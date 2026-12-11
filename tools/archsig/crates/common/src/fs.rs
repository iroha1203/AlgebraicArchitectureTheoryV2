//! 原子的ファイル/ディレクトリ書込・symlink 拒否・上限付き読込・排他ロック・相対パス正規化共通基盤。

use crate::control::{Checkpoint, Control};
use crate::limits::{DEFAULT_MAX_FILE_BYTES, read_regular_file_bounded, size_limit_exceeded_info};
use std::fs::{self, File, OpenOptions, TryLockError};
use std::io::{Seek, SeekFrom, Write};
use std::path::{Component, Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

/// ファイル・ディレクトリ出力オプション。
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct OutDirOptions {
    pub create_parents: bool,
    pub overwrite: bool,
    pub no_fsync: bool,
}

/// 相対パス解決時の基準ディレクトリ種別。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PathOriginBase {
    Root,
    Workspace,
    Fallback,
}

/// `archsig-common::fs` の中立エラー種別（呼び出し層で各クレートのエラー規約へ写像する）。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FsErrorKind {
    SymlinkRejected,
    NotFound,
    NotRegularFile,
    TooLarge,
    InvalidUtf8,
    InvalidOutDir,
    OutExists,
    MissingOutParent,
    InvalidOutParent,
    PathOutsideRoot,
    InvalidPath,
    WriteLockBusy,
    Interrupted,
    Io,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FsError {
    pub kind: FsErrorKind,
    pub message: String,
    pub path: Option<String>,
}

impl FsError {
    fn new(kind: FsErrorKind, message: impl Into<String>) -> Self {
        Self {
            kind,
            message: message.into(),
            path: None,
        }
    }

    pub fn with_path(mut self, path: impl Into<String>) -> Self {
        self.path = Some(path.into());
        self
    }

    pub fn with_path_ref(mut self, path: &Path) -> Self {
        self.path = Some(path.to_string_lossy().into_owned());
        self
    }
}

pub fn reject_symlink_if_exists(path: &Path) -> Result<(), FsError> {
    match fs::symlink_metadata(path) {
        Ok(meta) if meta.file_type().is_symlink() => Err(FsError::new(
            FsErrorKind::SymlinkRejected,
            format!("symlink `{}` is forbidden", path.display()),
        )
        .with_path_ref(path)),
        _ => Ok(()),
    }
}

pub fn reject_symlink_rel(base: &Path, rel: &str) -> Result<(), FsError> {
    let mut cur = base.to_path_buf();
    for comp in Path::new(rel).components() {
        match comp {
            Component::CurDir => {}
            Component::Normal(seg) => {
                cur.push(seg);
                reject_symlink_if_exists(&cur)?;
            }
            _ => {}
        }
    }
    Ok(())
}

pub fn ensure_dir_no_symlink(dir: &Path) -> Result<(), FsError> {
    reject_symlink_if_exists(dir)?;
    fs::create_dir_all(dir).map_err(|e| {
        FsError::new(
            FsErrorKind::Io,
            format!("failed creating `{}`: {e}", dir.display()),
        )
        .with_path_ref(dir)
    })?;
    reject_symlink_if_exists(dir)
}

pub fn read_bounded_no_symlink(path: &Path, max_bytes: u64) -> Result<Vec<u8>, FsError> {
    reject_symlink_if_exists(path)?;
    let meta = fs::symlink_metadata(path).map_err(|e| {
        if e.kind() == std::io::ErrorKind::NotFound {
            FsError::new(
                FsErrorKind::NotFound,
                format!("input file `{}` not found", path.display()),
            )
            .with_path_ref(path)
        } else {
            FsError::new(
                FsErrorKind::Io,
                format!("failed inspecting `{}`: {e}", path.display()),
            )
            .with_path_ref(path)
        }
    })?;
    if meta.file_type().is_symlink() {
        return Err(FsError::new(
            FsErrorKind::SymlinkRejected,
            format!("symlink `{}` is forbidden", path.display()),
        )
        .with_path_ref(path));
    }
    if !meta.is_file() {
        return Err(FsError::new(
            FsErrorKind::NotRegularFile,
            format!("input `{}` is not a regular file", path.display()),
        )
        .with_path_ref(path));
    }
    read_regular_file_bounded(path, max_bytes)
        .map_err(|e| classify_bounded_read_error(path, max_bytes, e))
}

fn classify_bounded_read_error(path: &Path, max_bytes: u64, e: std::io::Error) -> FsError {
    if let Some(info) = size_limit_exceeded_info(&e) {
        FsError::new(
            FsErrorKind::TooLarge,
            format!(
                "`{}` exceeds max_file_bytes ({} > {max_bytes}): {e}",
                path.display(),
                info.observed
            ),
        )
        .with_path_ref(path)
    } else if e.kind() == std::io::ErrorKind::NotFound {
        FsError::new(
            FsErrorKind::NotFound,
            format!("input file `{}` not found: {e}", path.display()),
        )
        .with_path_ref(path)
    } else {
        FsError::new(
            FsErrorKind::Io,
            format!("failed reading `{}`: {e}", path.display()),
        )
        .with_path_ref(path)
    }
}

pub fn read_no_symlink_bounded(path: &Path, max_bytes: u64) -> Result<String, FsError> {
    let bytes = read_bounded_no_symlink(path, max_bytes)?;
    String::from_utf8(bytes).map_err(|e| {
        FsError::new(
            FsErrorKind::InvalidUtf8,
            format!("failed to read `{}` as UTF-8: {e}", path.display()),
        )
        .with_path_ref(path)
    })
}

pub fn read_no_symlink(path: &Path) -> Result<String, FsError> {
    read_no_symlink_bounded(path, DEFAULT_MAX_FILE_BYTES)
}

pub fn write_atomic_no_symlink(path: &Path, bytes: &[u8]) -> Result<(), FsError> {
    write_atomic_no_symlink_opts(path, bytes, false)
}

pub fn write_atomic_no_symlink_opts(
    path: &Path,
    bytes: &[u8],
    no_fsync: bool,
) -> Result<(), FsError> {
    reject_symlink_if_exists(path)?;
    let parent = path.parent().unwrap_or_else(|| Path::new("."));
    let tmp = sibling_temp_path(path, "tmp");
    let mut file = OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&tmp)
        .map_err(|e| {
            FsError::new(
                FsErrorKind::Io,
                format!("cannot create temp `{}`: {e}", tmp.display()),
            )
            .with_path_ref(&tmp)
        })?;
    let write_res = if no_fsync {
        file.write_all(bytes)
    } else {
        file.write_all(bytes).and_then(|()| file.sync_all())
    };
    if let Err(e) = write_res {
        let _ = fs::remove_file(&tmp);
        return Err(FsError::new(
            FsErrorKind::Io,
            format!(
                "failed writing `{}` in `{}`: {e}",
                path.display(),
                parent.display()
            ),
        )
        .with_path_ref(path));
    }
    if let Err(e) = fs::rename(&tmp, path) {
        let _ = fs::remove_file(&tmp);
        return Err(FsError::new(
            FsErrorKind::Io,
            format!("failed renaming `{}`: {e}", path.display()),
        )
        .with_path_ref(path));
    }
    Ok(())
}

/// `WriteLockGuard::acquire` の既定最大待機時間（並列 `record` / `lock` の直列化用）。
pub const DEFAULT_WRITE_LOCK_WAIT: Duration = Duration::from_secs(2);

/// `.archsig/write.lock` の OS ファイルロック（`File::try_lock`）による排他取得・待機・`Drop` 時自動解放ガード。
///
/// プロセスが `SIGKILL` / OOM 等で異常終了した場合も OS カーネルがロックを自動解放するため、
/// 残留ファイルによる恒久停止が起きない。ロックファイル自体は unlink せず同一 inode 上で直列化する。
pub struct WriteLockGuard {
    _file: File,
}

impl WriteLockGuard {
    /// 既定の待機上限（`DEFAULT_WRITE_LOCK_WAIT`）で指数バックオフ待機しつつ排他ロックを取得する。
    pub fn acquire(root_dir: &Path) -> Result<Self, FsError> {
        Self::acquire_with_timeout(root_dir, DEFAULT_WRITE_LOCK_WAIT, None)
    }

    /// 待機なしで即時排他ロックを試行する（競合時は即 `WriteLockBusy`）。
    pub fn try_acquire(root_dir: &Path) -> Result<Self, FsError> {
        Self::acquire_with_timeout(root_dir, Duration::ZERO, None)
    }

    /// 指定待機時間と協調中断（`Control`）付きで排他ロックを取得する。
    pub fn acquire_with_timeout(
        root_dir: &Path,
        wait_timeout: Duration,
        control: Option<&Control>,
    ) -> Result<Self, FsError> {
        let lock_dir = root_dir.join(".archsig");
        ensure_dir_no_symlink(&lock_dir)?;
        let lock_path = lock_dir.join("write.lock");
        reject_symlink_if_exists(&lock_path)?;
        let mut f = OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .truncate(false)
            .open(&lock_path)
            .map_err(|e| {
                FsError::new(
                    FsErrorKind::Io,
                    format!("cannot open `{}`: {e}", lock_path.display()),
                )
                .with_path_ref(&lock_path)
            })?;
        let deadline = Instant::now() + wait_timeout;
        let mut backoff = Duration::from_millis(2);
        loop {
            if let Some(ctrl) = control
                && let Err(sig) = ctrl.checkpoint(Checkpoint::Work)
            {
                return Err(FsError::new(
                    FsErrorKind::Interrupted,
                    format!(
                        "interrupted ({sig:?}) while waiting for `{}`",
                        lock_path.display()
                    ),
                )
                .with_path_ref(&lock_path));
            }
            match f.try_lock() {
                Ok(()) => {
                    let _ = f.set_len(0);
                    let _ = f.seek(SeekFrom::Start(0));
                    let _ = writeln!(f, "pid={}", std::process::id());
                    return Ok(Self { _file: f });
                }
                Err(TryLockError::WouldBlock) => {
                    let now = Instant::now();
                    if now >= deadline {
                        return Err(FsError::new(
                            FsErrorKind::WriteLockBusy,
                            format!(
                                "failed to acquire `{}` within {}ms (lock held by another process)",
                                lock_path.display(),
                                wait_timeout.as_millis()
                            ),
                        )
                        .with_path_ref(&lock_path));
                    }
                    let remaining = deadline.saturating_duration_since(now);
                    std::thread::sleep(backoff.min(remaining));
                    backoff = (backoff * 2).min(Duration::from_millis(50));
                }
                Err(TryLockError::Error(e)) => {
                    return Err(FsError::new(
                        FsErrorKind::Io,
                        format!("failed to lock `{}`: {e}", lock_path.display()),
                    )
                    .with_path_ref(&lock_path));
                }
            }
        }
    }
}

fn normalize_dir_path(dir: &Path) -> PathBuf {
    let raw = dir.to_string_lossy();
    let trimmed = raw.trim_end_matches(['/', '\\']);
    if trimmed.is_empty() && !raw.is_empty() {
        dir.to_path_buf()
    } else {
        PathBuf::from(trimmed)
    }
}

pub fn validate_output_dir(dir: &Path, opts: OutDirOptions) -> Result<(), FsError> {
    let dir_norm = normalize_dir_path(dir);
    let dir = dir_norm.as_path();
    if dir.as_os_str().is_empty() {
        return Err(FsError::new(
            FsErrorKind::InvalidOutDir,
            "--out path is empty",
        ));
    }
    match fs::symlink_metadata(dir) {
        Ok(meta) => {
            if meta.file_type().is_symlink() || !meta.is_dir() {
                return Err(FsError::new(
                    FsErrorKind::InvalidOutDir,
                    format!(
                        "cannot write to non-directory or symlink `--out` `{}`",
                        dir.display()
                    ),
                )
                .with_path_ref(dir));
            }
            if !opts.overwrite {
                return Err(FsError::new(
                    FsErrorKind::OutExists,
                    format!(
                        "output directory `{}` already exists (pass --overwrite to replace)",
                        dir.display()
                    ),
                )
                .with_path_ref(dir));
            }
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => {
            return Err(FsError::new(
                FsErrorKind::Io,
                format!("cannot inspect `--out` `{}`: {e}", dir.display()),
            )
            .with_path_ref(dir));
        }
    }
    let parent = dir
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    if opts.create_parents {
        ensure_creatable_parent(parent)?;
    } else if !fs::metadata(parent).is_ok_and(|m| m.is_dir()) {
        return Err(FsError::new(
            FsErrorKind::MissingOutParent,
            format!(
                "output parent directory `{}` does not exist (pass --create-parents)",
                parent.display()
            ),
        )
        .with_path_ref(parent));
    }
    Ok(())
}

pub fn publish_output_dir(
    dir: &Path,
    files: &[(&str, &[u8])],
    opts: OutDirOptions,
) -> Result<(), FsError> {
    let dir_norm = normalize_dir_path(dir);
    let dir = dir_norm.as_path();
    validate_output_dir(dir, opts)?;
    if opts.create_parents
        && let Some(parent) = dir.parent().filter(|p| !p.as_os_str().is_empty())
    {
        fs::create_dir_all(parent).map_err(|e| {
            FsError::new(
                FsErrorKind::Io,
                format!("cannot create parent directory `{}`: {e}", parent.display()),
            )
            .with_path_ref(parent)
        })?;
    }
    let tmp_dir = sibling_temp_path(dir, "stage");
    fs::create_dir(&tmp_dir).map_err(|e| {
        FsError::new(
            FsErrorKind::Io,
            format!(
                "cannot create staging directory `{}`: {e}",
                tmp_dir.display()
            ),
        )
        .with_path_ref(&tmp_dir)
    })?;
    let mut guard = TempDirGuard {
        path: Some(tmp_dir.clone()),
    };
    for (name, bytes) in files {
        let p = tmp_dir.join(name);
        write_and_maybe_sync(&p, bytes, opts.no_fsync).map_err(|e| {
            FsError::new(
                FsErrorKind::Io,
                format!("cannot write staged file `{}`: {e}", p.display()),
            )
            .with_path_ref(&p)
        })?;
    }
    if !opts.no_fsync
        && let Ok(d) = File::open(&tmp_dir)
    {
        let _ = d.sync_all();
    }

    if let Ok(meta) = fs::symlink_metadata(dir) {
        if meta.file_type().is_symlink() || !meta.is_dir() {
            return Err(FsError::new(
                FsErrorKind::InvalidOutDir,
                format!(
                    "cannot overwrite non-directory or symlink `--out` `{}`",
                    dir.display()
                ),
            )
            .with_path_ref(dir));
        }
        if !opts.overwrite {
            return Err(FsError::new(
                FsErrorKind::OutExists,
                format!("output directory `{}` already exists", dir.display()),
            )
            .with_path_ref(dir));
        }
        let backup = sibling_temp_path(dir, "backup");
        fs::rename(dir, &backup).map_err(|e| {
            FsError::new(
                FsErrorKind::Io,
                format!("cannot move existing output `{}`: {e}", dir.display()),
            )
            .with_path_ref(dir)
        })?;
        match fs::rename(&tmp_dir, dir) {
            Ok(()) => {
                guard.path = None;
                let _ = fs::remove_dir_all(&backup);
                Ok(())
            }
            Err(e) => {
                let _ = fs::rename(&backup, dir);
                Err(FsError::new(
                    FsErrorKind::Io,
                    format!("cannot publish output directory `{}`: {e}", dir.display()),
                )
                .with_path_ref(dir))
            }
        }
    } else {
        fs::rename(&tmp_dir, dir).map_err(|e| {
            FsError::new(
                FsErrorKind::Io,
                format!("cannot publish output directory `{}`: {e}", dir.display()),
            )
            .with_path_ref(dir)
        })?;
        guard.path = None;
        Ok(())
    }
}

pub fn relative_slash_path_in_root_or_ws(
    file: &Path,
    root: Option<&Path>,
    ws_dir: Option<&Path>,
) -> Result<(String, PathOriginBase), FsError> {
    let Some(root_dir) = root else {
        if let Some(ws) = ws_dir
            && let Ok(rel) = strip_normalized_prefix(file, ws)
        {
            return Ok((rel, PathOriginBase::Workspace));
        }
        let name = file
            .file_name()
            .and_then(|n| n.to_str())
            .map(str::to_owned)
            .ok_or_else(|| {
                FsError::new(
                    FsErrorKind::InvalidPath,
                    format!("cannot determine UTF-8 file name for `{}`", file.display()),
                )
                .with_path_ref(file)
            })?;
        return Ok((name, PathOriginBase::Fallback));
    };
    if let Ok(rel) = strip_normalized_prefix(file, root_dir) {
        return Ok((rel, PathOriginBase::Root));
    }
    if let Some(ws) = ws_dir
        && let Ok(rel) = strip_normalized_prefix(file, ws)
    {
        return Ok((rel, PathOriginBase::Workspace));
    }
    Err(FsError::new(
        FsErrorKind::PathOutsideRoot,
        format!(
            "file `{}` must reside under `--root` `{}`{}",
            file.display(),
            root_dir.display(),
            ws_dir
                .map(|w| format!(" or workspace `{}`", w.display()))
                .unwrap_or_default()
        ),
    )
    .with_path_ref(file))
}

fn strip_normalized_prefix(file: &Path, base: &Path) -> Result<String, FsError> {
    let canon_base = fs::canonicalize(base).unwrap_or_else(|_| base.to_path_buf());
    let canon_file = fs::canonicalize(file).unwrap_or_else(|_| file.to_path_buf());
    let rel = canon_file.strip_prefix(&canon_base).map_err(|_| {
        FsError::new(
            FsErrorKind::PathOutsideRoot,
            format!(
                "file `{}` must reside under `{}`",
                file.display(),
                base.display()
            ),
        )
        .with_path_ref(file)
    })?;
    let mut parts = Vec::new();
    for comp in rel.components() {
        match comp {
            Component::Normal(seg) => {
                let s = seg.to_str().ok_or_else(|| {
                    FsError::new(
                        FsErrorKind::InvalidPath,
                        format!("non-UTF-8 segment in `{}`", file.display()),
                    )
                    .with_path_ref(file)
                })?;
                parts.push(s);
            }
            _ => {
                return Err(FsError::new(
                    FsErrorKind::InvalidPath,
                    format!("file `{}` resolves to non-normalized path", file.display()),
                )
                .with_path_ref(file));
            }
        }
    }
    if parts.is_empty() {
        return Err(FsError::new(
            FsErrorKind::InvalidPath,
            format!(
                "file `{}` resolves to empty relative path under `{}`",
                file.display(),
                base.display()
            ),
        )
        .with_path_ref(file));
    }
    Ok(parts.join("/"))
}

struct TempDirGuard {
    path: Option<PathBuf>,
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        if let Some(p) = self.path.take() {
            let _ = fs::remove_dir_all(p);
        }
    }
}

fn ensure_creatable_parent(parent: &Path) -> Result<(), FsError> {
    let mut cur = Some(parent);
    while let Some(dir) = cur {
        if dir.as_os_str().is_empty() {
            break;
        }
        if let Ok(meta) = fs::symlink_metadata(dir) {
            let is_dir = if meta.file_type().is_symlink() {
                fs::metadata(dir).is_ok_and(|m| m.is_dir())
            } else {
                meta.is_dir()
            };
            if !is_dir {
                return Err(FsError::new(
                    FsErrorKind::InvalidOutParent,
                    format!(
                        "output parent ancestor `{}` is not a directory",
                        dir.display()
                    ),
                )
                .with_path_ref(dir));
            }
            break;
        }
        cur = dir.parent();
    }
    Ok(())
}

fn sibling_temp_path(target: &Path, tag: &str) -> PathBuf {
    static COUNTER: AtomicU64 = AtomicU64::new(0);
    let n = COUNTER.fetch_add(1, Ordering::Relaxed);
    let pid = std::process::id();
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let file_name = target
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("archsig");
    let parent = target
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    parent.join(format!(".{file_name}.{tag}.{pid}.{nanos}.{n}.tmp"))
}

fn write_and_maybe_sync(path: &Path, bytes: &[u8], no_fsync: bool) -> std::io::Result<()> {
    let mut f = File::create(path)?;
    f.write_all(bytes)?;
    if !no_fsync {
        f.sync_all()?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn p8_read_no_symlink_bounded_and_invalid_data_classification() {
        let dir = std::env::temp_dir().join(format!("archsig-common-fs-p8-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();

        let ok_file = dir.join("ok.txt");
        fs::write(&ok_file, "hello").unwrap();
        assert_eq!(read_no_symlink_bounded(&ok_file, 5).unwrap(), "hello");
        assert_eq!(read_no_symlink(&ok_file).unwrap(), "hello");

        let err_large = read_no_symlink_bounded(&ok_file, 4).unwrap_err();
        assert_eq!(err_large.kind, FsErrorKind::TooLarge);

        let bad_utf8 = dir.join("bad_utf8.bin");
        fs::write(&bad_utf8, [0xffu8, 0xfe, 0x00]).unwrap();
        let err_utf8 = read_no_symlink_bounded(&bad_utf8, 16).unwrap_err();
        assert_eq!(err_utf8.kind, FsErrorKind::InvalidUtf8);

        let genuine_invalid =
            std::io::Error::new(std::io::ErrorKind::InvalidData, "genuine io invalid data");
        let classified = classify_bounded_read_error(&ok_file, 16, genuine_invalid);
        assert_eq!(classified.kind, FsErrorKind::Io);

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn write_lock_recovers_stale_file_serializes_threads_and_honors_control() {
        let dir =
            std::env::temp_dir().join(format!("archsig_p3_lock_test_{}", std::process::id(),));
        fs::create_dir_all(dir.join(".archsig")).unwrap();
        // Stale unheld lock file with dead PID must auto-recover
        fs::write(dir.join(".archsig/write.lock"), "pid=99999999\n").unwrap();
        {
            let _g1 = WriteLockGuard::acquire(&dir).expect("stale lock file must auto-recover");
            // Immediate try_acquire fails with WriteLockBusy
            let busy = WriteLockGuard::try_acquire(&dir)
                .err()
                .expect("held lock must fail try_acquire");
            assert_eq!(busy.kind, FsErrorKind::WriteLockBusy);

            // Control cancellation interrupts lock wait immediately
            let ctrl = Control::new(|_| Some(crate::control::Signal::Int));
            let intr =
                WriteLockGuard::acquire_with_timeout(&dir, Duration::from_secs(5), Some(&ctrl))
                    .err()
                    .expect("cancelled control must interrupt lock wait");
            assert_eq!(intr.kind, FsErrorKind::Interrupted);
        }

        // Concurrent threads serialize via backoff wait
        let counter = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
        let mut handles = Vec::new();
        for _ in 0..4 {
            let d = dir.clone();
            let c = std::sync::Arc::clone(&counter);
            handles.push(std::thread::spawn(move || {
                let _g = WriteLockGuard::acquire(&d).expect("thread must acquire lock");
                std::thread::sleep(Duration::from_millis(10));
                c.fetch_add(1, Ordering::SeqCst);
            }));
        }
        for h in handles {
            h.join().unwrap();
        }
        assert_eq!(counter.load(Ordering::SeqCst), 4);
        let _ = fs::remove_dir_all(&dir);
    }
}
