//! シンボリックリンク拒否・サイズ上限読込・一時領域経由の原子的ディレクトリ公開・相対パス解決。

use archsig_ir::{IrError, IrResult};
use archsig_lang::lock::reject_symlink_if_exists;
use std::fs::{self, File};
use std::io::Write;
use std::path::{Component, Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

/// ファイル・ディレクトリ出力オプション。
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct TlaOutOptions {
    pub create_parents: bool,
    pub overwrite: bool,
    pub no_fsync: bool,
}

pub fn read_bounded_no_symlink(path: &Path, max_bytes: u64) -> IrResult<Vec<u8>> {
    reject_symlink_if_exists(path)?;
    let meta = fs::symlink_metadata(path)
        .map_err(|e| IrError::io_error(format!("failed inspecting `{}`: {e}", path.display())))?;
    if meta.file_type().is_symlink() {
        return Err(IrError::symlink_rejected(&path.display().to_string()));
    }
    if !meta.is_file() {
        return Err(IrError::invalid(
            "invalid_input_file",
            format!("input `{}` is not a regular file", path.display()),
        ));
    }
    if meta.len() > max_bytes {
        return Err(IrError::invalid(
            "input_too_large",
            format!(
                "input `{}` exceeds max_file_bytes ({} > {max_bytes})",
                path.display(),
                meta.len()
            ),
        ));
    }
    fs::read(path)
        .map_err(|e| IrError::io_error(format!("failed reading `{}`: {e}", path.display())))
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

pub fn validate_output_dir(dir: &Path, opts: TlaOutOptions) -> IrResult<()> {
    let dir_norm = normalize_dir_path(dir);
    let dir = dir_norm.as_path();
    if dir.as_os_str().is_empty() {
        return Err(IrError::usage("invalid_out_dir", "--out path is empty"));
    }
    let meta_res = fs::symlink_metadata(dir);
    match meta_res {
        Ok(meta) => {
            if meta.file_type().is_symlink() || !meta.is_dir() {
                return Err(IrError::usage(
                    "invalid_out_dir",
                    format!(
                        "cannot write to non-directory or symlink `--out` `{}`",
                        dir.display()
                    ),
                ));
            }
            if !opts.overwrite {
                return Err(IrError::usage(
                    "out_exists",
                    format!(
                        "output directory `{}` already exists (pass --overwrite to replace)",
                        dir.display()
                    ),
                ));
            }
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => {
            return Err(IrError::io_error(format!(
                "cannot inspect `--out` `{}`: {e}",
                dir.display()
            )));
        }
    }
    let parent = dir
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    if opts.create_parents {
        ensure_creatable_parent(parent)?;
    } else if !fs::metadata(parent).is_ok_and(|m| m.is_dir()) {
        return Err(IrError::usage(
            "missing_out_parent",
            format!(
                "output parent directory `{}` does not exist (pass --create-parents)",
                parent.display()
            ),
        ));
    }
    Ok(())
}

pub fn publish_output_dir(
    dir: &Path,
    files: &[(&str, &[u8])],
    opts: TlaOutOptions,
) -> IrResult<()> {
    let dir_norm = normalize_dir_path(dir);
    let dir = dir_norm.as_path();
    validate_output_dir(dir, opts)?;
    if opts.create_parents
        && let Some(parent) = dir.parent().filter(|p| !p.as_os_str().is_empty())
    {
        fs::create_dir_all(parent).map_err(|e| {
            IrError::io_error(format!(
                "cannot create parent directory `{}`: {e}",
                parent.display()
            ))
        })?;
    }
    let tmp_dir = sibling_temp_path(dir, "tla_export");
    fs::create_dir(&tmp_dir).map_err(|e| {
        IrError::io_error(format!(
            "cannot create staging directory `{}`: {e}",
            tmp_dir.display()
        ))
    })?;
    let mut guard = TempDirGuard {
        path: Some(tmp_dir.clone()),
    };
    for (name, bytes) in files {
        let p = tmp_dir.join(name);
        write_and_maybe_sync(&p, bytes, opts.no_fsync).map_err(|e| {
            IrError::io_error(format!("cannot write staged file `{}`: {e}", p.display()))
        })?;
    }
    if !opts.no_fsync
        && let Ok(d) = File::open(&tmp_dir)
    {
        let _ = d.sync_all();
    }

    if let Ok(meta) = fs::symlink_metadata(dir) {
        if meta.file_type().is_symlink() || !meta.is_dir() {
            return Err(IrError::usage(
                "invalid_out_dir",
                format!(
                    "cannot overwrite non-directory or symlink `--out` `{}`",
                    dir.display()
                ),
            ));
        }
        if !opts.overwrite {
            return Err(IrError::usage(
                "out_exists",
                format!("output directory `{}` already exists", dir.display()),
            ));
        }
        let backup = sibling_temp_path(dir, "tla_backup");
        fs::rename(dir, &backup).map_err(|e| {
            IrError::io_error(format!(
                "cannot move existing output `{}`: {e}",
                dir.display()
            ))
        })?;
        match fs::rename(&tmp_dir, dir) {
            Ok(()) => {
                guard.path = None;
                let _ = fs::remove_dir_all(&backup);
                Ok(())
            }
            Err(e) => {
                let _ = fs::rename(&backup, dir);
                Err(IrError::io_error(format!(
                    "cannot publish output directory `{}`: {e}",
                    dir.display()
                )))
            }
        }
    } else {
        fs::rename(&tmp_dir, dir).map_err(|e| {
            IrError::io_error(format!(
                "cannot publish output directory `{}`: {e}",
                dir.display()
            ))
        })?;
        guard.path = None;
        Ok(())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PathOriginBase {
    Root,
    Workspace,
    Fallback,
}

pub fn relative_slash_path(file: &Path, root: Option<&Path>) -> IrResult<String> {
    relative_slash_path_in_root_or_ws(file, root, None).map(|(p, _)| p)
}

pub fn relative_slash_path_in_root_or_ws(
    file: &Path,
    root: Option<&Path>,
    ws_dir: Option<&Path>,
) -> IrResult<(String, PathOriginBase)> {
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
                IrError::invalid(
                    "invalid_path",
                    format!("cannot determine UTF-8 file name for `{}`", file.display()),
                )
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
    Err(IrError::invalid(
        "path_outside_root",
        format!(
            "file `{}` must reside under `--root` `{}`{}",
            file.display(),
            root_dir.display(),
            ws_dir
                .map(|w| format!(" or workspace `{}`", w.display()))
                .unwrap_or_default()
        ),
    ))
}

fn strip_normalized_prefix(file: &Path, base: &Path) -> IrResult<String> {
    let canon_base = fs::canonicalize(base).unwrap_or_else(|_| base.to_path_buf());
    let canon_file = fs::canonicalize(file).unwrap_or_else(|_| file.to_path_buf());
    let rel = canon_file.strip_prefix(&canon_base).map_err(|_| {
        IrError::invalid(
            "path_outside_root",
            format!(
                "file `{}` must reside under `{}`",
                file.display(),
                base.display()
            ),
        )
    })?;
    let mut parts = Vec::new();
    for comp in rel.components() {
        match comp {
            Component::Normal(seg) => {
                let s = seg.to_str().ok_or_else(|| {
                    IrError::invalid(
                        "invalid_path",
                        format!("non-UTF-8 segment in `{}`", file.display()),
                    )
                })?;
                parts.push(s);
            }
            _ => {
                return Err(IrError::invalid(
                    "invalid_path",
                    format!("file `{}` resolves to non-normalized path", file.display()),
                ));
            }
        }
    }
    if parts.is_empty() {
        return Err(IrError::invalid(
            "invalid_path",
            format!(
                "file `{}` resolves to empty relative path under `{}`",
                file.display(),
                base.display()
            ),
        ));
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

fn ensure_creatable_parent(parent: &Path) -> IrResult<()> {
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
                return Err(IrError::usage(
                    "invalid_out_parent",
                    format!(
                        "output parent ancestor `{}` is not a directory",
                        dir.display()
                    ),
                ));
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
    let base = target
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("archsig_out");
    let parent = target
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    parent.join(format!(".{base}.{tag}.{pid}.{n}.tmp"))
}

fn write_and_maybe_sync(path: &Path, bytes: &[u8], no_fsync: bool) -> std::io::Result<()> {
    let mut f = File::create(path)?;
    f.write_all(bytes)?;
    if !no_fsync {
        f.sync_all()?;
    }
    Ok(())
}
