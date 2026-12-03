//! ArchSig ⇔ TLA+（TLC）言語非依存の双方向連携コマンド（`archsig tla export` / `archsig tla ingest`）。
//!
//! - `export`: 検査済み ArchSig 3 入力と明示有限境界から、対応表（`archsig.tla-mapping/1`）付きの
//!   TLA+ 仕様（`.tla` / `.cfg`）を生成する。未観測値・境界未指定・未対応構文は近似せず明示拒否する。
//! - `ingest`: TLC 実行ログと対応表から、有限モデル検査の事実と反例トレース最終状態を
//!   根拠付き（SHA-256・UTF-8 byte span・取得手段 `runtime_observation`・対応範囲明示）で
//!   `archsig.archmap/2` へ還流する。

pub mod export;
pub mod expr;
pub mod ingest;
mod render;
pub mod tlc_log;

use crate::cli::OutOptions;
use crate::run::{Outcome, Signals, output};
use archsig_common::canonical::{Json, JsonObject};
use archsig_common::control::{Checkpoint, Control};
use archsig_common::issue::{Code, Details, Issue, Location};
use archsig_common::json::{JNode, JValue};
use archsig_input::result::{ResultIssue, Status};
use std::collections::BTreeSet;
use std::io::Write;
use std::path::{Path, PathBuf};

pub const TLA_MAPPING_FORMAT: &str = "archsig.tla-mapping/1";
pub const TLA_EXPORT_FORMAT: &str = "archsig.tla-export/1";
pub const TLA_INGEST_FORMAT: &str = "archsig.tla-ingest/1";

pub(crate) fn invalid_issue(
    signals: &mut dyn Signals,
    code: Code,
    message: impl Into<String>,
) -> Outcome {
    let status = if code == Code::UnsupportedVersion {
        Status::Unsupported
    } else {
        Status::Invalid
    };
    let exit_code = if status == Status::Unsupported {
        69
    } else {
        65
    };
    let issue = Issue {
        code,
        message: message.into(),
        location: Location::ArchMap {
            pointer: String::new(),
            span: None,
        },
        details: Details::Empty,
    };
    output::notify(
        signals,
        status,
        exit_code,
        None,
        vec![ResultIssue::Input(issue).wire()],
    )
}

pub(crate) fn unsupported_issue(signals: &mut dyn Signals, message: impl Into<String>) -> Outcome {
    let issue = Issue {
        code: Code::UnsupportedVersion,
        message: message.into(),
        location: Location::Law { span: (0, 0) },
        details: Details::Empty,
    };
    output::notify(
        signals,
        Status::Unsupported,
        69,
        None,
        vec![ResultIssue::Input(issue).wire()],
    )
}

pub(crate) fn usage_issue(
    signals: &mut dyn Signals,
    argument: impl Into<String>,
    message: impl Into<String>,
) -> Outcome {
    output::usage_without_result(
        signals,
        ResultIssue::Usage {
            argument: argument.into(),
            message: message.into(),
        },
    )
}

pub(crate) fn io_issue(
    signals: &mut dyn Signals,
    operation: &'static str,
    path: &Path,
    message: impl Into<String>,
) -> Outcome {
    output::without_result(
        signals,
        Status::Error,
        vec![ResultIssue::Io {
            operation,
            path: path.to_string_lossy().into_owned(),
            message: message.into(),
        }],
    )
}

pub(crate) fn check_control(control: &Control, signals: &mut dyn Signals) -> Result<(), Outcome> {
    if let Err(sig) = control.checkpoint(Checkpoint::Work) {
        return Err(output::without_result(
            signals,
            Status::Interrupted,
            vec![ResultIssue::Cancelled(sig)],
        ));
    }
    Ok(())
}

struct TempPathGuard {
    path: Option<PathBuf>,
    is_dir: bool,
}

impl TempPathGuard {
    fn dir(path: PathBuf) -> Self {
        Self {
            path: Some(path),
            is_dir: true,
        }
    }

    fn file(path: PathBuf) -> Self {
        Self {
            path: Some(path),
            is_dir: false,
        }
    }

    fn disarm(&mut self) {
        self.path = None;
    }
}

impl Drop for TempPathGuard {
    fn drop(&mut self) {
        if let Some(p) = self.path.take() {
            if self.is_dir {
                let _ = std::fs::remove_dir_all(p);
            } else {
                let _ = std::fs::remove_file(p);
            }
        }
    }
}

fn sibling_temp_path(target: &Path, tag: &str) -> PathBuf {
    use std::hash::BuildHasher;
    static COUNTER: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let n = COUNTER.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let pid = std::process::id();
    let salt = std::collections::hash_map::RandomState::new().hash_one((pid, n));
    let base = target
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("archsig_out");
    let parent = target
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    parent.join(format!(".{base}.{tag}.{pid}.{salt:016x}.tmp"))
}

fn sync_dir_if_supported(dir: &Path, no_fsync: bool) -> std::io::Result<()> {
    if no_fsync {
        return Ok(());
    }
    #[cfg(unix)]
    {
        if let Ok(d) = std::fs::File::open(dir) {
            let _ = d.sync_all();
        }
    }
    #[cfg(not(unix))]
    {
        let _ = dir;
    }
    Ok(())
}

fn ensure_creatable_parent(parent: &Path) -> Result<(), String> {
    let mut cur = Some(parent);
    while let Some(dir) = cur {
        if dir.as_os_str().is_empty() {
            break;
        }
        if let Ok(meta) = std::fs::symlink_metadata(dir) {
            let is_dir = if meta.file_type().is_symlink() {
                std::fs::metadata(dir).is_ok_and(|m| m.is_dir())
            } else {
                meta.is_dir()
            };
            if !is_dir {
                return Err("output parent ancestor is not a directory".to_owned());
            }
            break;
        }
        cur = dir.parent();
    }
    Ok(())
}

/// 出力ファイル向けの pretty JSON を fail-closed でエンコードする（表示用フォールバックを使わない）。
pub(crate) fn encode_pretty_json(
    json: &Json,
    path: &Path,
    signals: &mut dyn Signals,
) -> Result<String, Outcome> {
    let encode_depth = archsig_common::limits::DEFAULT_MAX_JSON_DEPTH.saturating_mul(2);
    let mut rendered = json.try_pretty_with_max_depth(encode_depth).map_err(|err| {
        io_issue(
            signals,
            "encode",
            path,
            format!("cannot encode JSON for `{}`: {}", path.display(), err.message),
        )
    })?;
    rendered.push('\n');
    Ok(rendered)
}

fn write_and_maybe_sync(path: &Path, bytes: &[u8], no_fsync: bool) -> std::io::Result<()> {
    let mut f = std::fs::File::create(path)?;
    f.write_all(bytes)?;
    if !no_fsync {
        f.sync_all()?;
    }
    Ok(())
}

/// 出力ディレクトリを事前検査（symlink 保護・既存チェック）し、一時ディレクトリから全ファイルを原子的に公開する。
pub(crate) fn validate_output_dir(
    dir: &Path,
    opts: OutOptions,
    signals: &mut dyn Signals,
) -> Result<(), Outcome> {
    output::out_ok_with_options(dir, opts)
        .map_err(|msg| usage_issue(signals, "--out", msg))
}

pub(crate) fn publish_output_dir(
    dir: &Path,
    files: &[(&str, &[u8])],
    opts: OutOptions,
    signals: &mut dyn Signals,
) -> Result<(), Outcome> {
    validate_output_dir(dir, opts, signals)?;
    if opts.create_parents
        && let Some(parent) = dir.parent().filter(|p| !p.as_os_str().is_empty())
    {
        std::fs::create_dir_all(parent).map_err(|err| {
            io_issue(
                signals,
                "create",
                parent,
                format!(
                    "cannot create parent directory `{}`: {err}",
                    parent.display()
                ),
            )
        })?;
    }

    let tmp_dir = sibling_temp_path(dir, "tla_export");
    std::fs::create_dir(&tmp_dir).map_err(|err| {
        io_issue(
            signals,
            "create",
            &tmp_dir,
            format!("cannot create staging directory `{}`: {err}", tmp_dir.display()),
        )
    })?;
    let mut guard = TempPathGuard::dir(tmp_dir.clone());

    for (name, bytes) in files {
        let p = tmp_dir.join(name);
        write_and_maybe_sync(&p, bytes, opts.no_fsync).map_err(|err| {
            io_issue(
                signals,
                "write",
                &p,
                format!("cannot write staged file `{}`: {err}", p.display()),
            )
        })?;
    }
    sync_dir_if_supported(&tmp_dir, opts.no_fsync).map_err(|err| {
        io_issue(
            signals,
            "flush",
            &tmp_dir,
            format!("cannot flush staging directory `{}`: {err}", tmp_dir.display()),
        )
    })?;

    match crate::platform::rename_noreplace(&tmp_dir, dir) {
        Ok(()) => {
            guard.disarm();
            Ok(())
        }
        Err(err) if err.kind() == std::io::ErrorKind::AlreadyExists && opts.overwrite => {
            if let Ok(meta) = std::fs::symlink_metadata(dir)
                && (meta.file_type().is_symlink() || !meta.is_dir())
            {
                return Err(usage_issue(
                    signals,
                    "--out",
                    "cannot overwrite non-directory or symlink output path",
                ));
            }
            let backup = sibling_temp_path(dir, "tla_backup");
            crate::platform::rename_noreplace(dir, &backup).map_err(|e| {
                io_issue(
                    signals,
                    "rename",
                    dir,
                    format!("cannot move existing output directory `{}`: {e}", dir.display()),
                )
            })?;
            match crate::platform::rename_noreplace(&tmp_dir, dir) {
                Ok(()) => {
                    guard.disarm();
                    let _ = std::fs::remove_dir_all(&backup);
                    Ok(())
                }
                Err(e) => {
                    let _ = crate::platform::rename_noreplace(&backup, dir);
                    Err(io_issue(
                        signals,
                        "rename",
                        dir,
                        format!("cannot publish output directory `{}`: {e}", dir.display()),
                    ))
                }
            }
        }
        Err(err) if err.kind() == std::io::ErrorKind::AlreadyExists => Err(usage_issue(
            signals,
            "--out",
            "output path already exists",
        )),
        Err(err) => Err(io_issue(
            signals,
            "rename",
            dir,
            format!("cannot publish output directory `{}`: {err}", dir.display()),
        )),
    }
}

/// 単一出力ファイルを symlink 保護付きで検査し、一時ファイル + `rename_noreplace` で原子的に公開する。
pub(crate) fn validate_output_file(
    path: &Path,
    opts: OutOptions,
    signals: &mut dyn Signals,
) -> Result<(), Outcome> {
    if path.as_os_str().is_empty() {
        return Err(usage_issue(signals, "--out", "output path is empty"));
    }
    let raw_lossy = path.as_os_str().to_string_lossy();
    if raw_lossy.ends_with('/') || raw_lossy.ends_with('\\') {
        return Err(usage_issue(
            signals,
            "--out",
            "output file path must not end with a directory separator",
        ));
    }
    let last = raw_lossy.rsplit(['/', '\\']).next();
    if matches!(last, Some("" | "." | "..")) {
        return Err(usage_issue(
            signals,
            "--out",
            "output path must end with a file name",
        ));
    }
    if let Ok(meta) = std::fs::symlink_metadata(path) {
        if !opts.overwrite {
            return Err(usage_issue(
                signals,
                "--out",
                format!(
                    "output file `{}` already exists (pass --overwrite to replace)",
                    path.display()
                ),
            ));
        }
        if meta.file_type().is_symlink() || meta.is_dir() {
            return Err(usage_issue(
                signals,
                "--out",
                format!(
                    "cannot overwrite directory or symlink output path `{}`",
                    path.display()
                ),
            ));
        }
    }
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    if opts.create_parents {
        ensure_creatable_parent(parent).map_err(|msg| usage_issue(signals, "--out", msg))?;
    } else if !std::fs::metadata(parent).is_ok_and(|m| m.is_dir()) {
        return Err(usage_issue(
            signals,
            "--out",
            format!("output parent directory `{}` does not exist", parent.display()),
        ));
    }
    Ok(())
}

pub(crate) fn write_output_file_atomic(
    path: &Path,
    bytes: &[u8],
    opts: OutOptions,
    signals: &mut dyn Signals,
) -> Result<(), Outcome> {
    validate_output_file(path, opts, signals)?;
    if opts.create_parents
        && let Some(parent) = path.parent().filter(|p| !p.as_os_str().is_empty())
    {
        std::fs::create_dir_all(parent).map_err(|err| {
            io_issue(
                signals,
                "create",
                parent,
                format!(
                    "cannot create parent directory `{}`: {err}",
                    parent.display()
                ),
            )
        })?;
    }
    let tmp_file = sibling_temp_path(path, "tla_ingest");
    let mut guard = TempPathGuard::file(tmp_file.clone());
    write_and_maybe_sync(&tmp_file, bytes, opts.no_fsync).map_err(|err| {
        io_issue(
            signals,
            "write",
            &tmp_file,
            format!("cannot write temporary file `{}`: {err}", tmp_file.display()),
        )
    })?;

    match crate::platform::rename_noreplace(&tmp_file, path) {
        Ok(()) => {
            guard.disarm();
            Ok(())
        }
        Err(err) if err.kind() == std::io::ErrorKind::AlreadyExists && opts.overwrite => {
            if let Ok(meta) = std::fs::symlink_metadata(path)
                && (meta.file_type().is_symlink() || meta.is_dir())
            {
                return Err(usage_issue(
                    signals,
                    "--out",
                    format!(
                        "cannot overwrite directory or symlink output path `{}`",
                        path.display()
                    ),
                ));
            }
            let backup = sibling_temp_path(path, "tla_file_backup");
            crate::platform::rename_noreplace(path, &backup).map_err(|e| {
                io_issue(
                    signals,
                    "rename",
                    path,
                    format!("cannot move existing output file `{}`: {e}", path.display()),
                )
            })?;
            match crate::platform::rename_noreplace(&tmp_file, path) {
                Ok(()) => {
                    guard.disarm();
                    let _ = std::fs::remove_file(&backup);
                    Ok(())
                }
                Err(e) => {
                    let _ = crate::platform::rename_noreplace(&backup, path);
                    Err(io_issue(
                        signals,
                        "rename",
                        path,
                        format!("cannot publish `{}`: {e}", path.display()),
                    ))
                }
            }
        }
        Err(err) if err.kind() == std::io::ErrorKind::AlreadyExists => Err(usage_issue(
            signals,
            "--out",
            format!("output file `{}` already exists", path.display()),
        )),
        Err(err) => Err(io_issue(
            signals,
            "rename",
            path,
            format!("cannot publish `{}`: {err}", path.display()),
        )),
    }
}

/// TLA+ 標準組み込みモジュール名（モジュール名自己循環や TLC ログ識別衝突を防ぐため共通管理）。
pub(crate) const TLA_STDLIB_MODULES: &[&str] = &[
    "Naturals",
    "Integers",
    "Reals",
    "Sequences",
    "FiniteSets",
    "Bags",
    "TLC",
    "TLCExt",
    "_TLCTrace",
    "_TETrace",
    "_JsonTrace",
    "Peano",
    "ProtoReals",
    "Randomization",
    "Json",
    "IOUtils",
    "Toolbox",
];

/// TLA+ / TLA+2（SANY）予約語および `archsig tla export` が生成するトップレベル識別子集合。
pub(crate) const TLA_RESERVED_IDENTS: &[&str] = &[
    "ACTION",
    "ASSUME",
    "ASSUMPTION",
    "AXIOM",
    "BOOLEAN",
    "BY",
    "CASE",
    "CHOOSE",
    "CONSTANT",
    "CONSTANTS",
    "COROLLARY",
    "DEF",
    "DEFINE",
    "DEFS",
    "DOMAIN",
    "ELSE",
    "ENABLED",
    "EXCEPT",
    "EXTENDS",
    "FALSE",
    "HAVE",
    "HIDE",
    "IF",
    "IN",
    "INSTANCE",
    "Int",
    "Init",
    "LAMBDA",
    "LEMMA",
    "LET",
    "LOCAL",
    "MODULE",
    "NEW",
    "Nat",
    "Next",
    "OBVIOUS",
    "OMITTED",
    "ONLY",
    "OTHER",
    "PICK",
    "PROOF",
    "PROPOSITION",
    "PROVE",
    "QED",
    "RECURSIVE",
    "STATE",
    "STRING",
    "SUBSET",
    "SUFFICES",
    "Spec",
    "TAKE",
    "TEMPORAL",
    "THEN",
    "THEOREM",
    "TRUE",
    "TypeOK",
    "UNCHANGED",
    "UNION",
    "USE",
    "VARIABLE",
    "VARIABLES",
    "WITH",
    "WITNESS",
    "vars",
];

fn is_tla_reserved_ident(name: &str) -> bool {
    TLA_RESERVED_IDENTS.contains(&name) || name.starts_with("WF_") || name.starts_with("SF_")
}

/// TLA+ 識別子として安全な名前へ写し、`used` 集合とも衝突しない一意名を割り当てる。
pub(crate) fn allocate_tla_ident(raw: &str, prefix: &str, used: &mut BTreeSet<String>) -> String {
    let valid_chars = raw
        .bytes()
        .all(|b| b.is_ascii_alphanumeric() || b == b'_')
        && raw.bytes().next().is_some_and(|b| b.is_ascii_alphabetic());
    let base = if valid_chars && !is_tla_reserved_ident(raw) {
        raw.to_owned()
    } else {
        let cleaned: String = raw
            .chars()
            .map(|c| {
                if c.is_ascii_alphanumeric() || c == '_' {
                    c
                } else {
                    '_'
                }
            })
            .collect();
        format!("{prefix}{cleaned}")
    };
    if !is_tla_reserved_ident(&base) && used.insert(base.clone()) {
        return base;
    }
    // `WF` / `SF` 等は `_{n}` を付けると `WF_*` / `SF_*` 禁止接頭辞になるため `prefix` を付与してから連番化する
    let stem = if is_tla_reserved_ident(&format!("{base}_1")) {
        let prefixed = format!("{prefix}{base}");
        if !is_tla_reserved_ident(&prefixed) && used.insert(prefixed.clone()) {
            return prefixed;
        }
        prefixed
    } else {
        base
    };
    let mut n: usize = 1;
    loop {
        let cand = format!("{stem}_{n}");
        if !is_tla_reserved_ident(&cand) && used.insert(cand.clone()) {
            return cand;
        }
        n += 1;
    }
}

pub(crate) fn is_valid_tla_module_name(name: &str) -> bool {
    !name.is_empty()
        && name.bytes().next().is_some_and(|b| b.is_ascii_alphabetic())
        && name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
        && !is_tla_reserved_ident(name)
        && !TLA_STDLIB_MODULES.contains(&name)
}

/// ArchMap `Id` 規則（`[A-Za-z][A-Za-z0-9_.-]*`）を満たすか検査する。
pub(crate) fn is_valid_archmap_id(id: &str) -> bool {
    let mut bytes = id.bytes();
    let Some(first) = bytes.next() else {
        return false;
    };
    first.is_ascii_alphabetic()
        && bytes.all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.' | b'-'))
}

/// ArchSig `QName`（`Seg.Seg...`、各セグメントが `[A-Za-z][A-Za-z0-9_]*`）を満たすか検査する。
pub(crate) fn is_valid_qname(qname: &str) -> bool {
    let mut parts = qname.split('.');
    let mut count = 0usize;
    for seg in &mut parts {
        let mut bytes = seg.bytes();
        let Some(first) = bytes.next() else {
            return false;
        };
        if !first.is_ascii_alphabetic()
            || !bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_')
        {
            return false;
        }
        count += 1;
    }
    count >= 2
}

/// `JNode` を canonical `Json` へ変換する（ArchMap の既知構造をそのまま保持）。
pub(crate) fn jnode_to_json(node: &JNode) -> Result<Json, String> {
    match &node.value {
        JValue::Null => Err("null value is forbidden in ArchMap JSON".to_owned()),
        JValue::Bool(b) => Ok(Json::Bool(*b)),
        JValue::Num(raw) => raw
            .parse::<u64>()
            .map(Json::Nat)
            .map_err(|_| format!("unsupported non-Nat JSON number `{raw}` in ArchMap")),
        JValue::Str(s) => Ok(Json::Str(s.clone())),
        JValue::Arr(items) => {
            let mut out = Vec::with_capacity(items.len());
            for item in items {
                out.push(jnode_to_json(item)?);
            }
            Ok(Json::Arr(out))
        }
        JValue::Obj(entries) => {
            let mut obj = JsonObject::new();
            for (k, v) in entries {
                obj.insert(k.clone(), jnode_to_json(v)?);
            }
            Ok(Json::Obj(obj))
        }
    }
}

/// `root` 基準の `/` 区切り相対パスを算出する。`root` 外なら明示エラーを返す。
pub(crate) fn relative_slash_path(file: &Path, root: Option<&Path>) -> Result<String, String> {
    let Some(root_dir) = root else {
        return file
            .file_name()
            .and_then(|n| n.to_str())
            .map(str::to_owned)
            .ok_or_else(|| format!("cannot determine UTF-8 file name for `{}`", file.display()));
    };
    let canon_root = std::fs::canonicalize(root_dir).unwrap_or_else(|_| root_dir.to_path_buf());
    let canon_file = std::fs::canonicalize(file).unwrap_or_else(|_| file.to_path_buf());
    let rel = canon_file.strip_prefix(&canon_root).map_err(|_| {
        format!(
            "file `{}` must reside under --root `{}` for ArchMap Location.path",
            file.display(),
            root_dir.display()
        )
    })?;
    let mut parts = Vec::new();
    for comp in rel.components() {
        match comp {
            std::path::Component::Normal(seg) => {
                let s = seg
                    .to_str()
                    .ok_or_else(|| format!("non-UTF-8 path segment in `{}`", file.display()))?;
                parts.push(s);
            }
            _ => {
                return Err(format!(
                    "file `{}` resolves to non-normalized relative path `{}`",
                    file.display(),
                    rel.display()
                ));
            }
        }
    }
    if parts.is_empty() {
        return Err(format!(
            "file `{}` resolves to empty relative path under --root",
            file.display()
        ));
    }
    Ok(parts.join("/"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn allocate_tla_ident_avoids_reserved_top_level_and_existing_vars() {
        let mut used = BTreeSet::new();
        used.insert("MyMod".to_owned());

        assert_eq!(allocate_tla_ident("count", "v_", &mut used), "count");
        assert_eq!(allocate_tla_ident("count", "p_", &mut used), "count_1");
        assert_eq!(allocate_tla_ident("vars", "v_", &mut used), "v_vars");
        assert_eq!(allocate_tla_ident("Spec", "v_", &mut used), "v_Spec");
        assert_eq!(allocate_tla_ident("IN", "p_", &mut used), "p_IN");
        assert_eq!(allocate_tla_ident("STATE", "v_", &mut used), "v_STATE");
        assert_eq!(allocate_tla_ident("ACTION", "p_", &mut used), "p_ACTION");
        assert_eq!(allocate_tla_ident("LAMBDA", "p_", &mut used), "p_LAMBDA");
        assert_eq!(allocate_tla_ident("PROVE", "v_", &mut used), "v_PROVE");
        assert_eq!(allocate_tla_ident("WF_flag", "v_", &mut used), "v_WF_flag");
        assert_eq!(allocate_tla_ident("SF_step", "p_", &mut used), "p_SF_step");
        assert_eq!(allocate_tla_ident("WF", "v_", &mut used), "WF");
        assert_eq!(allocate_tla_ident("WF", "p_", &mut used), "p_WF");
        assert_eq!(allocate_tla_ident("WF", "p_", &mut used), "p_WF_1");
        assert_eq!(allocate_tla_ident("SF", "v_", &mut used), "SF");
        assert_eq!(allocate_tla_ident("SF", "v_", &mut used), "v_SF");
        assert_eq!(allocate_tla_ident("SF", "v_", &mut used), "v_SF_1");
        assert_eq!(allocate_tla_ident("MyMod", "v_", &mut used), "MyMod_1");
    }

    #[test]
    fn validates_archmap_ids_qnames_and_module_names() {
        assert!(is_valid_archmap_id("tla_cand_a"));
        assert!(is_valid_archmap_id("snap-1.2"));
        assert!(!is_valid_archmap_id(""));
        assert!(!is_valid_archmap_id("1bad"));
        assert!(!is_valid_archmap_id("bad/id"));

        assert!(is_valid_qname("ClaimModel.TlaCheckRecord"));
        assert!(!is_valid_qname("SingleIdent"));
        assert!(!is_valid_qname("ClaimModel..Bad"));
        assert!(!is_valid_qname("1Bad.Ent"));

        assert!(is_valid_tla_module_name("ClaimAtomic"));
        assert!(!is_valid_tla_module_name("Spec"));
        assert!(!is_valid_tla_module_name("vars"));
        assert!(!is_valid_tla_module_name("PROVE"));
        assert!(!is_valid_tla_module_name("WF_flag"));
        assert!(!is_valid_tla_module_name("SF_step"));
        assert!(!is_valid_tla_module_name("Integers"));
        assert!(!is_valid_tla_module_name("Naturals"));
        assert!(!is_valid_tla_module_name("TLC"));
        assert!(!is_valid_tla_module_name("123Bad"));
    }
}
