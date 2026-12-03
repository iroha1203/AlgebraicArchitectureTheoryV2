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

use crate::cli::OutOptions;
use crate::run::{Outcome, Signals, output};
use archsig_common::canonical::{Json, JsonObject};
use archsig_common::issue::{Code, Details, Issue, Location};
use archsig_common::json::{JNode, JValue};
use archsig_input::result::{ResultIssue, Status};
use std::path::Path;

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

/// 出力ファイルまたはディレクトリを `--create-parents` / `--overwrite` 規律に沿って安全に準備・書込する。
pub(crate) fn prepare_output_dir(
    dir: &Path,
    opts: OutOptions,
    signals: &mut dyn Signals,
) -> Result<(), Outcome> {
    if dir.exists() {
        if !opts.overwrite {
            return Err(io_issue(
                signals,
                "write",
                dir,
                format!(
                    "output directory `{}` already exists (pass --overwrite to replace)",
                    dir.display()
                ),
            ));
        }
        if !dir.is_dir() {
            return Err(io_issue(
                signals,
                "write",
                dir,
                format!(
                    "output path `{}` exists and is not a directory",
                    dir.display()
                ),
            ));
        }
        return Ok(());
    }
    let res = if opts.create_parents {
        std::fs::create_dir_all(dir)
    } else {
        std::fs::create_dir(dir)
    };
    res.map_err(|err| {
        io_issue(
            signals,
            "write",
            dir,
            format!("cannot create output directory `{}`: {err}", dir.display()),
        )
    })
}

pub(crate) fn write_output_file(
    path: &Path,
    bytes: &[u8],
    opts: OutOptions,
    signals: &mut dyn Signals,
) -> Result<(), Outcome> {
    if path.exists() && !opts.overwrite {
        return Err(io_issue(
            signals,
            "write",
            path,
            format!(
                "output file `{}` already exists (pass --overwrite to replace)",
                path.display()
            ),
        ));
    }
    if opts.create_parents
        && let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        std::fs::create_dir_all(parent).map_err(|err| {
            io_issue(
                signals,
                "write",
                parent,
                format!(
                    "cannot create parent directory `{}`: {err}",
                    parent.display()
                ),
            )
        })?;
    }
    std::fs::write(path, bytes).map_err(|err| {
        io_issue(
            signals,
            "write",
            path,
            format!("cannot write `{}`: {err}", path.display()),
        )
    })
}

/// TLA+ 識別子として安全な名前へ写す（予約語衝突のみ `v_` 接頭辞を付与）。
pub(crate) fn sanitize_tla_var(field: &str) -> String {
    const RESERVED: &[&str] = &[
        "ASSUME",
        "ASSUMPTION",
        "AXIOM",
        "BOOLEAN",
        "CASE",
        "CHOOSE",
        "CONSTANT",
        "CONSTANTS",
        "DOMAIN",
        "ELSE",
        "ENABLED",
        "EXCEPT",
        "EXTENDS",
        "FALSE",
        "IF",
        "IN",
        "INSTANCE",
        "Int",
        "Init",
        "LET",
        "LOCAL",
        "MODULE",
        "Nat",
        "Next",
        "OTHER",
        "SF_",
        "STRING",
        "SUBSET",
        "THEN",
        "THEOREM",
        "TRUE",
        "TypeOK",
        "UNCHANGED",
        "UNION",
        "VARIABLE",
        "VARIABLES",
        "WF_",
        "WITH",
    ];
    let valid_chars = field
        .bytes()
        .all(|b| b.is_ascii_alphanumeric() || b == b'_')
        && field
            .bytes()
            .next()
            .is_some_and(|b| b.is_ascii_alphabetic());
    if valid_chars && !RESERVED.contains(&field) {
        field.to_owned()
    } else {
        let cleaned: String = field
            .chars()
            .map(|c| {
                if c.is_ascii_alphanumeric() || c == '_' {
                    c
                } else {
                    '_'
                }
            })
            .collect();
        format!("v_{cleaned}")
    }
}

pub(crate) fn is_valid_tla_module_name(name: &str) -> bool {
    !name.is_empty()
        && name.bytes().next().is_some_and(|b| b.is_ascii_alphabetic())
        && name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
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
