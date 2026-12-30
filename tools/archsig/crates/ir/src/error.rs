//! `archsig-ir` の構造化エラー型（終了コード規約対応）。

use crate::codes::ResourceLimitInfo;
use archsig_common::control::Signal;
use archsig_lang::error::{LangError, LangExitKind};
use std::fmt;

pub type IrResult<T> = Result<T, IrError>;

/// `IrError` 付属情報（エラー構造体サイズを 128 バイト未満に抑えるため `Box` 格納）。
#[derive(Clone, Debug, PartialEq, Eq, Default)]
struct IrErrorExtra {
    resource_limit: Option<ResourceLimitInfo>,
    extra_issues: Vec<IrError>,
}

/// IR 構築・封筒検証・ハンドルストア操作におけるエラー。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IrError {
    pub exit: LangExitKind,
    pub code: String,
    pub message: String,
    pub path: Option<String>,
    pub line: Option<u64>,
    pub col: Option<u64>,
    pub interrupted: Option<Signal>,
    extra: Option<Box<IrErrorExtra>>,
}

impl IrError {
    pub fn new(exit: LangExitKind, code: impl Into<String>, message: impl Into<String>) -> Self {
        Self {
            exit,
            code: code.into(),
            message: message.into(),
            path: None,
            line: None,
            col: None,
            interrupted: None,
            extra: None,
        }
    }

    pub fn interrupted(signal: Signal, message: impl Into<String>) -> Self {
        Self {
            exit: LangExitKind::Error,
            code: format!("interrupted_{}", signal.wire().to_ascii_lowercase()),
            message: message.into(),
            path: None,
            line: None,
            col: None,
            interrupted: Some(signal),
            extra: None,
        }
    }

    pub fn resource_limit_exceeded(info: ResourceLimitInfo, message: impl Into<String>) -> Self {
        Self {
            exit: LangExitKind::Error,
            code: "resource_limit_exceeded".to_owned(),
            message: message.into(),
            path: None,
            line: None,
            col: None,
            interrupted: None,
            extra: Some(Box::new(IrErrorExtra {
                resource_limit: Some(info),
                extra_issues: Vec::new(),
            })),
        }
    }

    pub fn interrupted_signal(&self) -> Option<Signal> {
        self.interrupted
    }

    pub fn resource_limit_info(&self) -> Option<&ResourceLimitInfo> {
        self.extra
            .as_deref()
            .and_then(|e| e.resource_limit.as_ref())
    }

    pub fn extra_issues(&self) -> &[IrError] {
        self.extra
            .as_deref()
            .map_or(&[], |e| e.extra_issues.as_slice())
    }

    pub fn with_location(
        mut self,
        path: Option<String>,
        line: Option<u64>,
        col: Option<u64>,
    ) -> Self {
        self.path = path;
        self.line = line;
        self.col = col;
        self
    }

    pub fn with_path(mut self, path: impl Into<String>) -> Self {
        self.path = Some(path.into());
        self
    }

    pub fn usage(code: impl Into<String>, message: impl Into<String>) -> Self {
        Self::new(LangExitKind::Usage, code, message)
    }

    pub fn invalid(code: impl Into<String>, message: impl Into<String>) -> Self {
        Self::new(LangExitKind::Invalid, code, message)
    }

    pub fn unsupported(code: impl Into<String>, message: impl Into<String>) -> Self {
        Self::new(LangExitKind::Unsupported, code, message)
    }

    pub fn internal(code: impl Into<String>, message: impl Into<String>) -> Self {
        Self::new(LangExitKind::Error, code, message)
    }

    pub fn stale_handle(handle: &str, expected: &str, found: &str) -> Self {
        Self::invalid(
            "stale_handle",
            format!(
                "handle `{handle}` is stale (recorded ir_digest `{found}`, current `{expected}`)"
            ),
        )
    }

    pub fn invalid_handle_ref(raw: &str, reason: &str) -> Self {
        Self::usage(
            "invalid_handle_ref",
            format!("invalid handle reference `{raw}`: {reason}"),
        )
    }

    pub fn unknown_handle(handle: &str) -> Self {
        Self::invalid("unknown_handle", format!("handle `{handle}` not found"))
    }

    pub fn invalid_envelope(reason: impl Into<String>) -> Self {
        Self::internal("invalid_envelope", reason)
    }

    pub fn symlink_rejected(path: &str) -> Self {
        Self::invalid("symlink_rejected", format!("symlink `{path}` is forbidden")).with_path(path)
    }

    pub fn io_error(message: impl Into<String>) -> Self {
        Self::internal("io_error", message)
    }
}

impl fmt::Display for IrError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "[{}] {}", self.code, self.message)
    }
}

impl std::error::Error for IrError {}

impl From<LangError> for IrError {
    fn from(err: LangError) -> Self {
        let code = if err.code == "symlink_forbidden" {
            "symlink_rejected".to_owned()
        } else {
            err.code.clone()
        };
        let resource_limit =
            err.resource_limit
                .as_ref()
                .map(|(name, limit, observed)| ResourceLimitInfo {
                    limit_name: name.clone(),
                    limit: *limit,
                    observed: *observed,
                });
        let extra_issues: Vec<IrError> = err
            .extra_issues
            .iter()
            .cloned()
            .map(IrError::from)
            .collect();
        let extra = if resource_limit.is_none() && extra_issues.is_empty() {
            None
        } else {
            Some(Box::new(IrErrorExtra {
                resource_limit,
                extra_issues,
            }))
        };
        Self {
            exit: err.exit,
            code,
            message: err.message.clone(),
            path: err.path.clone(),
            line: err.line.map(|l| l as u64),
            col: err.col.map(|c| c as u64),
            interrupted: err.interrupted,
            extra,
        }
    }
}

/// `archsig-common::fs::FsError` を `IrError` の終了コード規約へ写像する。
pub fn fs_err_to_ir(err: archsig_common::fs::FsError) -> IrError {
    use archsig_common::fs::FsErrorKind;
    let out = match err.kind {
        FsErrorKind::SymlinkRejected => IrError::invalid("symlink_rejected", err.message),
        FsErrorKind::InvalidOutDir => IrError::usage("invalid_out_dir", err.message),
        FsErrorKind::OutExists => IrError::usage("out_exists", err.message),
        FsErrorKind::MissingOutParent => IrError::usage("missing_out_parent", err.message),
        FsErrorKind::InvalidOutParent => IrError::usage("invalid_out_parent", err.message),
        FsErrorKind::NotFound => IrError::invalid("missing_input_file", err.message),
        FsErrorKind::NotRegularFile => IrError::invalid("invalid_input_file", err.message),
        FsErrorKind::PathOutsideRoot => IrError::invalid("path_outside_root", err.message),
        FsErrorKind::InvalidPath => IrError::invalid("invalid_path", err.message),
        FsErrorKind::InvalidUtf8 => IrError::invalid("invalid_utf8", err.message),
        FsErrorKind::TooLarge => IrError::invalid("input_too_large", err.message),
        FsErrorKind::WriteLockBusy => IrError::internal("write_lock_busy", err.message),
        FsErrorKind::Interrupted => IrError::internal("write_lock_interrupted", err.message),
        FsErrorKind::Io => IrError::io_error(err.message),
    };
    if let Some(path) = err.path {
        out.with_path(path)
    } else {
        out
    }
}

pub(crate) fn read_no_symlink(path: &std::path::Path) -> IrResult<String> {
    archsig_common::fs::read_no_symlink(path).map_err(fs_err_to_ir)
}

pub(crate) fn reject_symlink_if_exists(path: &std::path::Path) -> IrResult<()> {
    archsig_common::fs::reject_symlink_if_exists(path).map_err(fs_err_to_ir)
}

pub(crate) fn write_atomic_no_symlink_opts(
    path: &std::path::Path,
    bytes: &[u8],
    no_fsync: bool,
) -> IrResult<()> {
    archsig_common::fs::write_atomic_no_symlink_opts(path, bytes, no_fsync).map_err(fs_err_to_ir)
}

pub(crate) fn ensure_dir_no_symlink(dir: &std::path::Path) -> IrResult<()> {
    use archsig_common::fs::FsErrorKind;
    archsig_common::fs::ensure_dir_no_symlink(dir).map_err(|e| match e.kind {
        FsErrorKind::SymlinkRejected => IrError::symlink_rejected(&e.message),
        _ => IrError::io_error(e.message),
    })
}
