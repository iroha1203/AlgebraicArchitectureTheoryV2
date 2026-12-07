//! `archsig-ir` の構造化エラー型（終了コード規約対応）。

use archsig_lang::error::{LangError, LangExitKind};
use std::fmt;

pub type IrResult<T> = Result<T, IrError>;

/// IR 構築・封筒検証・ハンドルストア操作におけるエラー。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IrError {
    pub exit: LangExitKind,
    pub code: String,
    pub message: String,
    pub path: Option<String>,
    pub line: Option<u64>,
    pub col: Option<u64>,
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
        }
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
        Self::invalid("symlink_rejected", format!("symlink `{path}` is forbidden"))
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
        Self {
            exit: err.exit,
            code,
            message: err.message.clone(),
            path: err.path.clone(),
            line: err.line.map(|l| l as u64),
            col: err.col.map(|c| c as u64),
        }
    }
}
