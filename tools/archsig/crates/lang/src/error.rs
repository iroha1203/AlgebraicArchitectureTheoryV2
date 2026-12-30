//! `archsig-lang` の構造化診断と終了コード対応。

use crate::span::Span;
use std::fmt;
use std::ops::Deref;

/// `execution.md §4` 準拠の終了コード区分。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LangExitKind {
    /// `1`: `refuted`（`lock` 鮮度不一致・`fmt --check` 差分等）
    Refuted = 1,
    /// `64`: `usage`（引数/フラグ不正・分岐 DAG `ambiguous_default_snapshot`）
    Usage = 64,
    /// `65`: `invalid`（字句/構文/型/参照/結論注入/`--locked` 鮮度不一致）
    Invalid = 65,
    /// `69`: `unsupported`
    Unsupported = 69,
    /// `70`: `error`（I/O 失敗等）
    Error = 70,
}

impl LangExitKind {
    pub fn code(self) -> i32 {
        self as i32
    }
}

/// エラー詳細（`Result::Err` サイズ抑制のため `Box` 格納）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LangErrorDetail {
    pub exit: LangExitKind,
    pub code: String,
    pub message: String,
    pub span: Option<Span>,
    pub path: Option<String>,
    pub line: Option<usize>,
    pub col: Option<usize>,
    pub interrupted: Option<archsig_common::control::Signal>,
    pub resource_limit: Option<(String, u64, u64)>,
    pub extra_issues: Vec<LangError>,
}

/// 統一 DSL の字句・構文・静的検査・ロック検証エラー。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LangError(Box<LangErrorDetail>);

impl Deref for LangError {
    type Target = LangErrorDetail;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl LangError {
    pub fn new(exit: LangExitKind, code: impl Into<String>, message: impl Into<String>) -> Self {
        Self(Box::new(LangErrorDetail {
            exit,
            code: code.into(),
            message: message.into(),
            span: None,
            path: None,
            line: None,
            col: None,
            interrupted: None,
            resource_limit: None,
            extra_issues: Vec::new(),
        }))
    }

    pub fn interrupted(
        signal: archsig_common::control::Signal,
        message: impl Into<String>,
    ) -> Self {
        Self(Box::new(LangErrorDetail {
            exit: LangExitKind::Error,
            code: format!("interrupted_{}", signal.wire().to_ascii_lowercase()),
            message: message.into(),
            span: None,
            path: None,
            line: None,
            col: None,
            interrupted: Some(signal),
            resource_limit: None,
            extra_issues: Vec::new(),
        }))
    }

    pub fn resource_limit_exceeded(
        limit_name: impl Into<String>,
        limit: u64,
        observed: u64,
        message: impl Into<String>,
    ) -> Self {
        Self(Box::new(LangErrorDetail {
            exit: LangExitKind::Error,
            code: "resource_limit_exceeded".to_owned(),
            message: message.into(),
            span: None,
            path: None,
            line: None,
            col: None,
            interrupted: None,
            resource_limit: Some((limit_name.into(), limit, observed)),
            extra_issues: Vec::new(),
        }))
    }

    pub fn invalid(code: impl Into<String>, message: impl Into<String>) -> Self {
        Self::new(LangExitKind::Invalid, code, message)
    }

    pub fn usage(code: impl Into<String>, message: impl Into<String>) -> Self {
        Self::new(LangExitKind::Usage, code, message)
    }

    pub fn io_err(message: impl Into<String>) -> Self {
        Self::new(LangExitKind::Error, "io_error", message)
    }

    pub fn refuted(code: impl Into<String>, message: impl Into<String>) -> Self {
        Self::new(LangExitKind::Refuted, code, message)
    }

    pub fn error(code: impl Into<String>, message: impl Into<String>) -> Self {
        Self::new(LangExitKind::Error, code, message)
    }

    pub fn with_span(mut self, span: Span) -> Self {
        self.0.span = Some(span);
        self
    }

    pub fn with_path(mut self, path: impl Into<String>) -> Self {
        self.0.path = Some(path.into());
        self
    }

    pub fn with_location(mut self, path: impl Into<String>, line: usize, col: usize) -> Self {
        self.0.path = Some(path.into());
        self.0.line = Some(line);
        self.0.col = Some(col);
        self
    }

    /// 複数エラーを先頭を主エラー・残りを `extra_issues` として統合する。
    pub fn combine(errors: Vec<LangError>) -> Option<Self> {
        let mut iter = errors.into_iter();
        let mut first = iter.next()?;
        for mut next in iter {
            let nested = std::mem::take(&mut next.0.extra_issues);
            first.0.extra_issues.push(next);
            first.0.extra_issues.extend(nested);
        }
        Some(first)
    }
}

impl fmt::Display for LangError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let (Some(p), Some(l), Some(c)) = (&self.0.path, self.0.line, self.0.col) {
            write!(f, "[{}] {} ({p}:{l}:{c})", self.0.code, self.0.message)
        } else {
            write!(f, "[{}] {}", self.0.code, self.0.message)
        }
    }
}

impl std::error::Error for LangError {}

pub type LangResult<T> = Result<T, LangError>;

pub(crate) fn fs_err_to_lang(err: archsig_common::fs::FsError) -> LangError {
    use archsig_common::fs::FsErrorKind;
    let out = match err.kind {
        FsErrorKind::SymlinkRejected => LangError::invalid("symlink_forbidden", err.message),
        FsErrorKind::TooLarge => LangError::invalid("input_too_large", err.message),
        FsErrorKind::NotFound | FsErrorKind::InvalidUtf8 | FsErrorKind::NotRegularFile => {
            LangError::invalid("invalid_source_file", err.message)
        }
        FsErrorKind::WriteLockBusy => LangError::error("write_lock_busy", err.message),
        FsErrorKind::Interrupted => LangError::error("write_lock_interrupted", err.message),
        _ => LangError::error("io_write_failed", err.message),
    };
    if let Some(path) = err.path {
        out.with_path(path)
    } else {
        out
    }
}
