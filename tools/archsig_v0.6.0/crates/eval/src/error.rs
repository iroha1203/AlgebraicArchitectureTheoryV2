//! `archsig-eval` のエラー型・中断伝播・決定論的失敗表現。

use archsig_common::control::Signal;
use archsig_ir::{IrError, UndeterminedCode};
use std::collections::BTreeSet;
use std::fmt;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EvalError {
    Usage(String),
    Invalid(String),
    Ir(String),
    Interrupted {
        signal: Signal,
        detail: String,
    },
    Undetermined {
        code: UndeterminedCode,
        detail: String,
        missing_slots: BTreeSet<(String, String, String)>,
    },
}

impl EvalError {
    pub fn usage(msg: impl Into<String>) -> Self {
        Self::Usage(msg.into())
    }

    pub fn invalid(msg: impl Into<String>) -> Self {
        Self::Invalid(msg.into())
    }

    pub fn interrupted(signal: Signal, detail: impl Into<String>) -> Self {
        Self::Interrupted {
            signal,
            detail: detail.into(),
        }
    }

    pub fn undetermined(code: UndeterminedCode, detail: impl Into<String>) -> Self {
        Self::Undetermined {
            code,
            detail: detail.into(),
            missing_slots: BTreeSet::new(),
        }
    }
}

impl From<IrError> for EvalError {
    fn from(value: IrError) -> Self {
        match value.code.as_str() {
            "ambiguous_default_snapshot" | "unknown_snapshot" | "unknown_target" => {
                Self::Usage(value.message)
            }
            "stale_handle" | "invalid_handle" | "invalid_envelope" => Self::Invalid(value.message),
            _ => Self::Ir(value.message),
        }
    }
}

impl fmt::Display for EvalError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            EvalError::Usage(s) => write!(f, "usage: {s}"),
            EvalError::Invalid(s) => write!(f, "invalid: {s}"),
            EvalError::Ir(s) => write!(f, "ir error: {s}"),
            EvalError::Interrupted { signal, detail } => {
                write!(f, "interrupted ({}): {detail}", signal.wire())
            }
            EvalError::Undetermined { code, detail, .. } => {
                write!(f, "undetermined ({}): {detail}", code.as_str())
            }
        }
    }
}

impl std::error::Error for EvalError {}

pub type EvalResult<T> = Result<T, EvalError>;
