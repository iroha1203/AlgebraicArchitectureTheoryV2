//! `archsig-eval` のエラー型・中断伝播・決定論的失敗表現。

use crate::value_ops::SlotKey;
use archsig_common::control::Signal;
use archsig_ir::{IrError, ResourceLimitInfo, UndeterminedCode};
use std::collections::BTreeSet;
use std::fmt;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EvalError {
    Usage(String),
    AmbiguousDefaultSnapshot(String),
    Invalid(String),
    Ir(String),
    Interrupted {
        signal: Signal,
        detail: String,
    },
    Undetermined {
        code: UndeterminedCode,
        detail: String,
        missing_slots: BTreeSet<SlotKey>,
        limit_info: Option<ResourceLimitInfo>,
        guarded_operations: Vec<String>,
    },
}

impl EvalError {
    pub fn usage(msg: impl Into<String>) -> Self {
        Self::Usage(msg.into())
    }

    pub fn ambiguous_default_snapshot(msg: impl Into<String>) -> Self {
        Self::AmbiguousDefaultSnapshot(msg.into())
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
            limit_info: None,
            guarded_operations: Vec::new(),
        }
    }

    pub fn undetermined_with_missing(
        code: UndeterminedCode,
        detail: impl Into<String>,
        missing_slots: BTreeSet<SlotKey>,
    ) -> Self {
        Self::Undetermined {
            code,
            detail: detail.into(),
            missing_slots,
            limit_info: None,
            guarded_operations: Vec::new(),
        }
    }

    pub fn resource_limit(info: ResourceLimitInfo, detail: impl Into<String>) -> Self {
        Self::Undetermined {
            code: UndeterminedCode::ResourceLimitExceeded,
            detail: detail.into(),
            missing_slots: BTreeSet::new(),
            limit_info: Some(info),
            guarded_operations: Vec::new(),
        }
    }
}

impl From<IrError> for EvalError {
    fn from(value: IrError) -> Self {
        match value.code.as_str() {
            "ambiguous_default_snapshot" => Self::AmbiguousDefaultSnapshot(value.message),
            "unknown_snapshot" | "unknown_target" => Self::Usage(value.message),
            "stale_handle" | "invalid_handle" | "invalid_envelope" => Self::Invalid(value.message),
            _ => Self::Ir(value.message),
        }
    }
}

impl fmt::Display for EvalError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            EvalError::Usage(s) | EvalError::AmbiguousDefaultSnapshot(s) => write!(f, "usage: {s}"),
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn structured_eval_error_preserves_limit_info_and_ambiguous_snapshot() {
        let info = ResourceLimitInfo::new("custom_eval_limit", 7, 12);
        let err = EvalError::resource_limit(info.clone(), "custom limit hit");
        assert!(matches!(
            err,
            EvalError::Undetermined {
                code: UndeterminedCode::ResourceLimitExceeded,
                limit_info: Some(ref got),
                ..
            } if got == &info
        ));

        let ambig = EvalError::from(IrError::usage("ambiguous_default_snapshot", "two roots"));
        assert_eq!(
            ambig,
            EvalError::AmbiguousDefaultSnapshot("two roots".to_owned())
        );
    }
}
