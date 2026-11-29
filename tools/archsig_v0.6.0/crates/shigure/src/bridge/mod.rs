//! 通常 `reading`（`view` / `law` / `change`）から SHIGURE IR への自動 lowering 境界。
//!
//! 責務:
//! - 多項式・アフィン表現に収まる通常宣言を `CheckedShigureTask` / `CheckedRevisionTask` へ変換する
//! - 対象外構文（不等式・`if`/`match`・量化・`data` 構成子・ガード付き規則など）は
//!   暗黙に近似せず `BridgeOutcome::Unsupported(SilenceReason::ApplicabilityConditionNotMet)` を返す

mod expr;
mod multisource;
mod reading;
mod revision;

#[cfg(test)]
mod tests;

use crate::ir::result::SilenceReason;
use crate::ir::term::ScalarLit;
use crate::ir::validate::ValidationError;
use num_bigint::{BigInt, BigUint};
use num_integer::Integer;
use num_traits::Zero;

pub use multisource::lower_reading_multisource;
pub use reading::{lower_reading_task, lower_reading_task_for_query, resolve_reading_change_decl};
pub use revision::{
    ExtractedLinearSystem, compute_linear_snf_reuse, extract_task_linear_system,
    lower_reading_revision, lower_reading_revision_single, resolve_reading_revision_scope,
};

/// 10 進表記文字列から `ScalarLit::Z` を解析する。
pub fn parse_z_lit(s: &str) -> Option<ScalarLit> {
    BigInt::parse_bytes(s.trim().as_bytes(), 10).map(ScalarLit::Z)
}

/// 分子・分母文字列から既約な `ScalarLit::Q` を解析する。
pub fn parse_q_pair(n_str: &str, d_str: &str) -> Option<ScalarLit> {
    let mut num = BigInt::parse_bytes(n_str.trim().as_bytes(), 10)?;
    let mut den = BigInt::parse_bytes(d_str.trim().as_bytes(), 10)?;
    if den.is_zero() {
        return None;
    }
    if den < BigInt::zero() {
        num = -num;
        den = -den;
    }
    let g = num.gcd(&den);
    Some(ScalarLit::Q {
        num: num / &g,
        den: den / g,
    })
}

/// 10 進文字列から `ScalarLit::Fp` を解析する。
pub fn parse_fp_lit(val_str: &str, mod_str: &str) -> Option<ScalarLit> {
    let value = BigUint::parse_bytes(val_str.trim().as_bytes(), 10)?;
    let modulus = BigUint::parse_bytes(mod_str.trim().as_bytes(), 10)?;
    Some(ScalarLit::Fp { value, modulus })
}

/// 整数または `a/b` 有理数文字列を `ScalarLit` へ変換する。
pub fn parse_scalar_str(s: &str) -> Option<ScalarLit> {
    let trimmed = s.trim();
    if let Some((n, d)) = trimmed.split_once('/') {
        parse_q_pair(n, d)
    } else {
        parse_z_lit(trimmed)
    }
}

/// 自動 lowering の結果（成功・対象外による明示的沈黙・検証エラーを厳密に区別する）。
#[derive(Clone, Debug)]
pub enum BridgeOutcome<T> {
    Lowered(T),
    Unsupported(SilenceReason),
    Error(ValidationError),
}

impl<T> BridgeOutcome<T> {
    pub fn unwrap(self) -> T {
        match self {
            BridgeOutcome::Lowered(v) => v,
            BridgeOutcome::Unsupported(r) => panic!("unexpected unsupported bridge outcome: {r:?}"),
            BridgeOutcome::Error(e) => panic!("unexpected bridge validation error: {e}"),
        }
    }
}
