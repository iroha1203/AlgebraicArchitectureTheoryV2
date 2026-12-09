//! SHIGURE 計算核の全リソース上限を集約する `ShigureLimits`（`ShigureLimitConfig` エイリアス）と暴走検査。
//!
//! 50 項目の上限キー・既定値定義の本体は `archsig_common::shigure_limits` に一元配置し、
//! 本モジュールではソルバ計算用の実行時検査トレイト（`ShigureLimitsExt`）を提供する。

use crate::algebra::poly::{AlgebraError, Poly};
use crate::algebra::scalar::{Rat, RingCoeff};
pub use archsig_common::limits::{
    DEFAULT_MAX_ADAPTIVE_STATES, DEFAULT_MAX_ARTIN_DIM, DEFAULT_MAX_BIGINT_BITS,
    DEFAULT_MAX_BUCHBERGER_PAIRS, DEFAULT_MAX_COMPLETIONS, DEFAULT_MAX_CONGRUENCE_STEPS,
    DEFAULT_MAX_CONSTRUCTIBLE_STRATA, DEFAULT_MAX_DIAGNOSTIC_PARTITIONS,
    DEFAULT_MAX_DIM_REALIZATION_VERTICES, DEFAULT_MAX_ENUM_POINTS, DEFAULT_MAX_FITTING_MINORS,
    DEFAULT_MAX_FP_POINTS, DEFAULT_MAX_HANKEL_DIM, DEFAULT_MAX_HANKEL_WORDS,
    DEFAULT_MAX_HITTING_SET_RESULTS, DEFAULT_MAX_HITTING_SET_STEPS, DEFAULT_MAX_IMAGE_BRANCHES,
    DEFAULT_MAX_IMAGE_Y_PAIRS, DEFAULT_MAX_INT_OBS_DIM, DEFAULT_MAX_MIGRATION_STATES,
    DEFAULT_MAX_MIGRATION_VERTICES, DEFAULT_MAX_NONABELIAN_GROUP_SEARCH,
    DEFAULT_MAX_OBS_CANDIDATES, DEFAULT_MAX_OBS_INDICES, DEFAULT_MAX_OBS_REALIZATIONS,
    DEFAULT_MAX_OPEN_REPAIR_CELLS, DEFAULT_MAX_OPEN_REPAIR_SCOPES, DEFAULT_MAX_PARETO_SCOPES,
    DEFAULT_MAX_POLY_TERMS, DEFAULT_MAX_PRIME_FACTOR_STEPS, DEFAULT_MAX_QUOTIENT_BRANCHES,
    DEFAULT_MAX_QUOTIENT_Y_PAIRS, DEFAULT_MAX_REVISION_COMPLETIONS,
    DEFAULT_MAX_SAFE_SCHEME_GENERATORS, DEFAULT_MAX_SAFE_SCHEME_WORD_LENGTH,
    DEFAULT_MAX_SET_PARTITIONS, DEFAULT_MAX_SUBSET_STEPS, DEFAULT_MAX_SYZYGY_PAIRS,
    DEFAULT_MAX_TREEWIDTH_BAG_TUPLES, DEFAULT_MAX_VISIBILITY_CANDIDATES,
    DEFAULT_MAX_VISIBILITY_TABLE_ROWS, DEFAULT_SUPPORT_MAX_COMPLETIONS, MAX_AFFINE_MUS_RECORDS,
    MAX_COMBINED_STRATA, MAX_LIFT_BASIS_TERMS, MAX_MUS_RECORDS, MAX_PATH_CANDIDATES,
    MAX_RATIONAL_ROOT_COEFF, MAX_RATIONAL_ROOT_DIVISORS, MAX_WORD_LIFT_SKELETONS,
    SHIGURE_LIMIT_KEYS, ShigureLimitConfig,
};
use num_bigint::{BigInt, BigUint};

/// `crates/shigure/src/` 全体の計算資源上限設定（`archsig_common::limits::ShigureLimitConfig` と同一型）。
pub type ShigureLimits = ShigureLimitConfig;

pub use crate::control::{active_limits, with_active_limits};

/// `ShigureLimits` に SHIGURE 代数計算核向けの上限検査メソッドを提供する拡張トレイト。
pub trait ShigureLimitsExt {
    fn check_bigint_bits(&self, value: &BigInt, context: &str) -> Result<(), AlgebraError>;
    fn check_biguint_bits(&self, value: &BigUint, context: &str) -> Result<(), AlgebraError>;
    fn check_rat_bits(&self, value: &Rat, context: &str) -> Result<(), AlgebraError>;
    fn check_coeff<C: RingCoeff>(&self, coeff: &C, context: &str) -> Result<(), AlgebraError>;
    fn check_poly_terms(&self, terms: usize, context: &str) -> Result<(), AlgebraError>;
    fn check_poly<C: RingCoeff>(&self, poly: &Poly<C>, context: &str) -> Result<(), AlgebraError>;
}

impl ShigureLimitsExt for ShigureLimits {
    /// `BigInt` のビット長上限を検査する。
    fn check_bigint_bits(&self, value: &BigInt, context: &str) -> Result<(), AlgebraError> {
        let bits = value.bits();
        if bits > self.max_bigint_bits {
            return Err(AlgebraError::ResourceLimitExceeded {
                limit_name: "max_bigint_bits".to_owned(),
                limit: self.max_bigint_bits,
                observed: bits,
                detail: format!(
                    "{context}: BigInt bit length {bits} exceeds limit ({})",
                    self.max_bigint_bits
                ),
            });
        }
        Ok(())
    }

    /// `BigUint` のビット長上限を検査する。
    fn check_biguint_bits(&self, value: &BigUint, context: &str) -> Result<(), AlgebraError> {
        let bits = value.bits();
        if bits > self.max_bigint_bits {
            return Err(AlgebraError::ResourceLimitExceeded {
                limit_name: "max_bigint_bits".to_owned(),
                limit: self.max_bigint_bits,
                observed: bits,
                detail: format!(
                    "{context}: BigUint bit length {bits} exceeds limit ({})",
                    self.max_bigint_bits
                ),
            });
        }
        Ok(())
    }

    /// `Rat` の分子・分母ビット長上限を検査する。
    fn check_rat_bits(&self, value: &Rat, context: &str) -> Result<(), AlgebraError> {
        self.check_bigint_bits(value.num(), context)?;
        self.check_bigint_bits(value.den(), context)
    }

    /// 係数のビット長上限を検査する。
    fn check_coeff<C: RingCoeff>(&self, coeff: &C, context: &str) -> Result<(), AlgebraError> {
        let bits = coeff.coeff_max_bits();
        if bits > self.max_bigint_bits {
            return Err(AlgebraError::ResourceLimitExceeded {
                limit_name: "max_bigint_bits".to_owned(),
                limit: self.max_bigint_bits,
                observed: bits,
                detail: format!(
                    "{context}: scalar bit length {bits} exceeds limit ({})",
                    self.max_bigint_bits
                ),
            });
        }
        Ok(())
    }

    /// 多項式の項数上限を検査する。
    fn check_poly_terms(&self, terms: usize, context: &str) -> Result<(), AlgebraError> {
        if terms > self.max_poly_terms {
            return Err(AlgebraError::ResourceLimitExceeded {
                limit_name: "max_poly_terms".to_owned(),
                limit: self.max_poly_terms as u64,
                observed: terms as u64,
                detail: format!(
                    "{context}: polynomial term count {terms} exceeds limit ({})",
                    self.max_poly_terms
                ),
            });
        }
        Ok(())
    }

    /// 多項式の項数上限および全係数のビット長上限を検査する。
    fn check_poly<C: RingCoeff>(&self, poly: &Poly<C>, context: &str) -> Result<(), AlgebraError> {
        self.check_poly_terms(poly.terms().len(), context)?;
        for coeff in poly.terms().values() {
            self.check_coeff(coeff, context)?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use archsig_common::canonical::Json;

    #[test]
    fn shigure_limits_default_and_roundtrip_all_50_fields() {
        let mut limits = ShigureLimits::default();
        assert_eq!(ShigureLimits::field_names().len(), 50);
        let json = limits.to_json();
        let Json::Obj(ref map) = json else {
            panic!("limits json must be object");
        };
        assert_eq!(map.len(), 50);
        for &name in ShigureLimits::field_names() {
            let v = limits.get(name).unwrap();
            assert!(v > 0);
            limits.set(name, v + 1).unwrap();
            assert_eq!(limits.get(name), Some(v + 1));
        }
        assert!(limits.set("unknown_limit", 10).is_err());
        assert!(limits.set("max_bigint_bits", 0).is_err());

        let mut custom_cfg = ShigureLimitConfig::default();
        for (idx, &name) in ShigureLimitConfig::field_names().iter().enumerate() {
            custom_cfg.set(name, (idx as u64) + 100).unwrap();
        }
        let converted: ShigureLimits = custom_cfg.clone();
        assert_eq!(converted, custom_cfg);
    }

    #[test]
    fn active_limits_scope_restores_on_exit_and_panic() {
        assert_eq!(active_limits(), ShigureLimits::default());
        let custom = ShigureLimits {
            max_bigint_bits: 128,
            ..ShigureLimits::default()
        };
        with_active_limits(&custom, || {
            assert_eq!(active_limits().max_bigint_bits, 128);
        });
        assert_eq!(active_limits(), ShigureLimits::default());
        let res = std::panic::catch_unwind(|| {
            with_active_limits(&custom, || panic!("unwind check"));
        });
        assert!(res.is_err());
        assert_eq!(active_limits(), ShigureLimits::default());
    }
}
