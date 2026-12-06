//! SHIGURE 計算核の全リソース上限を集約する `ShigureLimits` と暴走検査。
//!
//! 50 項目の上限キー・既定値定義の本体は `archsig_common::limits` に一元配置し、
//! 本モジュールではソルバ計算用の実行時検査とスレッドローカル束縛を提供する。

use crate::algebra::poly::{AlgebraError, Poly};
use crate::algebra::scalar::{Rat, RingCoeff};
use archsig_common::canonical::Json;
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
use num_bigint::BigInt;
use std::cell::RefCell;

/// `crates/shigure/src/` 全体の計算資源上限を一元管理する構造体。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureLimits {
    pub max_buchberger_pairs: usize,
    pub max_syzygy_pairs: usize,
    pub max_fp_points: usize,
    pub max_artin_dim: usize,
    pub max_constructible_strata: usize,
    pub max_image_branches: usize,
    pub max_image_y_pairs: usize,
    pub max_quotient_branches: usize,
    pub max_quotient_y_pairs: usize,
    pub max_congruence_steps: usize,
    pub max_hitting_set_steps: usize,
    pub max_hitting_set_results: usize,
    pub max_set_partitions: usize,
    pub max_completions: usize,
    pub max_revision_completions: usize,
    pub max_obs_realizations: usize,
    pub max_obs_candidates: usize,
    pub max_obs_indices: usize,
    pub max_subset_steps: usize,
    pub max_support_completions: usize,
    pub max_combined_strata: usize,
    pub max_word_lift_skeletons: usize,
    pub max_lift_basis_terms: usize,
    pub max_dim_realization_vertices: usize,
    pub max_diagnostic_partitions: usize,
    pub max_enum_points: usize,
    pub max_rational_root_coeff: u64,
    pub max_rational_root_divisors: usize,
    pub max_path_candidates: usize,
    pub max_affine_mus_records: usize,
    pub max_mus_records: usize,
    pub max_bigint_bits: u64,
    pub max_poly_terms: usize,
    pub max_adaptive_states: usize,
    pub max_pareto_scopes: usize,
    pub max_migration_vertices: usize,
    pub max_migration_states: usize,
    pub max_treewidth_bag_tuples: usize,
    pub max_visibility_candidates: usize,
    pub max_visibility_table_rows: usize,
    pub max_safe_scheme_word_length: usize,
    pub max_safe_scheme_generators: usize,
    pub max_fitting_minors: usize,
    pub max_nonabelian_group_search: usize,
    pub max_open_repair_cells: usize,
    pub max_open_repair_scopes: usize,
    pub max_hankel_words: usize,
    pub max_hankel_dim: usize,
    pub max_int_obs_dim: usize,
    pub max_prime_factor_steps: usize,
}

macro_rules! map_limit_fields {
    ($src:expr, $dst:ident { $($field:ident),* $(,)? }) => {
        $dst {
            $($field: $src.$field),*
        }
    };
}

impl From<&ShigureLimitConfig> for ShigureLimits {
    fn from(cfg: &ShigureLimitConfig) -> Self {
        map_limit_fields!(
            cfg,
            ShigureLimits {
                max_buchberger_pairs,
                max_syzygy_pairs,
                max_fp_points,
                max_artin_dim,
                max_constructible_strata,
                max_image_branches,
                max_image_y_pairs,
                max_quotient_branches,
                max_quotient_y_pairs,
                max_congruence_steps,
                max_hitting_set_steps,
                max_hitting_set_results,
                max_set_partitions,
                max_completions,
                max_revision_completions,
                max_obs_realizations,
                max_obs_candidates,
                max_obs_indices,
                max_subset_steps,
                max_support_completions,
                max_combined_strata,
                max_word_lift_skeletons,
                max_lift_basis_terms,
                max_dim_realization_vertices,
                max_diagnostic_partitions,
                max_enum_points,
                max_rational_root_coeff,
                max_rational_root_divisors,
                max_path_candidates,
                max_affine_mus_records,
                max_mus_records,
                max_bigint_bits,
                max_poly_terms,
                max_adaptive_states,
                max_pareto_scopes,
                max_migration_vertices,
                max_migration_states,
                max_treewidth_bag_tuples,
                max_visibility_candidates,
                max_visibility_table_rows,
                max_safe_scheme_word_length,
                max_safe_scheme_generators,
                max_fitting_minors,
                max_nonabelian_group_search,
                max_open_repair_cells,
                max_open_repair_scopes,
                max_hankel_words,
                max_hankel_dim,
                max_int_obs_dim,
                max_prime_factor_steps,
            }
        )
    }
}

impl From<ShigureLimitConfig> for ShigureLimits {
    fn from(cfg: ShigureLimitConfig) -> Self {
        Self::from(&cfg)
    }
}

impl From<&ShigureLimits> for ShigureLimitConfig {
    fn from(limits: &ShigureLimits) -> Self {
        map_limit_fields!(
            limits,
            ShigureLimitConfig {
                max_buchberger_pairs,
                max_syzygy_pairs,
                max_fp_points,
                max_artin_dim,
                max_constructible_strata,
                max_image_branches,
                max_image_y_pairs,
                max_quotient_branches,
                max_quotient_y_pairs,
                max_congruence_steps,
                max_hitting_set_steps,
                max_hitting_set_results,
                max_set_partitions,
                max_completions,
                max_revision_completions,
                max_obs_realizations,
                max_obs_candidates,
                max_obs_indices,
                max_subset_steps,
                max_support_completions,
                max_combined_strata,
                max_word_lift_skeletons,
                max_lift_basis_terms,
                max_dim_realization_vertices,
                max_diagnostic_partitions,
                max_enum_points,
                max_rational_root_coeff,
                max_rational_root_divisors,
                max_path_candidates,
                max_affine_mus_records,
                max_mus_records,
                max_bigint_bits,
                max_poly_terms,
                max_adaptive_states,
                max_pareto_scopes,
                max_migration_vertices,
                max_migration_states,
                max_treewidth_bag_tuples,
                max_visibility_candidates,
                max_visibility_table_rows,
                max_safe_scheme_word_length,
                max_safe_scheme_generators,
                max_fitting_minors,
                max_nonabelian_group_search,
                max_open_repair_cells,
                max_open_repair_scopes,
                max_hankel_words,
                max_hankel_dim,
                max_int_obs_dim,
                max_prime_factor_steps,
            }
        )
    }
}

impl From<ShigureLimits> for ShigureLimitConfig {
    fn from(limits: ShigureLimits) -> Self {
        Self::from(&limits)
    }
}

impl Default for ShigureLimits {
    fn default() -> Self {
        Self::from(ShigureLimitConfig::default())
    }
}

impl ShigureLimits {
    /// 設定可能な全上限フィールド名の一覧（定義順）。
    pub fn field_names() -> &'static [&'static str] {
        SHIGURE_LIMIT_KEYS
    }

    /// フィールド名から現在の上限値を参照する。
    pub fn get(&self, name: &str) -> Option<u64> {
        ShigureLimitConfig::from(self).get(name)
    }

    /// フィールド名と正整数値で上限を明示調整する。
    pub fn set(&mut self, name: &str, value: u64) -> Result<(), String> {
        let mut cfg = ShigureLimitConfig::from(&*self);
        cfg.set(name, value)?;
        *self = Self::from(cfg);
        Ok(())
    }

    /// 適用中の上限一式を診断・監査用 JSON として出力する。
    pub fn to_json(&self) -> Json {
        ShigureLimitConfig::from(self).to_json()
    }

    /// `BigInt` のビット長上限を検査する。
    pub fn check_bigint_bits(&self, value: &BigInt, context: &str) -> Result<(), AlgebraError> {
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

    /// `Rat` の分子・分母ビット長上限を検査する。
    pub fn check_rat_bits(&self, value: &Rat, context: &str) -> Result<(), AlgebraError> {
        self.check_bigint_bits(value.num(), context)?;
        self.check_bigint_bits(value.den(), context)
    }

    /// 係数のビット長上限を検査する。
    pub fn check_coeff<C: RingCoeff>(&self, coeff: &C, context: &str) -> Result<(), AlgebraError> {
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
    pub fn check_poly_terms(&self, terms: usize, context: &str) -> Result<(), AlgebraError> {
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
    pub fn check_poly<C: RingCoeff>(
        &self,
        poly: &Poly<C>,
        context: &str,
    ) -> Result<(), AlgebraError> {
        self.check_poly_terms(poly.terms().len(), context)?;
        for coeff in poly.terms().values() {
            self.check_coeff(coeff, context)?;
        }
        Ok(())
    }
}

thread_local! {
    static ACTIVE_LIMITS: RefCell<Vec<ShigureLimits>> = const { RefCell::new(Vec::new()) };
}

struct LimitsGuard;

impl Drop for LimitsGuard {
    fn drop(&mut self) {
        ACTIVE_LIMITS.with(|stack| {
            stack.borrow_mut().pop();
        });
    }
}

/// 指定した `ShigureLimits` を現在のスレッド実行スコープへ適用する。
pub fn with_active_limits<T>(limits: &ShigureLimits, f: impl FnOnce() -> T) -> T {
    ACTIVE_LIMITS.with(|stack| {
        stack.borrow_mut().push(limits.clone());
    });
    let _guard = LimitsGuard;
    f()
}

/// 現在のスレッド実行スコープで有効な `ShigureLimits` を取得する（未設定時は既定値）。
pub fn active_limits() -> ShigureLimits {
    ACTIVE_LIMITS.with(|stack| stack.borrow().last().cloned().unwrap_or_default())
}

#[cfg(test)]
mod tests {
    use super::*;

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
        let converted = ShigureLimits::from(&custom_cfg);
        let back = ShigureLimitConfig::from(&converted);
        assert_eq!(back, custom_cfg);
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
