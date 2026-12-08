//! `compose --compare-reading` における非線形多項式イデアル同値・決定不能判定ヘルパ。

use crate::compose::compare_reading_nerve::LawComparisonOutcome;
use crate::shigure_bridge::run_shigure_guarded;
use archsig_common::control::Control;
use archsig_eval::EvalError;
use archsig_ir::UnifiedIr;
use archsig_shigure::algebra::groebner_field::GroebnerBasisField;
use archsig_shigure::algebra::poly::{Poly, VarOrder};
use archsig_shigure::algebra::{FieldCoeff, MonomialOrder};
use std::collections::BTreeSet;

/// 体（`Q` / `Fp`）上の非線形多項式族が相互のイデアル所属により同一イデアルを生成するか判定する。
///
/// 相互に属することが確認できれば互換（`None`）を返し、上限・中断・未証明差時は
/// 反証（`Refuted`）ではなく決定不能（`Undetermined` 相当の `LawComparisonOutcome`）へ倒す。
pub(crate) fn compare_nonlinear_field_ideals<C: FieldCoeff>(
    ir: &UnifiedIr,
    cp: &[Poly<C>],
    fp: &[Poly<C>],
    var_order: &VarOrder,
    zero_coeff: &C,
    control: &Control,
) -> Option<LawComparisonOutcome> {
    let limits = ir.limits.clone();
    let res = run_shigure_guarded(ir, control, || {
        let gb_c = GroebnerBasisField::compute_with_limits(
            cp,
            var_order.clone(),
            MonomialOrder::Grevlex,
            zero_coeff.clone(),
            &limits,
        )?;
        let gb_f = GroebnerBasisField::compute_with_limits(
            fp,
            var_order.clone(),
            MonomialOrder::Grevlex,
            zero_coeff.clone(),
            &limits,
        )?;
        for g in fp {
            let m = gb_c.membership_with_limits(g, &limits)?;
            if !(m.is_member && m.verified) {
                return Ok::<bool, archsig_shigure::algebra::poly::AlgebraError>(false);
            }
        }
        for g in cp {
            let m = gb_f.membership_with_limits(g, &limits)?;
            if !(m.is_member && m.verified) {
                return Ok(false);
            }
        }
        Ok(true)
    });

    match res {
        Ok(Ok(true)) => None,
        Ok(Ok(false)) => Some(LawComparisonOutcome::Unsupported(
            "nonlinear field ideals are not mutually equivalent without an explicit witness"
                .to_owned(),
        )),
        Ok(Err(archsig_shigure::algebra::poly::AlgebraError::Cancelled { signal, detail })) => {
            Some(LawComparisonOutcome::Interrupted(signal, detail))
        }
        Ok(Err(
            ref e @ archsig_shigure::algebra::poly::AlgebraError::ResourceLimitExceeded { .. },
        )) => Some(LawComparisonOutcome::Undet {
            code: archsig_ir::UndeterminedCode::ResourceLimitExceeded,
            detail: e.to_string(),
            slots: BTreeSet::new(),
        }),
        Ok(Err(e)) => Some(LawComparisonOutcome::Unsupported(format!(
            "nonlinear ideal equivalence check exceeded bounds or failed: {e}"
        ))),
        Err(EvalError::Interrupted { signal, detail }) => {
            Some(LawComparisonOutcome::Interrupted(signal, detail))
        }
        Err(EvalError::Undetermined {
            code,
            detail,
            missing_slots,
            ..
        }) => Some(LawComparisonOutcome::Undet {
            code,
            detail,
            slots: missing_slots,
        }),
        Err(e) => Some(LawComparisonOutcome::Unsupported(e.to_string())),
    }
}

/// `Z` 上の非線形多項式比較: 完全構文同型のみ互換とし、差がある場合は反証せず `Unsupported` へ倒す。
pub(crate) fn compare_nonlinear_z_sets(
    cz: &[Poly<num_bigint::BigInt>],
    fz: &[Poly<num_bigint::BigInt>],
    key_fn: fn(&Poly<num_bigint::BigInt>) -> String,
) -> Option<LawComparisonOutcome> {
    let c_set: BTreeSet<String> = cz.iter().map(key_fn).collect();
    let f_set: BTreeSet<String> = fz.iter().map(key_fn).collect();
    if c_set == f_set {
        return None;
    }
    Some(LawComparisonOutcome::Unsupported(
        "nonlinear integer polynomial ideal equivalence is outside decidable Z scope".to_owned(),
    ))
}
