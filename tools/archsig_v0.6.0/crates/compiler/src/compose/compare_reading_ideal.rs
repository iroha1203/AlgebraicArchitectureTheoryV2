//! `compose --compare-reading` における非線形多項式イデアル同値・決定不能判定ヘルパ。

use crate::compose::compare_reading_nerve::LawComparisonOutcome;
use crate::shigure_bridge::run_shigure_guarded;
use archsig_common::control::Control;
use archsig_eval::EvalError;
use archsig_ir::{UndeterminedCode, UnifiedIr};
use archsig_shigure::algebra::artin::{AffineSolutionField, rref_field, solve_affine_field};
use archsig_shigure::algebra::groebner_field::GroebnerBasisField;
use archsig_shigure::algebra::linear::{AffineSolutionZ, solve_affine_z};
use archsig_shigure::algebra::poly::{AlgebraError, Poly, VarOrder};
use archsig_shigure::algebra::{FieldCoeff, MonomialOrder, RingCoeff};
use num_bigint::BigInt;
use num_traits::Zero;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::{Display, Write as _};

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
        Ok(Err(archsig_shigure::algebra::poly::AlgebraError::ResourceLimitExceeded {
            limit_name,
            limit,
            observed,
            detail,
        })) => Some(LawComparisonOutcome::Undet {
            code: archsig_ir::UndeterminedCode::ResourceLimitExceeded,
            limit_info: Some(archsig_ir::ResourceLimitInfo::new(
                limit_name, limit, observed,
            )),
            detail,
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
            limit_info,
            detail,
            missing_slots,
            ..
        }) => Some(LawComparisonOutcome::Undet {
            code,
            limit_info,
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

pub(crate) fn run_nerve_guarded<T>(
    ir: &UnifiedIr,
    control: &Control,
    f: impl FnOnce() -> Result<T, AlgebraError>,
) -> Result<T, LawComparisonOutcome> {
    match run_shigure_guarded(ir, control, f) {
        Ok(Ok(v)) => Ok(v),
        Ok(Err(AlgebraError::Cancelled { signal, detail }))
        | Err(EvalError::Interrupted { signal, detail }) => {
            Err(LawComparisonOutcome::Interrupted(signal, detail))
        }
        Ok(Err(AlgebraError::ResourceLimitExceeded {
            limit_name,
            limit,
            observed,
            detail,
        })) => Err(LawComparisonOutcome::Undet {
            code: UndeterminedCode::ResourceLimitExceeded,
            limit_info: Some(archsig_ir::ResourceLimitInfo::new(
                limit_name, limit, observed,
            )),
            detail,
            slots: BTreeSet::new(),
        }),
        Ok(Err(e)) => Err(LawComparisonOutcome::Unsupported(e.to_string())),
        Err(EvalError::Undetermined {
            code,
            limit_info,
            detail,
            missing_slots,
            ..
        }) => Err(LawComparisonOutcome::Undet {
            code,
            limit_info,
            detail,
            slots: missing_slots,
        }),
        Err(e) => Err(LawComparisonOutcome::Unsupported(e.to_string())),
    }
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn check_affine_field_compat<C: FieldCoeff + Display>(
    ir: &UnifiedIr,
    control: &Control,
    cm: &[Vec<C>],
    cr: &[C],
    fm: &[Vec<C>],
    fr: &[C],
    n: usize,
    zero: &C,
    var_order_vec: &[String],
) -> Option<LawComparisonOutcome> {
    let aug_rref = |m: &[Vec<C>], r: &[C]| -> Result<Vec<Vec<C>>, AlgebraError> {
        let aug: Vec<Vec<C>> = m
            .iter()
            .zip(r)
            .map(|(row, b)| {
                let mut x = row.clone();
                x.push(b.clone());
                x
            })
            .collect();
        let res = rref_field(&aug, n + 1, zero)?;
        Ok(res
            .matrix
            .into_iter()
            .filter(|row| row.iter().any(|c| !c.coeff_is_zero()))
            .collect())
    };
    let (crref, frref, c_sol, f_sol) = match run_nerve_guarded(ir, control, || {
        Ok((
            aug_rref(cm, cr)?,
            aug_rref(fm, fr)?,
            solve_affine_field(cm, cr, n, zero)?,
            solve_affine_field(fm, fr, n, zero)?,
        ))
    }) {
        Ok(v) => v,
        Err(outcome) => return Some(outcome),
    };
    match (c_sol, f_sol) {
        (
            AffineSolutionField::Consistent {
                particular: cp,
                kernel_basis: ck,
                ..
            },
            AffineSolutionField::Consistent {
                particular: fp,
                kernel_basis: fk,
                ..
            },
        ) => {
            if crref != frref {
                let witness_pt = find_diff_pt_ring(&cp, &ck, &frref, n, zero)
                    .or_else(|| find_diff_pt_ring(&fp, &fk, &crref, n, zero));
                let wit_map = witness_pt
                    .map(|pt| format_witness_pt(var_order_vec, &pt))
                    .unwrap_or_default();
                return Some(LawComparisonOutcome::Incompatible {
                    detail: "coarse and fine required invariant solution spaces differ under correspondence reading".to_owned(),
                    witness: wit_map,
                });
            }
            None
        }
        (
            AffineSolutionField::Inconsistent { .. },
            AffineSolutionField::Consistent { particular, .. },
        ) => Some(LawComparisonOutcome::Incompatible {
            detail:
                "coarse required invariants are unsatisfiable while fine invariants are satisfiable"
                    .to_owned(),
            witness: format_witness_pt(var_order_vec, &particular),
        }),
        (
            AffineSolutionField::Consistent { particular, .. },
            AffineSolutionField::Inconsistent { .. },
        ) => Some(LawComparisonOutcome::Incompatible {
            detail:
                "fine required invariants are unsatisfiable while coarse invariants are satisfiable"
                    .to_owned(),
            witness: format_witness_pt(var_order_vec, &particular),
        }),
        _ => None,
    }
}

fn format_witness_pt<C: Display>(var_order_vec: &[String], pt: &[C]) -> BTreeMap<String, String> {
    var_order_vec
        .iter()
        .zip(pt)
        .map(|(vn, val)| (vn.clone(), val.to_string()))
        .collect()
}

fn find_diff_pt_ring<C: RingCoeff>(
    part: &[C],
    ker: &[Vec<C>],
    other_aug: &[Vec<C>],
    n: usize,
    zero: &C,
) -> Option<Vec<C>> {
    let satisfies = |pt: &[C]| -> bool {
        other_aug.iter().all(|row| {
            let lhs = row[..n]
                .iter()
                .zip(pt)
                .fold(zero.zero_like(), |acc, (a, x)| acc.add_ref(&a.mul_ref(x)));
            lhs == row[n]
        })
    };
    if !satisfies(part) {
        return Some(part.to_vec());
    }
    for v in ker {
        let cand: Vec<C> = part.iter().zip(v).map(|(a, b)| a.add_ref(b)).collect();
        if !satisfies(&cand) {
            return Some(cand);
        }
    }
    None
}

fn format_canonical_poly_terms<C: RingCoeff + Display>(
    terms: impl Iterator<Item = (Vec<u32>, C)>,
) -> String {
    let mut s = String::new();
    for (exps, coeff) in terms {
        let _ = write!(&mut s, "{exps:?}:{coeff};");
    }
    s
}

pub(crate) fn canonical_poly_key_z(poly: &Poly<BigInt>) -> String {
    let Some((_, lead)) = poly.terms().iter().next_back() else {
        return String::new();
    };
    let flip = *lead < BigInt::zero();
    format_canonical_poly_terms(poly.terms().iter().map(|(m, c)| {
        let norm = if flip { -c } else { c.clone() };
        (m.exps().to_vec(), norm)
    }))
}

fn augment_rows_z(m: &[Vec<BigInt>], r: &[BigInt]) -> Vec<Vec<BigInt>> {
    m.iter()
        .zip(r)
        .map(|(row, b)| {
            let mut x = row.clone();
            x.push(b.clone());
            x
        })
        .collect()
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn check_affine_z_compat(
    ir: &UnifiedIr,
    control: &Control,
    cm: &[Vec<BigInt>],
    cr: &[BigInt],
    fm: &[Vec<BigInt>],
    fr: &[BigInt],
    n: usize,
    var_order_vec: &[String],
) -> Option<LawComparisonOutcome> {
    let zero_z = BigInt::zero();
    let (c_sol, f_sol) = match run_nerve_guarded(ir, control, || {
        Ok((solve_affine_z(cm, cr, n)?, solve_affine_z(fm, fr, n)?))
    }) {
        Ok(v) => v,
        Err(outcome) => return Some(outcome),
    };
    match (c_sol, f_sol) {
        (
            AffineSolutionZ::Consistent {
                particular: cp,
                kernel_basis: ck,
                ..
            },
            AffineSolutionZ::Consistent {
                particular: fp,
                kernel_basis: fk,
                ..
            },
        ) => {
            let f_aug = augment_rows_z(fm, fr);
            let c_aug = augment_rows_z(cm, cr);
            if let Some(pt) = find_diff_pt_ring(&cp, &ck, &f_aug, n, &zero_z)
                .or_else(|| find_diff_pt_ring(&fp, &fk, &c_aug, n, &zero_z))
            {
                return Some(LawComparisonOutcome::Incompatible {
                    detail: "coarse and fine Z-affine required invariant solution sets differ under correspondence reading".to_owned(),
                    witness: format_witness_pt(var_order_vec, &pt),
                });
            }
            None
        }
        (
            AffineSolutionZ::Inconsistent { .. },
            AffineSolutionZ::Consistent { particular, .. },
        ) => Some(LawComparisonOutcome::Incompatible {
            detail: "coarse required invariants are unsatisfiable over Z while fine invariants are satisfiable".to_owned(),
            witness: format_witness_pt(var_order_vec, &particular),
        }),
        (
            AffineSolutionZ::Consistent { particular, .. },
            AffineSolutionZ::Inconsistent { .. },
        ) => Some(LawComparisonOutcome::Incompatible {
            detail: "fine required invariants are unsatisfiable over Z while coarse invariants are satisfiable".to_owned(),
            witness: format_witness_pt(var_order_vec, &particular),
        }),
        _ => None,
    }
}
