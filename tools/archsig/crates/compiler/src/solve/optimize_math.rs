//! 経路 6 (`solve --optimize`) 用の行列・スカラー演算・カーネル計算ヘルパ。

use crate::shigure_bridge::{CompileCtx, run_shigure_guarded};
use crate::solve::optimize_lower::OptimizeLowerErr;
use archsig_eval::EvalError;
use archsig_ir::{ResourceLimitInfo, UndeterminedCode};
use archsig_shigure::algebra::poly::AlgebraError;
use archsig_shigure::algebra::scalar::{FpElem, Rat};
use archsig_shigure::algebra::scalar_lit::{compute_field_kernel_lits, subst_poly_lits};
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::Zero;
use std::collections::{BTreeMap, BTreeSet};

pub(crate) const MAX_ENCODE_COEFF_ABS: i64 = 16;

fn map_guarded_kernel_err<T>(
    res: Result<Result<T, AlgebraError>, EvalError>,
) -> Result<T, OptimizeLowerErr> {
    match res {
        Ok(Ok(v)) => Ok(v),
        Ok(Err(AlgebraError::Cancelled { signal, detail }))
        | Err(EvalError::Interrupted { signal, detail }) => {
            Err(OptimizeLowerErr::Interrupted { signal, detail })
        }
        Ok(Err(AlgebraError::ResourceLimitExceeded {
            limit_name,
            limit,
            observed,
            detail,
        })) => Err(OptimizeLowerErr::Undetermined {
            code: UndeterminedCode::ResourceLimitExceeded,
            detail,
            missing_slots: BTreeSet::new(),
            limit_info: Some(ResourceLimitInfo::new(limit_name, limit, observed)),
        }),
        Err(EvalError::Undetermined {
            code,
            limit_info,
            detail,
            missing_slots,
            ..
        }) => Err(OptimizeLowerErr::Undetermined {
            code,
            detail,
            missing_slots,
            limit_info,
        }),
        Ok(Err(AlgebraError::InvalidPrimeModulus { .. } | AlgebraError::DomainMismatch { .. })) => {
            Err((
                UndeterminedCode::UnsupportedCoeffRing,
                "unsupported coefficient ring".to_owned(),
            )
                .into())
        }
        Ok(Err(e)) => Err((
            UndeterminedCode::ApplicabilityConditionNotMet,
            e.to_string(),
        )
            .into()),
        Err(e) => Err((
            UndeterminedCode::ApplicabilityConditionNotMet,
            e.to_string(),
        )
            .into()),
    }
}

pub(crate) fn compute_kernel_d0(
    ctx: &CompileCtx<'_>,
    d1_lits: &[Vec<ScalarLit>],
    k: usize,
    domain: &CoeffDomain,
) -> Result<(usize, Vec<Vec<ScalarLit>>), OptimizeLowerErr> {
    if matches!(domain, CoeffDomain::Z) {
        return Err((
            UndeterminedCode::UnsupportedCoeffRing,
            "field conservation requires Q or Fp".to_owned(),
        )
            .into());
    }
    map_guarded_kernel_err(run_shigure_guarded(ctx.ir, ctx.control, || {
        compute_field_kernel_lits(d1_lits, k, domain)
    }))
}

pub(crate) fn sanitize_ident(s: &str) -> String {
    s.chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '_' {
                c
            } else {
                '_'
            }
        })
        .collect()
}

fn map_lit_alg_err(err: AlgebraError) -> (UndeterminedCode, String) {
    match err {
        AlgebraError::InvalidPrimeModulus { .. } | AlgebraError::DomainMismatch { .. } => {
            (UndeterminedCode::UnsupportedCoeffRing, err.to_string())
        }
        other => (
            UndeterminedCode::ApplicabilityConditionNotMet,
            other.to_string(),
        ),
    }
}

pub(crate) fn is_zero_lit(s: &ScalarLit) -> bool {
    ScalarLit::is_zero(s)
}

pub(crate) fn zero_lit(dom: &CoeffDomain) -> Result<ScalarLit, (UndeterminedCode, String)> {
    ScalarLit::zero_for(dom).map_err(map_lit_alg_err)
}

pub(crate) fn one_lit(dom: &CoeffDomain) -> Result<ScalarLit, (UndeterminedCode, String)> {
    ScalarLit::one_for(dom).map_err(map_lit_alg_err)
}

pub(crate) fn lit_to_z_lossless(l: &ScalarLit) -> BigInt {
    ScalarLit::to_bigint_lossless(l)
}

pub(crate) fn lit_to_rat_lossless(l: &ScalarLit) -> Rat {
    ScalarLit::to_rat_lossless(l)
}

pub(crate) fn lit_with_fp_ring(l: &ScalarLit, ring: &FpElem) -> FpElem {
    ScalarLit::to_fp_elem_with(l, ring)
}

pub(crate) fn subst_map_lits(p: &PolyExpr, map: &BTreeMap<String, ScalarLit>) -> PolyExpr {
    subst_poly_lits(p, map)
}

pub(crate) fn row_denom_lcm(
    c_row: &[ScalarLit],
    r_row: &[ScalarLit],
    c0: &ScalarLit,
    dom: &CoeffDomain,
) -> BigInt {
    if !matches!(dom, CoeffDomain::Q) {
        return BigInt::from(1);
    }
    let mut acc = BigInt::from(1);
    for l in c_row.iter().chain(r_row).chain(std::iter::once(c0)) {
        if let ScalarLit::Q { den, .. } = l
            && !den.is_zero()
        {
            acc = acc.lcm(den);
        }
    }
    acc
}

pub(crate) fn mul_lit_int(
    l: &ScalarLit,
    k: &BigInt,
    dom: &CoeffDomain,
) -> Result<ScalarLit, (UndeterminedCode, String)> {
    ScalarLit::mul_bigint_in(l, k, dom).map_err(map_lit_alg_err)
}

pub(crate) fn scalar_to_signed_small_int(
    l: &ScalarLit,
    dom: &CoeffDomain,
) -> Result<i64, (UndeterminedCode, String)> {
    let v = match (l, dom) {
        (ScalarLit::Z(n), _) => n.clone(),
        (ScalarLit::Q { num, den }, _) if *den == BigInt::from(1) => num.clone(),
        (ScalarLit::Fp { value, modulus }, CoeffDomain::Fp(_)) => {
            let raw = BigInt::from(value.clone());
            let m = BigInt::from(modulus.clone());
            if &raw * BigInt::from(2) > m {
                raw - m
            } else {
                raw
            }
        }
        _ => {
            return Err((
                UndeterminedCode::ApplicabilityConditionNotMet,
                "non-integer overwrite matrix coefficient".to_owned(),
            ));
        }
    };
    let as_i64 = i64::try_from(&v).map_err(|_| {
        (
            UndeterminedCode::ApplicabilityConditionNotMet,
            "overwrite coefficient exceeds i64 bound".to_owned(),
        )
    })?;
    if as_i64.abs() > MAX_ENCODE_COEFF_ABS {
        return Err((
            UndeterminedCode::ApplicabilityConditionNotMet,
            format!(
                "overwrite coefficient |{as_i64}| exceeds complex encoding bound {MAX_ENCODE_COEFF_ABS}"
            ),
        ));
    }
    Ok(as_i64)
}

pub(crate) fn neg_lit(
    a: &ScalarLit,
    dom: &CoeffDomain,
) -> Result<ScalarLit, (UndeterminedCode, String)> {
    ScalarLit::neg_in(a, dom).map_err(map_lit_alg_err)
}

pub(crate) fn add_lits(
    a: &ScalarLit,
    b: &ScalarLit,
    dom: &CoeffDomain,
) -> Result<ScalarLit, (UndeterminedCode, String)> {
    ScalarLit::add_in(a, b, dom).map_err(map_lit_alg_err)
}

pub(crate) fn sub_lit(
    a: &ScalarLit,
    b: &ScalarLit,
    dom: &CoeffDomain,
) -> Result<ScalarLit, (UndeterminedCode, String)> {
    ScalarLit::sub_in(a, b, dom).map_err(map_lit_alg_err)
}

pub(crate) fn mul_lits(
    a: &ScalarLit,
    b: &ScalarLit,
    dom: &CoeffDomain,
) -> Result<ScalarLit, (UndeterminedCode, String)> {
    ScalarLit::mul_in(a, b, dom).map_err(map_lit_alg_err)
}

pub(crate) fn is_unit_lit(l: &ScalarLit, dom: &CoeffDomain) -> bool {
    ScalarLit::is_unit_in(l, dom)
}

pub(crate) fn div_lit(
    a: &ScalarLit,
    b: &ScalarLit,
    dom: &CoeffDomain,
) -> Result<ScalarLit, EvalError> {
    ScalarLit::div_in(a, b, dom).map_err(|e| match e {
        AlgebraError::Cancelled { signal, detail } => EvalError::interrupted(signal, detail),
        AlgebraError::ResourceLimitExceeded {
            limit_name,
            limit,
            observed,
            detail,
        } => EvalError::resource_limit(
            archsig_ir::ResourceLimitInfo::new(limit_name, limit, observed),
            detail,
        ),
        AlgebraError::InvalidPrimeModulus { .. } | AlgebraError::DomainMismatch { .. } => {
            EvalError::undetermined(UndeterminedCode::UnsupportedCoeffRing, e.to_string())
        }
        other => EvalError::undetermined(
            UndeterminedCode::ApplicabilityConditionNotMet,
            other.to_string(),
        ),
    })
}
