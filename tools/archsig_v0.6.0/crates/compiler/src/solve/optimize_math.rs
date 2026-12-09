//! 経路 6 (`solve --optimize`) 用の行列・スカラー演算・カーネル計算ヘルパ。

use crate::shigure_bridge::{CompileCtx, run_shigure_guarded};
use crate::solve::optimize_lower::OptimizeLowerErr;
use archsig_eval::EvalError;
use archsig_ir::{ResourceLimitInfo, UndeterminedCode};
use archsig_shigure::algebra::artin::{AffineSolutionField, solve_affine_field};
use archsig_shigure::algebra::poly::AlgebraError;
use archsig_shigure::algebra::scalar::{FpElem, Rat};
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
        Ok(Err(AlgebraError::InvalidPrimeModulus { .. })) => Err((
            UndeterminedCode::UnsupportedCoeffRing,
            "invalid prime".to_owned(),
        )
            .into()),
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
    let m = d1_lits.len();
    match domain {
        CoeffDomain::Q => {
            let mat: Vec<Vec<Rat>> = d1_lits
                .iter()
                .map(|r| r.iter().map(lit_to_rat_lossless).collect())
                .collect();
            let rhs = vec![Rat::zero(); m];
            let sol = map_guarded_kernel_err(run_shigure_guarded(ctx.ir, ctx.control, || {
                solve_affine_field(&mat, &rhs, k, &Rat::zero())
            }))?;
            let AffineSolutionField::Consistent { kernel_basis, .. } = sol else {
                return Err((
                    UndeterminedCode::ApplicabilityConditionNotMet,
                    "unexpected inconsistent homogeneous conservation kernel".to_owned(),
                )
                    .into());
            };
            let dim0 = kernel_basis.len();
            let mut d0 = vec![vec![]; k];
            for row_idx in 0..k {
                d0[row_idx] = (0..dim0)
                    .map(|col_idx| {
                        ScalarLit::rat(
                            kernel_basis[col_idx][row_idx].num().clone(),
                            kernel_basis[col_idx][row_idx].den().clone(),
                        )
                        .ok_or_else(|| {
                            OptimizeLowerErr::from((
                                UndeterminedCode::ApplicabilityConditionNotMet,
                                "non-rational conservation kernel scalar".to_owned(),
                            ))
                        })
                    })
                    .collect::<Result<Vec<_>, _>>()?;
            }
            Ok((dim0, d0))
        }
        CoeffDomain::Fp(p) => {
            let zero = map_guarded_kernel_err(run_shigure_guarded(ctx.ir, ctx.control, || {
                FpElem::try_zero(p.clone())
            }))?;
            let mat: Vec<Vec<FpElem>> = d1_lits
                .iter()
                .map(|r| {
                    r.iter()
                        .map(|l| lit_with_fp_ring(l, &zero))
                        .collect::<Vec<_>>()
                })
                .collect();
            let rhs = vec![zero.clone(); m];
            let sol = map_guarded_kernel_err(run_shigure_guarded(ctx.ir, ctx.control, || {
                solve_affine_field(&mat, &rhs, k, &zero)
            }))?;
            let AffineSolutionField::Consistent { kernel_basis, .. } = sol else {
                return Err((
                    UndeterminedCode::ApplicabilityConditionNotMet,
                    "unexpected inconsistent Fp conservation kernel".to_owned(),
                )
                    .into());
            };
            let dim0 = kernel_basis.len();
            let mut d0 = vec![vec![]; k];
            for row_idx in 0..k {
                d0[row_idx] = (0..dim0)
                    .map(|col_idx| {
                        ScalarLit::fp(
                            BigInt::from(kernel_basis[col_idx][row_idx].value().clone()),
                            p.clone(),
                        )
                        .ok_or_else(|| {
                            OptimizeLowerErr::from((
                                UndeterminedCode::ApplicabilityConditionNotMet,
                                "non-finite-field conservation kernel scalar".to_owned(),
                            ))
                        })
                    })
                    .collect::<Result<Vec<_>, _>>()?;
            }
            Ok((dim0, d0))
        }
        CoeffDomain::Z => Err((
            UndeterminedCode::UnsupportedCoeffRing,
            "field conservation requires Q or Fp".to_owned(),
        )
            .into()),
    }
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

pub(crate) fn is_zero_lit(s: &ScalarLit) -> bool {
    match s {
        ScalarLit::Z(n) => *n == BigInt::from(0),
        ScalarLit::Q { num, .. } => *num == BigInt::from(0),
        ScalarLit::Fp { value, .. } => value == &num_bigint::BigUint::from(0u8),
    }
}

pub(crate) fn zero_lit(dom: &CoeffDomain) -> Result<ScalarLit, (UndeterminedCode, String)> {
    match dom {
        CoeffDomain::Z => Ok(ScalarLit::int(BigInt::from(0))),
        CoeffDomain::Q => ScalarLit::rat(BigInt::from(0), BigInt::from(1)).ok_or_else(|| {
            (
                UndeterminedCode::ApplicabilityConditionNotMet,
                "bad 0/1".into(),
            )
        }),
        CoeffDomain::Fp(p) => ScalarLit::fp(BigInt::from(0), p.clone())
            .ok_or_else(|| (UndeterminedCode::UnsupportedCoeffRing, "bad Fp(0)".into())),
    }
}

pub(crate) fn one_lit(dom: &CoeffDomain) -> Result<ScalarLit, (UndeterminedCode, String)> {
    match dom {
        CoeffDomain::Z => Ok(ScalarLit::int(BigInt::from(1))),
        CoeffDomain::Q => ScalarLit::rat(BigInt::from(1), BigInt::from(1)).ok_or_else(|| {
            (
                UndeterminedCode::ApplicabilityConditionNotMet,
                "bad 1/1".into(),
            )
        }),
        CoeffDomain::Fp(p) => ScalarLit::fp(BigInt::from(1), p.clone())
            .ok_or_else(|| (UndeterminedCode::UnsupportedCoeffRing, "bad Fp(1)".into())),
    }
}

pub(crate) fn lit_to_z_lossless(l: &ScalarLit) -> BigInt {
    match l {
        ScalarLit::Z(v) => v.clone(),
        ScalarLit::Q { num, den } if *den == BigInt::from(1) => num.clone(),
        ScalarLit::Fp { value, .. } => BigInt::from(value.clone()),
        ScalarLit::Q { num, .. } => num.clone(),
    }
}

pub(crate) fn lit_to_rat_lossless(l: &ScalarLit) -> Rat {
    match l {
        ScalarLit::Z(v) => Rat::from_int(v.clone()),
        ScalarLit::Q { num, den } => Rat::new(num.clone(), den.clone()).unwrap_or_else(Rat::zero),
        ScalarLit::Fp { value, .. } => Rat::from_int(BigInt::from(value.clone())),
    }
}

pub(crate) fn lit_with_fp_ring(l: &ScalarLit, ring: &FpElem) -> FpElem {
    let v = match l {
        ScalarLit::Z(n) => n.clone(),
        ScalarLit::Fp { value, .. } => BigInt::from(value.clone()),
        ScalarLit::Q { num, .. } => num.clone(),
    };
    ring.with_same_modulus(v)
}

pub(crate) fn subst_map_lits(p: &PolyExpr, map: &BTreeMap<String, ScalarLit>) -> PolyExpr {
    match p {
        PolyExpr::ParamVar(v) | PolyExpr::ArgVar(v) | PolyExpr::StateVar(v) => map
            .get(v)
            .cloned()
            .map_or_else(|| p.clone(), PolyExpr::Const),
        PolyExpr::Neg(a) => PolyExpr::Neg(Box::new(subst_map_lits(a, map))),
        PolyExpr::Add(a, b) => PolyExpr::Add(
            Box::new(subst_map_lits(a, map)),
            Box::new(subst_map_lits(b, map)),
        ),
        PolyExpr::Sub(a, b) => PolyExpr::Sub(
            Box::new(subst_map_lits(a, map)),
            Box::new(subst_map_lits(b, map)),
        ),
        PolyExpr::Mul(a, b) => PolyExpr::Mul(
            Box::new(subst_map_lits(a, map)),
            Box::new(subst_map_lits(b, map)),
        ),
        PolyExpr::Pow(a, e) => PolyExpr::Pow(Box::new(subst_map_lits(a, map)), *e),
        other => other.clone(),
    }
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
    let k_lit = match dom {
        CoeffDomain::Z => ScalarLit::int(k.clone()),
        CoeffDomain::Q => ScalarLit::rat(k.clone(), BigInt::from(1)).ok_or_else(|| {
            (
                UndeterminedCode::ApplicabilityConditionNotMet,
                "bad q".into(),
            )
        })?,
        CoeffDomain::Fp(p) => ScalarLit::fp(k.clone(), p.clone())
            .ok_or_else(|| (UndeterminedCode::UnsupportedCoeffRing, "bad fp".into()))?,
    };
    mul_lits(l, &k_lit, dom)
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
    match (a, dom) {
        (ScalarLit::Z(n), CoeffDomain::Z) => Ok(ScalarLit::int(-n)),
        (ScalarLit::Q { num, den }, CoeffDomain::Q) => ScalarLit::rat(-num, den.clone())
            .ok_or_else(|| {
                (
                    UndeterminedCode::ApplicabilityConditionNotMet,
                    "bad q neg".into(),
                )
            }),
        (ScalarLit::Fp { value, modulus }, CoeffDomain::Fp(p)) if modulus == p => {
            ScalarLit::fp(-BigInt::from(value.clone()), p.clone())
                .ok_or_else(|| (UndeterminedCode::UnsupportedCoeffRing, "bad fp neg".into()))
        }
        _ => Err((
            UndeterminedCode::UnsupportedCoeffRing,
            "domain mismatch".into(),
        )),
    }
}

pub(crate) fn add_lits(
    a: &ScalarLit,
    b: &ScalarLit,
    dom: &CoeffDomain,
) -> Result<ScalarLit, (UndeterminedCode, String)> {
    match (a, b, dom) {
        (ScalarLit::Z(x), ScalarLit::Z(y), CoeffDomain::Z) => Ok(ScalarLit::int(x + y)),
        (ScalarLit::Q { num: an, den: ad }, ScalarLit::Q { num: bn, den: bd }, CoeffDomain::Q) => {
            ScalarLit::rat(an * bd + bn * ad, ad * bd).ok_or_else(|| {
                (
                    UndeterminedCode::ApplicabilityConditionNotMet,
                    "bad q add".into(),
                )
            })
        }
        (
            ScalarLit::Fp {
                value: x,
                modulus: xm,
            },
            ScalarLit::Fp {
                value: y,
                modulus: ym,
            },
            CoeffDomain::Fp(p),
        ) if xm == p && ym == p => {
            ScalarLit::fp(BigInt::from(x.clone()) + BigInt::from(y.clone()), p.clone())
                .ok_or_else(|| (UndeterminedCode::UnsupportedCoeffRing, "bad fp add".into()))
        }
        _ => Err((
            UndeterminedCode::UnsupportedCoeffRing,
            "domain mismatch".into(),
        )),
    }
}

pub(crate) fn sub_lit(
    a: &ScalarLit,
    b: &ScalarLit,
    dom: &CoeffDomain,
) -> Result<ScalarLit, (UndeterminedCode, String)> {
    let nb = neg_lit(b, dom)?;
    add_lits(a, &nb, dom)
}

pub(crate) fn mul_lits(
    a: &ScalarLit,
    b: &ScalarLit,
    dom: &CoeffDomain,
) -> Result<ScalarLit, (UndeterminedCode, String)> {
    match (a, b, dom) {
        (ScalarLit::Z(x), ScalarLit::Z(y), CoeffDomain::Z) => Ok(ScalarLit::int(x * y)),
        (ScalarLit::Q { num: an, den: ad }, ScalarLit::Q { num: bn, den: bd }, CoeffDomain::Q) => {
            ScalarLit::rat(an * bn, ad * bd).ok_or_else(|| {
                (
                    UndeterminedCode::ApplicabilityConditionNotMet,
                    "bad q mul".into(),
                )
            })
        }
        (
            ScalarLit::Fp {
                value: x,
                modulus: xm,
            },
            ScalarLit::Fp {
                value: y,
                modulus: ym,
            },
            CoeffDomain::Fp(p),
        ) if xm == p && ym == p => {
            ScalarLit::fp(BigInt::from(x.clone()) * BigInt::from(y.clone()), p.clone())
                .ok_or_else(|| (UndeterminedCode::UnsupportedCoeffRing, "bad fp mul".into()))
        }
        _ => Err((
            UndeterminedCode::UnsupportedCoeffRing,
            "domain mismatch".into(),
        )),
    }
}

pub(crate) fn is_unit_lit(l: &ScalarLit, dom: &CoeffDomain) -> bool {
    match (l, dom) {
        (ScalarLit::Z(n), CoeffDomain::Z) => *n == BigInt::from(1) || *n == BigInt::from(-1),
        (ScalarLit::Q { num, .. }, CoeffDomain::Q) => *num != BigInt::from(0),
        (ScalarLit::Fp { value, modulus }, CoeffDomain::Fp(p)) if modulus == p => {
            *value != num_bigint::BigUint::from(0u8)
        }
        _ => false,
    }
}

pub(crate) fn div_lit(
    a: &ScalarLit,
    b: &ScalarLit,
    dom: &CoeffDomain,
) -> Result<ScalarLit, EvalError> {
    let app_err = |msg: &str| {
        EvalError::undetermined(
            UndeterminedCode::ApplicabilityConditionNotMet,
            msg.to_owned(),
        )
    };
    let ring_err =
        |msg: String| EvalError::undetermined(UndeterminedCode::UnsupportedCoeffRing, msg);
    match (a, b, dom) {
        (ScalarLit::Z(x), ScalarLit::Z(y), CoeffDomain::Z)
            if *y == BigInt::from(1) || *y == BigInt::from(-1) =>
        {
            Ok(ScalarLit::int(x * y))
        }
        (ScalarLit::Q { num: an, den: ad }, ScalarLit::Q { num: bn, den: bd }, CoeffDomain::Q)
            if *bn != BigInt::from(0) =>
        {
            ScalarLit::rat(an * bd, ad * bn).ok_or_else(|| app_err("bad q div"))
        }
        (
            ScalarLit::Fp {
                value: x,
                modulus: xm,
            },
            ScalarLit::Fp {
                value: y,
                modulus: ym,
            },
            CoeffDomain::Fp(p),
        ) if xm == p && ym == p => {
            let bx = FpElem::try_new(BigInt::from(x.clone()), p.clone()).map_err(|e| match e {
                AlgebraError::Cancelled { signal, detail } => {
                    EvalError::interrupted(signal, detail)
                }
                AlgebraError::ResourceLimitExceeded {
                    limit_name,
                    limit,
                    observed,
                    detail,
                } => EvalError::resource_limit(
                    archsig_ir::ResourceLimitInfo::new(limit_name, limit, observed),
                    detail,
                ),
                _ => ring_err("bad fp a".to_owned()),
            })?;
            let by = bx.with_same_modulus(BigInt::from(y.clone()));
            let inv = by.inv().ok_or_else(|| app_err("non-invertible Fp scale"))?;
            let q = bx
                .mul_checked(&inv)
                .ok_or_else(|| ring_err("Fp modulus mismatch".to_owned()))?;
            ScalarLit::fp(BigInt::from(q.value().clone()), p.clone())
                .ok_or_else(|| ring_err("bad fp q".to_owned()))
        }
        _ => Err(app_err("division requires domain unit")),
    }
}
