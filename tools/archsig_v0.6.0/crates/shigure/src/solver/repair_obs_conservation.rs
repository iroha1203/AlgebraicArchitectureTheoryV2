//! AAT 第21章 §21.9 凍結範囲と必要情報の三項保存則ソルバ
//! （定理 21.17 / 例 21.18：体次元等式および有限アーベル群位数積等式）。

use crate::algebra::artin::{AffineSolutionField, rref_field, solve_affine_field};
use crate::algebra::cochain::{CochainComplex, mat_mul};
use crate::algebra::scalar::{FpElem, Rat};
use crate::algebra::snf::SnfFactorizationZ;
use crate::algebra::syzygy::FieldCoeff;
use crate::ir::provenance::MathClause;
use crate::ir::repair_obs::ConservationSpec;
use crate::ir::result::{ApplicabilityCheck, SilenceReason};
use crate::ir::result::repair_obs::{ConservationResult, ScopeConservationEntry};
use crate::ir::term::{CoeffDomain, ScalarLit};
use crate::solver::preservation::map_algebra_silence;
use num_bigint::BigInt;
use num_traits::{One, Zero};
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn solve_conservation(
    spec: &ConservationSpec,
    domain: &CoeffDomain,
    checks: &mut Vec<ApplicabilityCheck>,
) -> Result<ConservationResult, SilenceReason> {
    if let Some(m) = &spec.finite_exponent {
        return solve_conservation_finite_group(spec, m, checks);
    }

    match domain {
        CoeffDomain::Q => solve_conservation_field(
            spec,
            &Rat::zero(),
            |lit| match lit {
                ScalarLit::Z(n) => Ok(Rat::from_int(n.clone())),
                ScalarLit::Q { num, den } => Rat::new(num.clone(), den.clone()).ok_or_else(|| {
                    SilenceReason::ApplicabilityConditionNotMet {
                        condition: "valid_rational".to_owned(),
                        detail: "zero denominator in conservation matrix".to_owned(),
                    }
                }),
                ScalarLit::Fp { .. } => Err(SilenceReason::UnsupportedCoeffRing {
                    domain: domain.clone(),
                    detail: "Fp literal in Q conservation".to_owned(),
                }),
            },
            None,
            checks,
        ),
        CoeffDomain::Fp(p) => {
            let zero =
                FpElem::zero(p.clone()).ok_or_else(|| SilenceReason::UnsupportedCoeffRing {
                    domain: domain.clone(),
                    detail: "invalid prime modulus".to_owned(),
                })?;
            let m_int = BigInt::from(p.clone());
            let d0_z = lits_to_bigint_matrix(&spec.d0, domain)?;
            let d1_z = lits_to_bigint_matrix(&spec.d1, domain)?;
            // まず体上の複体検査 d^1 * d^0 == 0 (mod p) を先に通してから有限群位数計算へ進む。
            let mut result = solve_conservation_field(
                spec,
                &zero,
                |lit| match lit {
                    ScalarLit::Z(n) => FpElem::new(n.clone(), p.clone()).ok_or_else(|| {
                        SilenceReason::UnsupportedCoeffRing {
                            domain: domain.clone(),
                            detail: "invalid Fp entry".to_owned(),
                        }
                    }),
                    ScalarLit::Fp { value, modulus } if modulus == p => {
                        FpElem::new(BigInt::from(value.clone()), p.clone()).ok_or_else(|| {
                            SilenceReason::UnsupportedCoeffRing {
                                domain: domain.clone(),
                                detail: "invalid Fp entry".to_owned(),
                            }
                        })
                    }
                    _ => Err(SilenceReason::UnsupportedCoeffRing {
                        domain: domain.clone(),
                        detail: "domain mismatch in Fp conservation".to_owned(),
                    }),
                },
                None,
                checks,
            )?;
            let group_entries = compute_group_entries(spec, &d0_z, &d1_z, &m_int)?;
            for (scope, g) in result.scopes.iter_mut().zip(group_entries) {
                scope.group_exponent = Some(g.exponent);
                scope.group_c0_quotient_order = Some(g.c0_quotient_order);
                scope.group_h1_ambient_order = Some(g.h1_ambient_order);
                scope.group_h1_scope_order = Some(g.h1_scope_order);
                scope.group_h1_ratio_order = Some(g.h1_ratio_order);
                scope.group_dec_obstruction_order = Some(g.dec_obstruction_order);
                scope.group_frozen_order = Some(g.frozen_order);
                scope.group_identity_verified = Some(g.identity_verified);
            }
            Ok(result)
        }
        CoeffDomain::Z => Err(SilenceReason::UnsupportedCoeffRing {
            domain: domain.clone(),
            detail:
                "conservation-based observation transfer requires a field (`Q` or `Fp(p)`) or `finite_exponent >= 2` over `Z`"
                    .to_owned(),
        }),
    }
}

fn lits_to_bigint_matrix(
    rows: &[Vec<ScalarLit>],
    domain: &CoeffDomain,
) -> Result<Vec<Vec<BigInt>>, SilenceReason> {
    rows.iter()
        .map(|row| {
            row.iter()
                .map(|l| match l {
                    ScalarLit::Z(n) => Ok(n.clone()),
                    ScalarLit::Fp { value, .. } => Ok(BigInt::from(value.clone())),
                    ScalarLit::Q { .. } => Err(SilenceReason::UnsupportedCoeffRing {
                        domain: domain.clone(),
                        detail: "rational entry in integer group conservation".to_owned(),
                    }),
                })
                .collect()
        })
        .collect()
}

fn solve_conservation_field<C: FieldCoeff>(
    spec: &ConservationSpec,
    zero: &C,
    conv: impl Fn(&ScalarLit) -> Result<C, SilenceReason>,
    group_entries: Option<Vec<GroupCounts>>,
    checks: &mut Vec<ApplicabilityCheck>,
) -> Result<ConservationResult, SilenceReason> {
    let d0 = convert_mat(&spec.d0, &conv)?;
    let d1 = convert_mat(&spec.d1, &conv)?;
    let complex = CochainComplex::new(
        spec.dim0,
        spec.dim1,
        spec.dim2,
        d0.clone(),
        d1.clone(),
        zero.zero_like(),
    )
    .map_err(map_algebra_silence)?;
    let amb_coh = complex.cohomology_field().map_err(map_algebra_silence)?;
    let im_d1_amb = rref_field(&d1, spec.dim1, zero)
        .map_err(map_algebra_silence)?
        .rank;

    let edge_coord_map: BTreeMap<&str, &[usize]> = spec
        .edges
        .iter()
        .map(|e| (e.id.as_str(), e.coords.as_slice()))
        .collect();

    let mut entries = Vec::with_capacity(spec.scopes.len());
    for (s_idx, scope) in spec.scopes.iter().enumerate() {
        let mut allowed_set: BTreeSet<usize> = spec.always_allowed.iter().copied().collect();
        for eid in &scope.edges {
            if let Some(coords) = edge_coord_map.get(eid.as_str()) {
                allowed_set.extend(coords.iter().copied());
            }
        }
        let allowed_coords: Vec<usize> = allowed_set.iter().copied().collect();
        let frozen_coords: Vec<usize> = (0..spec.dim1)
            .filter(|i| !allowed_set.contains(i))
            .collect();
        let frozen_count = frozen_coords.len();

        // 1. dim(C_E^0 / C_S^0) = rank(P_frozen * d^0)
        let p_frozen_d0: Vec<Vec<C>> = frozen_coords.iter().map(|&r| d0[r].clone()).collect();
        let reid_reduction = if p_frozen_d0.is_empty() || spec.dim0 == 0 {
            0
        } else {
            rref_field(&p_frozen_d0, spec.dim0, zero)
                .map_err(map_algebra_silence)?
                .rank
        };

        // C_S^0 = ker(P_frozen * d^0) を明示構成して複体 C_S^\bullet を組む。
        let c_s0_basis: Vec<Vec<C>> = if p_frozen_d0.is_empty() {
            (0..spec.dim0)
                .map(|i| {
                    let mut v = vec![zero.zero_like(); spec.dim0];
                    v[i] = zero.one_like();
                    v
                })
                .collect()
        } else if spec.dim0 == 0 {
            Vec::new()
        } else {
            let rhs = vec![zero.zero_like(); p_frozen_d0.len()];
            match solve_affine_field(&p_frozen_d0, &rhs, spec.dim0, zero)
                .map_err(map_algebra_silence)?
            {
                AffineSolutionField::Consistent { kernel_basis, .. } => kernel_basis,
                AffineSolutionField::Inconsistent { .. } => Vec::new(),
            }
        };

        let dim0_s = c_s0_basis.len();
        let dim1_s = allowed_coords.len();
        let mut cs0_mat = vec![vec![zero.zero_like(); dim0_s]; spec.dim0];
        for (col, basis_vec) in c_s0_basis.iter().enumerate() {
            for (row, val) in basis_vec.iter().enumerate() {
                cs0_mat[row][col] = val.clone();
            }
        }
        let p_allowed_d0: Vec<Vec<C>> = allowed_coords.iter().map(|&r| d0[r].clone()).collect();
        let d0_s = if dim1_s == 0 || dim0_s == 0 {
            vec![vec![zero.zero_like(); dim0_s]; dim1_s]
        } else {
            mat_mul(&p_allowed_d0, &cs0_mat, dim0_s, zero)
        };
        let d1_s: Vec<Vec<C>> = d1
            .iter()
            .map(|row| allowed_coords.iter().map(|&c| row[c].clone()).collect())
            .collect();

        let sub_complex = CochainComplex::new(
            dim0_s,
            dim1_s,
            spec.dim2,
            d0_s,
            d1_s.clone(),
            zero.zero_like(),
        )
        .map_err(map_algebra_silence)?;
        let sub_coh = sub_complex
            .cohomology_field()
            .map_err(map_algebra_silence)?;
        let im_d1_s = if dim1_s == 0 || spec.dim2 == 0 {
            0
        } else {
            rref_field(&d1_s, dim1_s, zero)
                .map_err(map_algebra_silence)?
                .rank
        };
        let iso_diff = amb_coh.h1_dim.saturating_sub(sub_coh.h1_dim);
        let m_dec = im_d1_amb.saturating_sub(im_d1_s);
        let field_ok = reid_reduction + iso_diff + m_dec == frozen_count
            && sub_coh.h1_dim <= amb_coh.h1_dim
            && im_d1_s <= im_d1_amb;

        let g = group_entries.as_ref().map(|v| &v[s_idx]);
        entries.push(ScopeConservationEntry {
            scope_id: scope.id.clone(),
            allowed_edges: scope.edges.clone(),
            frozen_coord_count: frozen_count,
            reidentification_reduction_dim: Some(reid_reduction),
            h1_ambient_dim: Some(amb_coh.h1_dim),
            h1_scope_dim: Some(sub_coh.h1_dim),
            isomorphism_class_diff_dim: Some(iso_diff),
            m_dec_dim: Some(m_dec),
            h0_ambient_dim: Some(amb_coh.h0_dim),
            h0_scope_dim: Some(sub_coh.h0_dim),
            field_identity_verified: Some(field_ok),
            group_exponent: g.map(|x| x.exponent.clone()),
            group_c0_quotient_order: g.map(|x| x.c0_quotient_order.clone()),
            group_h1_ambient_order: g.map(|x| x.h1_ambient_order.clone()),
            group_h1_scope_order: g.map(|x| x.h1_scope_order.clone()),
            group_h1_ratio_order: g.map(|x| x.h1_ratio_order.clone()),
            group_dec_obstruction_order: g.map(|x| x.dec_obstruction_order.clone()),
            group_frozen_order: g.map(|x| x.frozen_order.clone()),
            group_identity_verified: g.map(|x| x.identity_verified),
        });
    }

    checks.push(ApplicabilityCheck::passed(
        "cochain_complex_d1_d0_zero",
        MathClause::AatCh21Thm21Dot17,
    ));
    Ok(ConservationResult {
        complex_condition_verified: true,
        scopes: entries,
    })
}

struct GroupCounts {
    exponent: String,
    c0_quotient_order: String,
    h1_ambient_order: String,
    h1_scope_order: String,
    h1_ratio_order: String,
    dec_obstruction_order: String,
    frozen_order: String,
    identity_verified: bool,
}

fn solve_conservation_finite_group(
    spec: &ConservationSpec,
    m: &BigInt,
    checks: &mut Vec<ApplicabilityCheck>,
) -> Result<ConservationResult, SilenceReason> {
    let d0_z = lits_to_bigint_matrix(&spec.d0, &CoeffDomain::Z)?;
    let d1_z = lits_to_bigint_matrix(&spec.d1, &CoeffDomain::Z)?;

    let prod = mat_mul(&d1_z, &d0_z, spec.dim0, &BigInt::zero());
    for row in &prod {
        for val in row {
            if !(val % m).is_zero() {
                let reason = SilenceReason::ApplicabilityConditionNotMet {
                    condition: "cochain_complex_mod_m".to_owned(),
                    detail: format!("d^1 * d^0 != 0 mod {m} in finite abelian group conservation"),
                };
                checks.push(ApplicabilityCheck::failed(
                    "cochain_complex_d1_d0_zero",
                    MathClause::AatCh21Thm21Dot17,
                    reason.code(),
                ));
                return Err(reason);
            }
        }
    }
    checks.push(ApplicabilityCheck::passed(
        "cochain_complex_d1_d0_zero",
        MathClause::AatCh21Thm21Dot17,
    ));

    let group_entries = compute_group_entries_full(spec, &d0_z, &d1_z, m)?;
    let scopes = spec
        .scopes
        .iter()
        .zip(group_entries)
        .map(|(scope, g)| ScopeConservationEntry {
            scope_id: scope.id.clone(),
            allowed_edges: scope.edges.clone(),
            frozen_coord_count: g.frozen_coord_count,
            reidentification_reduction_dim: None,
            h1_ambient_dim: None,
            h1_scope_dim: None,
            isomorphism_class_diff_dim: None,
            m_dec_dim: None,
            h0_ambient_dim: None,
            h0_scope_dim: None,
            field_identity_verified: None,
            group_exponent: Some(g.exponent),
            group_c0_quotient_order: Some(g.c0_quotient_order),
            group_h1_ambient_order: Some(g.h1_ambient_order),
            group_h1_scope_order: Some(g.h1_scope_order),
            group_h1_ratio_order: Some(g.h1_ratio_order),
            group_dec_obstruction_order: Some(g.dec_obstruction_order),
            group_frozen_order: Some(g.frozen_order),
            group_identity_verified: Some(g.identity_verified),
        })
        .collect();

    Ok(ConservationResult {
        complex_condition_verified: true,
        scopes,
    })
}

struct GroupCountsWithFrozen {
    frozen_coord_count: usize,
    exponent: String,
    c0_quotient_order: String,
    h1_ambient_order: String,
    h1_scope_order: String,
    h1_ratio_order: String,
    dec_obstruction_order: String,
    frozen_order: String,
    identity_verified: bool,
}

fn compute_group_entries(
    spec: &ConservationSpec,
    d0: &[Vec<BigInt>],
    d1: &[Vec<BigInt>],
    m: &BigInt,
) -> Result<Vec<GroupCounts>, SilenceReason> {
    let items = compute_group_entries_full(spec, d0, d1, m)?;
    Ok(items
        .into_iter()
        .map(|x| GroupCounts {
            exponent: x.exponent,
            c0_quotient_order: x.c0_quotient_order,
            h1_ambient_order: x.h1_ambient_order,
            h1_scope_order: x.h1_scope_order,
            h1_ratio_order: x.h1_ratio_order,
            dec_obstruction_order: x.dec_obstruction_order,
            frozen_order: x.frozen_order,
            identity_verified: x.identity_verified,
        })
        .collect())
}

fn compute_group_entries_full(
    spec: &ConservationSpec,
    d0: &[Vec<BigInt>],
    d1: &[Vec<BigInt>],
    m: &BigInt,
) -> Result<Vec<GroupCountsWithFrozen>, SilenceReason> {
    let im_d0_amb = mod_m_image_order(d0, spec.dim1, spec.dim0, m)?;
    let im_d1_amb = mod_m_image_order(d1, spec.dim2, spec.dim1, m)?;
    let ker_d1_amb = pow_bigint(m, spec.dim1) / &im_d1_amb;
    let h1_amb_order = &ker_d1_amb / &im_d0_amb;

    let edge_coord_map: BTreeMap<&str, &[usize]> = spec
        .edges
        .iter()
        .map(|e| (e.id.as_str(), e.coords.as_slice()))
        .collect();

    let mut out = Vec::with_capacity(spec.scopes.len());
    for scope in &spec.scopes {
        let mut allowed_set: BTreeSet<usize> = spec.always_allowed.iter().copied().collect();
        for eid in &scope.edges {
            if let Some(coords) = edge_coord_map.get(eid.as_str()) {
                allowed_set.extend(coords.iter().copied());
            }
        }
        let allowed_coords: Vec<usize> = allowed_set.iter().copied().collect();
        let frozen_coords: Vec<usize> = (0..spec.dim1)
            .filter(|i| !allowed_set.contains(i))
            .collect();
        let f_cnt = frozen_coords.len();

        let p_frozen_d0: Vec<Vec<BigInt>> = frozen_coords.iter().map(|&r| d0[r].clone()).collect();
        let c0_quot_order = mod_m_image_order(&p_frozen_d0, f_cnt, spec.dim0, m)?;

        let d1_s: Vec<Vec<BigInt>> = d1
            .iter()
            .map(|row| allowed_coords.iter().map(|&c| row[c].clone()).collect())
            .collect();
        let dim1_s = allowed_coords.len();
        let im_d1_s = mod_m_image_order(&d1_s, spec.dim2, dim1_s, m)?;
        let ker_d1_s = pow_bigint(m, dim1_s) / &im_d1_s;

        // C_S^0 = { x in Z^{n0} : P_frozen * d0 * x in m * Z^f } の生成元を求める。
        let cs0_gens = preimage_mod_m_generators(&p_frozen_d0, f_cnt, spec.dim0, m)?;
        let p_allowed_d0: Vec<Vec<BigInt>> =
            allowed_coords.iter().map(|&r| d0[r].clone()).collect();
        let d0_s = if dim1_s == 0 || cs0_gens.is_empty() {
            vec![vec![BigInt::zero(); cs0_gens.len()]; dim1_s]
        } else {
            let mut gen_mat = vec![vec![BigInt::zero(); cs0_gens.len()]; spec.dim0];
            for (c, g) in cs0_gens.iter().enumerate() {
                for (r, val) in g.iter().enumerate() {
                    gen_mat[r][c] = val.clone();
                }
            }
            mat_mul(&p_allowed_d0, &gen_mat, cs0_gens.len(), &BigInt::zero())
        };
        let im_d0_s = mod_m_image_order(&d0_s, dim1_s, cs0_gens.len(), m)?;
        if im_d0_s.is_zero() || im_d1_s.is_zero() {
            return Err(SilenceReason::ApplicabilityConditionNotMet {
                condition: "cochain_complex_d1_d0_zero".to_owned(),
                detail: "scope conservation quotient denominator is zero".to_owned(),
            });
        }
        let h1_scope_order = &ker_d1_s / &im_d0_s;
        if h1_scope_order.is_zero() {
            return Err(SilenceReason::ApplicabilityConditionNotMet {
                condition: "cochain_complex_d1_d0_zero".to_owned(),
                detail: "d^1 * d^0 != 0 leads to zero H^1(C_S) order".to_owned(),
            });
        }
        let h1_ratio_order = &h1_amb_order / &h1_scope_order;
        let dec_obstruction_order = &im_d1_amb / &im_d1_s;
        let frozen_order = pow_bigint(m, f_cnt);
        let prod_lhs = &c0_quot_order * &h1_ratio_order * &dec_obstruction_order;
        let identity_verified = (&h1_amb_order % &h1_scope_order).is_zero()
            && (&im_d1_amb % &im_d1_s).is_zero()
            && prod_lhs == frozen_order;

        out.push(GroupCountsWithFrozen {
            frozen_coord_count: f_cnt,
            exponent: m.to_string(),
            c0_quotient_order: c0_quot_order.to_string(),
            h1_ambient_order: h1_amb_order.to_string(),
            h1_scope_order: h1_scope_order.to_string(),
            h1_ratio_order: h1_ratio_order.to_string(),
            dec_obstruction_order: dec_obstruction_order.to_string(),
            frozen_order: frozen_order.to_string(),
            identity_verified,
        });
    }
    Ok(out)
}

/// `[A | m I_r]` の SNF から $(\mathbb{Z}/m\mathbb{Z})^c \to (\mathbb{Z}/m\mathbb{Z})^r$ の像位数を計算する。
fn mod_m_image_order(
    mat: &[Vec<BigInt>],
    rows: usize,
    cols: usize,
    m: &BigInt,
) -> Result<BigInt, SilenceReason> {
    if rows == 0 {
        return Ok(BigInt::one());
    }
    let total_cols = cols + rows;
    let mut aug = vec![vec![BigInt::zero(); total_cols]; rows];
    for (r, row) in mat.iter().enumerate() {
        for (c, val) in row.iter().enumerate() {
            aug[r][c] = val.clone();
        }
        aug[r][cols + r] = m.clone();
    }
    let snf = SnfFactorizationZ::compute(&aug, total_cols).map_err(map_algebra_silence)?;
    let mut order = BigInt::one();
    for d in &snf.diagonals {
        order *= m / d;
    }
    Ok(order)
}

/// $\{ x \in \mathbb{Z}^{cols} : A x \equiv 0 \pmod m \}$ の $\mathbb{Z}$-生成元列を返す。
fn preimage_mod_m_generators(
    mat: &[Vec<BigInt>],
    rows: usize,
    cols: usize,
    m: &BigInt,
) -> Result<Vec<Vec<BigInt>>, SilenceReason> {
    if cols == 0 {
        return Ok(Vec::new());
    }
    if rows == 0 {
        return Ok((0..cols)
            .map(|i| {
                let mut v = vec![BigInt::zero(); cols];
                v[i] = BigInt::one();
                v
            })
            .collect());
    }
    let total_cols = cols + rows;
    let mut aug = vec![vec![BigInt::zero(); total_cols]; rows];
    for (r, row) in mat.iter().enumerate() {
        for (c, val) in row.iter().enumerate() {
            aug[r][c] = val.clone();
        }
        aug[r][cols + r] = -m;
    }
    let snf = SnfFactorizationZ::compute(&aug, total_cols).map_err(map_algebra_silence)?;
    let mut gens: Vec<Vec<BigInt>> = snf
        .kernel_basis
        .into_iter()
        .map(|k| k[..cols].to_vec())
        .collect();
    for i in 0..cols {
        let mut e = vec![BigInt::zero(); cols];
        e[i] = m.clone();
        gens.push(e);
    }
    Ok(gens)
}

fn pow_bigint(base: &BigInt, exp: usize) -> BigInt {
    let mut acc = BigInt::one();
    for _ in 0..exp {
        acc *= base;
    }
    acc
}

fn convert_mat<C: FieldCoeff>(
    rows: &[Vec<ScalarLit>],
    conv: &impl Fn(&ScalarLit) -> Result<C, SilenceReason>,
) -> Result<Vec<Vec<C>>, SilenceReason> {
    rows.iter().map(|r| r.iter().map(conv).collect()).collect()
}
