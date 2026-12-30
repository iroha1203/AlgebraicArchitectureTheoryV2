//! AAT 第12章 §12.10・付録 §C.9（命題 12.20・定理 12.21・例 12.22・命題 12.23・補題 C.11）
//! 指定将来要求の 1 次持ち上げ障害 $[J_t \tau] \in \operatorname{coker} J_z$・Fitting イデアル滑らかチャート・表示変化診断。

use super::multi_lift::map_algebra_err;
use super::multi_lift_triple::{
    build_jacobian_polys, eval_jacobian_polys, eval_syzygy_dual_dim_from_gens,
    precompute_syzygy_gens,
};
use crate::algebra::MonomialOrder;
use crate::algebra::artin::{AffineSolutionField, rref_field, solve_affine_field};
use crate::algebra::poly::Poly;
use crate::algebra::poly_expr::{AlgebraError, ExprBindings};
use crate::algebra::scalar::RingCoeff;
use crate::algebra::syzygy::{FieldCoeff, ideal_membership_field_with_limits};
use crate::ir::multi_lift::MultiLiftFutureReqSpec;
use crate::ir::provenance::MathClause;
use crate::ir::result::multi_lift::{
    FittingMinorEntry, FutureReqCandidateEntry, FutureReqDetail, ReqLiftResultEntry,
    TheoryComparisonEntry,
};
use crate::ir::result::{ApplicabilityCheck, ReevalCheck, SilenceReason};
use crate::ir::term::ScalarLit;
use crate::limits::ShigureLimits;
use crate::limits::ShigureLimitsExt;

fn binom_capped(n: usize, k: usize, cap: usize) -> Option<usize> {
    if k > n {
        return Some(0);
    }
    let k = k.min(n - k);
    let mut num: u128 = 1;
    for i in 0..k {
        num = num.checked_mul((n - i) as u128)?;
        num /= (i + 1) as u128;
        if num > cap as u128 {
            return None;
        }
    }
    Some(num as usize)
}

fn square_det<C: FieldCoeff>(
    mat: &[Vec<C>],
    zero_c: &C,
    limits: &ShigureLimits,
) -> Result<C, SilenceReason> {
    let n = mat.len();
    if n == 0 {
        return Ok(zero_c.one_like());
    }
    let mut a = mat.to_vec();
    let mut det = zero_c.one_like();
    for col in 0..n {
        crate::control::check_cancelled("future_req_fitting_det").map_err(map_algebra_err)?;
        let Some(piv) = (col..n).find(|&r| !a[r][col].coeff_is_zero()) else {
            return Ok(zero_c.zero_like());
        };
        if piv != col {
            a.swap(col, piv);
            det = det.neg_ref();
        }
        let diag = a[col][col].clone();
        det = det.mul_ref(&diag);
        limits
            .check_coeff(&det, "future_req_fitting_det")
            .map_err(map_algebra_err)?;
        let inv = diag
            .coeff_inv()
            .ok_or_else(|| SilenceReason::FiniteEnumerationOutOfScope {
                detail: "unexpected non-invertible pivot in Fitting minor determinant".to_owned(),
            })?;
        for r in (col + 1)..n {
            if a[r][col].coeff_is_zero() {
                continue;
            }
            let factor = a[r][col].mul_ref(&inv);
            limits
                .check_coeff(&factor, "future_req_fitting_det")
                .map_err(map_algebra_err)?;
            let (head, tail) = a.split_at_mut(r);
            let pivot_row = &head[col];
            for (target, pivot) in tail[0][col..n].iter_mut().zip(&pivot_row[col..n]) {
                let prod = factor.mul_ref(pivot);
                *target = target.sub_ref(&prod);
                limits
                    .check_coeff(target, "future_req_fitting_det")
                    .map_err(map_algebra_err)?;
            }
        }
    }
    Ok(det)
}

fn enumerate_combinations(
    n: usize,
    k: usize,
    start: usize,
    cur: &mut Vec<usize>,
    out: &mut Vec<Vec<usize>>,
) {
    if cur.len() == k {
        out.push(cur.clone());
        return;
    }
    let need = k - cur.len();
    for i in start..=(n - need) {
        cur.push(i);
        enumerate_combinations(n, k, i + 1, cur, out);
        cur.pop();
    }
}

fn verify_dual_lift<C: RingCoeff>(
    polys: &[Poly<C>],
    t0: &[C],
    z0: &[C],
    tau: &[C],
    u: &[C],
    zero_c: &C,
    limits: &ShigureLimits,
) -> Result<bool, SilenceReason> {
    let eval_c: Vec<C> = t0.iter().chain(z0).cloned().collect();
    let eval_e: Vec<C> = tau.iter().chain(u).cloned().collect();
    for f in polys {
        let f0 = f.eval_at(&eval_c).map_err(map_algebra_err)?;
        if !f0.coeff_is_zero() {
            return Ok(false);
        }
        let mut f1 = zero_c.zero_like();
        for (idx, e_val) in eval_e.iter().enumerate() {
            if e_val.coeff_is_zero() {
                continue;
            }
            let dp = f.partial_derivative(idx).map_err(map_algebra_err)?;
            let dval = dp.eval_at(&eval_c).map_err(map_algebra_err)?;
            let prod = dval.mul_ref(e_val);
            f1 = f1.add_ref(&prod);
            limits
                .check_coeff(&f1, "future_req_dual_verify")
                .map_err(map_algebra_err)?;
        }
        if !f1.coeff_is_zero() {
            return Ok(false);
        }
    }
    Ok(true)
}

pub(super) fn solve_future_req<C: FieldCoeff, E, F>(
    spec: &MultiLiftFutureReqSpec,
    zero_c: &C,
    mut expand_poly: E,
    mut convert_lit: F,
    limits: &ShigureLimits,
    checks: &mut Vec<ApplicabilityCheck>,
) -> Result<FutureReqDetail, SilenceReason>
where
    E: FnMut(&crate::ir::term::PolyExpr, &ExprBindings) -> Result<Poly<C>, AlgebraError>,
    F: FnMut(&ScalarLit) -> Result<C, SilenceReason>,
{
    let n_req = spec.req_vars.len();
    let n_int = spec.internal_vars.len();
    let total_vars = n_req + n_int;
    let r = spec.laws.len();

    let mut all_names = spec.req_vars.clone();
    all_names.extend(spec.internal_vars.iter().cloned());
    let (vars, bindings) =
        ExprBindings::from_slices(&all_names, &[], &[]).map_err(map_algebra_err)?;

    let mut polys = Vec::with_capacity(r);
    for l in &spec.laws {
        let p = expand_poly(&l.poly, &bindings).map_err(map_algebra_err)?;
        limits
            .check_poly(&p, "multi_lift_future_law")
            .map_err(map_algebra_err)?;
        polys.push(p);
    }

    let mut req_vecs = Vec::with_capacity(spec.requirements.len());
    for req in &spec.requirements {
        let vec = spec
            .req_vars
            .iter()
            .map(|v| convert_lit(&req.values[v]))
            .collect::<Result<Vec<_>, _>>()?;
        req_vecs.push((req.id.clone(), vec));
    }

    let mut tc_polys = Vec::with_capacity(spec.theory_comparisons.len());
    for tc in &spec.theory_comparisons {
        let mut combined = polys.clone();
        let mut extra = Vec::with_capacity(tc.extra_laws.len());
        for el in &tc.extra_laws {
            let p = expand_poly(&el.poly, &bindings).map_err(map_algebra_err)?;
            limits
                .check_poly(&p, "multi_lift_future_extra_law")
                .map_err(map_algebra_err)?;
            combined.push(p.clone());
            extra.push(p);
        }
        tc_polys.push((tc.name.clone(), extra, combined));
    }

    // Fitting 小行列式組合せ上限を事前検査（n_int >= r の場合）
    let minor_combos = if n_int >= r {
        let Some(cnt) = binom_capped(n_int, r, limits.max_fitting_minors) else {
            let detail = format!(
                "Fitting minor combination count C({n_int}, {r}) exceeds max_fitting_minors ({})",
                limits.max_fitting_minors
            );
            checks.push(ApplicabilityCheck::failed(
                "fitting_minors_bound",
                MathClause::AatCh12Thm12Dot21,
                &detail,
            ));
            return Err(SilenceReason::ResourceLimitExceeded {
                limit_name: "max_fitting_minors".to_owned(),
                limit: limits.max_fitting_minors as u64,
                observed: (limits.max_fitting_minors + 1) as u64,
                detail,
            });
        };
        let mut out = Vec::with_capacity(cnt);
        let mut cur = Vec::with_capacity(r);
        enumerate_combinations(n_int, r, 0, &mut cur, &mut out);
        out
    } else {
        Vec::new()
    };
    checks.push(ApplicabilityCheck::passed(
        "fitting_minors_bound",
        MathClause::AatCh12Thm12Dot21,
    ));

    let j_full_polys = build_jacobian_polys(&polys, total_vars)?;
    let mut old_syz_cache: Option<Vec<Vec<Poly<C>>>> = None;
    let mut tc_cache: Option<Vec<TcPrecomp<C>>> = None;

    let mut candidate_entries = Vec::with_capacity(spec.candidates.len());
    let mut all_verified = true;

    for cand in &spec.candidates {
        crate::control::check_cancelled("multi_lift_future_cand").map_err(map_algebra_err)?;
        let full_pt = all_names
            .iter()
            .map(|v| convert_lit(&cand.values[v]))
            .collect::<Result<Vec<_>, _>>()?;
        let t0 = full_pt[..n_req].to_vec();
        let z0 = full_pt[n_req..].to_vec();

        let mut base_residuals = Vec::with_capacity(r);
        let mut base_point_valid = true;
        for f in &polys {
            let val = f.eval_at(&full_pt).map_err(map_algebra_err)?;
            if !val.coeff_is_zero() {
                base_point_valid = false;
            }
            base_residuals.push(val.to_string());
        }

        let j_full = eval_jacobian_polys(&j_full_polys, &full_pt, total_vars)?;
        let j_t: Vec<Vec<C>> = j_full.iter().map(|row| row[..n_req].to_vec()).collect();
        let j_z: Vec<Vec<C>> = j_full.iter().map(|row| row[n_req..].to_vec()).collect();

        let zero_r = vec![zero_c.zero_like(); r];
        let ker_sol = solve_affine_field(&j_z, &zero_r, n_int, zero_c).map_err(map_algebra_err)?;
        let ker_jz_basis = match ker_sol {
            AffineSolutionField::Consistent {
                kernel_basis,
                verified,
                ..
            } => {
                if !verified {
                    all_verified = false;
                }
                kernel_basis
            }
            AffineSolutionField::Inconsistent { .. } => {
                all_verified = false;
                Vec::new()
            }
        };
        let torsor_dim = ker_jz_basis.len();
        let rank_jz = n_int - torsor_dim;
        let coker_jz_dim = r.saturating_sub(rank_jz);

        let (coker_basis_raw, movable_image_basis_raw, liftable_req_dir_basis_raw) =
            compute_coker_and_liftable_dirs(
                &CokerDirInput {
                    j_t: &j_t,
                    j_z: &j_z,
                    r,
                    n_req,
                    n_int,
                    rank_jz,
                    coker_jz_dim,
                    zero_c,
                    limits,
                },
                &mut all_verified,
            )?;

        let requirement_lifts = if base_point_valid {
            evaluate_requirement_lifts(
                &ReqLiftEvalInput {
                    polys: &polys,
                    j_t: &j_t,
                    j_z: &j_z,
                    t0: &t0,
                    z0: &z0,
                    req_vecs: &req_vecs,
                    r,
                    n_int,
                    zero_c,
                    limits,
                },
                &mut all_verified,
            )?
        } else {
            Vec::new()
        };

        // Fitting イデアル Fitt_s(Omega_{A_0/B}) の r x r 小行列式検査（Theorem 12.21 & Lem C.11）
        let relative_dim_s = n_int.saturating_sub(r);
        let mut nonzero_minors = Vec::new();
        for cols in &minor_combos {
            let sub_mat: Vec<Vec<C>> = (0..r)
                .map(|row_i| cols.iter().map(|&c_j| j_z[row_i][c_j].clone()).collect())
                .collect();
            let det = square_det(&sub_mat, zero_c, limits)?;
            if !det.coeff_is_zero() {
                let pivot_vars = cols
                    .iter()
                    .map(|&idx| spec.internal_vars[idx].clone())
                    .collect();
                let free_vars = (0..n_int)
                    .filter(|idx| !cols.contains(idx))
                    .map(|idx| spec.internal_vars[idx].clone())
                    .collect();
                nonzero_minors.push(FittingMinorEntry {
                    eq_indices: (0..r).collect(),
                    pivot_vars,
                    free_vars,
                    determinant: det.to_string(),
                });
            }
        }
        let smooth_chart_exists = base_point_valid && !nonzero_minors.is_empty();

        // theory_comparison (命題 12.23)
        let theory_comparisons = if !tc_polys.is_empty() && base_point_valid {
            evaluate_theory_comparisons_at_point(
                &TheoryCmpEvalInput {
                    polys: &polys,
                    vars: &vars,
                    tc_polys: &tc_polys,
                    j_full: &j_full,
                    full_pt: &full_pt,
                    zero_r: &zero_r,
                    total_vars,
                    zero_c,
                    limits,
                },
                &mut old_syz_cache,
                &mut tc_cache,
            )?
        } else {
            Vec::new()
        };

        let fmt_mat = |m: &[Vec<C>]| -> Vec<Vec<String>> {
            m.iter()
                .map(|row| row.iter().map(ToString::to_string).collect())
                .collect()
        };
        candidate_entries.push(FutureReqCandidateEntry {
            id: cand.id.clone(),
            base_point_valid,
            base_point_residuals: base_residuals,
            rank_jz,
            torsor_dim,
            coker_jz_dim,
            ker_jz_basis: fmt_mat(&ker_jz_basis),
            coker_basis: fmt_mat(&coker_basis_raw),
            movable_image_basis: fmt_mat(&movable_image_basis_raw),
            liftable_req_dir_basis: fmt_mat(&liftable_req_dir_basis_raw),
            j_t: fmt_mat(&j_t),
            j_z: fmt_mat(&j_z),
            requirement_lifts,
            relative_dim_s,
            total_minors_checked: minor_combos.len(),
            smooth_chart_exists,
            nonzero_minors,
            theory_comparisons,
        });
    }

    let is_linear = polys.iter().all(Poly::is_affine);
    Ok(FutureReqDetail {
        req_vars: spec.req_vars.clone(),
        internal_vars: spec.internal_vars.clone(),
        is_linear,
        base_ring_contrast: spec.base_ring_contrast.clone(),
        smooth_chart_applicability_note: "an invertible r x r Jacobian minor implies smooth liftability only on charts with independent free variables over the base ring; Fitting ideal invertibility alone (e.g., B=Z -> A=Fp) must not be conflated with general smoothness.".to_owned(),
        candidates: candidate_entries,
        reevaluation: ReevalCheck {
            checked: true,
            matched: all_verified,
            detail: format!(
                "checked {} candidate(s) with Jacobian lift, Fitting minors, and theory comparison reevaluation",
                spec.candidates.len()
            ),
        },
    })
}

struct TcPrecomp<C: RingCoeff> {
    name: String,
    new_polys: Vec<Poly<C>>,
    new_jac: Vec<Vec<Poly<C>>>,
    new_syz: Vec<Vec<Poly<C>>>,
    ideals_globally_equal: bool,
}

struct CokerDirInput<'a, C: FieldCoeff> {
    j_t: &'a [Vec<C>],
    j_z: &'a [Vec<C>],
    r: usize,
    n_req: usize,
    n_int: usize,
    rank_jz: usize,
    coker_jz_dim: usize,
    zero_c: &'a C,
    limits: &'a ShigureLimits,
}

type CokerDirs<C> = (Vec<Vec<C>>, Vec<Vec<C>>, Vec<Vec<C>>);

fn compute_coker_and_liftable_dirs<C: FieldCoeff>(
    inp: &CokerDirInput<'_, C>,
    all_verified: &mut bool,
) -> Result<CokerDirs<C>, SilenceReason> {
    let CokerDirInput {
        j_t,
        j_z,
        r,
        n_req,
        n_int,
        rank_jz,
        coker_jz_dim,
        zero_c,
        limits,
    } = *inp;
    // 命題 4.9: 可動方向の像 im(J_z)、余核基底 ker(J_z^T)、および持ち上げ可能要求方向空間 ker(W_coker * J_t)
    let mut j_z_t: Vec<Vec<C>> = vec![vec![zero_c.zero_like(); r]; n_int];
    for (ri, row) in j_z.iter().enumerate() {
        for (ci, val) in row.iter().enumerate() {
            j_z_t[ci][ri] = val.clone();
        }
    }
    let zero_n_int = vec![zero_c.zero_like(); n_int];
    let coker_basis_raw: Vec<Vec<C>> = if r == 0 {
        Vec::new()
    } else {
        match solve_affine_field(&j_z_t, &zero_n_int, r, zero_c).map_err(map_algebra_err)? {
            AffineSolutionField::Consistent {
                kernel_basis,
                verified,
                ..
            } => {
                if !verified {
                    *all_verified = false;
                }
                kernel_basis
            }
            AffineSolutionField::Inconsistent { .. } => {
                *all_verified = false;
                Vec::new()
            }
        }
    };
    let movable_image_basis_raw: Vec<Vec<C>> = if r == 0 || n_int == 0 {
        Vec::new()
    } else {
        let (u_t, _, piv_t) = crate::algebra::ariadne::rref_with_row_ops(&j_z_t, r, zero_c, limits)
            .map_err(map_algebra_err)?;
        u_t.into_iter().take(piv_t.len()).collect()
    };
    // 独立検算: coker_basis ⊥ movable_image_basis かつ次元一致
    if coker_basis_raw.len() != coker_jz_dim || movable_image_basis_raw.len() != rank_jz {
        *all_verified = false;
    }
    for cb in &coker_basis_raw {
        for imb in &movable_image_basis_raw {
            let mut dot = zero_c.zero_like();
            for (a, b) in cb.iter().zip(imb) {
                dot = dot.add_ref(&a.mul_ref(b));
            }
            if !dot.coeff_is_zero() {
                *all_verified = false;
            }
        }
    }
    let liftable_req_dir_basis_raw: Vec<Vec<C>> = if n_req == 0 {
        Vec::new()
    } else if coker_basis_raw.is_empty() {
        let one_c = zero_c.one_like();
        (0..n_req)
            .map(|idx| {
                let mut e = vec![zero_c.zero_like(); n_req];
                e[idx] = one_c.clone();
                e
            })
            .collect()
    } else {
        let mut m_obs: Vec<Vec<C>> = Vec::with_capacity(coker_basis_raw.len());
        for cb in &coker_basis_raw {
            let mut row = vec![zero_c.zero_like(); n_req];
            for (ri, cb_i) in cb.iter().enumerate() {
                if cb_i.coeff_is_zero() {
                    continue;
                }
                for (qi, jt_iq) in j_t[ri].iter().enumerate() {
                    if !jt_iq.coeff_is_zero() {
                        row[qi] = row[qi].add_ref(&cb_i.mul_ref(jt_iq));
                    }
                }
            }
            m_obs.push(row);
        }
        let zero_coker = vec![zero_c.zero_like(); m_obs.len()];
        match solve_affine_field(&m_obs, &zero_coker, n_req, zero_c).map_err(map_algebra_err)? {
            AffineSolutionField::Consistent {
                kernel_basis,
                verified,
                ..
            } => {
                if !verified {
                    *all_verified = false;
                }
                kernel_basis
            }
            AffineSolutionField::Inconsistent { .. } => {
                *all_verified = false;
                Vec::new()
            }
        }
    };
    Ok((
        coker_basis_raw,
        movable_image_basis_raw,
        liftable_req_dir_basis_raw,
    ))
}

struct ReqLiftEvalInput<'a, C: FieldCoeff> {
    polys: &'a [Poly<C>],
    j_t: &'a [Vec<C>],
    j_z: &'a [Vec<C>],
    t0: &'a [C],
    z0: &'a [C],
    req_vecs: &'a [(String, Vec<C>)],
    r: usize,
    n_int: usize,
    zero_c: &'a C,
    limits: &'a ShigureLimits,
}

fn evaluate_requirement_lifts<C: FieldCoeff>(
    inp: &ReqLiftEvalInput<'_, C>,
    all_verified: &mut bool,
) -> Result<Vec<ReqLiftResultEntry>, SilenceReason> {
    let ReqLiftEvalInput {
        polys,
        j_t,
        j_z,
        t0,
        z0,
        req_vecs,
        r,
        n_int,
        zero_c,
        limits,
    } = *inp;
    let mut requirement_lifts = Vec::with_capacity(req_vecs.len());
    for (req_id, tau) in req_vecs {
        let mut jt_tau = Vec::with_capacity(r);
        let mut neg_jt_tau = Vec::with_capacity(r);
        for row in j_t {
            let mut acc = zero_c.zero_like();
            for (a_ij, tau_j) in row.iter().zip(tau) {
                acc = acc.add_ref(&a_ij.mul_ref(tau_j));
            }
            neg_jt_tau.push(acc.neg_ref());
            jt_tau.push(acc);
        }
        let jt_tau_vector: Vec<String> = jt_tau.iter().map(ToString::to_string).collect();
        let lift_sol =
            solve_affine_field(j_z, &neg_jt_tau, n_int, zero_c).map_err(map_algebra_err)?;
        match lift_sol {
            AffineSolutionField::Consistent {
                particular,
                verified,
                ..
            } => {
                let dual_ok = if r == 0 {
                    verified
                } else {
                    verified && verify_dual_lift(polys, t0, z0, tau, &particular, zero_c, limits)?
                };
                if !dual_ok {
                    *all_verified = false;
                }
                requirement_lifts.push(ReqLiftResultEntry {
                    req_id: req_id.clone(),
                    jt_tau_vector,
                    liftable: true,
                    solution_u: Some(particular.iter().map(ToString::to_string).collect()),
                    cokernel_certificate: None,
                    verified: dual_ok,
                });
            }
            AffineSolutionField::Inconsistent {
                certificate,
                verified,
            } => {
                if !verified {
                    *all_verified = false;
                }
                requirement_lifts.push(ReqLiftResultEntry {
                    req_id: req_id.clone(),
                    jt_tau_vector,
                    liftable: false,
                    solution_u: None,
                    cokernel_certificate: Some(
                        certificate.iter().map(ToString::to_string).collect(),
                    ),
                    verified,
                });
            }
        }
    }
    Ok(requirement_lifts)
}

type TcPolyEntry<C> = (String, Vec<Poly<C>>, Vec<Poly<C>>);

struct TheoryCmpEvalInput<'a, C: FieldCoeff> {
    polys: &'a [Poly<C>],
    vars: &'a crate::algebra::VarOrder,
    tc_polys: &'a [TcPolyEntry<C>],
    j_full: &'a [Vec<C>],
    full_pt: &'a [C],
    zero_r: &'a [C],
    total_vars: usize,
    zero_c: &'a C,
    limits: &'a ShigureLimits,
}

fn evaluate_theory_comparisons_at_point<C: FieldCoeff>(
    inp: &TheoryCmpEvalInput<'_, C>,
    old_syz_cache: &mut Option<Vec<Vec<Poly<C>>>>,
    tc_cache: &mut Option<Vec<TcPrecomp<C>>>,
) -> Result<Vec<TheoryComparisonEntry>, SilenceReason> {
    let TheoryCmpEvalInput {
        polys,
        vars,
        tc_polys,
        j_full,
        full_pt,
        zero_r,
        total_vars,
        zero_c,
        limits,
    } = *inp;
    if old_syz_cache.is_none() {
        *old_syz_cache = Some(precompute_syzygy_gens(polys, vars, limits)?);
    }
    if tc_cache.is_none() {
        let mut items = Vec::with_capacity(tc_polys.len());
        for (tc_name, extra_polys, new_polys) in tc_polys {
            let new_jac = build_jacobian_polys(new_polys, total_vars)?;
            let new_syz = precompute_syzygy_gens(new_polys, vars, limits)?;
            let mut ideals_globally_equal = true;
            for ep in extra_polys {
                if polys.is_empty() {
                    if !ep.is_zero() {
                        ideals_globally_equal = false;
                        break;
                    }
                } else if ideal_membership_field_with_limits(
                    ep,
                    polys,
                    vars,
                    MonomialOrder::Grevlex,
                    limits,
                )
                .map_err(map_algebra_err)?
                .is_none()
                {
                    ideals_globally_equal = false;
                    break;
                }
            }
            items.push(TcPrecomp {
                name: tc_name.clone(),
                new_polys: new_polys.clone(),
                new_jac,
                new_syz,
                ideals_globally_equal,
            });
        }
        *tc_cache = Some(items);
    }
    let old_syz = old_syz_cache.as_deref().unwrap_or(&[]);
    let tc_items = tc_cache.as_deref().unwrap_or(&[]);
    let e_old_dim = eval_syzygy_dual_dim_from_gens(polys, old_syz, full_pt, zero_c)?;
    let rref_old = rref_field(j_full, total_vars, zero_c).map_err(map_algebra_err)?;
    let old_tangent_sol =
        solve_affine_field(j_full, zero_r, total_vars, zero_c).map_err(map_algebra_err)?;
    let old_t_basis = match old_tangent_sol {
        AffineSolutionField::Consistent { kernel_basis, .. } => kernel_basis,
        AffineSolutionField::Inconsistent { .. } => Vec::new(),
    };
    let old_tangent_dim = old_t_basis.len();
    let old_obstruction_dim = e_old_dim.saturating_sub(rref_old.rank);

    let mut theory_comparisons = Vec::with_capacity(tc_polys.len());
    for tc in tc_items {
        let new_valid = tc
            .new_polys
            .iter()
            .all(|p| p.eval_at(full_pt).is_ok_and(|v| v.coeff_is_zero()));
        let r_new = tc.new_polys.len();
        let zero_r_new = vec![zero_c.zero_like(); r_new];
        let e_new_dim =
            eval_syzygy_dual_dim_from_gens(&tc.new_polys, &tc.new_syz, full_pt, zero_c)?;
        let j_new = eval_jacobian_polys(&tc.new_jac, full_pt, total_vars)?;
        let rref_new = rref_field(&j_new, total_vars, zero_c).map_err(map_algebra_err)?;
        let new_tangent_sol =
            solve_affine_field(&j_new, &zero_r_new, total_vars, zero_c).map_err(map_algebra_err)?;
        let new_t_basis = match new_tangent_sol {
            AffineSolutionField::Consistent { kernel_basis, .. } => kernel_basis,
            AffineSolutionField::Inconsistent { .. } => Vec::new(),
        };
        let new_tangent_dim = new_t_basis.len();
        let new_obstruction_dim = e_new_dim.saturating_sub(rref_new.rank);

        // T_old の基底ベクトルのうち T_new の span に入らない補空間基底を抽出
        let mut lost_tangent_directions = Vec::new();
        let mut cur_span: Vec<Vec<C>> = new_t_basis.clone();
        let mut cur_rank = rref_field(&cur_span, total_vars, zero_c)
            .map_err(map_algebra_err)?
            .rank;
        for tv in &old_t_basis {
            if !new_valid {
                lost_tangent_directions.push(tv.iter().map(ToString::to_string).collect());
                continue;
            }
            let mut test = cur_span.clone();
            test.push(tv.clone());
            let next_rank = rref_field(&test, total_vars, zero_c)
                .map_err(map_algebra_err)?
                .rank;
            if next_rank > cur_rank {
                cur_span = test;
                cur_rank = next_rank;
            }
        }
        if new_valid {
            // T_old から追加されて rank を増やした分だけ lost_tangent_directions へ収集
            for tv in &cur_span[new_t_basis.len()..] {
                lost_tangent_directions.push(tv.iter().map(ToString::to_string).collect());
            }
        }

        let tangent_map_surjective = new_valid && old_tangent_dim == new_tangent_dim;
        let first_order_invariants_match =
            tangent_map_surjective && old_obstruction_dim == new_obstruction_dim;
        let ideals_globally_equal = tc.ideals_globally_equal;
        // 命題 12.23 は必要条件のみを与えるため、大域イデアル一致時のみ Some(true)、
        // 1次不変量不一致時のみ Some(false)、1次一致だが大域イデアル不一致時は None とする。
        let presentation_equivalent = if new_valid && ideals_globally_equal {
            Some(true)
        } else if !new_valid || !first_order_invariants_match {
            Some(false)
        } else {
            None
        };
        theory_comparisons.push(TheoryComparisonEntry {
            name: tc.name.clone(),
            old_tangent_dim,
            new_tangent_dim,
            tangent_map_surjective,
            lost_tangent_directions,
            old_obstruction_dim,
            new_obstruction_dim,
            first_order_invariants_match,
            ideals_globally_equal,
            presentation_equivalent,
        });
    }
    Ok(theory_comparisons)
}
