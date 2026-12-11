//! AAT 第12章 §12.8（設定 12.15・定理 12.16・例 12.17）
//! 2 変更混合障害 $\overline{B}(v_i, v_j)$ と三重持ち上げ障害 $\mathfrak{o}_3(v_1, v_2, v_3) = [r_w] + U_v$。
//! 標数 2・3 を含め $2$・$6$ による除算を一切使わず単項式展開（$R_2, R_3, k[\epsilon]/(\epsilon^3)$）のみで厳密計算する。

use super::multi_lift::map_algebra_err;
use crate::algebra::MonomialOrder;
use crate::algebra::artin::{AffineSolutionField, rref_field, solve_affine_field};
use crate::algebra::poly::{Poly, VarOrder};
use crate::algebra::poly_expr::{AlgebraError, ExprBindings};
use crate::algebra::scalar::RingCoeff;
use crate::algebra::syzygy::{FieldCoeff, compute_syzygies_field_with_limits, jacobian_polys};
use crate::ir::multi_lift::MultiLiftTripleSpec;
use crate::ir::provenance::MathClause;
use crate::ir::result::multi_lift::{
    PairLiftEntry, SingleParamOrder2Entry, TripleLiftDetail, TripleLiftEntry,
};
use crate::ir::result::{ApplicabilityCheck, ReevalCheck, SilenceReason};
use crate::ir::term::ScalarLit;
use crate::limits::ShigureLimits;
use crate::limits::ShigureLimitsExt;

#[derive(Clone, Debug)]
struct BoolCubeElem<C: RingCoeff, const K: usize>(Vec<C>);

impl<C: RingCoeff, const K: usize> BoolCubeElem<C, K> {
    fn size() -> usize {
        1usize << K
    }

    fn zero(zero_c: &C) -> Self {
        Self(vec![zero_c.zero_like(); Self::size()])
    }

    fn const_val(c: C) -> Self {
        let mut v = vec![c.zero_like(); Self::size()];
        v[0] = c;
        Self(v)
    }

    fn add(&self, rhs: &Self, limits: &ShigureLimits) -> Result<Self, SilenceReason> {
        let mut out = Vec::with_capacity(Self::size());
        for (a, b) in self.0.iter().zip(&rhs.0) {
            let s = a.add_ref(b);
            limits
                .check_coeff(&s, "bool_cube_add")
                .map_err(map_algebra_err)?;
            out.push(s);
        }
        Ok(Self(out))
    }

    fn mul(&self, rhs: &Self, limits: &ShigureLimits) -> Result<Self, SilenceReason> {
        let sz = Self::size();
        let mut out = vec![self.0[0].zero_like(); sz];
        for (m1, a) in self.0.iter().enumerate() {
            if a.coeff_is_zero() {
                continue;
            }
            for (m2, b) in rhs.0.iter().enumerate() {
                if (m1 & m2) != 0 || b.coeff_is_zero() {
                    continue;
                }
                let prod = a.mul_ref(b);
                let idx = m1 | m2;
                out[idx] = out[idx].add_ref(&prod);
                limits
                    .check_coeff(&out[idx], "bool_cube_mul")
                    .map_err(map_algebra_err)?;
            }
        }
        Ok(Self(out))
    }

    fn pow(&self, exp: u32, zero_c: &C, limits: &ShigureLimits) -> Result<Self, SilenceReason> {
        let mut res = Self::const_val(zero_c.one_like());
        let mut base = self.clone();
        let mut e = exp;
        while e > 0 {
            if e & 1 == 1 {
                res = res.mul(&base, limits)?;
            }
            e >>= 1;
            if e > 0 {
                base = base.mul(&base, limits)?;
            }
        }
        Ok(res)
    }

    fn eval_poly(
        poly: &Poly<C>,
        coords: &[Self],
        zero_c: &C,
        limits: &ShigureLimits,
    ) -> Result<Self, SilenceReason> {
        let mut acc = Self::zero(zero_c);
        for (mono, coeff) in poly.terms() {
            let mut term = Self::const_val(coeff.clone());
            for (idx, &e) in mono.exps().iter().enumerate() {
                if e > 0 {
                    let p = coords[idx].pow(e, zero_c, limits)?;
                    term = term.mul(&p, limits)?;
                }
            }
            acc = acc.add(&term, limits)?;
        }
        Ok(acc)
    }
}

fn eval_trunc3<C: RingCoeff>(
    poly: &Poly<C>,
    a: &[C],
    v: &[C],
    w: &[C],
    zero_c: &C,
    limits: &ShigureLimits,
) -> Result<[C; 3], SilenceReason> {
    let mul3 = |x: &[C; 3], y: &[C; 3]| -> Result<[C; 3], SilenceReason> {
        let mut out = [zero_c.zero_like(), zero_c.zero_like(), zero_c.zero_like()];
        for i in 0..3 {
            for j in 0..(3 - i) {
                let p = x[i].mul_ref(&y[j]);
                out[i + j] = out[i + j].add_ref(&p);
                limits
                    .check_coeff(&out[i + j], "trunc3_mul")
                    .map_err(map_algebra_err)?;
            }
        }
        Ok(out)
    };
    let pow3 = |base_in: &[C; 3], mut e: u32| -> Result<[C; 3], SilenceReason> {
        let mut res = [zero_c.one_like(), zero_c.zero_like(), zero_c.zero_like()];
        let mut b = base_in.clone();
        while e > 0 {
            if e & 1 == 1 {
                res = mul3(&res, &b)?;
            }
            e >>= 1;
            if e > 0 {
                b = mul3(&b, &b)?;
            }
        }
        Ok(res)
    };
    let coords: Vec<[C; 3]> = a
        .iter()
        .zip(v)
        .zip(w)
        .map(|((ai, vi), wi)| [ai.clone(), vi.clone(), wi.clone()])
        .collect();
    let mut acc = [zero_c.zero_like(), zero_c.zero_like(), zero_c.zero_like()];
    for (mono, coeff) in poly.terms() {
        let mut term = [coeff.clone(), zero_c.zero_like(), zero_c.zero_like()];
        for (idx, &e) in mono.exps().iter().enumerate() {
            if e > 0 {
                let p = pow3(&coords[idx], e)?;
                term = mul3(&term, &p)?;
            }
        }
        for i in 0..3 {
            acc[i] = acc[i].add_ref(&term[i]);
            limits
                .check_coeff(&acc[i], "trunc3_add")
                .map_err(map_algebra_err)?;
        }
    }
    Ok(acc)
}

fn eval_bilinear_b<C: RingCoeff>(
    polys: &[Poly<C>],
    a: &[C],
    v: &[C],
    w: &[C],
    zero_c: &C,
    limits: &ShigureLimits,
) -> Result<Vec<C>, SilenceReason> {
    let coords: Vec<BoolCubeElem<C, 2>> = a
        .iter()
        .zip(v)
        .zip(w)
        .map(|((ai, vi), wi)| {
            BoolCubeElem(vec![ai.clone(), vi.clone(), wi.clone(), zero_c.zero_like()])
        })
        .collect();
    let mut out = Vec::with_capacity(polys.len());
    for f in polys {
        let ev = BoolCubeElem::<C, 2>::eval_poly(f, &coords, zero_c, limits)?;
        out.push(ev.0[3].clone());
    }
    Ok(out)
}

fn eval_trilinear_c<C: RingCoeff>(
    polys: &[Poly<C>],
    a: &[C],
    v1: &[C],
    v2: &[C],
    v3: &[C],
    zero_c: &C,
    limits: &ShigureLimits,
) -> Result<Vec<C>, SilenceReason> {
    let coords: Vec<BoolCubeElem<C, 3>> = (0..a.len())
        .map(|i| {
            BoolCubeElem(vec![
                a[i].clone(),
                v1[i].clone(),
                v2[i].clone(),
                zero_c.zero_like(),
                v3[i].clone(),
                zero_c.zero_like(),
                zero_c.zero_like(),
                zero_c.zero_like(),
            ])
        })
        .collect();
    let mut out = Vec::with_capacity(polys.len());
    for f in polys {
        let ev = BoolCubeElem::<C, 3>::eval_poly(f, &coords, zero_c, limits)?;
        out.push(ev.0[7].clone());
    }
    Ok(out)
}

pub(super) fn precompute_syzygy_gens<C: FieldCoeff>(
    polys: &[Poly<C>],
    vars: &VarOrder,
    limits: &ShigureLimits,
) -> Result<Vec<Vec<Poly<C>>>, SilenceReason> {
    if polys.is_empty() {
        return Ok(Vec::new());
    }
    let syz =
        compute_syzygies_field_with_limits(polys, vars.clone(), MonomialOrder::Grevlex, limits)
            .map_err(map_algebra_err)?;
    if !syz.verified {
        return Err(SilenceReason::FiniteEnumerationOutOfScope {
            detail: "syzygy verification failed while computing E = Hom(I/I^2, k)".to_owned(),
        });
    }
    Ok(syz.generators)
}

pub(super) fn eval_syzygy_dual_dim_from_gens<C: FieldCoeff>(
    polys: &[Poly<C>],
    syz_gens: &[Vec<Poly<C>>],
    a: &[C],
    zero_c: &C,
) -> Result<usize, SilenceReason> {
    let r = polys.len();
    if r == 0 {
        return Ok(0);
    }
    let mut rows: Vec<Vec<C>> = Vec::with_capacity(syz_gens.len() + r);
    for (i, f) in polys.iter().enumerate() {
        if f.is_zero() {
            let mut row = vec![zero_c.zero_like(); r];
            row[i] = zero_c.one_like();
            rows.push(row);
        }
    }
    for syz_gen in syz_gens {
        let mut row = Vec::with_capacity(r);
        for s_i in syz_gen {
            row.push(s_i.eval_at(a).map_err(map_algebra_err)?);
        }
        rows.push(row);
    }
    let rref = rref_field(&rows, r, zero_c).map_err(map_algebra_err)?;
    Ok(r - rref.rank)
}

pub(super) fn eval_syzygy_dual_dim<C: FieldCoeff>(
    polys: &[Poly<C>],
    a: &[C],
    vars: &VarOrder,
    zero_c: &C,
    limits: &ShigureLimits,
) -> Result<usize, SilenceReason> {
    let gens = precompute_syzygy_gens(polys, vars, limits)?;
    eval_syzygy_dual_dim_from_gens(polys, &gens, a, zero_c)
}

pub(super) fn build_jacobian_polys<C: RingCoeff>(
    polys: &[Poly<C>],
    num_vars: usize,
) -> Result<Vec<Vec<Poly<C>>>, SilenceReason> {
    jacobian_polys(polys, num_vars).map_err(map_algebra_err)
}

pub(super) fn eval_jacobian_polys<C: RingCoeff>(
    j_polys: &[Vec<Poly<C>>],
    a: &[C],
    num_vars: usize,
) -> Result<Vec<Vec<C>>, SilenceReason> {
    let mut mat = Vec::with_capacity(j_polys.len());
    for row in j_polys {
        let mut vals = Vec::with_capacity(num_vars);
        for entry in row {
            vals.push(entry.eval_at(a).map_err(map_algebra_err)?);
        }
        mat.push(vals);
    }
    Ok(mat)
}

pub(super) fn eval_jacobian_at<C: RingCoeff>(
    polys: &[Poly<C>],
    a: &[C],
    num_vars: usize,
) -> Result<Vec<Vec<C>>, SilenceReason> {
    let j_polys = build_jacobian_polys(polys, num_vars)?;
    eval_jacobian_polys(&j_polys, a, num_vars)
}

fn mat_vec_mul<C: RingCoeff>(mat: &[Vec<C>], vec: &[C], zero_c: &C) -> Vec<C> {
    mat.iter()
        .map(|row| {
            let mut acc = zero_c.zero_like();
            for (a, x) in row.iter().zip(vec) {
                acc = acc.add_ref(&a.mul_ref(x));
            }
            acc
        })
        .collect()
}

fn fmt_vec<C: RingCoeff>(v: &[C]) -> Vec<String> {
    v.iter().map(ToString::to_string).collect()
}

pub(super) fn solve_triple_lift<C: FieldCoeff, E, F>(
    spec: &MultiLiftTripleSpec,
    zero_c: &C,
    mut expand_poly: E,
    mut convert_lit: F,
    limits: &ShigureLimits,
    checks: &mut Vec<ApplicabilityCheck>,
) -> Result<TripleLiftDetail, SilenceReason>
where
    E: FnMut(&crate::ir::term::PolyExpr, &ExprBindings) -> Result<Poly<C>, AlgebraError>,
    F: FnMut(&ScalarLit) -> Result<C, SilenceReason>,
{
    let n = spec.vars.len();
    let r = spec.laws.len();
    let (vars, bindings) =
        ExprBindings::from_slices(&spec.vars, &[], &[]).map_err(map_algebra_err)?;
    let mut polys = Vec::with_capacity(r);
    for l in &spec.laws {
        let p = expand_poly(&l.poly, &bindings).map_err(map_algebra_err)?;
        limits
            .check_poly(&p, "multi_lift_triple_law")
            .map_err(map_algebra_err)?;
        polys.push(p);
    }

    let a: Vec<C> = spec
        .vars
        .iter()
        .map(|v| convert_lit(&spec.base_point[v]))
        .collect::<Result<Vec<_>, _>>()?;
    let mut dirs: Vec<(String, Vec<C>)> = Vec::with_capacity(spec.directions.len());
    for d in &spec.directions {
        let vec = spec
            .vars
            .iter()
            .map(|v| convert_lit(&d.values[v]))
            .collect::<Result<Vec<_>, _>>()?;
        dirs.push((d.id.clone(), vec));
    }

    let mut base_residuals = Vec::with_capacity(r);
    let mut base_point_valid = true;
    for p in &polys {
        let val = p.eval_at(&a).map_err(map_algebra_err)?;
        if !val.coeff_is_zero() {
            base_point_valid = false;
        }
        base_residuals.push(val.to_string());
    }

    let cotangent_dual_dim = eval_syzygy_dual_dim(&polys, &a, &vars, zero_c, limits)?;
    let j_mat = eval_jacobian_at(&polys, &a, n)?;
    let rref_j = rref_field(&j_mat, n, zero_c).map_err(map_algebra_err)?;
    let rank_j = rref_j.rank;
    let zero_r = vec![zero_c.zero_like(); r];
    let tangent_sol = solve_affine_field(&j_mat, &zero_r, n, zero_c).map_err(map_algebra_err)?;
    let tangent_basis = match tangent_sol {
        AffineSolutionField::Consistent {
            kernel_basis,
            verified,
            ..
        } if verified => kernel_basis,
        _ => {
            return Err(SilenceReason::FiniteEnumerationOutOfScope {
                detail: "failed to compute verified tangent space ker(J)".to_owned(),
            });
        }
    };
    let tangent_dim = tangent_basis.len();
    let obstruction_space_dim = cotangent_dual_dim.saturating_sub(rank_j);

    let mut non_tangent_directions = Vec::new();
    for (did, v) in &dirs {
        let jv = mat_vec_mul(&j_mat, v, zero_c);
        if jv.iter().any(|c| !c.coeff_is_zero()) {
            non_tangent_directions.push(did.clone());
        }
    }
    let all_directions_tangent = non_tangent_directions.is_empty();

    if !base_point_valid || !all_directions_tangent {
        checks.push(ApplicabilityCheck::failed(
            "triple_lift_base_point_and_tangents",
            MathClause::AatCh12Set12Dot15,
            format!(
                "base_point_valid={base_point_valid}, non_tangent_directions={}",
                non_tangent_directions.join(",")
            ),
        ));
        return Ok(TripleLiftDetail {
            base_point_valid,
            base_point_residuals: base_residuals,
            tangent_dim,
            cotangent_dual_dim,
            obstruction_space_dim,
            all_directions_tangent,
            non_tangent_directions,
            single_param_order2: Vec::new(),
            pair_results: Vec::new(),
            triple_results: Vec::new(),
            reevaluation: ReevalCheck {
                checked: true,
                matched: true,
                detail: "base point or tangent preconditions explicitly refuted".to_owned(),
            },
        });
    }
    checks.push(ApplicabilityCheck::passed(
        "triple_lift_base_point_and_tangents",
        MathClause::AatCh12Set12Dot15,
    ));

    // 単一方向 2 次判定 (標数 2 での x^2 = 0 等との対照)
    let mut single_param_order2 = Vec::with_capacity(dirs.len());
    let zero_n = vec![zero_c.zero_like(); n];
    for (did, v) in &dirs {
        let mut q_vec = Vec::with_capacity(r);
        let mut neg_q = Vec::with_capacity(r);
        for f in &polys {
            let t = eval_trunc3(f, &a, v, &zero_n, zero_c, limits)?;
            q_vec.push(t[2].clone());
            neg_q.push(t[2].neg_ref());
        }
        let sol = solve_affine_field(&j_mat, &neg_q, n, zero_c).map_err(map_algebra_err)?;
        match sol {
            AffineSolutionField::Consistent {
                particular,
                verified,
                ..
            } => {
                let mut re_ok = verified;
                for f in &polys {
                    let t = eval_trunc3(f, &a, v, &particular, zero_c, limits)?;
                    if !t[0].coeff_is_zero() || !t[1].coeff_is_zero() || !t[2].coeff_is_zero() {
                        re_ok = false;
                    }
                }
                single_param_order2.push(SingleParamOrder2Entry {
                    dir_id: did.clone(),
                    order2_liftable: true,
                    quadratic_residual: fmt_vec(&q_vec),
                    correction_w: Some(fmt_vec(&particular)),
                    verified: re_ok,
                });
            }
            AffineSolutionField::Inconsistent { verified, .. } => {
                single_param_order2.push(SingleParamOrder2Entry {
                    dir_id: did.clone(),
                    order2_liftable: false,
                    quadratic_residual: fmt_vec(&q_vec),
                    correction_w: None,
                    verified,
                });
            }
        }
    }

    // 全ペア i < j の混合障害 B(v_i, v_j) と補正 w_ij
    let m = dirs.len();
    let mut pair_w: Vec<Vec<Option<Vec<C>>>> = vec![vec![None; m]; m];
    let mut pair_results = Vec::new();
    for i in 0..m {
        for j in (i + 1)..m {
            crate::control::check_cancelled("multi_lift_pair").map_err(map_algebra_err)?;
            let b_vec = eval_bilinear_b(&polys, &a, &dirs[i].1, &dirs[j].1, zero_c, limits)?;
            let neg_b: Vec<C> = b_vec.iter().map(RingCoeff::neg_ref).collect();
            let sol = solve_affine_field(&j_mat, &neg_b, n, zero_c).map_err(map_algebra_err)?;
            match sol {
                AffineSolutionField::Consistent {
                    particular,
                    verified,
                    ..
                } => {
                    let coords: Vec<BoolCubeElem<C, 2>> = (0..n)
                        .map(|k| {
                            BoolCubeElem(vec![
                                a[k].clone(),
                                dirs[i].1[k].clone(),
                                dirs[j].1[k].clone(),
                                particular[k].clone(),
                            ])
                        })
                        .collect();
                    let mut r2_ok = verified;
                    for f in &polys {
                        let ev = BoolCubeElem::<C, 2>::eval_poly(f, &coords, zero_c, limits)?;
                        if ev.0.iter().any(|c| !c.coeff_is_zero()) {
                            r2_ok = false;
                        }
                    }
                    pair_w[i][j] = Some(particular.clone());
                    pair_results.push(PairLiftEntry {
                        first: dirs[i].0.clone(),
                        second: dirs[j].0.clone(),
                        mixed_obstruction_zero: true,
                        b_vector: fmt_vec(&b_vec),
                        pair_correction: Some(fmt_vec(&particular)),
                        cokernel_certificate: None,
                        verified: r2_ok,
                    });
                }
                AffineSolutionField::Inconsistent {
                    certificate,
                    verified,
                } => {
                    pair_results.push(PairLiftEntry {
                        first: dirs[i].0.clone(),
                        second: dirs[j].0.clone(),
                        mixed_obstruction_zero: false,
                        b_vector: fmt_vec(&b_vec),
                        pair_correction: None,
                        cokernel_certificate: Some(fmt_vec(&certificate)),
                        verified,
                    });
                }
            }
        }
    }

    // 三重組 i < j < ell の三重障害と R3 持ち上げ判定
    let mut triple_results = Vec::new();
    for i in 0..m {
        for j in (i + 1)..m {
            for ell in (j + 1)..m {
                crate::control::check_cancelled("multi_lift_triple").map_err(map_algebra_err)?;
                let (Some(w_ij), Some(w_il), Some(w_jl)) =
                    (&pair_w[i][j], &pair_w[i][ell], &pair_w[j][ell])
                else {
                    triple_results.push(TripleLiftEntry {
                        first: dirs[i].0.clone(),
                        second: dirs[j].0.clone(),
                        third: dirs[ell].0.clone(),
                        all_pairs_liftable: false,
                        triple_lift_exists: false,
                        r_w_vector: Vec::new(),
                        indeterminacy_dim: 0,
                        quotient_obstruction_dim: obstruction_space_dim,
                        direct_fixed_pair_liftable: false,
                        adjusted_w_12: None,
                        adjusted_w_13: None,
                        adjusted_w_23: None,
                        cubic_correction_z: None,
                        quotient_certificate: None,
                        r3_verified: true,
                    });
                    continue;
                };

                let c_vec = eval_trilinear_c(
                    &polys,
                    &a,
                    &dirs[i].1,
                    &dirs[j].1,
                    &dirs[ell].1,
                    zero_c,
                    limits,
                )?;
                let b1_w23 = eval_bilinear_b(&polys, &a, &dirs[i].1, w_jl, zero_c, limits)?;
                let b2_w13 = eval_bilinear_b(&polys, &a, &dirs[j].1, w_il, zero_c, limits)?;
                let b3_w12 = eval_bilinear_b(&polys, &a, &dirs[ell].1, w_ij, zero_c, limits)?;
                let r_w: Vec<C> = (0..r)
                    .map(|idx| {
                        c_vec[idx]
                            .add_ref(&b1_w23[idx])
                            .add_ref(&b2_w13[idx])
                            .add_ref(&b3_w12[idx])
                    })
                    .collect();
                let neg_r_w: Vec<C> = r_w.iter().map(RingCoeff::neg_ref).collect();

                let direct_sol =
                    solve_affine_field(&j_mat, &neg_r_w, n, zero_c).map_err(map_algebra_err)?;
                let direct_fixed_pair_liftable =
                    matches!(direct_sol, AffineSolutionField::Consistent { .. });

                // U_v = B(v_i, T) + B(v_j, T) + B(v_ell, T) 列を組み込んだ行列 M
                let mut m_cols: Vec<Vec<C>> = Vec::with_capacity(3 * tangent_dim);
                for dir_v in [&dirs[i].1, &dirs[j].1, &dirs[ell].1] {
                    for t_vec in &tangent_basis {
                        m_cols.push(eval_bilinear_b(&polys, &a, dir_v, t_vec, zero_c, limits)?);
                    }
                }
                let total_cols = n + m_cols.len();
                let mut combined_mat = Vec::with_capacity(r);
                for row_idx in 0..r {
                    let mut row = j_mat[row_idx].clone();
                    for col in &m_cols {
                        row.push(col[row_idx].clone());
                    }
                    combined_mat.push(row);
                }
                let rref_m =
                    rref_field(&combined_mat, total_cols, zero_c).map_err(map_algebra_err)?;
                let indeterminacy_dim = rref_m.rank.saturating_sub(rank_j);
                let quotient_obstruction_dim = cotangent_dual_dim.saturating_sub(rref_m.rank);

                let adj_sol = solve_affine_field(&combined_mat, &neg_r_w, total_cols, zero_c)
                    .map_err(map_algebra_err)?;
                match adj_sol {
                    AffineSolutionField::Consistent {
                        particular,
                        verified,
                        ..
                    } => {
                        let z = particular[..n].to_vec();
                        let combine_shift = |base_w: &[C], offset: usize| -> Vec<C> {
                            let mut w_new = base_w.to_vec();
                            for (a_idx, t_vec) in tangent_basis.iter().enumerate() {
                                let coeff = &particular[offset + a_idx];
                                if !coeff.coeff_is_zero() {
                                    for k in 0..n {
                                        let delta = coeff.mul_ref(&t_vec[k]);
                                        w_new[k] = w_new[k].add_ref(&delta);
                                    }
                                }
                            }
                            w_new
                        };
                        let w23_p = combine_shift(w_jl, n);
                        let w13_p = combine_shift(w_il, n + tangent_dim);
                        let w12_p = combine_shift(w_ij, n + 2 * tangent_dim);

                        // R_3 = k[e1,e2,e3]/(e1^2,e2^2,e3^2) 独立全成分検算
                        let coords: Vec<BoolCubeElem<C, 3>> = (0..n)
                            .map(|k| {
                                BoolCubeElem(vec![
                                    a[k].clone(),
                                    dirs[i].1[k].clone(),
                                    dirs[j].1[k].clone(),
                                    w12_p[k].clone(),
                                    dirs[ell].1[k].clone(),
                                    w13_p[k].clone(),
                                    w23_p[k].clone(),
                                    z[k].clone(),
                                ])
                            })
                            .collect();
                        let mut r3_ok = verified;
                        for f in &polys {
                            let ev = BoolCubeElem::<C, 3>::eval_poly(f, &coords, zero_c, limits)?;
                            if ev.0.iter().any(|c| !c.coeff_is_zero()) {
                                r3_ok = false;
                            }
                        }
                        triple_results.push(TripleLiftEntry {
                            first: dirs[i].0.clone(),
                            second: dirs[j].0.clone(),
                            third: dirs[ell].0.clone(),
                            all_pairs_liftable: true,
                            triple_lift_exists: true,
                            r_w_vector: fmt_vec(&r_w),
                            indeterminacy_dim,
                            quotient_obstruction_dim,
                            direct_fixed_pair_liftable,
                            adjusted_w_12: Some(fmt_vec(&w12_p)),
                            adjusted_w_13: Some(fmt_vec(&w13_p)),
                            adjusted_w_23: Some(fmt_vec(&w23_p)),
                            cubic_correction_z: Some(fmt_vec(&z)),
                            quotient_certificate: None,
                            r3_verified: r3_ok,
                        });
                    }
                    AffineSolutionField::Inconsistent {
                        certificate,
                        verified,
                    } => {
                        triple_results.push(TripleLiftEntry {
                            first: dirs[i].0.clone(),
                            second: dirs[j].0.clone(),
                            third: dirs[ell].0.clone(),
                            all_pairs_liftable: true,
                            triple_lift_exists: false,
                            r_w_vector: fmt_vec(&r_w),
                            indeterminacy_dim,
                            quotient_obstruction_dim,
                            direct_fixed_pair_liftable,
                            adjusted_w_12: None,
                            adjusted_w_13: None,
                            adjusted_w_23: None,
                            cubic_correction_z: None,
                            quotient_certificate: Some(fmt_vec(&certificate)),
                            r3_verified: verified,
                        });
                    }
                }
            }
        }
    }

    let matched = single_param_order2.iter().all(|s| s.verified)
        && pair_results.iter().all(|p| p.verified)
        && triple_results.iter().all(|t| t.r3_verified);
    let reeval_detail = format!(
        "independently verified {} pair and {} triple polynomial lift(s) without char-2/3 division",
        pair_results.len(),
        triple_results.len()
    );

    Ok(TripleLiftDetail {
        base_point_valid,
        base_point_residuals: base_residuals,
        tangent_dim,
        cotangent_dual_dim,
        obstruction_space_dim,
        all_directions_tangent,
        non_tangent_directions,
        single_param_order2,
        pair_results,
        triple_results,
        reevaluation: ReevalCheck {
            checked: true,
            matched,
            detail: reeval_detail,
        },
    })
}
