//! AAT 第20章後半（§20.9–20.11）整数係数 $\mathbb{Z}$ アフィン変更族の厳密判定（SNF 使用）。

use super::visibility_affine::{
    AffineLayout, LocalAffineSolution, map_algebra_err, mat_from_lit, mat_mul, mat_vec,
    vec_from_lit, verify_local_laws_on_x,
};
use crate::algebra::snf::{SnfFactorizationZ, SnfRhsSolutionZ};
use crate::ir::result::SilenceReason;
use crate::ir::result::visibility::{
    FalseMatchCounterexample, ImageFactorizationSummary, PatchVisibilityResult,
    VisibilityCounterexample,
};
use crate::ir::visibility::{VisibilityAffinePatchSpec, VisibilityAffineSpec};
use crate::limits::{ShigureLimits, ShigureLimitsExt};
use num_bigint::BigInt;
use num_traits::Zero;
use std::collections::BTreeMap;

fn checked_mat_vec_z(
    mat: &[Vec<BigInt>],
    v: &[BigInt],
    limits: &ShigureLimits,
    ctx: &str,
) -> Result<Vec<BigInt>, SilenceReason> {
    let mut out = Vec::with_capacity(mat.len());
    for (r, row) in mat.iter().enumerate() {
        if r & 15 == 0 {
            crate::control::check_cancelled_silence(ctx)?;
        }
        let mut acc = BigInt::zero();
        for (a, b) in row.iter().zip(v.iter()) {
            acc += a * b;
            limits
                .check_bigint_bits(&acc, ctx)
                .map_err(map_algebra_err)?;
        }
        out.push(acc);
    }
    Ok(out)
}

fn checked_mat_mul_z(
    a: &[Vec<BigInt>],
    b: &[Vec<BigInt>],
    cols: usize,
    limits: &ShigureLimits,
    ctx: &str,
) -> Result<Vec<Vec<BigInt>>, SilenceReason> {
    let mut out = Vec::with_capacity(a.len());
    for (r, a_row) in a.iter().enumerate() {
        if r & 15 == 0 {
            crate::control::check_cancelled_silence(ctx)?;
        }
        let mut row = Vec::with_capacity(cols);
        for c in 0..cols {
            let mut acc = BigInt::zero();
            for (k, b_row) in b.iter().enumerate() {
                acc += &a_row[k] * &b_row[c];
                limits
                    .check_bigint_bits(&acc, ctx)
                    .map_err(map_algebra_err)?;
            }
            row.push(acc);
        }
        out.push(row);
    }
    Ok(out)
}

fn verified_snf_solve_z(
    mat: &[Vec<BigInt>],
    num_cols: usize,
    rhs: &[BigInt],
    ctx: &str,
) -> Result<SnfRhsSolutionZ, SilenceReason> {
    let limits = crate::limits::active_limits();
    let snf =
        SnfFactorizationZ::compute_with_limits(mat, num_cols, &limits).map_err(map_algebra_err)?;
    if !snf.umv_verified || !snf.unimodular_verified || !snf.divisibility_verified {
        return Err(SilenceReason::FiniteEnumerationOutOfScope {
            detail: format!("SNF verification failed on {ctx}"),
        });
    }
    let sol = snf.solve_rhs(mat, rhs).map_err(map_algebra_err)?;
    if !sol.reeval_verified {
        return Err(SilenceReason::FiniteEnumerationOutOfScope {
            detail: format!("SNF RHS reevaluation failed on {ctx}"),
        });
    }
    Ok(sol)
}

/// 整数上パッチ単体の局所可視性を判定し、実像上の因子化と周囲格子延長可否（例 20.20）を区別する。
pub(super) fn eval_patch_visibility_z(
    patch: &VisibilityAffinePatchSpec,
    r_mat: &[Vec<BigInt>],
    local_solution_empty: bool,
) -> Result<(PatchVisibilityResult, Option<Vec<BigInt>>), SilenceReason> {
    let zero = BigInt::zero();
    let x0 = vec_from_lit(&patch.base_point, &zero);
    let a_mat = mat_from_lit(&patch.direction_matrix, &zero);
    let l_mat = mat_from_lit(&patch.eval_matrix, &zero);
    let c_vec = vec_from_lit(&patch.eval_offset, &zero);

    let m_i = a_mat.first().map_or(0, Vec::len);
    let r_x0 = mat_vec(r_mat, &x0, &zero);
    let l_x0_minus_c: Vec<BigInt> = mat_vec(&l_mat, &x0, &zero)
        .into_iter()
        .zip(&c_vec)
        .map(|(lx, c)| lx - c)
        .collect();

    if m_i == 0 {
        let zero_m = vec![vec![BigInt::zero(); r_mat.len()]; l_mat.len()];
        return Ok((
            PatchVisibilityResult {
                patch_id: patch.id.clone(),
                locally_visible: true,
                ambient_z_extension_exists: Some(true),
                image_factorization: Some(ImageFactorizationSummary {
                    ambient_linear: Some(
                        zero_m
                            .iter()
                            .map(|r| r.iter().map(ToString::to_string).collect())
                            .collect(),
                    ),
                    offset: l_x0_minus_c.iter().map(ToString::to_string).collect(),
                    formula_rows: l_x0_minus_c.iter().map(ToString::to_string).collect(),
                    table_map: None,
                    verified: true,
                }),
                visibility_counterexample: None,
                local_solution_empty,
            },
            None,
        ));
    }

    let p_mat = mat_mul(r_mat, &a_mat, m_i, &zero);
    let e_mat = mat_mul(&l_mat, &a_mat, m_i, &zero);

    let limits = crate::limits::active_limits();
    let snf = if p_mat.is_empty() {
        None
    } else {
        let f = SnfFactorizationZ::compute_with_limits(&p_mat, m_i, &limits)
            .map_err(map_algebra_err)?;
        if !f.umv_verified || !f.unimodular_verified || !f.divisibility_verified {
            return Err(SilenceReason::FiniteEnumerationOutOfScope {
                detail: format!("SNF verification failed on patch `{}`", patch.id),
            });
        }
        Some(f)
    };

    let kernel_basis: Vec<Vec<BigInt>> = match &snf {
        Some(f) => f.kernel_basis.clone(),
        None => (0..m_i)
            .map(|k| {
                let mut v = vec![BigInt::zero(); m_i];
                v[k] = BigInt::from(1);
                v
            })
            .collect(),
    };

    for kv in &kernel_basis {
        let ev = mat_vec(&e_mat, kv, &zero);
        if ev.iter().any(|val| !val.is_zero()) {
            let diff = mat_vec(&a_mat, kv, &zero);
            let x2: Vec<BigInt> = x0.iter().zip(&diff).map(|(a, b)| a + b).collect();
            let r_x2 = mat_vec(r_mat, &x2, &zero);
            let l_x2_minus_c: Vec<BigInt> = mat_vec(&l_mat, &x2, &zero)
                .into_iter()
                .zip(&c_vec)
                .map(|(lx, c)| lx - c)
                .collect();
            let verified = r_x0 == r_x2 && l_x0_minus_c != l_x2_minus_c;
            return Ok((
                PatchVisibilityResult {
                    patch_id: patch.id.clone(),
                    locally_visible: false,
                    ambient_z_extension_exists: Some(false),
                    image_factorization: None,
                    visibility_counterexample: Some(VisibilityCounterexample {
                        patch_id: patch.id.clone(),
                        first_label: "x0".to_owned(),
                        first_point: x0.iter().map(ToString::to_string).collect(),
                        second_label: "x0 + A*t".to_owned(),
                        second_point: x2.iter().map(ToString::to_string).collect(),
                        shared_readout_values: r_x0.iter().map(ToString::to_string).collect(),
                        first_eval: l_x0_minus_c.iter().map(ToString::to_string).collect(),
                        second_eval: l_x2_minus_c.iter().map(ToString::to_string).collect(),
                        verified,
                    }),
                    local_solution_empty,
                },
                Some(diff),
            ));
        }
    }

    // 実像上で ker(P) ⊆ ker(E) が成立。周囲格子 Z^{d_i} への延長可否を s_k | W_{:,k} で判定。
    let mut ambient_exists = true;
    let mut ambient_m: Option<Vec<Vec<BigInt>>> = None;
    let offset_vec: Vec<String>;
    let mut formula_rows = Vec::with_capacity(l_mat.len());
    let mut verified = true;

    if let Some(f) = &snf {
        let w_mat = mat_mul(&e_mat, &f.v, m_i, &zero);
        let r_rank = f.rank;
        let d_i = r_mat.len();
        for w_row in w_mat.iter().take(l_mat.len()) {
            for (col_idx, w_val) in w_row.iter().enumerate().take(r_rank) {
                if !(w_val % &f.diagonals[col_idx]).is_zero() {
                    ambient_exists = false;
                }
            }
        }
        if ambient_exists {
            let mut n_mat = vec![vec![BigInt::zero(); d_i]; l_mat.len()];
            for (n_row, w_row) in n_mat.iter_mut().zip(&w_mat).take(l_mat.len()) {
                for col_idx in 0..r_rank {
                    n_row[col_idx] = &w_row[col_idx] / &f.diagonals[col_idx];
                }
            }
            let m_z = mat_mul(&n_mat, &f.u, d_i, &zero);
            let check_mp = mat_mul(&m_z, &p_mat, m_i, &zero);
            verified = check_mp == e_mat;
            let m_rx0 = mat_vec(&m_z, &r_x0, &zero);
            offset_vec = l_x0_minus_c
                .iter()
                .zip(&m_rx0)
                .map(|(a, b)| (a - b).to_string())
                .collect();
            for (row_idx, m_row) in m_z.iter().enumerate().take(l_mat.len()) {
                let row_terms: Vec<String> = m_row
                    .iter()
                    .enumerate()
                    .filter(|(_, v)| !v.is_zero())
                    .map(|(j, v)| format!("{v}*y[{j}]"))
                    .collect();
                let mut expr = if row_terms.is_empty() {
                    "0".to_owned()
                } else {
                    row_terms.join(" + ")
                };
                if offset_vec[row_idx] != "0" {
                    expr = format!("{expr} + {}", offset_vec[row_idx]);
                }
                formula_rows.push(expr);
            }
            ambient_m = Some(m_z);
        } else {
            offset_vec = l_x0_minus_c.iter().map(ToString::to_string).collect();
            for (row_idx, w_row) in w_mat.iter().enumerate().take(l_mat.len()) {
                let mut parts = Vec::new();
                for (col_idx, w) in w_row.iter().enumerate().take(r_rank) {
                    if w.is_zero() {
                        continue;
                    }
                    let s = &f.diagonals[col_idx];
                    let u_terms: Vec<String> = f.u[col_idx]
                        .iter()
                        .enumerate()
                        .filter(|(_, c)| !c.is_zero())
                        .map(|(j, c)| format!("{c}*(y[{j}]-{})", r_x0[j]))
                        .collect();
                    let uy = if u_terms.is_empty() {
                        "0".to_owned()
                    } else {
                        u_terms.join(" + ")
                    };
                    parts.push(format!("({w}/{s})*({uy})"));
                }
                let mut expr = if parts.is_empty() {
                    "0".to_owned()
                } else {
                    parts.join(" + ")
                };
                if offset_vec[row_idx] != "0" {
                    expr = format!("{expr} + {}", offset_vec[row_idx]);
                }
                formula_rows.push(expr);
            }
        }
    } else {
        offset_vec = l_x0_minus_c.iter().map(ToString::to_string).collect();
        formula_rows.clone_from(&offset_vec);
    }

    Ok((
        PatchVisibilityResult {
            patch_id: patch.id.clone(),
            locally_visible: true,
            ambient_z_extension_exists: Some(ambient_exists),
            image_factorization: Some(ImageFactorizationSummary {
                ambient_linear: ambient_m.map(|m| {
                    m.iter()
                        .map(|r| r.iter().map(ToString::to_string).collect())
                        .collect()
                }),
                offset: offset_vec,
                formula_rows,
                table_map: None,
                verified,
            }),
            visibility_counterexample: None,
            local_solution_empty,
        },
        None,
    ))
}

/// 整数係数パッチ上の局所解集合 $F_i$ のアフィン表示 $(a_i, T_i)$ を求める。
pub(super) fn solve_patch_local_z(
    patch: &VisibilityAffinePatchSpec,
) -> Result<Option<LocalAffineSolution<BigInt>>, SilenceReason> {
    let zero = BigInt::zero();
    let x0 = vec_from_lit(&patch.base_point, &zero);
    let a_mat = mat_from_lit(&patch.direction_matrix, &zero);
    let l_mat = mat_from_lit(&patch.eval_matrix, &zero);
    let c_vec = vec_from_lit(&patch.eval_offset, &zero);
    let n_i = x0.len();
    let m_i = a_mat.first().map_or(0, Vec::len);

    let limits = crate::limits::active_limits();
    if l_mat.is_empty() {
        return Ok(Some((x0, a_mat)));
    }
    if m_i == 0 {
        let lx0 = checked_mat_vec_z(&l_mat, &x0, &limits, "visibility_z_local_m0")?;
        if lx0 == c_vec {
            return Ok(Some((x0, vec![Vec::new(); n_i])));
        } else {
            return Ok(None);
        }
    }

    let e_mat = checked_mat_mul_z(&l_mat, &a_mat, m_i, &limits, "visibility_z_local_e")?;
    let lx0 = checked_mat_vec_z(&l_mat, &x0, &limits, "visibility_z_local_rhs")?;
    let mut rhs = Vec::with_capacity(c_vec.len());
    for (c, lx) in c_vec.iter().zip(lx0) {
        let val = c - lx;
        limits
            .check_bigint_bits(&val, "visibility_z_local_rhs")
            .map_err(map_algebra_err)?;
        rhs.push(val);
    }
    let sol = verified_snf_solve_z(
        &e_mat,
        m_i,
        &rhs,
        &format!("patch `{}` local solve", patch.id),
    )?;
    if !sol.solvable {
        return Ok(None);
    }
    let s0 = sol.particular.expect("solvable particular");
    let step = checked_mat_vec_z(&a_mat, &s0, &limits, "visibility_z_local_step")?;
    let mut a_out = Vec::with_capacity(x0.len());
    for (a, b) in x0.iter().zip(step) {
        let val = a + b;
        limits
            .check_bigint_bits(&val, "visibility_z_local_a")
            .map_err(map_algebra_err)?;
        a_out.push(val);
    }
    let d_free = sol.kernel_basis.len();
    let mut k_mat = vec![vec![BigInt::zero(); d_free]; m_i];
    for (col_idx, kv) in sol.kernel_basis.iter().enumerate() {
        for (row_idx, val) in kv.iter().enumerate() {
            k_mat[row_idx][col_idx] = val.clone();
        }
    }
    let t_out = checked_mat_mul_z(&a_mat, &k_mat, d_free, &limits, "visibility_z_local_t")?;
    Ok(Some((a_out, t_out)))
}

/// 整数係数アフィン族での公開共有照合の忠実性を判定（定理 20.22・命題 20.26）。
pub(super) fn eval_shared_matching_z(
    af: &VisibilityAffineSpec,
    local_affines: &[LocalAffineSolution<BigInt>],
    h_mat: &[Vec<BigInt>],
    s_mat: &[Vec<BigInt>],
    layout: &AffineLayout<'_>,
) -> Result<Option<(FalseMatchCounterexample, Vec<BigInt>)>, SilenceReason> {
    if layout.overlaps.is_empty() || h_mat.is_empty() {
        return Ok(None);
    }
    let zero = BigInt::zero();
    let total_x = layout.total_x;
    let mut a_stack = Vec::with_capacity(total_x);
    let total_free: usize = local_affines
        .iter()
        .map(|(_, t)| t.first().map_or(0, Vec::len))
        .sum();
    let mut t_block = vec![vec![BigInt::zero(); total_free]; total_x];
    let mut row_off = 0usize;
    let mut col_off = 0usize;
    for (a_i, t_i) in local_affines {
        a_stack.extend(a_i.iter().cloned());
        let cols_i = t_i.first().map_or(0, Vec::len);
        for (r, row) in t_i.iter().enumerate() {
            for (c, val) in row.iter().enumerate() {
                t_block[row_off + r][col_off + c] = val.clone();
            }
        }
        row_off += a_i.len();
        col_off += cols_i;
    }

    let limits = crate::limits::active_limits();
    let witness_x = if s_mat.is_empty() {
        let h_a = checked_mat_vec_z(h_mat, &a_stack, &limits, "visibility_z_match_ha")?;
        if h_a.iter().any(|v| !v.is_zero()) {
            Some(a_stack.clone())
        } else {
            let h_t = checked_mat_mul_z(
                h_mat,
                &t_block,
                total_free,
                &limits,
                "visibility_z_match_ht",
            )?;
            if let Some(bad_col) =
                (0..total_free).find(|&c| h_t.iter().any(|row| !row[c].is_zero()))
            {
                let mut cand = Vec::with_capacity(total_x);
                for r in 0..total_x {
                    let val = &a_stack[r] + &t_block[r][bad_col];
                    limits
                        .check_bigint_bits(&val, "visibility_z_match_cand")
                        .map_err(map_algebra_err)?;
                    cand.push(val);
                }
                Some(cand)
            } else {
                None
            }
        }
    } else if total_free == 0 {
        let s_a = checked_mat_vec_z(s_mat, &a_stack, &limits, "visibility_z_match_sa")?;
        if s_a.iter().all(BigInt::is_zero)
            && checked_mat_vec_z(h_mat, &a_stack, &limits, "visibility_z_match_ha")?
                .iter()
                .any(|v| !v.is_zero())
        {
            Some(a_stack.clone())
        } else {
            None
        }
    } else {
        let st = checked_mat_mul_z(
            s_mat,
            &t_block,
            total_free,
            &limits,
            "visibility_z_match_st",
        )?;
        let neg_sa: Vec<BigInt> =
            checked_mat_vec_z(s_mat, &a_stack, &limits, "visibility_z_match_sa")?
                .into_iter()
                .map(|v| -v)
                .collect();
        let sol = verified_snf_solve_z(&st, total_free, &neg_sa, "shared matching")?;
        if !sol.solvable {
            None
        } else {
            let t0 = sol.particular.expect("solvable particular");
            let tt0 = checked_mat_vec_z(&t_block, &t0, &limits, "visibility_z_match_xpart")?;
            let mut x_part = Vec::with_capacity(a_stack.len());
            for (a, b) in a_stack.iter().zip(tt0) {
                let val = a + b;
                limits
                    .check_bigint_bits(&val, "visibility_z_match_xpart")
                    .map_err(map_algebra_err)?;
                x_part.push(val);
            }
            if checked_mat_vec_z(h_mat, &x_part, &limits, "visibility_z_match_hx")?
                .iter()
                .any(|v| !v.is_zero())
            {
                Some(x_part)
            } else {
                let mut bad_x = None;
                for gv in &sol.kernel_basis {
                    crate::control::check_cancelled_silence("visibility_z_match_ker")?;
                    let tg = checked_mat_vec_z(&t_block, gv, &limits, "visibility_z_match_tg")?;
                    if checked_mat_vec_z(h_mat, &tg, &limits, "visibility_z_match_htg")?
                        .iter()
                        .any(|v| !v.is_zero())
                    {
                        let mut cand = Vec::with_capacity(x_part.len());
                        for (a, b) in x_part.iter().zip(tg) {
                            let val = a + b;
                            limits
                                .check_bigint_bits(&val, "visibility_z_match_badx")
                                .map_err(map_algebra_err)?;
                            cand.push(val);
                        }
                        bad_x = Some(cand);
                        break;
                    }
                }
                bad_x
            }
        }
    };

    let Some(x_vec) = witness_x else {
        return Ok(None);
    };
    let mut selections = BTreeMap::new();
    for (p_idx, p) in af.patches.iter().enumerate() {
        let slice = &x_vec[layout.offsets[p_idx]..layout.offsets[p_idx] + p.coords.len()];
        selections.insert(
            p.id.clone(),
            slice.iter().map(ToString::to_string).collect(),
        );
    }
    let verified = verify_local_laws_on_x(af, layout.offsets, &x_vec, &zero)
        && checked_mat_vec_z(s_mat, &x_vec, &limits, "visibility_z_verify")?
            .iter()
            .all(BigInt::is_zero);
    for (i, ci, j, cj, coord) in layout.overlaps {
        let v1 = &x_vec[layout.offsets[*i] + *ci];
        let v2 = &x_vec[layout.offsets[*j] + *cj];
        if v1 != v2 {
            return Ok(Some((
                FalseMatchCounterexample {
                    local_selections: selections,
                    row_ids: None,
                    mismatched_coord: coord.clone(),
                    left_patch: af.patches[*i].id.clone(),
                    left_value: v1.to_string(),
                    right_patch: af.patches[*j].id.clone(),
                    right_value: v2.to_string(),
                    verified,
                },
                x_vec,
            )));
        }
    }
    unreachable!("non-zero H * x must witness an overlap mismatch")
}
