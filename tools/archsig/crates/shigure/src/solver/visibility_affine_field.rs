//! AAT 第20章後半（§20.9–20.11）体 $\mathbb{Q} / \mathbb{F}_p$ アフィン変更族バックエンド。

use super::visibility_affine::{
    AffineBackend, AffineLayout, AffineScalar, LocalAffineSolution, map_algebra_err, mat_from_lit,
    mat_mul, mat_vec, vec_from_lit, verify_local_laws_on_x,
};
use crate::algebra::artin::{AffineSolutionField, rref_field, solve_affine_field};
use crate::algebra::scalar::RingCoeff;
use crate::algebra::syzygy::FieldCoeff;
use crate::ir::result::SilenceReason;
use crate::ir::result::visibility::{
    FalseMatchCounterexample, ImageFactorizationSummary, PatchVisibilityResult,
    VisibilityCounterexample,
};
use crate::ir::visibility::{VisibilityAffinePatchSpec, VisibilityAffineSpec};
use std::collections::BTreeMap;

pub(super) struct FieldBackend;

impl<C: FieldCoeff + AffineScalar> AffineBackend<C> for FieldBackend {
    fn eval_patch_visibility(
        &self,
        patch: &VisibilityAffinePatchSpec,
        r_mat: &[Vec<C>],
        local_solution_empty: bool,
        zero: &C,
    ) -> Result<(PatchVisibilityResult, Option<Vec<C>>), SilenceReason> {
        let x0 = vec_from_lit(&patch.base_point, zero);
        let a_mat = mat_from_lit(&patch.direction_matrix, zero);
        let l_mat = mat_from_lit(&patch.eval_matrix, zero);
        let c_vec = vec_from_lit(&patch.eval_offset, zero);
        let m_i = a_mat.first().map_or(0, Vec::len);

        let r_x0 = mat_vec(r_mat, &x0, zero);
        let l_x0_minus_c: Vec<C> = mat_vec(&l_mat, &x0, zero)
            .into_iter()
            .zip(&c_vec)
            .map(|(lx, c)| lx.sub_ref(c))
            .collect();

        if m_i == 0 {
            let zero_m = vec![vec![zero.zero_like(); r_mat.len()]; l_mat.len()];
            return Ok((
                PatchVisibilityResult {
                    patch_id: patch.id.clone(),
                    locally_visible: true,
                    ambient_z_extension_exists: None,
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

        let p_mat = mat_mul(r_mat, &a_mat, m_i, zero);
        let e_mat = mat_mul(&l_mat, &a_mat, m_i, zero);

        let kernel_basis: Vec<Vec<C>> = if p_mat.is_empty() {
            (0..m_i)
                .map(|k| {
                    let mut v = vec![zero.zero_like(); m_i];
                    v[k] = zero.one_like();
                    v
                })
                .collect()
        } else {
            let rref = rref_field(&p_mat, m_i, zero).map_err(map_algebra_err)?;
            let mut basis = Vec::new();
            for col in 0..m_i {
                if !rref.pivot_cols.contains(&col) {
                    let mut v = vec![zero.zero_like(); m_i];
                    v[col] = zero.one_like();
                    for (r_idx, &pcol) in rref.pivot_cols.iter().enumerate() {
                        v[pcol] = rref.matrix[r_idx][col].neg_ref();
                    }
                    basis.push(v);
                }
            }
            basis
        };

        for kv in &kernel_basis {
            let ev = mat_vec(&e_mat, kv, zero);
            if ev.iter().any(|val| !val.coeff_is_zero()) {
                let diff = mat_vec(&a_mat, kv, zero);
                let x2: Vec<C> = x0.iter().zip(&diff).map(|(a, b)| a.add_ref(b)).collect();
                let r_x2 = mat_vec(r_mat, &x2, zero);
                let l_x2_minus_c: Vec<C> = mat_vec(&l_mat, &x2, zero)
                    .into_iter()
                    .zip(&c_vec)
                    .map(|(lx, c)| lx.sub_ref(c))
                    .collect();
                let verified = r_x0 == r_x2 && l_x0_minus_c != l_x2_minus_c;
                let cx = VisibilityCounterexample {
                    patch_id: patch.id.clone(),
                    first_label: "x0".to_owned(),
                    first_point: x0.iter().map(ToString::to_string).collect(),
                    second_label: "x0 + A*t".to_owned(),
                    second_point: x2.iter().map(ToString::to_string).collect(),
                    shared_readout_values: r_x0.iter().map(ToString::to_string).collect(),
                    first_eval: l_x0_minus_c.iter().map(ToString::to_string).collect(),
                    second_eval: l_x2_minus_c.iter().map(ToString::to_string).collect(),
                    verified,
                };
                return Ok((
                    PatchVisibilityResult {
                        patch_id: patch.id.clone(),
                        locally_visible: false,
                        ambient_z_extension_exists: None,
                        image_factorization: None,
                        visibility_counterexample: Some(cx),
                        local_solution_empty,
                    },
                    Some(diff),
                ));
            }
        }

        // ker(P) ⊆ ker(E) より P^T * m_row = e_row を解き線形写像 M を復元する。
        let d_i = r_mat.len();
        let mut p_t = vec![vec![zero.zero_like(); d_i]; m_i];
        for (r, prow) in p_mat.iter().enumerate() {
            for (c, val) in prow.iter().enumerate() {
                p_t[c][r] = val.clone();
            }
        }
        let mut m_rows = Vec::with_capacity(e_mat.len());
        for erow in &e_mat {
            if d_i == 0 {
                m_rows.push(Vec::new());
            } else {
                match solve_affine_field(&p_t, erow, d_i, zero).map_err(map_algebra_err)? {
                    AffineSolutionField::Consistent { particular, .. } => m_rows.push(particular),
                    AffineSolutionField::Inconsistent { .. } => {
                        return Err(SilenceReason::FiniteEnumerationOutOfScope {
                            detail: format!(
                                "unexpected inconsistent factorization on patch `{}`",
                                patch.id
                            ),
                        });
                    }
                }
            }
        }
        let verified = mat_mul(&m_rows, &p_mat, m_i, zero) == e_mat;
        let m_rx0 = mat_vec(&m_rows, &r_x0, zero);
        let offset_c: Vec<C> = l_x0_minus_c
            .iter()
            .zip(&m_rx0)
            .map(|(a, b)| a.sub_ref(b))
            .collect();
        let mut formula_rows = Vec::with_capacity(m_rows.len());
        for (r_idx, row) in m_rows.iter().enumerate() {
            let terms: Vec<String> = row
                .iter()
                .enumerate()
                .filter(|(_, v)| !v.coeff_is_zero())
                .map(|(j, v)| format!("{v}*y[{j}]"))
                .collect();
            let mut expr = if terms.is_empty() {
                "0".to_owned()
            } else {
                terms.join(" + ")
            };
            if !offset_c[r_idx].coeff_is_zero() {
                expr = format!("{expr} + {}", offset_c[r_idx]);
            }
            formula_rows.push(expr);
        }

        Ok((
            PatchVisibilityResult {
                patch_id: patch.id.clone(),
                locally_visible: true,
                ambient_z_extension_exists: None,
                image_factorization: Some(ImageFactorizationSummary {
                    ambient_linear: Some(
                        m_rows
                            .iter()
                            .map(|r| r.iter().map(ToString::to_string).collect())
                            .collect(),
                    ),
                    offset: offset_c.iter().map(ToString::to_string).collect(),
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

    fn solve_patch_local(
        &self,
        patch: &VisibilityAffinePatchSpec,
        zero: &C,
    ) -> Result<Option<LocalAffineSolution<C>>, SilenceReason> {
        let x0 = vec_from_lit(&patch.base_point, zero);
        let a_mat = mat_from_lit(&patch.direction_matrix, zero);
        let l_mat = mat_from_lit(&patch.eval_matrix, zero);
        let c_vec = vec_from_lit(&patch.eval_offset, zero);
        let n_i = x0.len();
        let m_i = a_mat.first().map_or(0, Vec::len);

        if l_mat.is_empty() {
            return Ok(Some((x0, a_mat)));
        }
        if m_i == 0 {
            let lx0 = mat_vec(&l_mat, &x0, zero);
            if lx0 == c_vec {
                return Ok(Some((x0, vec![Vec::new(); n_i])));
            } else {
                return Ok(None);
            }
        }

        let e_mat = mat_mul(&l_mat, &a_mat, m_i, zero);
        let rhs: Vec<C> = c_vec
            .iter()
            .zip(mat_vec(&l_mat, &x0, zero))
            .map(|(c, lx)| c.sub_ref(&lx))
            .collect();
        match solve_affine_field(&e_mat, &rhs, m_i, zero).map_err(map_algebra_err)? {
            AffineSolutionField::Inconsistent { .. } => Ok(None),
            AffineSolutionField::Consistent {
                particular,
                kernel_basis,
                ..
            } => {
                let step = mat_vec(&a_mat, &particular, zero);
                let a_out: Vec<C> = x0.iter().zip(step).map(|(a, b)| a.add_ref(&b)).collect();
                let d_free = kernel_basis.len();
                let mut k_mat = vec![vec![zero.zero_like(); d_free]; m_i];
                for (c_idx, kv) in kernel_basis.iter().enumerate() {
                    for (r_idx, val) in kv.iter().enumerate() {
                        k_mat[r_idx][c_idx] = val.clone();
                    }
                }
                let t_out = mat_mul(&a_mat, &k_mat, d_free, zero);
                Ok(Some((a_out, t_out)))
            }
        }
    }

    fn eval_shared_matching(
        &self,
        af: &VisibilityAffineSpec,
        local_affines: &[LocalAffineSolution<C>],
        h_mat: &[Vec<C>],
        s_mat: &[Vec<C>],
        layout: &AffineLayout<'_>,
        zero: &C,
    ) -> Result<Option<(FalseMatchCounterexample, Vec<C>)>, SilenceReason> {
        if layout.overlaps.is_empty() || h_mat.is_empty() {
            return Ok(None);
        }
        let total_x = layout.total_x;
        let total_free: usize = local_affines
            .iter()
            .map(|(_, t)| t.first().map_or(0, Vec::len))
            .sum();
        let mut a_stack = Vec::with_capacity(total_x);
        let mut t_block = vec![vec![zero.zero_like(); total_free]; total_x];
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

        let witness_x = if s_mat.is_empty() {
            let h_a = mat_vec(h_mat, &a_stack, zero);
            if h_a.iter().any(|v| !v.coeff_is_zero()) {
                Some(a_stack.clone())
            } else {
                let h_t = mat_mul(h_mat, &t_block, total_free, zero);
                (0..total_free)
                    .find(|&c| h_t.iter().any(|row| !row[c].coeff_is_zero()))
                    .map(|bad_col| {
                        (0..total_x)
                            .map(|r| a_stack[r].add_ref(&t_block[r][bad_col]))
                            .collect()
                    })
            }
        } else if total_free == 0 {
            let s_a = mat_vec(s_mat, &a_stack, zero);
            if s_a.iter().all(RingCoeff::coeff_is_zero)
                && mat_vec(h_mat, &a_stack, zero)
                    .iter()
                    .any(|v| !v.coeff_is_zero())
            {
                Some(a_stack.clone())
            } else {
                None
            }
        } else {
            let st = mat_mul(s_mat, &t_block, total_free, zero);
            let neg_sa: Vec<C> = mat_vec(s_mat, &a_stack, zero)
                .into_iter()
                .map(|v| v.neg_ref())
                .collect();
            match solve_affine_field(&st, &neg_sa, total_free, zero).map_err(map_algebra_err)? {
                AffineSolutionField::Inconsistent { .. } => None,
                AffineSolutionField::Consistent {
                    particular,
                    kernel_basis,
                    ..
                } => {
                    let x_part: Vec<C> = a_stack
                        .iter()
                        .zip(mat_vec(&t_block, &particular, zero))
                        .map(|(a, b)| a.add_ref(&b))
                        .collect();
                    if mat_vec(h_mat, &x_part, zero)
                        .iter()
                        .any(|v| !v.coeff_is_zero())
                    {
                        Some(x_part)
                    } else {
                        let mut bad_x = None;
                        for gv in &kernel_basis {
                            let tg = mat_vec(&t_block, gv, zero);
                            if mat_vec(h_mat, &tg, zero).iter().any(|v| !v.coeff_is_zero()) {
                                bad_x = Some(
                                    x_part
                                        .iter()
                                        .zip(tg)
                                        .map(|(a, b)| a.add_ref(&b))
                                        .collect::<Vec<_>>(),
                                );
                                break;
                            }
                        }
                        bad_x
                    }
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
        let verified = verify_local_laws_on_x(af, layout.offsets, &x_vec, zero)
            && mat_vec(s_mat, &x_vec, zero)
                .iter()
                .all(RingCoeff::coeff_is_zero);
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
}
