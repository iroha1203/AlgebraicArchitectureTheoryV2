//! AAT 第23章 §23.4 体係数（$\mathbb{Q}$ / $\mathbb{F}_p$）上の有限ハンケル表最小実現・同型比較。

use super::hankel::{
    HankelWordAtlas, TypedWord, check_dim_limit, col_words_for_sort, compose_op_paths,
    compose_paths, convert_field_matrix, row_words_for_sort, table_block,
};
use super::hankel_field_linalg::{
    FieldMat, FieldRealization, build_r_and_o, eval_laws_field, eval_word_action, invert_square,
    lower_body, mat_id, mat_is_zero, mat_mul, mat_transpose, mat_zero, nullspace_basis,
};
use super::open_repair::{OpenRepairField, map_algebra_err};
use crate::ShigureLimits;
use crate::algebra::artin::{RrefResult, rref_field};
use crate::control::check_cancelled;
use crate::ir::hankel::{HankelRealizationBodySpec, HankelTableEntrySpec, HankelTaskSpec};
use crate::ir::provenance::MathClause;
use crate::ir::result::{ApplicabilityCheck, ReevalCheck, SilenceReason};
use crate::ir::result::hankel::{
    HankelComparisonDetail, HankelIsoSortEntry, HankelMinimalityDetail, HankelSeparatingWord,
    HankelSortMinimalityEntry, HankelSynthesisDetail, ReconstructedOpRealization,
    ReconstructedSortRealization,
};
use crate::ir::term::CoeffDomain;
use std::collections::BTreeMap;

fn check_realization_minimality<C: OpenRepairField>(
    spec: &HankelTaskSpec,
    real: &FieldRealization<C>,
    atlas: &HankelWordAtlas,
    zero: &C,
    limits: &ShigureLimits,
) -> Result<(Vec<HankelSortMinimalityEntry>, bool), SilenceReason> {
    let mut entries = Vec::with_capacity(spec.sorts.len());
    let mut all_minimal = true;
    for s in &spec.sorts {
        check_cancelled("hankel_minimality_field").map_err(map_algebra_err)?;
        let (r_mat, total_c, o_mat, total_r) = build_r_and_o(real, atlas, &s.name, zero, limits)?;
        let r_rank = if s.state_dim == 0 || total_c == 0 {
            0
        } else {
            rref_field(&r_mat, total_c, zero)
                .map_err(map_algebra_err)?
                .rank
        };
        let o_rank = if total_r == 0 || s.state_dim == 0 {
            0
        } else {
            rref_field(&o_mat, s.state_dim, zero)
                .map_err(map_algebra_err)?
                .rank
        };
        let r_surj = r_rank == s.state_dim;
        let o_inj = o_rank == s.state_dim;
        if !r_surj || !o_inj {
            all_minimal = false;
        }
        entries.push(HankelSortMinimalityEntry {
            sort: s.name.clone(),
            state_dim: s.state_dim,
            reachability_rank: r_rank,
            reachability_surjective: r_surj,
            reachability_cokernel_torsion: Vec::new(),
            observability_rank: o_rank,
            observability_injective: o_inj,
            dual_observability_surjective: o_inj,
            observability_cokernel_torsion: Vec::new(),
        });
    }
    Ok((entries, all_minimal))
}

pub(super) fn check_minimality_field<C: OpenRepairField>(
    spec: &HankelTaskSpec,
    body: &HankelRealizationBodySpec,
    atlas: &HankelWordAtlas,
    domain: &CoeffDomain,
    zero: &C,
    limits: &ShigureLimits,
    checks: &mut Vec<ApplicabilityCheck>,
) -> Result<(HankelMinimalityDetail, bool), SilenceReason> {
    let real = lower_body(body, domain, limits)?;
    let law_fails = eval_laws_field(&spec.laws, &real, atlas, domain, zero, limits)?;
    if !law_fails.is_empty() {
        let msg = law_fails.join("; ");
        checks.push(ApplicabilityCheck::failed(
            "realization_laws_satisfied",
            MathClause::AatCh23Setting23Dot7,
            &msg,
        ));
        return Err(SilenceReason::ApplicabilityConditionNotMet {
            condition: "realization_laws_satisfied".to_owned(),
            detail: msg,
        });
    }
    checks.push(ApplicabilityCheck::passed(
        "realization_laws_satisfied",
        MathClause::AatCh23Setting23Dot7,
    ));
    let (per_sort, all_minimal) = check_realization_minimality(spec, &real, atlas, zero, limits)?;
    Ok((
        HankelMinimalityDetail {
            all_minimal,
            word_bound_d: atlas.d_bound,
            per_sort,
        },
        all_minimal,
    ))
}

struct SortHankelDecomp<C: OpenRepairField> {
    h_s: FieldMat<C>,
    total_c: usize,
    total_r: usize,
    q_pivots: Vec<usize>,
    b_basis: FieldMat<C>,
    u1_split: FieldMat<C>,
    v2_kernel: FieldMat<C>,
    row_words: Vec<TypedWord>,
    col_words: Vec<TypedWord>,
}

struct BlockPlace<'a> {
    r_off: usize,
    c_off: usize,
    src: &'a str,
    dst_sort: &'a str,
    path: &'a [String],
    rows: usize,
    cols: usize,
}

fn fill_hankel_block<C: OpenRepairField>(
    dst: &mut [Vec<C>],
    place: &BlockPlace<'_>,
    table_map: &BTreeMap<(String, String, Vec<String>), &HankelTableEntrySpec>,
    domain: &CoeffDomain,
    limits: &ShigureLimits,
) -> Result<(), SilenceReason> {
    if let Some(raw) = table_block(
        table_map,
        place.src,
        place.dst_sort,
        place.path,
        place.rows,
        place.cols,
    ) {
        let conv = convert_field_matrix::<C>(raw, domain, limits)?;
        for (r, conv_row) in conv.iter().enumerate().take(place.rows) {
            for (c, val) in conv_row.iter().enumerate().take(place.cols) {
                dst[place.r_off + r][place.c_off + c] = val.clone();
            }
        }
    }
    Ok(())
}

pub(super) fn synthesize_hankel_field<C: OpenRepairField>(
    spec: &HankelTaskSpec,
    table: &[HankelTableEntrySpec],
    atlas: &HankelWordAtlas,
    domain: &CoeffDomain,
    zero: &C,
    limits: &ShigureLimits,
) -> Result<(HankelSynthesisDetail, bool), SilenceReason> {
    let table_map: BTreeMap<(String, String, Vec<String>), &HankelTableEntrySpec> = table
        .iter()
        .map(|e| ((e.src.clone(), e.dst.clone(), e.path.clone()), e))
        .collect();

    let mut decomps = BTreeMap::new();
    let mut cond1_failures = Vec::new();
    let mut rec_sorts = Vec::with_capacity(spec.sorts.len());

    for s in &spec.sorts {
        check_cancelled("hankel_cond1_field").map_err(map_algebra_err)?;
        let col_words: Vec<TypedWord> = col_words_for_sort(atlas, &s.name)
            .into_iter()
            .cloned()
            .collect();
        let row_words: Vec<TypedWord> = row_words_for_sort(atlas, &s.name)
            .into_iter()
            .cloned()
            .collect();
        let total_c: usize = col_words
            .iter()
            .map(|w| atlas.sort_map[&w.src].input_dim)
            .sum();
        let total_r: usize = row_words
            .iter()
            .map(|v| atlas.sort_map[&v.dst].output_dim)
            .sum();
        check_dim_limit(total_c, limits, &format!("H_{} column count", s.name))?;
        check_dim_limit(total_r, limits, &format!("H_{} row count", s.name))?;

        let mut h_s = mat_zero(total_r, total_c, zero);
        let mut r_off = 0usize;
        for v in &row_words {
            let q_t = atlas.sort_map[&v.dst].output_dim;
            let mut c_off = 0usize;
            for w in &col_words {
                let p_u = atlas.sort_map[&w.src].input_dim;
                let vw = compose_paths(&v.path, &w.path);
                let place = BlockPlace {
                    r_off,
                    c_off,
                    src: &w.src,
                    dst_sort: &v.dst,
                    path: &vw,
                    rows: q_t,
                    cols: p_u,
                };
                fill_hankel_block(&mut h_s, &place, &table_map, domain, limits)?;
                c_off += p_u;
            }
            r_off += q_t;
        }

        let rref = if total_r == 0 || total_c == 0 {
            RrefResult {
                rank: 0,
                pivot_cols: Vec::new(),
                matrix: Vec::new(),
            }
        } else {
            rref_field(&h_s, total_c, zero).map_err(map_algebra_err)?
        };
        if rref.rank != s.state_dim {
            cond1_failures.push(format!(
                "sort `{}` Hankel rank {} != state_dim {}",
                s.name, rref.rank, s.state_dim
            ));
            rec_sorts.push(ReconstructedSortRealization {
                sort: s.name.clone(),
                hankel_rank: rref.rank,
                snf_diagonals: Vec::new(),
                input_matrix: Vec::new(),
                output_matrix: Vec::new(),
            });
            continue;
        }

        let q_pivots = rref.pivot_cols.clone();
        let mut b_basis = mat_zero(total_r, s.state_dim, zero);
        for (dst_r, src_row) in b_basis.iter_mut().zip(&h_s) {
            for (k, &qcol) in q_pivots.iter().enumerate() {
                dst_r[k] = src_row[qcol].clone();
            }
        }
        let p_pivots = if total_r == 0 || s.state_dim == 0 {
            Vec::new()
        } else {
            let bt = mat_transpose(&b_basis, total_r, s.state_dim, zero);
            rref_field(&bt, total_r, zero)
                .map_err(map_algebra_err)?
                .pivot_cols
        };
        let mut a_minor = mat_zero(s.state_dim, s.state_dim, zero);
        for (i, &prow) in p_pivots.iter().enumerate() {
            for (j, &qcol) in q_pivots.iter().enumerate() {
                a_minor[i][j] = h_s[prow][qcol].clone();
            }
        }
        let Some(a_inv) = invert_square(&a_minor, s.state_dim, zero, limits)? else {
            cond1_failures.push(format!(
                "sort `{}` failed invertible minor extraction",
                s.name
            ));
            rec_sorts.push(ReconstructedSortRealization {
                sort: s.name.clone(),
                hankel_rank: rref.rank,
                snf_diagonals: Vec::new(),
                input_matrix: Vec::new(),
                output_matrix: Vec::new(),
            });
            continue;
        };
        let mut u1_split = mat_zero(s.state_dim, total_r, zero);
        for i in 0..s.state_dim {
            for (j, &prow) in p_pivots.iter().enumerate() {
                u1_split[i][prow] = a_inv[i][j].clone();
            }
        }
        let v2_kernel = nullspace_basis(&rref, total_c, zero, limits)?;
        decomps.insert(
            s.name.clone(),
            SortHankelDecomp {
                h_s,
                total_c,
                total_r,
                q_pivots,
                b_basis,
                u1_split,
                v2_kernel,
                row_words,
                col_words,
            },
        );
    }

    if !cond1_failures.is_empty() {
        return Ok((
            HankelSynthesisDetail {
                condition1_satisfied: false,
                condition2_satisfied: false,
                condition3_satisfied: false,
                condition1_failures: cond1_failures,
                condition2_failures: Vec::new(),
                condition3_failures: Vec::new(),
                reconstructed_sorts: rec_sorts,
                reconstructed_ops: Vec::new(),
                table_entries_checked: 0,
                reevaluation: ReevalCheck {
                    checked: true,
                    matched: true,
                    detail: "condition 1 rank violation verified".to_owned(),
                },
            },
            false,
        ));
    }

    let mut cond2_failures = Vec::new();
    let mut rec_ops_mat = BTreeMap::new();
    for op in &spec.ops {
        check_cancelled("hankel_cond2_field").map_err(map_algebra_err)?;
        let ds = &decomps[&op.src];
        let dt = &decomps[&op.dst];
        let mut h_e = mat_zero(dt.total_r, ds.total_c, zero);
        let mut r_off = 0usize;
        for v in &dt.row_words {
            let q_t = atlas.sort_map[&v.dst].output_dim;
            let mut c_off = 0usize;
            for w in &ds.col_words {
                let p_u = atlas.sort_map[&w.src].input_dim;
                let vew = compose_op_paths(&v.path, &op.name, &w.path);
                let place = BlockPlace {
                    r_off,
                    c_off,
                    src: &w.src,
                    dst_sort: &v.dst,
                    path: &vew,
                    rows: q_t,
                    cols: p_u,
                };
                fill_hankel_block(&mut h_e, &place, &table_map, domain, limits)?;
                c_off += p_u;
            }
            r_off += q_t;
        }
        let kv = ds.v2_kernel.first().map_or(0, Vec::len);
        let ker_prod = mat_mul(&h_e, &ds.v2_kernel, kv, zero, limits)?;
        if !mat_is_zero(&ker_prod) {
            cond2_failures.push(format!(
                "op `{}` violates H_e(ker H_{}) = 0",
                op.name, op.src
            ));
        }
        let t_all = mat_mul(&dt.u1_split, &h_e, ds.total_c, zero, limits)?;
        let recon_check = mat_mul(&dt.b_basis, &t_all, ds.total_c, zero, limits)?;
        if recon_check != h_e {
            cond2_failures.push(format!(
                "op `{}` violates im H_e <= im H_{}",
                op.name, op.dst
            ));
        }
        let n_dst = atlas.sort_map[&op.dst].state_dim;
        let mut t_op = mat_zero(n_dst, ds.q_pivots.len(), zero);
        for (dst_r, src_row) in t_op.iter_mut().zip(&t_all) {
            for (j, &qcol) in ds.q_pivots.iter().enumerate() {
                dst_r[j] = src_row[qcol].clone();
            }
        }
        rec_ops_mat.insert(op.name.clone(), t_op);
    }

    if !cond2_failures.is_empty() {
        return Ok((
            HankelSynthesisDetail {
                condition1_satisfied: true,
                condition2_satisfied: false,
                condition3_satisfied: false,
                condition1_failures: Vec::new(),
                condition2_failures: cond2_failures,
                condition3_failures: Vec::new(),
                reconstructed_sorts: Vec::new(),
                reconstructed_ops: Vec::new(),
                table_entries_checked: 0,
                reevaluation: ReevalCheck {
                    checked: true,
                    matched: true,
                    detail: "condition 2 shift compatibility violation verified".to_owned(),
                },
            },
            false,
        ));
    }

    let mut rec_inputs = BTreeMap::new();
    let mut rec_outputs = BTreeMap::new();
    for s in &spec.sorts {
        let d = &decomps[&s.name];
        let mut h_empty_cols = mat_zero(d.total_r, s.input_dim, zero);
        for (dst_row, src_row) in h_empty_cols.iter_mut().zip(&d.h_s).take(d.total_r) {
            for (dst_cell, src_cell) in dst_row.iter_mut().zip(src_row).take(s.input_dim) {
                *dst_cell = src_cell.clone();
            }
        }
        let i_s = mat_mul(&d.u1_split, &h_empty_cols, s.input_dim, zero, limits)?;
        let mut o_s = mat_zero(s.output_dim, s.state_dim, zero);
        for (dst_row, src_row) in o_s.iter_mut().zip(&d.b_basis).take(s.output_dim) {
            for (dst_cell, src_cell) in dst_row.iter_mut().zip(src_row).take(s.state_dim) {
                *dst_cell = src_cell.clone();
            }
        }
        rec_sorts.push(ReconstructedSortRealization {
            sort: s.name.clone(),
            hankel_rank: s.state_dim,
            snf_diagonals: Vec::new(),
            input_matrix: i_s
                .iter()
                .map(|r| r.iter().map(C::fmt_elem).collect())
                .collect(),
            output_matrix: o_s
                .iter()
                .map(|r| r.iter().map(C::fmt_elem).collect())
                .collect(),
        });
        rec_inputs.insert(s.name.clone(), i_s);
        rec_outputs.insert(s.name.clone(), o_s);
    }
    let rec_ops: Vec<ReconstructedOpRealization> = spec
        .ops
        .iter()
        .map(|op| ReconstructedOpRealization {
            op: op.name.clone(),
            src: op.src.clone(),
            dst: op.dst.clone(),
            matrix: rec_ops_mat[&op.name]
                .iter()
                .map(|r| r.iter().map(C::fmt_elem).collect())
                .collect(),
        })
        .collect();

    let real = FieldRealization {
        inputs: rec_inputs,
        outputs: rec_outputs,
        ops: rec_ops_mat,
    };
    let cond3_failures = eval_laws_field(&spec.laws, &real, atlas, domain, zero, limits)?;
    let cond3_ok = cond3_failures.is_empty();

    let mut checked_entries = 0usize;
    let mut table_match = true;
    for w in &atlas.words_all {
        let p_u = atlas.sort_map[&w.src].input_dim;
        let q_t = atlas.sort_map[&w.dst].output_dim;
        if p_u == 0 || q_t == 0 {
            continue;
        }
        checked_entries += 1;
        let got = eval_word_action(&real, atlas, &w.src, &w.dst, &w.path, zero, limits)?;
        let Some(raw) = table_block(&table_map, &w.src, &w.dst, &w.path, q_t, p_u) else {
            table_match = false;
            continue;
        };
        let expected = convert_field_matrix::<C>(raw, domain, limits)?;
        if got != expected {
            table_match = false;
        }
    }
    let (_, recon_minimal) = check_realization_minimality(spec, &real, atlas, zero, limits)?;
    let reeval_matched = table_match && recon_minimal;

    Ok((
        HankelSynthesisDetail {
            condition1_satisfied: true,
            condition2_satisfied: true,
            condition3_satisfied: cond3_ok,
            condition1_failures: Vec::new(),
            condition2_failures: Vec::new(),
            condition3_failures: cond3_failures,
            reconstructed_sorts: rec_sorts,
            reconstructed_ops: rec_ops,
            table_entries_checked: checked_entries,
            reevaluation: ReevalCheck {
                checked: true,
                matched: reeval_matched,
                detail: if reeval_matched {
                    format!(
                        "all {checked_entries} bounded Hankel entries o_t T_w i_u == a_w and minimality verified"
                    )
                } else {
                    "reconstructed realization failed Hankel table or minimality reevaluation"
                        .to_owned()
                },
            },
        },
        cond3_ok && reeval_matched,
    ))
}

#[allow(clippy::too_many_arguments)]
pub(super) fn compare_realizations_field<C: OpenRepairField>(
    spec: &HankelTaskSpec,
    cmp: &crate::ir::hankel::HankelCompareSpec,
    atlas: &HankelWordAtlas,
    domain: &CoeffDomain,
    zero: &C,
    limits: &ShigureLimits,
    checks: &mut Vec<ApplicabilityCheck>,
) -> Result<(HankelComparisonDetail, bool), SilenceReason> {
    let left_real = lower_body(&cmp.left, domain, limits)?;
    let right_real = lower_body(&cmp.right, domain, limits)?;

    let mut law_fails = eval_laws_field(&spec.laws, &left_real, atlas, domain, zero, limits)?;
    for f in eval_laws_field(&spec.laws, &right_real, atlas, domain, zero, limits)? {
        law_fails.push(format!("right: {f}"));
    }
    if !law_fails.is_empty() {
        let msg = law_fails.join("; ");
        checks.push(ApplicabilityCheck::failed(
            "realization_laws_satisfied",
            MathClause::AatCh23Setting23Dot7,
            &msg,
        ));
        return Err(SilenceReason::ApplicabilityConditionNotMet {
            condition: "realization_laws_satisfied".to_owned(),
            detail: msg,
        });
    }
    checks.push(ApplicabilityCheck::passed(
        "realization_laws_satisfied",
        MathClause::AatCh23Setting23Dot7,
    ));

    let (left_min, left_ok) = check_realization_minimality(spec, &left_real, atlas, zero, limits)?;
    let (right_min, right_ok) =
        check_realization_minimality(spec, &right_real, atlas, zero, limits)?;
    if !left_ok || !right_ok {
        let msg = format!(
            "trace realization comparison requires both realizations to be minimal (left_minimal={left_ok}, right_minimal={right_ok})"
        );
        checks.push(ApplicabilityCheck::failed(
            "minimal_realizations",
            MathClause::AatCh23Thm23Dot9,
            &msg,
        ));
        return Err(SilenceReason::ApplicabilityConditionNotMet {
            condition: "minimal_realizations".to_owned(),
            detail: msg,
        });
    }
    checks.push(ApplicabilityCheck::passed(
        "minimal_realizations",
        MathClause::AatCh23Thm23Dot9,
    ));

    let mut agrees_up_to = 0usize;
    let mut sep_word = None;
    for w in &atlas.words_all {
        let l_val = eval_word_action(&left_real, atlas, &w.src, &w.dst, &w.path, zero, limits)?;
        let r_val = eval_word_action(&right_real, atlas, &w.src, &w.dst, &w.path, zero, limits)?;
        if l_val != r_val {
            agrees_up_to = w.len.saturating_sub(1);
            sep_word = Some(HankelSeparatingWord {
                path: w.path.clone(),
                src: w.src.clone(),
                dst: w.dst.clone(),
                length: w.len,
                left_value: l_val
                    .iter()
                    .map(|r| r.iter().map(C::fmt_elem).collect())
                    .collect(),
                right_value: r_val
                    .iter()
                    .map(|r| r.iter().map(C::fmt_elem).collect())
                    .collect(),
            });
            break;
        }
    }

    if sep_word.is_some() {
        return Ok((
            HankelComparisonDetail {
                left_minimal: true,
                right_minimal: true,
                left_minimality: left_min,
                right_minimality: right_min,
                word_bound_2n_minus_1: atlas.max_word_len,
                agrees_up_to_length: agrees_up_to,
                isomorphic: false,
                isomorphisms: Vec::new(),
                shortest_separating_word: sep_word,
                reevaluation: ReevalCheck {
                    checked: true,
                    matched: true,
                    detail: "separating word directly verified on left vs right realizations"
                        .to_owned(),
                },
            },
            false,
        ));
    }

    let mut phi_map = BTreeMap::new();
    let mut phi_inv_map = BTreeMap::new();
    let mut iso_entries = Vec::with_capacity(spec.sorts.len());
    let mut reeval_ok = true;

    for s in &spec.sorts {
        let n_s = s.state_dim;
        let (r_l, total_c, o_l, total_r) = build_r_and_o(&left_real, atlas, &s.name, zero, limits)?;
        let (r_r, _, o_r, _) = build_r_and_o(&right_real, atlas, &s.name, zero, limits)?;

        let r_pinv = if n_s == 0 {
            vec![Vec::new(); total_c]
        } else {
            let rref_l = rref_field(&r_l, total_c, zero).map_err(map_algebra_err)?;
            let mut a_sub = mat_zero(n_s, n_s, zero);
            for (r, row) in r_l.iter().enumerate() {
                for (c, &pcol) in rref_l.pivot_cols.iter().enumerate() {
                    a_sub[r][c] = row[pcol].clone();
                }
            }
            if let Some(a_inv) = invert_square(&a_sub, n_s, zero, limits)? {
                let mut pinv = mat_zero(total_c, n_s, zero);
                for (i, &pcol) in rref_l.pivot_cols.iter().enumerate() {
                    for j in 0..n_s {
                        pinv[pcol][j] = a_inv[i][j].clone();
                    }
                }
                pinv
            } else {
                reeval_ok = false;
                mat_zero(total_c, n_s, zero)
            }
        };
        let phi_s = mat_mul(&r_r, &r_pinv, n_s, zero, limits)?;
        let Some(phi_inv_s) = invert_square(&phi_s, n_s, zero, limits)? else {
            return Err(SilenceReason::FiniteEnumerationOutOfScope {
                detail: format!("failed inverting isomorphism phi_{}", s.name),
            });
        };
        let id_s = mat_id(n_s, zero);
        if mat_mul(&phi_s, &phi_inv_s, n_s, zero, limits)? != id_s
            || mat_mul(&phi_s, &r_l, total_c, zero, limits)? != r_r
            || mat_mul(&o_r, &phi_s, n_s, zero, limits)? != o_l
            || mat_mul(
                &phi_s,
                &left_real.inputs[&s.name],
                s.input_dim,
                zero,
                limits,
            )? != right_real.inputs[&s.name]
            || mat_mul(&right_real.outputs[&s.name], &phi_s, n_s, zero, limits)?
                != left_real.outputs[&s.name]
        {
            reeval_ok = false;
        }
        let _ = total_r;
        iso_entries.push(HankelIsoSortEntry {
            sort: s.name.clone(),
            phi_matrix: phi_s
                .iter()
                .map(|r| r.iter().map(C::fmt_elem).collect())
                .collect(),
            phi_inv_matrix: phi_inv_s
                .iter()
                .map(|r| r.iter().map(C::fmt_elem).collect())
                .collect(),
        });
        phi_map.insert(s.name.clone(), phi_s);
        phi_inv_map.insert(s.name.clone(), phi_inv_s);
    }

    for op in &spec.ops {
        let n_src = atlas.sort_map[&op.src].state_dim;
        let lhs = mat_mul(
            &phi_map[&op.dst],
            &left_real.ops[&op.name],
            n_src,
            zero,
            limits,
        )?;
        let rhs = mat_mul(
            &right_real.ops[&op.name],
            &phi_map[&op.src],
            n_src,
            zero,
            limits,
        )?;
        if lhs != rhs {
            reeval_ok = false;
        }
    }
    let _ = phi_inv_map;

    Ok((
        HankelComparisonDetail {
            left_minimal: true,
            right_minimal: true,
            left_minimality: left_min,
            right_minimality: right_min,
            word_bound_2n_minus_1: atlas.max_word_len,
            agrees_up_to_length: atlas.max_word_len,
            isomorphic: reeval_ok,
            isomorphisms: iso_entries,
            shortest_separating_word: None,
            reevaluation: ReevalCheck {
                checked: true,
                matched: reeval_ok,
                detail: if reeval_ok {
                    "unique isomorphism phi_s commutes with inputs, outputs, and all operators"
                        .to_owned()
                } else {
                    "constructed isomorphism failed equational reevaluation".to_owned()
                },
            },
        },
        reeval_ok,
    ))
}
