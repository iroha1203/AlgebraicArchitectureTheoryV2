//! AAT 第23章 §23.4 整数環 $\mathbb{Z}$ 上の有限ハンケル表最小実現・同型比較（SNF 判定）。

use super::hankel::{
    HankelWordAtlas, LinearRealization, TypedWord, build_r_and_o, check_dim_limit,
    check_matrix_limits_z, col_words_for_sort, compose_op_paths, compose_paths, convert_matrix,
    eval_laws, eval_word_action, find_separating_word, h_mat_mul, lower_body, row_words_for_sort,
    table_block,
};
use super::open_repair::map_algebra_err;
use crate::ShigureLimits;
use crate::algebra::matrix::{fmt_mat, mat_id, mat_is_zero, mat_zero};
use crate::algebra::snf::SnfFactorizationZ;
use crate::control::check_cancelled;
use crate::ir::hankel::{HankelRealizationBodySpec, HankelTableEntrySpec, HankelTaskSpec};
use crate::ir::provenance::MathClause;
use crate::ir::result::hankel::{
    HankelComparisonDetail, HankelIsoSortEntry, HankelMinimalityDetail, HankelSortMinimalityEntry,
    HankelSynthesisDetail, ReconstructedOpRealization, ReconstructedSortRealization,
};
use crate::ir::result::{ApplicabilityCheck, ReevalCheck, SilenceReason};
use crate::ir::term::{CoeffDomain, ScalarLit};
use num_bigint::BigInt;
use num_traits::{One, Zero};
use std::collections::BTreeMap;

type ZMat = Vec<Vec<BigInt>>;

fn convert_z_matrix(raw: &[Vec<ScalarLit>], limits: &ShigureLimits) -> Result<ZMat, SilenceReason> {
    convert_matrix(raw, &CoeffDomain::Z, &BigInt::zero(), limits)
}

fn snf_verified(
    mat: &[Vec<BigInt>],
    rows: usize,
    cols: usize,
    limits: &ShigureLimits,
) -> Result<Option<SnfFactorizationZ>, SilenceReason> {
    if rows == 0 || cols == 0 {
        return Ok(None);
    }
    check_matrix_limits_z(mat, limits, "hankel_z snf input")?;
    let snf = SnfFactorizationZ::compute_with_limits(mat, cols, limits).map_err(map_algebra_err)?;
    if !(snf.umv_verified && snf.unimodular_verified && snf.divisibility_verified) {
        return Err(SilenceReason::FiniteEnumerationOutOfScope {
            detail: "SNF self-verification failed over Z".to_owned(),
        });
    }
    Ok(Some(snf))
}

type MinimalityZResult = (
    Vec<HankelSortMinimalityEntry>,
    bool,
    BTreeMap<String, Option<SnfFactorizationZ>>,
);

fn check_realization_minimality_z(
    spec: &HankelTaskSpec,
    real: &LinearRealization<BigInt>,
    atlas: &HankelWordAtlas,
    limits: &ShigureLimits,
) -> Result<MinimalityZResult, SilenceReason> {
    let z = BigInt::zero();
    let mut entries = Vec::with_capacity(spec.sorts.len());
    let mut r_snfs = BTreeMap::new();
    let mut all_minimal = true;
    for s in &spec.sorts {
        check_cancelled("hankel_minimality_z").map_err(map_algebra_err)?;
        let (r_mat, total_c, o_mat, total_r) = build_r_and_o(real, atlas, &s.name, &z, limits)?;
        let r_snf = snf_verified(&r_mat, s.state_dim, total_c, limits)?;
        let (r_rank, r_torsion, r_surj) = match &r_snf {
            None => (0, Vec::new(), s.state_dim == 0),
            Some(snf) => (
                snf.rank,
                snf.cokernel_torsion
                    .iter()
                    .map(ToString::to_string)
                    .collect(),
                snf.rank == s.state_dim && snf.diagonals.iter().all(BigInt::is_one),
            ),
        };
        let o_snf = snf_verified(&o_mat, total_r, s.state_dim, limits)?;
        let (o_rank, o_torsion, o_inj, o_dual_surj) = match &o_snf {
            None => (0, Vec::new(), s.state_dim == 0, s.state_dim == 0),
            Some(snf) => (
                snf.rank,
                snf.cokernel_torsion
                    .iter()
                    .map(ToString::to_string)
                    .collect(),
                snf.rank == s.state_dim,
                snf.rank == s.state_dim && snf.diagonals.iter().all(BigInt::is_one),
            ),
        };
        if !r_surj || !o_dual_surj {
            all_minimal = false;
        }
        r_snfs.insert(s.name.clone(), r_snf);
        entries.push(HankelSortMinimalityEntry {
            sort: s.name.clone(),
            state_dim: s.state_dim,
            reachability_rank: r_rank,
            reachability_surjective: r_surj,
            reachability_cokernel_torsion: r_torsion,
            observability_rank: o_rank,
            observability_injective: o_inj,
            dual_observability_surjective: o_dual_surj,
            observability_cokernel_torsion: o_torsion,
        });
    }
    Ok((entries, all_minimal, r_snfs))
}

pub(super) fn check_minimality_z(
    spec: &HankelTaskSpec,
    body: &HankelRealizationBodySpec,
    atlas: &HankelWordAtlas,
    limits: &ShigureLimits,
    checks: &mut Vec<crate::ir::result::ApplicabilityCheck>,
) -> Result<(HankelMinimalityDetail, bool), SilenceReason> {
    let z = BigInt::zero();
    let real = lower_body(body, &CoeffDomain::Z, &z, limits)?;
    let law_fails = eval_laws(&spec.laws, &real, atlas, &CoeffDomain::Z, &z, limits)?;
    if !law_fails.is_empty() {
        let msg = law_fails.join("; ");
        checks.push(crate::ir::result::ApplicabilityCheck::failed(
            "realization_laws_satisfied",
            MathClause::AatCh23Setting23Dot7,
            &msg,
        ));
        return Err(SilenceReason::ApplicabilityConditionNotMet {
            condition: "realization_laws_satisfied".to_owned(),
            detail: msg,
        });
    }
    checks.push(crate::ir::result::ApplicabilityCheck::passed(
        "realization_laws_satisfied",
        MathClause::AatCh23Setting23Dot7,
    ));
    let (per_sort, all_minimal, _) = check_realization_minimality_z(spec, &real, atlas, limits)?;
    Ok((
        HankelMinimalityDetail {
            all_minimal,
            word_bound_d: atlas.d_bound,
            per_sort,
        },
        all_minimal,
    ))
}

struct SortHankelZDecomp {
    h_s: ZMat,
    total_c: usize,
    total_r: usize,
    diagonals: Vec<String>,
    u1: ZMat,
    u2: ZMat,
    v1: ZMat,
    v2: ZMat,
    row_words: Vec<TypedWord>,
    col_words: Vec<TypedWord>,
}

struct ZBlockPlace<'a> {
    r_off: usize,
    c_off: usize,
    src: &'a str,
    dst_sort: &'a str,
    path: &'a [String],
    rows: usize,
    cols: usize,
}

fn fill_z_block(
    dst: &mut [Vec<BigInt>],
    place: &ZBlockPlace<'_>,
    table_map: &BTreeMap<(String, String, Vec<String>), &HankelTableEntrySpec>,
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
        let conv = convert_z_matrix(raw, limits)?;
        for (r, conv_row) in conv.iter().enumerate().take(place.rows) {
            for (c, val) in conv_row.iter().enumerate().take(place.cols) {
                dst[place.r_off + r][place.c_off + c] = val.clone();
            }
        }
    }
    Ok(())
}

pub(super) fn synthesize_hankel_z(
    spec: &HankelTaskSpec,
    table: &[HankelTableEntrySpec],
    atlas: &HankelWordAtlas,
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
        check_cancelled("hankel_cond1_z").map_err(map_algebra_err)?;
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

        let mut h_s = mat_zero(total_r, total_c, &BigInt::zero());
        let mut r_off = 0usize;
        for v in &row_words {
            let q_t = atlas.sort_map[&v.dst].output_dim;
            let mut c_off = 0usize;
            for w in &col_words {
                let p_u = atlas.sort_map[&w.src].input_dim;
                let vw = compose_paths(&v.path, &w.path);
                let place = ZBlockPlace {
                    r_off,
                    c_off,
                    src: &w.src,
                    dst_sort: &v.dst,
                    path: &vw,
                    rows: q_t,
                    cols: p_u,
                };
                fill_z_block(&mut h_s, &place, &table_map, limits)?;
                c_off += p_u;
            }
            r_off += q_t;
        }

        let snf_opt = snf_verified(&h_s, total_r, total_c, limits)?;
        let z = BigInt::zero();
        let (rank, diags_str, all_unit, u1, u2, v1, v2) = match snf_opt {
            None => (
                0,
                Vec::new(),
                true,
                mat_zero(0, total_r, &z),
                mat_id(total_r, &z),
                mat_zero(total_c, 0, &z),
                mat_id(total_c, &z),
            ),
            Some(snf) => {
                let all_unit = snf.diagonals.iter().all(BigInt::is_one);
                let diags: Vec<String> = snf.diagonals.iter().map(ToString::to_string).collect();
                let u1 = snf.u.iter().take(s.state_dim).cloned().collect();
                let u2 = snf.u.iter().skip(s.state_dim).cloned().collect();
                let v1 = snf
                    .v
                    .iter()
                    .map(|row| row.iter().take(s.state_dim).cloned().collect())
                    .collect();
                let mut v2 = mat_zero(total_c, snf.kernel_basis.len(), &z);
                for (k, col) in snf.kernel_basis.iter().enumerate() {
                    for (r, val) in col.iter().enumerate() {
                        v2[r][k] = val.clone();
                    }
                }
                (snf.rank, diags, all_unit, u1, u2, v1, v2)
            }
        };

        if rank != s.state_dim || !all_unit {
            cond1_failures.push(format!(
                "sort `{}` SNF rank={rank}, expected={}, diagonals=[{}]",
                s.name,
                s.state_dim,
                diags_str.join(", ")
            ));
            rec_sorts.push(ReconstructedSortRealization {
                sort: s.name.clone(),
                hankel_rank: rank,
                snf_diagonals: diags_str,
                input_matrix: Vec::new(),
                output_matrix: Vec::new(),
            });
            continue;
        }
        decomps.insert(
            s.name.clone(),
            SortHankelZDecomp {
                h_s,
                total_c,
                total_r,
                diagonals: diags_str,
                u1,
                u2,
                v1,
                v2,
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
                    detail: "Z SNF condition 1 violation verified".to_owned(),
                },
            },
            false,
        ));
    }

    let mut cond2_failures = Vec::new();
    let mut rec_ops_mat = BTreeMap::new();
    let z = BigInt::zero();
    for op in &spec.ops {
        check_cancelled("hankel_cond2_z").map_err(map_algebra_err)?;
        let ds = &decomps[&op.src];
        let dt = &decomps[&op.dst];
        let mut h_e = mat_zero(dt.total_r, ds.total_c, &z);
        let mut r_off = 0usize;
        for v in &dt.row_words {
            let q_t = atlas.sort_map[&v.dst].output_dim;
            let mut c_off = 0usize;
            for w in &ds.col_words {
                let p_u = atlas.sort_map[&w.src].input_dim;
                let vew = compose_op_paths(&v.path, &op.name, &w.path);
                let place = ZBlockPlace {
                    r_off,
                    c_off,
                    src: &w.src,
                    dst_sort: &v.dst,
                    path: &vew,
                    rows: q_t,
                    cols: p_u,
                };
                fill_z_block(&mut h_e, &place, &table_map, limits)?;
                c_off += p_u;
            }
            r_off += q_t;
        }
        let kv = ds.v2.first().map_or(0, Vec::len);
        let ker_prod = h_mat_mul(&h_e, &ds.v2, kv, &z, limits)?;
        if !mat_is_zero(&ker_prod) {
            cond2_failures.push(format!(
                "op `{}` violates H_e(ker H_{}) = 0",
                op.name, op.src
            ));
        }
        let coker_prod = h_mat_mul(&dt.u2, &h_e, ds.total_c, &z, limits)?;
        if !mat_is_zero(&coker_prod) {
            cond2_failures.push(format!(
                "op `{}` violates im H_e <= im H_{}",
                op.name, op.dst
            ));
        }
        let u1_he = h_mat_mul(&dt.u1, &h_e, ds.total_c, &z, limits)?;
        let n_src = atlas.sort_map[&op.src].state_dim;
        let t_op = h_mat_mul(&u1_he, &ds.v1, n_src, &z, limits)?;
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
                    detail: "Z SNF condition 2 shift violation verified".to_owned(),
                },
            },
            false,
        ));
    }

    let mut rec_inputs = BTreeMap::new();
    let mut rec_outputs = BTreeMap::new();
    for s in &spec.sorts {
        let d = &decomps[&s.name];
        let mut h_empty = mat_zero(d.total_r, s.input_dim, &z);
        for (dst_row, src_row) in h_empty.iter_mut().zip(&d.h_s).take(d.total_r) {
            for (dst_cell, src_cell) in dst_row.iter_mut().zip(src_row).take(s.input_dim) {
                *dst_cell = src_cell.clone();
            }
        }
        let i_s = h_mat_mul(&d.u1, &h_empty, s.input_dim, &z, limits)?;
        let basis_im = h_mat_mul(&d.h_s, &d.v1, s.state_dim, &z, limits)?;
        let o_s: ZMat = basis_im.into_iter().take(s.output_dim).collect();
        rec_sorts.push(ReconstructedSortRealization {
            sort: s.name.clone(),
            hankel_rank: s.state_dim,
            snf_diagonals: d.diagonals.clone(),
            input_matrix: fmt_mat(&i_s),
            output_matrix: fmt_mat(&o_s),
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
            matrix: fmt_mat(&rec_ops_mat[&op.name]),
        })
        .collect();

    let real = LinearRealization {
        inputs: rec_inputs,
        outputs: rec_outputs,
        ops: rec_ops_mat,
    };
    let cond3_failures = eval_laws(&spec.laws, &real, atlas, &CoeffDomain::Z, &z, limits)?;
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
        let got = eval_word_action(&real, atlas, &w.src, &w.dst, &w.path, &z, limits)?;
        let Some(raw) = table_block(&table_map, &w.src, &w.dst, &w.path, q_t, p_u) else {
            table_match = false;
            continue;
        };
        let expected = convert_z_matrix(raw, limits)?;
        if got != expected {
            table_match = false;
        }
    }
    let (_, recon_minimal, _) = check_realization_minimality_z(spec, &real, atlas, limits)?;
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
                        "Z SNF verified all {checked_entries} bounded Hankel entries and minimality"
                    )
                } else {
                    "reconstructed Z realization failed Hankel table or minimality reevaluation"
                        .to_owned()
                },
            },
        },
        cond3_ok && reeval_matched,
    ))
}

fn right_inverse_from_r_snf(
    snf: Option<&SnfFactorizationZ>,
    n_s: usize,
    total_c: usize,
    limits: &ShigureLimits,
) -> Result<ZMat, SilenceReason> {
    let Some(snf) = snf else {
        return Ok(mat_zero(total_c, n_s, &BigInt::zero()));
    };
    let v1: ZMat = snf
        .v
        .iter()
        .map(|row| row.iter().take(n_s).cloned().collect())
        .collect();
    h_mat_mul(&v1, &snf.u, n_s, &BigInt::zero(), limits)
}

pub(super) fn compare_realizations_z(
    spec: &HankelTaskSpec,
    cmp: &crate::ir::hankel::HankelCompareSpec,
    atlas: &HankelWordAtlas,
    limits: &ShigureLimits,
    checks: &mut Vec<ApplicabilityCheck>,
) -> Result<(HankelComparisonDetail, bool), SilenceReason> {
    let z = BigInt::zero();
    let left_real = lower_body(&cmp.left, &CoeffDomain::Z, &z, limits)?;
    let right_real = lower_body(&cmp.right, &CoeffDomain::Z, &z, limits)?;

    let mut law_fails = eval_laws(&spec.laws, &left_real, atlas, &CoeffDomain::Z, &z, limits)?;
    for f in eval_laws(&spec.laws, &right_real, atlas, &CoeffDomain::Z, &z, limits)? {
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

    let (left_min, left_ok, left_snfs) =
        check_realization_minimality_z(spec, &left_real, atlas, limits)?;
    let (right_min, right_ok, right_snfs) =
        check_realization_minimality_z(spec, &right_real, atlas, limits)?;
    if !left_ok || !right_ok {
        let msg = format!(
            "trace realization comparison over Z requires both realizations to be minimal (left_minimal={left_ok}, right_minimal={right_ok})"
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

    let (agrees_up_to, sep_word) =
        find_separating_word(&left_real, &right_real, atlas, &z, limits)?;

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
                    detail: "Z separating word directly verified on left vs right realizations"
                        .to_owned(),
                },
            },
            false,
        ));
    }

    let mut phi_map = BTreeMap::new();
    let mut iso_entries = Vec::with_capacity(spec.sorts.len());
    let mut reeval_ok = true;

    for s in &spec.sorts {
        let n_s = s.state_dim;
        let (r_l, total_c, o_l, _) = build_r_and_o(&left_real, atlas, &s.name, &z, limits)?;
        let (r_r, _, o_r, _) = build_r_and_o(&right_real, atlas, &s.name, &z, limits)?;
        let l_pinv = right_inverse_from_r_snf(left_snfs[&s.name].as_ref(), n_s, total_c, limits)?;
        let r_pinv = right_inverse_from_r_snf(right_snfs[&s.name].as_ref(), n_s, total_c, limits)?;

        let phi_s = h_mat_mul(&r_r, &l_pinv, n_s, &z, limits)?;
        let phi_inv_s = h_mat_mul(&r_l, &r_pinv, n_s, &z, limits)?;
        let id_s = mat_id(n_s, &z);
        if h_mat_mul(&phi_s, &phi_inv_s, n_s, &z, limits)? != id_s
            || h_mat_mul(&phi_inv_s, &phi_s, n_s, &z, limits)? != id_s
            || h_mat_mul(&phi_s, &r_l, total_c, &z, limits)? != r_r
            || h_mat_mul(&o_r, &phi_s, n_s, &z, limits)? != o_l
            || h_mat_mul(&phi_s, &left_real.inputs[&s.name], s.input_dim, &z, limits)?
                != right_real.inputs[&s.name]
            || h_mat_mul(&right_real.outputs[&s.name], &phi_s, n_s, &z, limits)?
                != left_real.outputs[&s.name]
        {
            reeval_ok = false;
        }
        iso_entries.push(HankelIsoSortEntry {
            sort: s.name.clone(),
            phi_matrix: fmt_mat(&phi_s),
            phi_inv_matrix: fmt_mat(&phi_inv_s),
        });
        phi_map.insert(s.name.clone(), phi_s);
    }

    for op in &spec.ops {
        let n_src = atlas.sort_map[&op.src].state_dim;
        let lhs = h_mat_mul(
            &phi_map[&op.dst],
            &left_real.ops[&op.name],
            n_src,
            &z,
            limits,
        )?;
        let rhs = h_mat_mul(
            &right_real.ops[&op.name],
            &phi_map[&op.src],
            n_src,
            &z,
            limits,
        )?;
        if lhs != rhs {
            reeval_ok = false;
        }
    }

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
                    "Z unimodular isomorphism phi_s commutes with inputs, outputs, and operators"
                        .to_owned()
                } else {
                    "constructed Z isomorphism failed equational reevaluation".to_owned()
                },
            },
        },
        reeval_ok,
    ))
}
