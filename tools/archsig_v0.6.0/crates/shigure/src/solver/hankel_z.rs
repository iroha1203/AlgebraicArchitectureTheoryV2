//! AAT 第23章 §23.4 整数環 $\mathbb{Z}$ 上の有限ハンケル表最小実現・同型比較（SNF 判定）。

use super::hankel::{
    HankelWordAtlas, TypedWord, check_dim_limit, check_matrix_limits_z, col_words_for_sort,
    compose_op_paths, compose_paths, convert_z_lit, row_words_for_sort, table_block,
};
use super::open_repair::map_algebra_err;
use crate::ShigureLimits;
use crate::algebra::snf::SnfFactorizationZ;
use crate::control::check_cancelled;
use crate::ir::hankel::HankelLawKind;
use crate::ir::hankel::{
    HankelLawSpec, HankelRealizationBodySpec, HankelTableEntrySpec, HankelTaskSpec,
};
use crate::ir::provenance::MathClause;
use crate::ir::result::hankel::{
    HankelComparisonDetail, HankelIsoSortEntry, HankelMinimalityDetail, HankelSeparatingWord,
    HankelSortMinimalityEntry, HankelSynthesisDetail, ReconstructedOpRealization,
    ReconstructedSortRealization,
};
use crate::ir::result::{ApplicabilityCheck, ReevalCheck, SilenceReason};
use crate::ir::term::ScalarLit;
use crate::limits::ShigureLimitsExt;
use num_bigint::BigInt;
use num_traits::{One, Zero};
use std::collections::BTreeMap;

type ZMat = Vec<Vec<BigInt>>;

struct ZRealization {
    inputs: BTreeMap<String, ZMat>,
    outputs: BTreeMap<String, ZMat>,
    ops: BTreeMap<String, ZMat>,
}

fn mat_zero(rows: usize, cols: usize) -> ZMat {
    vec![vec![BigInt::zero(); cols]; rows]
}

fn mat_id(n: usize) -> ZMat {
    let mut m = mat_zero(n, n);
    for (i, r) in m.iter_mut().enumerate() {
        r[i] = BigInt::one();
    }
    m
}

fn mat_is_zero(m: &[Vec<BigInt>]) -> bool {
    m.iter().all(|r| r.iter().all(BigInt::is_zero))
}

fn mat_mul(
    a: &[Vec<BigInt>],
    b: &[Vec<BigInt>],
    b_cols: usize,
    limits: &ShigureLimits,
) -> Result<ZMat, SilenceReason> {
    let mut out = mat_zero(a.len(), b_cols);
    for (out_row, a_row) in out.iter_mut().zip(a) {
        for (a_val, b_row) in a_row.iter().zip(b) {
            if a_val.is_zero() {
                continue;
            }
            for (dst, b_val) in out_row.iter_mut().zip(b_row) {
                *dst += a_val * b_val;
                limits
                    .check_bigint_bits(dst, "hankel_z mat_mul")
                    .map_err(map_algebra_err)?;
            }
        }
    }
    Ok(out)
}

fn mat_add(
    a: &[Vec<BigInt>],
    b: &[Vec<BigInt>],
    limits: &ShigureLimits,
) -> Result<ZMat, SilenceReason> {
    let mut out = a.to_vec();
    for (dr, sr) in out.iter_mut().zip(b) {
        for (d, s) in dr.iter_mut().zip(sr) {
            *d += s;
            limits
                .check_bigint_bits(d, "hankel_z mat_add")
                .map_err(map_algebra_err)?;
        }
    }
    Ok(out)
}

fn mat_scale(s: &BigInt, a: &[Vec<BigInt>], limits: &ShigureLimits) -> Result<ZMat, SilenceReason> {
    let mut out = a.to_vec();
    for r in &mut out {
        for v in r {
            *v *= s;
            limits
                .check_bigint_bits(v, "hankel_z mat_scale")
                .map_err(map_algebra_err)?;
        }
    }
    Ok(out)
}

fn fmt_z_mat(m: &[Vec<BigInt>]) -> Vec<Vec<String>> {
    m.iter()
        .map(|r| r.iter().map(ToString::to_string).collect())
        .collect()
}

fn convert_z_matrix(raw: &[Vec<ScalarLit>], limits: &ShigureLimits) -> Result<ZMat, SilenceReason> {
    let mut out = Vec::with_capacity(raw.len());
    for row in raw {
        let mut r = Vec::with_capacity(row.len());
        for lit in row {
            r.push(convert_z_lit(lit, limits)?);
        }
        out.push(r);
    }
    Ok(out)
}

fn lower_body_z(
    body: &HankelRealizationBodySpec,
    limits: &ShigureLimits,
) -> Result<ZRealization, SilenceReason> {
    let mut inputs = BTreeMap::new();
    for (k, mat) in &body.inputs {
        inputs.insert(k.clone(), convert_z_matrix(mat, limits)?);
    }
    let mut outputs = BTreeMap::new();
    for (k, mat) in &body.outputs {
        outputs.insert(k.clone(), convert_z_matrix(mat, limits)?);
    }
    let mut ops = BTreeMap::new();
    for (k, mat) in &body.op_matrices {
        ops.insert(k.clone(), convert_z_matrix(mat, limits)?);
    }
    Ok(ZRealization {
        inputs,
        outputs,
        ops,
    })
}

fn eval_word_op(
    real: &ZRealization,
    atlas: &HankelWordAtlas,
    src: &str,
    path: &[String],
    limits: &ShigureLimits,
) -> Result<ZMat, SilenceReason> {
    let n_src = atlas.sort_map[src].state_dim;
    let mut cur = mat_id(n_src);
    for op_name in path.iter().rev() {
        let cur_cols = cur.first().map_or(n_src, Vec::len);
        cur = mat_mul(&real.ops[op_name], &cur, cur_cols, limits)?;
    }
    Ok(cur)
}

fn eval_word_action(
    real: &ZRealization,
    atlas: &HankelWordAtlas,
    src: &str,
    dst: &str,
    path: &[String],
    limits: &ShigureLimits,
) -> Result<ZMat, SilenceReason> {
    let t_w = eval_word_op(real, atlas, src, path, limits)?;
    let p_src = atlas.sort_map[src].input_dim;
    let t_i = mat_mul(&t_w, &real.inputs[src], p_src, limits)?;
    mat_mul(&real.outputs[dst], &t_i, p_src, limits)
}

fn build_r_and_o(
    real: &ZRealization,
    atlas: &HankelWordAtlas,
    sort: &str,
    limits: &ShigureLimits,
) -> Result<(ZMat, usize, ZMat, usize), SilenceReason> {
    let n_s = atlas.sort_map[sort].state_dim;
    let col_words = col_words_for_sort(atlas, sort);
    let total_c: usize = col_words
        .iter()
        .map(|w| atlas.sort_map[&w.src].input_dim)
        .sum();
    check_dim_limit(total_c, limits, &format!("R_{{{sort},d}} column count"))?;
    let mut r_mat = mat_zero(n_s, total_c);
    let mut c_off = 0usize;
    for w in col_words {
        let p_u = atlas.sort_map[&w.src].input_dim;
        let t_w = eval_word_op(real, atlas, &w.src, &w.path, limits)?;
        let blk = mat_mul(&t_w, &real.inputs[&w.src], p_u, limits)?;
        for r in 0..n_s {
            for c in 0..p_u {
                r_mat[r][c_off + c] = blk[r][c].clone();
            }
        }
        c_off += p_u;
    }

    let row_words = row_words_for_sort(atlas, sort);
    let total_r: usize = row_words
        .iter()
        .map(|v| atlas.sort_map[&v.dst].output_dim)
        .sum();
    check_dim_limit(total_r, limits, &format!("O_{{{sort},d}} row count"))?;
    let mut o_mat = mat_zero(total_r, n_s);
    let mut r_off = 0usize;
    for v in row_words {
        let q_t = atlas.sort_map[&v.dst].output_dim;
        let t_v = eval_word_op(real, atlas, &v.src, &v.path, limits)?;
        let blk = mat_mul(&real.outputs[&v.dst], &t_v, n_s, limits)?;
        for r in 0..q_t {
            for c in 0..n_s {
                o_mat[r_off + r][c] = blk[r][c].clone();
            }
        }
        r_off += q_t;
    }
    Ok((r_mat, total_c, o_mat, total_r))
}

fn eval_laws_z(
    laws: &[HankelLawSpec],
    real: &ZRealization,
    atlas: &HankelWordAtlas,
    limits: &ShigureLimits,
) -> Result<Vec<String>, SilenceReason> {
    let mut failures = Vec::new();
    for law in laws {
        check_cancelled("hankel_eval_laws_z").map_err(map_algebra_err)?;
        let n_src = atlas.sort_map[&law.src].state_dim;
        let n_dst = atlas.sort_map[&law.dst].state_dim;
        let mut t_comb = mat_zero(n_dst, n_src);
        for term in &law.terms {
            let mut scalar = convert_z_lit(&term.coeff, limits)?;
            if term.negated {
                scalar = -scalar;
            }
            let t_w = eval_word_op(real, atlas, &law.src, &term.path, limits)?;
            let scaled = mat_scale(&scalar, &t_w, limits)?;
            t_comb = mat_add(&t_comb, &scaled, limits)?;
        }
        let res = match law.kind {
            HankelLawKind::State => t_comb,
            HankelLawKind::Input => {
                let p_src = atlas.sort_map[&law.src].input_dim;
                mat_mul(&t_comb, &real.inputs[&law.src], p_src, limits)?
            }
            HankelLawKind::Output => mat_mul(&real.outputs[&law.dst], &t_comb, n_src, limits)?,
            HankelLawKind::Io => {
                let p_src = atlas.sort_map[&law.src].input_dim;
                let t_i = mat_mul(&t_comb, &real.inputs[&law.src], p_src, limits)?;
                mat_mul(&real.outputs[&law.dst], &t_i, p_src, limits)?
            }
        };
        if !mat_is_zero(&res) {
            failures.push(format!("law `{}` has nonzero residual", law.name));
        }
    }
    Ok(failures)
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
    real: &ZRealization,
    atlas: &HankelWordAtlas,
    limits: &ShigureLimits,
) -> Result<MinimalityZResult, SilenceReason> {
    let mut entries = Vec::with_capacity(spec.sorts.len());
    let mut r_snfs = BTreeMap::new();
    let mut all_minimal = true;
    for s in &spec.sorts {
        check_cancelled("hankel_minimality_z").map_err(map_algebra_err)?;
        let (r_mat, total_c, o_mat, total_r) = build_r_and_o(real, atlas, &s.name, limits)?;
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
    let real = lower_body_z(body, limits)?;
    let law_fails = eval_laws_z(&spec.laws, &real, atlas, limits)?;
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

        let mut h_s = mat_zero(total_r, total_c);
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
        let (rank, diags_str, all_unit, u1, u2, v1, v2) = match snf_opt {
            None => (
                0,
                Vec::new(),
                true,
                mat_zero(0, total_r),
                mat_id(total_r),
                mat_zero(total_c, 0),
                mat_id(total_c),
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
                let mut v2 = mat_zero(total_c, snf.kernel_basis.len());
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
    for op in &spec.ops {
        check_cancelled("hankel_cond2_z").map_err(map_algebra_err)?;
        let ds = &decomps[&op.src];
        let dt = &decomps[&op.dst];
        let mut h_e = mat_zero(dt.total_r, ds.total_c);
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
        let ker_prod = mat_mul(&h_e, &ds.v2, kv, limits)?;
        if !mat_is_zero(&ker_prod) {
            cond2_failures.push(format!(
                "op `{}` violates H_e(ker H_{}) = 0",
                op.name, op.src
            ));
        }
        let coker_prod = mat_mul(&dt.u2, &h_e, ds.total_c, limits)?;
        if !mat_is_zero(&coker_prod) {
            cond2_failures.push(format!(
                "op `{}` violates im H_e <= im H_{}",
                op.name, op.dst
            ));
        }
        let u1_he = mat_mul(&dt.u1, &h_e, ds.total_c, limits)?;
        let n_src = atlas.sort_map[&op.src].state_dim;
        let t_op = mat_mul(&u1_he, &ds.v1, n_src, limits)?;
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
        let mut h_empty = mat_zero(d.total_r, s.input_dim);
        for (dst_row, src_row) in h_empty.iter_mut().zip(&d.h_s).take(d.total_r) {
            for (dst_cell, src_cell) in dst_row.iter_mut().zip(src_row).take(s.input_dim) {
                *dst_cell = src_cell.clone();
            }
        }
        let i_s = mat_mul(&d.u1, &h_empty, s.input_dim, limits)?;
        let basis_im = mat_mul(&d.h_s, &d.v1, s.state_dim, limits)?;
        let o_s: ZMat = basis_im.into_iter().take(s.output_dim).collect();
        rec_sorts.push(ReconstructedSortRealization {
            sort: s.name.clone(),
            hankel_rank: s.state_dim,
            snf_diagonals: d.diagonals.clone(),
            input_matrix: fmt_z_mat(&i_s),
            output_matrix: fmt_z_mat(&o_s),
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
            matrix: fmt_z_mat(&rec_ops_mat[&op.name]),
        })
        .collect();

    let real = ZRealization {
        inputs: rec_inputs,
        outputs: rec_outputs,
        ops: rec_ops_mat,
    };
    let cond3_failures = eval_laws_z(&spec.laws, &real, atlas, limits)?;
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
        let got = eval_word_action(&real, atlas, &w.src, &w.dst, &w.path, limits)?;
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
        return Ok(mat_zero(total_c, n_s));
    };
    let v1: ZMat = snf
        .v
        .iter()
        .map(|row| row.iter().take(n_s).cloned().collect())
        .collect();
    mat_mul(&v1, &snf.u, n_s, limits)
}

pub(super) fn compare_realizations_z(
    spec: &HankelTaskSpec,
    cmp: &crate::ir::hankel::HankelCompareSpec,
    atlas: &HankelWordAtlas,
    limits: &ShigureLimits,
    checks: &mut Vec<ApplicabilityCheck>,
) -> Result<(HankelComparisonDetail, bool), SilenceReason> {
    let left_real = lower_body_z(&cmp.left, limits)?;
    let right_real = lower_body_z(&cmp.right, limits)?;

    let mut law_fails = eval_laws_z(&spec.laws, &left_real, atlas, limits)?;
    for f in eval_laws_z(&spec.laws, &right_real, atlas, limits)? {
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

    let mut agrees_up_to = 0usize;
    let mut sep_word = None;
    for w in &atlas.words_all {
        let l_val = eval_word_action(&left_real, atlas, &w.src, &w.dst, &w.path, limits)?;
        let r_val = eval_word_action(&right_real, atlas, &w.src, &w.dst, &w.path, limits)?;
        if l_val != r_val {
            agrees_up_to = w.len.saturating_sub(1);
            sep_word = Some(HankelSeparatingWord {
                path: w.path.clone(),
                src: w.src.clone(),
                dst: w.dst.clone(),
                length: w.len,
                left_value: fmt_z_mat(&l_val),
                right_value: fmt_z_mat(&r_val),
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
        let (r_l, total_c, o_l, _) = build_r_and_o(&left_real, atlas, &s.name, limits)?;
        let (r_r, _, o_r, _) = build_r_and_o(&right_real, atlas, &s.name, limits)?;
        let l_pinv = right_inverse_from_r_snf(left_snfs[&s.name].as_ref(), n_s, total_c, limits)?;
        let r_pinv = right_inverse_from_r_snf(right_snfs[&s.name].as_ref(), n_s, total_c, limits)?;

        let phi_s = mat_mul(&r_r, &l_pinv, n_s, limits)?;
        let phi_inv_s = mat_mul(&r_l, &r_pinv, n_s, limits)?;
        let id_s = mat_id(n_s);
        if mat_mul(&phi_s, &phi_inv_s, n_s, limits)? != id_s
            || mat_mul(&phi_inv_s, &phi_s, n_s, limits)? != id_s
            || mat_mul(&phi_s, &r_l, total_c, limits)? != r_r
            || mat_mul(&o_r, &phi_s, n_s, limits)? != o_l
            || mat_mul(&phi_s, &left_real.inputs[&s.name], s.input_dim, limits)?
                != right_real.inputs[&s.name]
            || mat_mul(&right_real.outputs[&s.name], &phi_s, n_s, limits)?
                != left_real.outputs[&s.name]
        {
            reeval_ok = false;
        }
        iso_entries.push(HankelIsoSortEntry {
            sort: s.name.clone(),
            phi_matrix: fmt_z_mat(&phi_s),
            phi_inv_matrix: fmt_z_mat(&phi_inv_s),
        });
        phi_map.insert(s.name.clone(), phi_s);
    }

    for op in &spec.ops {
        let n_src = atlas.sort_map[&op.src].state_dim;
        let lhs = mat_mul(&phi_map[&op.dst], &left_real.ops[&op.name], n_src, limits)?;
        let rhs = mat_mul(&right_real.ops[&op.name], &phi_map[&op.src], n_src, limits)?;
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
