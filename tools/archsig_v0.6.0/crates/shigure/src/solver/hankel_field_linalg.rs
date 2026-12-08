//! AAT 第23章 §23.4 体係数（$\mathbb{Q}$ / $\mathbb{F}_p$）上の行列演算・最小実現補助関数。

use super::hankel::{
    HankelWordAtlas, check_dim_limit, col_words_for_sort, convert_field_matrix, row_words_for_sort,
};
use super::open_repair::{OpenRepairField, convert_lit, map_algebra_err};
use crate::ShigureLimits;
use crate::algebra::artin::RrefResult;
use crate::control::check_cancelled;
use crate::ir::hankel::HankelLawKind;
use crate::ir::hankel::{HankelLawSpec, HankelRealizationBodySpec};
use crate::ir::result::SilenceReason;
use crate::ir::term::CoeffDomain;
use crate::limits::ShigureLimitsExt;
use std::collections::BTreeMap;

pub(super) type FieldMat<C> = Vec<Vec<C>>;

pub(super) struct FieldRealization<C: OpenRepairField> {
    pub inputs: BTreeMap<String, FieldMat<C>>,
    pub outputs: BTreeMap<String, FieldMat<C>>,
    pub ops: BTreeMap<String, FieldMat<C>>,
}

pub(super) fn mat_zero<C: OpenRepairField>(rows: usize, cols: usize, zero: &C) -> FieldMat<C> {
    vec![vec![zero.zero_like(); cols]; rows]
}

pub(super) fn mat_id<C: OpenRepairField>(n: usize, zero: &C) -> FieldMat<C> {
    let mut m = mat_zero(n, n, zero);
    for (i, row) in m.iter_mut().enumerate() {
        row[i] = zero.one_like();
    }
    m
}

pub(super) fn mat_is_zero<C: OpenRepairField>(m: &[Vec<C>]) -> bool {
    m.iter().all(|r| r.iter().all(C::coeff_is_zero))
}

pub(super) fn mat_transpose<C: OpenRepairField>(
    m: &[Vec<C>],
    rows: usize,
    cols: usize,
    zero: &C,
) -> FieldMat<C> {
    let mut out = mat_zero(cols, rows, zero);
    for (r, row) in m.iter().enumerate() {
        for (c, v) in row.iter().enumerate() {
            out[c][r] = v.clone();
        }
    }
    out
}

pub(super) fn mat_mul<C: OpenRepairField>(
    a: &[Vec<C>],
    b: &[Vec<C>],
    b_cols: usize,
    zero: &C,
    limits: &ShigureLimits,
) -> Result<FieldMat<C>, SilenceReason> {
    let mut out = vec![vec![zero.zero_like(); b_cols]; a.len()];
    for (out_row, a_row) in out.iter_mut().zip(a) {
        for (a_val, b_row) in a_row.iter().zip(b) {
            if a_val.coeff_is_zero() {
                continue;
            }
            for (dst, b_val) in out_row.iter_mut().zip(b_row) {
                let prod = a_val.mul_ref(b_val);
                *dst = dst.add_ref(&prod);
                limits
                    .check_coeff(dst, "hankel_field mat_mul")
                    .map_err(map_algebra_err)?;
            }
        }
    }
    Ok(out)
}

fn mat_add<C: OpenRepairField>(
    a: &[Vec<C>],
    b: &[Vec<C>],
    limits: &ShigureLimits,
) -> Result<FieldMat<C>, SilenceReason> {
    let mut out = a.to_vec();
    for (dst_r, src_r) in out.iter_mut().zip(b) {
        for (dst, src) in dst_r.iter_mut().zip(src_r) {
            *dst = dst.add_ref(src);
            limits
                .check_coeff(dst, "hankel_field mat_add")
                .map_err(map_algebra_err)?;
        }
    }
    Ok(out)
}

fn mat_scale<C: OpenRepairField>(
    scalar: &C,
    a: &[Vec<C>],
    limits: &ShigureLimits,
) -> Result<FieldMat<C>, SilenceReason> {
    let mut out = a.to_vec();
    for r in &mut out {
        for v in r {
            *v = v.mul_ref(scalar);
            limits
                .check_coeff(v, "hankel_field mat_scale")
                .map_err(map_algebra_err)?;
        }
    }
    Ok(out)
}

pub(super) fn invert_square<C: OpenRepairField>(
    a: &[Vec<C>],
    n: usize,
    zero: &C,
    limits: &ShigureLimits,
) -> Result<Option<FieldMat<C>>, SilenceReason> {
    if n == 0 {
        return Ok(Some(Vec::new()));
    }
    let mut work = Vec::with_capacity(n);
    for (i, row) in a.iter().enumerate() {
        let mut ext = row.clone();
        ext.extend(vec![zero.zero_like(); n]);
        ext[n + i] = zero.one_like();
        work.push(ext);
    }
    for col in 0..n {
        let Some(piv) = (col..n).find(|&r| !work[r][col].coeff_is_zero()) else {
            return Ok(None);
        };
        if piv != col {
            work.swap(piv, col);
        }
        let Some(inv_piv) = work[col][col].coeff_inv() else {
            return Ok(None);
        };
        for entry in &mut work[col][col..2 * n] {
            *entry = entry.mul_ref(&inv_piv);
            limits
                .check_coeff(entry, "hankel_field invert")
                .map_err(map_algebra_err)?;
        }
        let piv_row = work[col][col..2 * n].to_vec();
        for (r, row) in work.iter_mut().enumerate() {
            if r == col {
                continue;
            }
            let factor = row[col].clone();
            if factor.coeff_is_zero() {
                continue;
            }
            for (dst, pv) in row[col..2 * n].iter_mut().zip(&piv_row) {
                let sub = factor.mul_ref(pv);
                *dst = dst.sub_ref(&sub);
                limits
                    .check_coeff(dst, "hankel_field invert elim")
                    .map_err(map_algebra_err)?;
            }
        }
    }
    let inv: FieldMat<C> = work.into_iter().map(|r| r[n..2 * n].to_vec()).collect();
    let id = mat_id(n, zero);
    if mat_mul(a, &inv, n, zero, limits)? != id || mat_mul(&inv, a, n, zero, limits)? != id {
        return Ok(None);
    }
    Ok(Some(inv))
}

pub(super) fn nullspace_basis<C: OpenRepairField>(
    rref: &RrefResult<C>,
    num_cols: usize,
    zero: &C,
    limits: &ShigureLimits,
) -> Result<FieldMat<C>, SilenceReason> {
    let mut free_cols = Vec::new();
    for c in 0..num_cols {
        if !rref.pivot_cols.contains(&c) {
            free_cols.push(c);
        }
    }
    let mut basis = mat_zero(num_cols, free_cols.len(), zero);
    for (k, &fcol) in free_cols.iter().enumerate() {
        basis[fcol][k] = zero.one_like();
        for (row_idx, &pcol) in rref.pivot_cols.iter().enumerate() {
            let neg = zero.sub_ref(&rref.matrix[row_idx][fcol]);
            limits
                .check_coeff(&neg, "hankel_field kernel")
                .map_err(map_algebra_err)?;
            basis[pcol][k] = neg;
        }
    }
    Ok(basis)
}

pub(super) fn eval_word_op<C: OpenRepairField>(
    real: &FieldRealization<C>,
    atlas: &HankelWordAtlas,
    src: &str,
    path: &[String],
    zero: &C,
    limits: &ShigureLimits,
) -> Result<FieldMat<C>, SilenceReason> {
    let n_src = atlas.sort_map[src].state_dim;
    let mut cur = mat_id(n_src, zero);
    for op_name in path.iter().rev() {
        let op_mat = &real.ops[op_name];
        let cur_cols = cur.first().map_or(n_src, Vec::len);
        cur = mat_mul(op_mat, &cur, cur_cols, zero, limits)?;
    }
    Ok(cur)
}

pub(super) fn eval_word_action<C: OpenRepairField>(
    real: &FieldRealization<C>,
    atlas: &HankelWordAtlas,
    src: &str,
    dst: &str,
    path: &[String],
    zero: &C,
    limits: &ShigureLimits,
) -> Result<FieldMat<C>, SilenceReason> {
    let t_w = eval_word_op(real, atlas, src, path, zero, limits)?;
    let inp = &real.inputs[src];
    let p_src = atlas.sort_map[src].input_dim;
    let t_i = mat_mul(&t_w, inp, p_src, zero, limits)?;
    let out = &real.outputs[dst];
    mat_mul(out, &t_i, p_src, zero, limits)
}

pub(super) fn lower_body<C: OpenRepairField>(
    body: &HankelRealizationBodySpec,
    domain: &CoeffDomain,
    limits: &ShigureLimits,
) -> Result<FieldRealization<C>, SilenceReason> {
    let mut inputs = BTreeMap::new();
    for (k, mat) in &body.inputs {
        inputs.insert(k.clone(), convert_field_matrix(mat, domain, limits)?);
    }
    let mut outputs = BTreeMap::new();
    for (k, mat) in &body.outputs {
        outputs.insert(k.clone(), convert_field_matrix(mat, domain, limits)?);
    }
    let mut ops = BTreeMap::new();
    for (k, mat) in &body.op_matrices {
        ops.insert(k.clone(), convert_field_matrix(mat, domain, limits)?);
    }
    Ok(FieldRealization {
        inputs,
        outputs,
        ops,
    })
}

pub(super) fn build_r_and_o<C: OpenRepairField>(
    real: &FieldRealization<C>,
    atlas: &HankelWordAtlas,
    sort: &str,
    zero: &C,
    limits: &ShigureLimits,
) -> Result<(FieldMat<C>, usize, FieldMat<C>, usize), SilenceReason> {
    let s_spec = &atlas.sort_map[sort];
    let n_s = s_spec.state_dim;
    let col_words = col_words_for_sort(atlas, sort);
    let total_c: usize = col_words
        .iter()
        .map(|w| atlas.sort_map[&w.src].input_dim)
        .sum();
    check_dim_limit(total_c, limits, &format!("R_{{{sort},d}} column count"))?;
    let mut r_mat = mat_zero(n_s, total_c, zero);
    let mut c_off = 0usize;
    for w in col_words {
        let p_u = atlas.sort_map[&w.src].input_dim;
        let t_w = eval_word_op(real, atlas, &w.src, &w.path, zero, limits)?;
        let blk = mat_mul(&t_w, &real.inputs[&w.src], p_u, zero, limits)?;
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
    let mut o_mat = mat_zero(total_r, n_s, zero);
    let mut r_off = 0usize;
    for v in row_words {
        let q_t = atlas.sort_map[&v.dst].output_dim;
        let t_v = eval_word_op(real, atlas, &v.src, &v.path, zero, limits)?;
        let blk = mat_mul(&real.outputs[&v.dst], &t_v, n_s, zero, limits)?;
        for r in 0..q_t {
            for c in 0..n_s {
                o_mat[r_off + r][c] = blk[r][c].clone();
            }
        }
        r_off += q_t;
    }

    Ok((r_mat, total_c, o_mat, total_r))
}

pub(super) fn eval_laws_field<C: OpenRepairField>(
    laws: &[HankelLawSpec],
    real: &FieldRealization<C>,
    atlas: &HankelWordAtlas,
    domain: &CoeffDomain,
    zero: &C,
    limits: &ShigureLimits,
) -> Result<Vec<String>, SilenceReason> {
    let mut failures = Vec::new();
    for law in laws {
        check_cancelled("hankel_eval_laws_field").map_err(map_algebra_err)?;
        let n_src = atlas.sort_map[&law.src].state_dim;
        let n_dst = atlas.sort_map[&law.dst].state_dim;
        let mut t_comb = mat_zero(n_dst, n_src, zero);
        for term in &law.terms {
            let mut scalar = convert_lit::<C>(&term.coeff, domain)?;
            if term.negated {
                scalar = zero.sub_ref(&scalar);
            }
            let t_w = eval_word_op(real, atlas, &law.src, &term.path, zero, limits)?;
            let scaled = mat_scale(&scalar, &t_w, limits)?;
            t_comb = mat_add(&t_comb, &scaled, limits)?;
        }
        let res = match law.kind {
            HankelLawKind::State => t_comb,
            HankelLawKind::Input => {
                let p_src = atlas.sort_map[&law.src].input_dim;
                mat_mul(&t_comb, &real.inputs[&law.src], p_src, zero, limits)?
            }
            HankelLawKind::Output => {
                mat_mul(&real.outputs[&law.dst], &t_comb, n_src, zero, limits)?
            }
            HankelLawKind::Io => {
                let p_src = atlas.sort_map[&law.src].input_dim;
                let t_i = mat_mul(&t_comb, &real.inputs[&law.src], p_src, zero, limits)?;
                mat_mul(&real.outputs[&law.dst], &t_i, p_src, zero, limits)?
            }
        };
        if !mat_is_zero(&res) {
            failures.push(format!("law `{}` has nonzero residual", law.name));
        }
    }
    Ok(failures)
}
