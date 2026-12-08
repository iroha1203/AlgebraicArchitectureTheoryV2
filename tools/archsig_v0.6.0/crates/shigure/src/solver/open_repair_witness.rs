//! AAT 第11章 §11.6–11.8・§11.12 内部辺分割（定理 11.12）および厳密表示同型（定理 11.9）の検算。

use super::open_repair::{OpenRepairField, convert_lit, map_algebra_err};
use super::open_repair_replace::{canonical_rref_aug, extract_affine_linear};
use crate::ShigureLimits;
use crate::ir::open_repair::{InternalReplaceSpec, StrictIsoWitnessSpec, SubdivisionWitnessSpec};
use crate::ir::result::SilenceReason;
use crate::ir::term::{CoeffDomain, PolyExpr};
use crate::limits::ShigureLimitsExt;
use std::collections::{BTreeMap, BTreeSet};

pub(super) type LinearSys<C> = (Vec<Vec<C>>, Vec<C>);
pub(super) type ScopePairSys<C> = (Vec<Vec<C>>, Vec<C>, Vec<Vec<C>>, Vec<C>);

pub(super) fn verify_subdivision_witness<C: OpenRepairField>(
    ir: &InternalReplaceSpec,
    sub: &SubdivisionWitnessSpec,
    before_sys: &LinearSys<C>,
    after_sys: &LinearSys<C>,
    domain: &CoeffDomain,
    zero: &C,
    limits: &ShigureLimits,
) -> Result<(bool, String), SilenceReason> {
    if sub.new_vertex_fixed {
        return Ok((
            false,
            "subdivision invalid: new intermediate vertex cannot be fixed (Thm 11.12)".to_owned(),
        ));
    }
    if ir
        .before_side
        .internal_candidates
        .contains(&sub.replaced_edge)
        || ir
            .after_side
            .internal_candidates
            .contains(&sub.split_edges[0])
        || ir
            .after_side
            .internal_candidates
            .contains(&sub.split_edges[1])
    {
        return Ok((
            false,
            "subdivision edge and split edges must be always-allowed, not candidates".to_owned(),
        ));
    }
    let rho2: C = convert_lit(&sub.transport_factor, domain)?;
    limits
        .check_coeff(&rho2, "open_repair subdivision rho2")
        .map_err(map_algebra_err)?;
    if rho2.coeff_is_zero() {
        return Ok((
            false,
            "subdivision invalid: transport factor must be invertible (nonzero)".to_owned(),
        ));
    }

    let b_others: BTreeSet<&str> = ir
        .before_side
        .internal_vars
        .iter()
        .map(String::as_str)
        .filter(|&v| v != sub.replaced_edge)
        .collect();
    let a_others: BTreeSet<&str> = ir
        .after_side
        .internal_vars
        .iter()
        .map(String::as_str)
        .filter(|&v| v != sub.split_edges[0] && v != sub.split_edges[1])
        .collect();
    if b_others != a_others {
        return Ok((
            false,
            "subdivision invalid: non-subdivided internal variables differ".to_owned(),
        ));
    }
    let b_cands: BTreeSet<&str> = ir
        .before_side
        .internal_candidates
        .iter()
        .map(String::as_str)
        .collect();
    let a_cands: BTreeSet<&str> = ir
        .after_side
        .internal_candidates
        .iter()
        .map(String::as_str)
        .collect();
    if b_cands != a_cands {
        return Ok((
            false,
            "subdivision invalid: internal candidate names differ".to_owned(),
        ));
    }
    for sc in &ir.scopes {
        let sc_b: BTreeSet<&str> = sc.before_allowed.iter().map(String::as_str).collect();
        let sc_a: BTreeSet<&str> = sc.after_allowed.iter().map(String::as_str).collect();
        if sc_b != sc_a {
            return Ok((
                false,
                format!(
                    "subdivision invalid: scope `{}` allows different candidates on before vs after",
                    sc.name
                ),
            ));
        }
    }

    let b_vars: Vec<String> = ir
        .before_side
        .internal_vars
        .iter()
        .chain(ir.shared_vars.iter())
        .cloned()
        .collect();
    let a_vars: Vec<String> = ir
        .after_side
        .internal_vars
        .iter()
        .chain(ir.shared_vars.iter())
        .cloned()
        .collect();
    let a_pos: BTreeMap<&str, usize> = a_vars
        .iter()
        .enumerate()
        .map(|(i, v)| (v.as_str(), i))
        .collect();
    let (Some(&e1_col), Some(&e2_col)) = (
        a_pos.get(sub.split_edges[0].as_str()),
        a_pos.get(sub.split_edges[1].as_str()),
    ) else {
        return Ok((
            false,
            "subdivision split edges missing in after vars".to_owned(),
        ));
    };

    let mut mapped_rows = Vec::with_capacity(before_sys.0.len());
    for row in &before_sys.0 {
        let mut out = vec![zero.zero_like(); a_vars.len()];
        for (b_col, vname) in b_vars.iter().enumerate() {
            let coeff = &row[b_col];
            if coeff.coeff_is_zero() {
                continue;
            }
            if vname == &sub.replaced_edge {
                let term1 = coeff.mul_ref(&rho2);
                out[e1_col] = out[e1_col].add_ref(&term1);
                out[e2_col] = out[e2_col].add_ref(coeff);
            } else if let Some(&a_col) = a_pos.get(vname.as_str()) {
                out[a_col] = out[a_col].add_ref(coeff);
            }
        }
        mapped_rows.push(out);
    }

    let before_pullback_rref = canonical_rref_aug(&mapped_rows, &before_sys.1, a_vars.len(), zero)?;
    let after_rref = canonical_rref_aug(&after_sys.0, &after_sys.1, a_vars.len(), zero)?;
    if before_pullback_rref == after_rref {
        Ok((
            true,
            "internal edge subdivision F: R_S(K') ~= R_S(K) verified under e -> e2 + rho2*e1"
                .to_owned(),
        ))
    } else {
        Ok((
            false,
            "subdivision pullback of before laws does not match after laws".to_owned(),
        ))
    }
}

fn build_affine_substitution_matrix<C: OpenRepairField>(
    map: &BTreeMap<String, PolyExpr>,
    target_vars: &[String],
    src_vars: &[String],
    shared_vars: &[String],
    domain: &CoeffDomain,
    zero: &C,
    limits: &ShigureLimits,
) -> Result<Option<LinearSys<C>>, SilenceReason> {
    let target_set: BTreeSet<&str> = target_vars.iter().map(String::as_str).collect();
    let shared_set: BTreeSet<&str> = shared_vars.iter().map(String::as_str).collect();
    for k in map.keys() {
        if !target_set.contains(k.as_str()) && !shared_set.contains(k.as_str()) {
            return Ok(None);
        }
    }
    let all_src: Vec<String> = src_vars.iter().chain(shared_vars.iter()).cloned().collect();
    let src_index: BTreeMap<String, usize> = all_src
        .iter()
        .enumerate()
        .map(|(i, v)| (v.clone(), i))
        .collect();
    let n_src = all_src.len();
    let mut rows = Vec::with_capacity(target_vars.len() + shared_vars.len());
    let mut consts = Vec::with_capacity(target_vars.len() + shared_vars.len());
    for v in target_vars {
        let Some(expr) = map.get(v) else {
            return Ok(None);
        };
        let Some(lin) = extract_affine_linear(expr, &src_index, n_src, domain, zero, limits)?
        else {
            return Ok(None);
        };
        rows.push(lin.coeffs);
        consts.push(lin.constant);
    }
    for v in shared_vars {
        let Some(&col) = src_index.get(v) else {
            return Ok(None);
        };
        if let Some(expr) = map.get(v) {
            let Some(lin) = extract_affine_linear(expr, &src_index, n_src, domain, zero, limits)?
            else {
                return Ok(None);
            };
            if !lin.constant.coeff_is_zero() {
                return Ok(None);
            }
            let one = zero.one_like();
            for (idx, c) in lin.coeffs.iter().enumerate() {
                let ok = if idx == col {
                    c.sub_ref(&one).coeff_is_zero()
                } else {
                    c.coeff_is_zero()
                };
                if !ok {
                    return Ok(None);
                }
            }
        }
        let mut r = vec![zero.zero_like(); n_src];
        r[col] = zero.one_like();
        rows.push(r);
        consts.push(zero.zero_like());
    }
    Ok(Some((rows, consts)))
}

fn compose_affine<C: OpenRepairField>(
    outer: &LinearSys<C>,
    inner: &LinearSys<C>,
    n_in: usize,
    zero: &C,
    limits: &ShigureLimits,
) -> Result<LinearSys<C>, SilenceReason> {
    let m = outer.0.len();
    let mut out_mat = vec![vec![zero.zero_like(); n_in]; m];
    let mut out_const = Vec::with_capacity(m);
    for (out_row, (outer_row, outer_c)) in out_mat.iter_mut().zip(outer.0.iter().zip(&outer.1)) {
        let mut c_acc = outer_c.clone();
        for (o_entry, (inner_row, ik_const)) in outer_row.iter().zip(inner.0.iter().zip(&inner.1)) {
            c_acc = c_acc.add_ref(&o_entry.mul_ref(ik_const));
            for (dst, i_entry) in out_row.iter_mut().zip(inner_row) {
                let prod = o_entry.mul_ref(i_entry);
                *dst = dst.add_ref(&prod);
                limits
                    .check_coeff(dst, "open_repair iso compose")
                    .map_err(map_algebra_err)?;
            }
        }
        limits
            .check_coeff(&c_acc, "open_repair iso compose const")
            .map_err(map_algebra_err)?;
        out_const.push(c_acc);
    }
    Ok((out_mat, out_const))
}

fn is_identity_affine<C: OpenRepairField>(map: &LinearSys<C>, zero: &C) -> bool {
    let n = map.0.len();
    if map.1.len() != n {
        return false;
    }
    for (i, (row, c)) in map.0.iter().zip(&map.1).enumerate() {
        if row.len() != n || !c.coeff_is_zero() {
            return false;
        }
        for (j, val) in row.iter().enumerate() {
            let expected = if i == j {
                zero.one_like()
            } else {
                zero.zero_like()
            };
            if *val != expected {
                return false;
            }
        }
    }
    true
}

fn pullback_system<C: OpenRepairField>(
    sys: &LinearSys<C>,
    sub: &LinearSys<C>,
    n_src: usize,
    zero: &C,
    limits: &ShigureLimits,
) -> Result<LinearSys<C>, SilenceReason> {
    let mut out_mat = Vec::with_capacity(sys.0.len());
    let mut out_rhs = Vec::with_capacity(sys.1.len());
    for (row, b) in sys.0.iter().zip(&sys.1) {
        let mut new_row = vec![zero.zero_like(); n_src];
        let mut new_b = b.clone();
        for (k, a_k) in row.iter().enumerate() {
            if a_k.coeff_is_zero() {
                continue;
            }
            new_b = new_b.sub_ref(&a_k.mul_ref(&sub.1[k]));
            for (dst, s_entry) in new_row.iter_mut().zip(&sub.0[k]) {
                *dst = dst.add_ref(&a_k.mul_ref(s_entry));
                limits
                    .check_coeff(dst, "open_repair iso pullback")
                    .map_err(map_algebra_err)?;
            }
        }
        out_mat.push(new_row);
        out_rhs.push(new_b);
    }
    Ok((out_mat, out_rhs))
}

pub(super) fn verify_strict_iso_witness<C: OpenRepairField>(
    ir: &InternalReplaceSpec,
    iso: &StrictIsoWitnessSpec,
    scope_systems: &[ScopePairSys<C>],
    domain: &CoeffDomain,
    zero: &C,
    limits: &ShigureLimits,
) -> Result<(bool, String), SilenceReason> {
    if ir.before_side.internal_vars.len() != ir.after_side.internal_vars.len() {
        return Ok((
            false,
            "strict_iso cannot hold when before and after internal variable dimensions differ"
                .to_owned(),
        ));
    }
    let Some(fwd) = build_affine_substitution_matrix(
        &iso.forward,
        &ir.after_side.internal_vars,
        &ir.before_side.internal_vars,
        &ir.shared_vars,
        domain,
        zero,
        limits,
    )?
    else {
        return Ok((
            false,
            "strict_iso forward map is incomplete or nonlinear".to_owned(),
        ));
    };
    let Some(bwd) = build_affine_substitution_matrix(
        &iso.backward,
        &ir.before_side.internal_vars,
        &ir.after_side.internal_vars,
        &ir.shared_vars,
        domain,
        zero,
        limits,
    )?
    else {
        return Ok((
            false,
            "strict_iso backward map is incomplete or nonlinear".to_owned(),
        ));
    };

    let n_b = ir.before_side.internal_vars.len() + ir.shared_vars.len();
    let n_a = ir.after_side.internal_vars.len() + ir.shared_vars.len();
    let gf = compose_affine(&bwd, &fwd, n_b, zero, limits)?;
    let fg = compose_affine(&fwd, &bwd, n_a, zero, limits)?;
    if !is_identity_affine(&gf, zero) || !is_identity_affine(&fg, zero) {
        return Ok((
            false,
            "strict_iso forward and backward maps are not mutual inverses".to_owned(),
        ));
    }
    for (b_mat, b_rhs, a_mat, a_rhs) in scope_systems {
        let a_pull = pullback_system(&(a_mat.clone(), a_rhs.clone()), &fwd, n_b, zero, limits)?;
        let b_pull = pullback_system(&(b_mat.clone(), b_rhs.clone()), &bwd, n_a, zero, limits)?;
        if canonical_rref_aug(&a_pull.0, &a_pull.1, n_b, zero)?
            != canonical_rref_aug(b_mat, b_rhs, n_b, zero)?
            || canonical_rref_aug(&b_pull.0, &b_pull.1, n_a, zero)?
                != canonical_rref_aug(a_mat, a_rhs, n_a, zero)?
        {
            return Ok((
                false,
                "strict_iso does not preserve permitted repair equations across scopes".to_owned(),
            ));
        }
    }

    Ok((
        true,
        "strict_iso mutual inverse affine equivalence verified across all scopes".to_owned(),
    ))
}
