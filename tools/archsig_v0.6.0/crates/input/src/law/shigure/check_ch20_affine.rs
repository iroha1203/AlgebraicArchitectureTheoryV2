//! `shigure visibility` 宣言（AAT 第20章後半 §20.9–20.11）のアフィン変更族静的意味検査。

use super::ast_ch20::*;
use super::ast_ext::ShigureScalarLit;
use super::check::CResult;
use super::check_ch20::{
    check_coords_cover, check_partial_costs, check_single_origin, check_supports,
};
use super::check_ext_common::check_scalar_lit;
use super::check_phase4_lift_artin::p4_type_err;
use super::*;
use crate::law::ast::{Ident, Span};
use crate::law::check::{duplicate, reference};
use archsig_common::control::{Checkpoint, Control};
use archsig_common::json::InputError;
use num_bigint::BigInt;
use std::collections::{HashMap, HashSet};

fn check_lit_vec<E: InputError>(
    vec: &[ShigureScalarLit],
    domain: &ShigureCoeffDomain,
    span: Span,
    control: &Control,
) -> CResult<(), E> {
    for lit in vec {
        check_scalar_lit(lit, domain, span, control)?;
    }
    Ok(())
}

fn check_lit_matrix_cols<E: InputError>(
    mat: &[Vec<ShigureScalarLit>],
    expected_cols: usize,
    domain: &ShigureCoeffDomain,
    span: Span,
    control: &Control,
    context: &str,
) -> CResult<(), E> {
    for (r_i, row) in mat.iter().enumerate() {
        if row.len() != expected_cols {
            return p4_type_err(
                span,
                format!(
                    "{context}: matrix row {r_i} has {} cols, expected {expected_cols}",
                    row.len()
                ),
            );
        }
        check_lit_vec(row, domain, span, control)?;
    }
    Ok(())
}

fn scalar_equal(a: &ShigureScalarLit, b: &ShigureScalarLit, domain: &ShigureCoeffDomain) -> bool {
    match (a, b, domain) {
        (ShigureScalarLit::Int(x), ShigureScalarLit::Int(y), ShigureCoeffDomain::Z) => x == y,
        (ShigureScalarLit::Int(x), ShigureScalarLit::Int(y), ShigureCoeffDomain::Fp(p)) => {
            let mod_bi = BigInt::from_biguint(num_bigint::Sign::Plus, p.clone());
            let rx = ((x % &mod_bi) + &mod_bi) % &mod_bi;
            let ry = ((y % &mod_bi) + &mod_bi) % &mod_bi;
            rx == ry
        }
        (ShigureScalarLit::Fp { value: v1, .. }, ShigureScalarLit::Fp { value: v2, .. }, _) => {
            v1 == v2
        }
        _ => {
            let to_q = |lit: &ShigureScalarLit| -> Option<(BigInt, BigInt)> {
                match lit {
                    ShigureScalarLit::Int(n) => Some((n.clone(), BigInt::from(1))),
                    ShigureScalarLit::Rat { num, den } if *den > BigInt::from(0) => {
                        Some((num.clone(), den.clone()))
                    }
                    _ => None,
                }
            };
            match (to_q(a), to_q(b)) {
                (Some((n1, d1)), Some((n2, d2))) => &n1 * &d2 == &n2 * &d1,
                _ => a == b,
            }
        }
    }
}

fn matrices_equal(
    a: &[Vec<ShigureScalarLit>],
    b: &[Vec<ShigureScalarLit>],
    domain: &ShigureCoeffDomain,
) -> bool {
    a.len() == b.len()
        && a.iter().zip(b).all(|(ra, rb)| {
            ra.len() == rb.len() && ra.iter().zip(rb).all(|(x, y)| scalar_equal(x, y, domain))
        })
}

#[allow(clippy::too_many_arguments)]
fn check_affine_shared_pair<E: InputError>(
    p1: &Ident,
    p2: &Ident,
    on_coords: &[Ident],
    left_patch: Option<&Ident>,
    left_matrix: &[Vec<ShigureScalarLit>],
    right_patch: Option<&Ident>,
    right_matrix: &[Vec<ShigureScalarLit>],
    patch_coords: &HashMap<&str, HashSet<&str>>,
    domain: &ShigureCoeffDomain,
    span: Span,
    control: &Control,
    context: &str,
) -> CResult<(Vec<String>, Vec<Vec<ShigureScalarLit>>), E> {
    if p1.name == p2.name {
        return p4_type_err(p2.span, format!("{context} requires distinct patches"));
    }
    let Some(s1) = patch_coords.get(p1.name.as_str()) else {
        return reference(p1.span, format!("unknown patch `{}` in {context}", p1.name));
    };
    let Some(s2) = patch_coords.get(p2.name.as_str()) else {
        return reference(p2.span, format!("unknown patch `{}` in {context}", p2.name));
    };
    let mut seen_on = HashSet::new();
    let mut on_names = Vec::with_capacity(on_coords.len());
    for c in on_coords {
        if !seen_on.insert(c.name.as_str()) {
            return duplicate(
                c.span,
                format!("duplicate coord `{}` in `on` of {context}", c.name),
            );
        }
        if !s1.contains(c.name.as_str()) || !s2.contains(c.name.as_str()) {
            return p4_type_err(
                c.span,
                format!(
                    "coord `{}` in `on` of {context} must be shared by `{}` and `{}`",
                    c.name, p1.name, p2.name
                ),
            );
        }
        on_names.push(c.name.clone());
    }
    if on_names.is_empty() {
        return p4_type_err(span, format!("{context} requires non-empty `on` coords"));
    }
    let Some(lp) = left_patch else {
        return p4_type_err(
            span,
            format!("{context} requires `left` side for `{}`", p1.name),
        );
    };
    let Some(rp) = right_patch else {
        return p4_type_err(
            span,
            format!("{context} requires `right` side for `{}`", p2.name),
        );
    };
    if lp.name != p1.name {
        return p4_type_err(
            lp.span,
            format!("{context} `left` patch must match `{}`", p1.name),
        );
    }
    if rp.name != p2.name {
        return p4_type_err(
            rp.span,
            format!("{context} `right` patch must match `{}`", p2.name),
        );
    }
    check_lit_matrix_cols(
        left_matrix,
        on_names.len(),
        domain,
        span,
        control,
        &format!("{context}.left"),
    )?;
    check_lit_matrix_cols(
        right_matrix,
        on_names.len(),
        domain,
        span,
        control,
        &format!("{context}.right"),
    )?;
    if !matrices_equal(left_matrix, right_matrix, domain) {
        return p4_type_err(
            span,
            format!(
                "{context}: `left` and `right` shared readout matrices must be equal (Construction 20.21)"
            ),
        );
    }
    Ok((on_names, left_matrix.to_vec()))
}

pub(super) fn check_affine<E: InputError>(
    raw: &RawVisibilityAffineSpec,
    domain: &ShigureCoeffDomain,
    control: &Control,
    context: &str,
) -> CResult<ShigureVisibilityAffineSpec, E> {
    let af_ctx = format!("{context}.affine");
    let patch_list: Vec<(&str, &[Ident], Span)> = raw
        .patches
        .iter()
        .map(|p| (p.id.name.as_str(), p.coords.as_slice(), p.span))
        .collect();
    let global_names = check_coords_cover(&raw.coords, &patch_list, raw.span, &af_ctx)?;

    let mut seen_patches = HashSet::new();
    let mut patches = Vec::with_capacity(raw.patches.len());
    for p in &raw.patches {
        E::checkpoint(control, Checkpoint::LawSemantics)?;
        if !seen_patches.insert(p.id.name.as_str()) {
            return duplicate(
                p.id.span,
                format!("duplicate patch `{}` in {af_ctx}", p.id.name),
            );
        }
        let n_i = p.coords.len();
        if p.base_point.len() != n_i {
            return p4_type_err(
                p.span,
                format!(
                    "patch `{}` base_point len {} != coords len {n_i}",
                    p.id.name,
                    p.base_point.len()
                ),
            );
        }
        check_lit_vec(&p.base_point, domain, p.span, control)?;

        let dir_mat = if p.direction_matrix.is_empty() {
            vec![Vec::new(); n_i]
        } else {
            if p.direction_matrix.len() != n_i {
                return p4_type_err(
                    p.span,
                    format!(
                        "patch `{}` direction_matrix rows {} != coords len {n_i}",
                        p.id.name,
                        p.direction_matrix.len()
                    ),
                );
            }
            let m_i = p.direction_matrix[0].len();
            check_lit_matrix_cols(
                &p.direction_matrix,
                m_i,
                domain,
                p.span,
                control,
                &format!("{af_ctx}.patch `{}`.direction_matrix", p.id.name),
            )?;
            p.direction_matrix.clone()
        };

        if p.eval_matrix.len() != p.eval_offset.len() {
            return p4_type_err(
                p.span,
                format!(
                    "patch `{}` eval_matrix rows {} != eval_offset len {}",
                    p.id.name,
                    p.eval_matrix.len(),
                    p.eval_offset.len()
                ),
            );
        }
        check_lit_matrix_cols(
            &p.eval_matrix,
            n_i,
            domain,
            p.span,
            control,
            &format!("{af_ctx}.patch `{}`.eval_matrix", p.id.name),
        )?;
        check_lit_vec(&p.eval_offset, domain, p.span, control)?;
        check_lit_matrix_cols(
            &p.pub_matrix,
            n_i,
            domain,
            p.span,
            control,
            &format!("{af_ctx}.patch `{}`.pub_matrix", p.id.name),
        )?;

        patches.push(ShigureVisibilityAffinePatch {
            id: p.id.name.clone(),
            coords: p.coords.iter().map(|c| c.name.clone()).collect(),
            base_point: p.base_point.clone(),
            direction_matrix: dir_mat,
            eval_matrix: p.eval_matrix.clone(),
            eval_offset: p.eval_offset.clone(),
            pub_matrix: p.pub_matrix.clone(),
            span: p.span,
        });
    }

    let global_set: HashSet<&str> = global_names.iter().map(String::as_str).collect();
    let patch_coord_sets: HashMap<&str, HashSet<&str>> = patches
        .iter()
        .map(|p| {
            (
                p.id.as_str(),
                p.coords.iter().map(String::as_str).collect::<HashSet<_>>(),
            )
        })
        .collect();
    let supports = check_supports(
        &raw.supports,
        &patch_coord_sets,
        &global_set,
        control,
        &af_ctx,
    )?;

    let mut seen_shared = HashSet::new();
    let mut shared_readouts = Vec::with_capacity(raw.shared_readouts.len());
    for sr in &raw.shared_readouts {
        if !seen_shared.insert(sr.id.name.as_str()) {
            return duplicate(
                sr.id.span,
                format!("duplicate shared_readout `{}`", sr.id.name),
            );
        }
        let sr_ctx = format!("`shared_readout` `{}`", sr.id.name);
        let (on_coords, matrix) = check_affine_shared_pair(
            &sr.p1,
            &sr.p2,
            &sr.on_coords,
            sr.left_patch.as_ref(),
            &sr.left_matrix,
            sr.right_patch.as_ref(),
            &sr.right_matrix,
            &patch_coord_sets,
            domain,
            sr.span,
            control,
            &sr_ctx,
        )?;
        shared_readouts.push(ShigureVisibilityAffineSharedReadout {
            id: sr.id.name.clone(),
            p1: sr.p1.name.clone(),
            p2: sr.p2.name.clone(),
            on_coords,
            matrix,
            span: sr.span,
        });
    }

    let cost_refs: Vec<Option<&(ShigureScalarLit, Span)>> =
        raw.candidates.iter().map(|c| c.cost.as_ref()).collect();
    check_partial_costs(&cost_refs, raw.span, &af_ctx)?;

    let mut seen_cands = HashSet::new();
    let mut candidates = Vec::with_capacity(raw.candidates.len());
    for cand in &raw.candidates {
        if !seen_cands.insert(cand.id.name.as_str()) {
            return duplicate(
                cand.id.span,
                format!("duplicate candidate `{}` in {af_ctx}", cand.id.name),
            );
        }
        let c_ctx = format!("{af_ctx}.candidate `{}`", cand.id.name);
        let origin = check_single_origin(cand.origin.as_ref(), cand.span, &c_ctx)?;
        let kind = match &cand.kind {
            RawVisibilityAffineCandidateKind::Local { patch, matrix } => {
                let Some(p_set) = patch_coord_sets.get(patch.name.as_str()) else {
                    return reference(
                        patch.span,
                        format!("unknown patch `{}` in {c_ctx}", patch.name),
                    );
                };
                check_lit_matrix_cols(matrix, p_set.len(), domain, cand.span, control, &c_ctx)?;
                ShigureVisibilityAffineCandidateKind::Local {
                    patch: patch.name.clone(),
                    matrix: matrix.clone(),
                }
            }
            RawVisibilityAffineCandidateKind::Shared {
                p1,
                p2,
                on_coords,
                left_patch,
                left_matrix,
                right_patch,
                right_matrix,
            } => {
                let (on_names, matrix) = check_affine_shared_pair(
                    p1,
                    p2,
                    on_coords,
                    left_patch.as_ref(),
                    left_matrix,
                    right_patch.as_ref(),
                    right_matrix,
                    &patch_coord_sets,
                    domain,
                    cand.span,
                    control,
                    &c_ctx,
                )?;
                ShigureVisibilityAffineCandidateKind::Shared {
                    p1: p1.name.clone(),
                    p2: p2.name.clone(),
                    on_coords: on_names,
                    matrix,
                }
            }
        };
        candidates.push(ShigureVisibilityAffineCandidate {
            id: cand.id.name.clone(),
            cost: cand.cost.as_ref().map(|(l, _)| l.clone()),
            origin,
            kind,
            span: cand.span,
        });
    }

    Ok(ShigureVisibilityAffineSpec {
        coords: global_names,
        patches,
        supports,
        shared_readouts,
        candidates,
        span: raw.span,
    })
}
