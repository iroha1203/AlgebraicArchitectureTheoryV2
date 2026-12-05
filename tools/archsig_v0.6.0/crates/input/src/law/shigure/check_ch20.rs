//! `shigure visibility` 宣言（AAT 第20章後半 §20.9–20.11）の静的意味検査。

use super::ast_ch20::*;
use super::ast_ext::ShigureScalarLit;
use super::ast_phase3::{RawOriginRef, ShigureOriginRef};
use super::check::{CResult, CoordCheckCtx, check_coeff_domain, check_member_coord_value};
use super::check_ch20_affine::check_affine;
use super::check_phase4_lift_artin::{check_p4_origins, p4_type_err};
use super::check_phase5_common::check_nonnegative_cost_lit;
use super::*;
use crate::law::ast::{Ident, Span};
use crate::law::check::{Checker, duplicate, full, reference};
use archsig_common::control::{Checkpoint, Control};
use archsig_common::json::InputError;
use std::collections::{HashMap, HashSet};

pub(super) fn check_all_ch20_tasks<E: InputError>(
    checker: &Checker<'_, E>,
    out: &mut CheckedShigureDecls,
    control: &Control,
) -> CResult<(), E> {
    let readings = checker.ast.clone();
    for (r_idx, r) in readings.iter().enumerate() {
        for d in &r.shigure_decls {
            if let ShigureDeclAst::Visibility(raw) = d {
                E::checkpoint(control, Checkpoint::LawSemantics)?;
                let checked =
                    check_visibility(raw.as_ref(), r_idx, &r.name.name, checker, control)?;
                out.visibility_tasks.insert(checked.name.clone(), checked);
            }
        }
    }
    Ok(())
}

fn check_visibility<E: InputError>(
    raw: &RawVisibilityTask,
    r_idx: usize,
    reading_name: &str,
    checker: &Checker<'_, E>,
    control: &Control,
) -> CResult<ShigureVisibilityTask, E> {
    let full_name = full(reading_name, &[&raw.name.name]);
    let context = format!("`shigure visibility` `{}`", raw.name.name);
    let coeff_domain = match &raw.domain {
        Some(dom) => check_coeff_domain(dom, control)?,
        None => ShigureCoeffDomain::Q,
    };
    let origins = check_p4_origins(&raw.origins, raw.span, &context)?;

    let coord_ctx = CoordCheckCtx {
        coeff_domain: &coeff_domain,
        r_idx,
        checker,
        control,
    };
    let mut seen_coords = HashSet::new();
    let mut observed_coords = Vec::with_capacity(raw.observed_coords.len());
    for c in &raw.observed_coords {
        E::checkpoint(control, Checkpoint::LawSemantics)?;
        if !seen_coords.insert(c.id.name.as_str()) {
            return duplicate(
                c.id.span,
                format!("duplicate coord `{}` in {context}", c.id.name),
            );
        }
        let val = check_member_coord_value(&c.value, &coord_ctx, c.span)?;
        observed_coords.push(ShigureVisibilityCoordSpec {
            id: c.id.name.clone(),
            value: val,
            span: c.span,
        });
    }

    let finite_table = raw
        .finite_table
        .as_ref()
        .map(|ft| check_finite_table(ft, control, &context))
        .transpose()?;
    let affine = raw
        .affine
        .as_ref()
        .map(|af| check_affine(af, &coeff_domain, control, &context))
        .transpose()?;

    Ok(ShigureVisibilityTask {
        name: full_name,
        reading: reading_name.to_owned(),
        coeff_domain,
        origins,
        observed_coords,
        nonlinear_out_of_scope: raw.nonlinear_out_of_scope,
        finite_table,
        affine,
        span: raw.span,
    })
}

pub(super) fn check_single_origin<E: InputError>(
    raw: Option<&RawOriginRef>,
    span: Span,
    context: &str,
) -> CResult<ShigureOriginRef, E> {
    let Some(r) = raw else {
        return p4_type_err(span, format!("{context} requires an explicit `origin`"));
    };
    let checked = check_p4_origins(std::slice::from_ref(r), span, context)?;
    Ok(checked.into_iter().next().unwrap())
}

pub(super) fn check_coords_cover<E: InputError>(
    global: &[Ident],
    patch_lists: &[(&str, &[Ident], Span)],
    block_span: Span,
    context: &str,
) -> CResult<Vec<String>, E> {
    if global.is_empty() {
        return p4_type_err(block_span, format!("{context} requires non-empty `coords`"));
    }
    let mut global_set = HashSet::new();
    let mut global_names = Vec::with_capacity(global.len());
    for g in global {
        if !global_set.insert(g.name.as_str()) {
            return duplicate(g.span, format!("duplicate coord `{}` in {context}", g.name));
        }
        global_names.push(g.name.clone());
    }
    if patch_lists.is_empty() {
        return p4_type_err(
            block_span,
            format!("{context} requires at least one `patch`"),
        );
    }
    let mut covered: HashSet<&str> = HashSet::new();
    for &(pname, pcoords, pspan) in patch_lists {
        if pcoords.is_empty() {
            return p4_type_err(
                pspan,
                format!("patch `{pname}` in {context} requires non-empty `coords`"),
            );
        }
        let mut local_seen = HashSet::new();
        for c in pcoords {
            if !global_set.contains(c.name.as_str()) {
                return reference(
                    c.span,
                    format!("unknown coord `{}` in patch `{pname}` of {context}", c.name),
                );
            }
            if !local_seen.insert(c.name.as_str()) {
                return duplicate(
                    c.span,
                    format!(
                        "duplicate coord `{}` in patch `{pname}` of {context}",
                        c.name
                    ),
                );
            }
            covered.insert(c.name.as_str());
        }
    }
    for g in global {
        if !covered.contains(g.name.as_str()) {
            return p4_type_err(
                g.span,
                format!(
                    "global coord `{}` is not covered by any patch in {context}",
                    g.name
                ),
            );
        }
    }
    Ok(global_names)
}

pub(super) fn check_supports<E: InputError>(
    supports: &[RawVisibilitySupportDecl],
    patch_coords: &HashMap<&str, HashSet<&str>>,
    global_coords: &HashSet<&str>,
    control: &Control,
    context: &str,
) -> CResult<Vec<ShigureVisibilitySupportDecl>, E> {
    let mut seen_ids = HashSet::new();
    let mut out = Vec::with_capacity(supports.len());
    for s in supports {
        E::checkpoint(control, Checkpoint::LawSemantics)?;
        if !seen_ids.insert((s.kind as u8, s.id.name.as_str())) {
            return duplicate(
                s.id.span,
                format!("duplicate support assignment `{}` in {context}", s.id.name),
            );
        }
        let Some(p_set) = patch_coords.get(s.patch.name.as_str()) else {
            return reference(
                s.patch.span,
                format!(
                    "unknown patch `{}` in support assignment `{}`",
                    s.patch.name, s.id.name
                ),
            );
        };
        let mut sup_out = Vec::with_capacity(s.support.len());
        for c in &s.support {
            if !global_coords.contains(c.name.as_str()) {
                return reference(
                    c.span,
                    format!("unknown coord `{}` in support of `{}`", c.name, s.id.name),
                );
            }
            if !p_set.contains(c.name.as_str()) {
                return p4_type_err(
                    c.span,
                    format!(
                        "support coord `{}` of `{}` escapes assigned patch `{}` (Construction 20.21)",
                        c.name, s.id.name, s.patch.name
                    ),
                );
            }
            sup_out.push(c.name.clone());
        }
        out.push(ShigureVisibilitySupportDecl {
            kind: s.kind,
            id: s.id.name.clone(),
            support: sup_out,
            patch: s.patch.name.clone(),
            span: s.span,
        });
    }
    Ok(out)
}

pub(super) fn check_partial_costs<E: InputError>(
    costs: &[Option<&(ShigureScalarLit, Span)>],
    span: Span,
    context: &str,
) -> CResult<bool, E> {
    let any_cost = costs.iter().any(Option::is_some);
    let all_cost = costs.iter().all(Option::is_some);
    if any_cost && !all_cost {
        return p4_type_err(
            span,
            format!("{context}: partial `cost` specification across candidates is forbidden"),
        );
    }
    for (lit, cspan) in costs.iter().flatten() {
        check_nonnegative_cost_lit(lit, *cspan, context)?;
    }
    Ok(all_cost)
}

// ---- 有限表静的検査 ----

type PatchRowLookup<'a> = HashMap<&'a str, HashMap<&'a str, &'a [String]>>;

fn check_row_map<E: InputError>(
    patch: &str,
    entries: &[RawRowOutputEntry],
    patch_rows: &PatchRowLookup<'_>,
    span: Span,
    context: &str,
) -> CResult<(CheckedRowOutputMap, usize), E> {
    let Some(rows) = patch_rows.get(patch) else {
        return reference(span, format!("unknown patch `{patch}` in {context}"));
    };
    let mut seen = HashSet::new();
    let mut out = Vec::with_capacity(entries.len());
    let mut expected_arity: Option<usize> = None;
    for (rid, vals, rspan) in entries {
        if !rows.contains_key(rid.name.as_str()) {
            return reference(
                rid.span,
                format!(
                    "unknown row `{}` for patch `{patch}` in {context}",
                    rid.name
                ),
            );
        }
        if !seen.insert(rid.name.as_str()) {
            return duplicate(
                rid.span,
                format!(
                    "duplicate row `{}` for patch `{patch}` in {context}",
                    rid.name
                ),
            );
        }
        if let Some(a) = expected_arity {
            if vals.len() != a {
                return p4_type_err(
                    *rspan,
                    format!(
                        "row `{}` output arity {} differs from {a} in {context}",
                        rid.name,
                        vals.len()
                    ),
                );
            }
        } else {
            expected_arity = Some(vals.len());
        }
        out.push((
            rid.name.clone(),
            vals.iter().map(|(s, _)| s.clone()).collect(),
        ));
    }
    if seen.len() != rows.len() {
        return p4_type_err(
            span,
            format!(
                "{context} for patch `{patch}` covers {} rows, expected {}",
                seen.len(),
                rows.len()
            ),
        );
    }
    Ok((out, expected_arity.unwrap_or(0)))
}

#[allow(clippy::too_many_arguments)]
fn check_table_shared_pair<E: InputError>(
    p1: &Ident,
    p2: &Ident,
    left_patch: Option<&Ident>,
    left_map: &[RawRowOutputEntry],
    right_patch: Option<&Ident>,
    right_map: &[RawRowOutputEntry],
    patch_coord_order: &HashMap<&str, &[String]>,
    patch_rows: &PatchRowLookup<'_>,
    span: Span,
    context: &str,
) -> CResult<(CheckedRowOutputMap, CheckedRowOutputMap), E> {
    if p1.name == p2.name {
        return p4_type_err(p2.span, format!("{context} requires distinct patches"));
    }
    let Some(c1) = patch_coord_order.get(p1.name.as_str()) else {
        return reference(p1.span, format!("unknown patch `{}` in {context}", p1.name));
    };
    let Some(c2) = patch_coord_order.get(p2.name.as_str()) else {
        return reference(p2.span, format!("unknown patch `{}` in {context}", p2.name));
    };
    let shared: Vec<&str> = c1
        .iter()
        .filter(|x| c2.iter().any(|y| y == *x))
        .map(String::as_str)
        .collect();
    if shared.is_empty() {
        return p4_type_err(
            span,
            format!(
                "{context} patches `{}` and `{}` share no coordinates",
                p1.name, p2.name
            ),
        );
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
            format!(
                "{context} `left` patch `{}` must match `{}`",
                lp.name, p1.name
            ),
        );
    }
    if rp.name != p2.name {
        return p4_type_err(
            rp.span,
            format!(
                "{context} `right` patch `{}` must match `{}`",
                rp.name, p2.name
            ),
        );
    }

    let (l_checked, l_arity) = check_row_map(&p1.name, left_map, patch_rows, span, context)?;
    let (r_checked, r_arity) = check_row_map(&p2.name, right_map, patch_rows, span, context)?;
    if !l_checked.is_empty() && !r_checked.is_empty() && l_arity != r_arity {
        return p4_type_err(
            span,
            format!("{context} left/right output arities differ ({l_arity} vs {r_arity})"),
        );
    }

    // Construction 20.21: 共有読取り u_ij は共有座標 W_ij のみによる単一の写像でなければならない。
    let idx1: Vec<usize> = shared
        .iter()
        .map(|s| c1.iter().position(|c| c == s).unwrap())
        .collect();
    let idx2: Vec<usize> = shared
        .iter()
        .map(|s| c2.iter().position(|c| c == s).unwrap())
        .collect();
    let rows1 = &patch_rows[p1.name.as_str()];
    let rows2 = &patch_rows[p2.name.as_str()];
    let mut shared_fn: HashMap<Vec<String>, Vec<String>> = HashMap::new();

    for (rid, out_vec) in &l_checked {
        let key: Vec<String> = idx1
            .iter()
            .map(|&i| rows1[rid.as_str()][i].clone())
            .collect();
        if let Some(prev) = shared_fn.get(&key) {
            if prev != out_vec {
                return p4_type_err(
                    span,
                    format!(
                        "{context}: left side `{}` fails to factor through shared coords (non-functional map on overlap)",
                        p1.name
                    ),
                );
            }
        } else {
            shared_fn.insert(key, out_vec.clone());
        }
    }
    for (rid, out_vec) in &r_checked {
        let key: Vec<String> = idx2
            .iter()
            .map(|&i| rows2[rid.as_str()][i].clone())
            .collect();
        if let Some(prev) = shared_fn.get(&key) {
            if prev != out_vec {
                return p4_type_err(
                    span,
                    format!(
                        "{context}: right side `{}` disagrees with left side on shared coordinates (Construction 20.21 requires single shared map u_ij)",
                        p2.name
                    ),
                );
            }
        } else {
            shared_fn.insert(key, out_vec.clone());
        }
    }
    Ok((l_checked, r_checked))
}

fn check_finite_table<E: InputError>(
    raw: &RawVisibilityFiniteTableSpec,
    control: &Control,
    context: &str,
) -> CResult<ShigureVisibilityFiniteTableSpec, E> {
    let ft_ctx = format!("{context}.finite_table");
    let patch_list: Vec<(&str, &[Ident], Span)> = raw
        .patches
        .iter()
        .map(|p| (p.id.name.as_str(), p.coords.as_slice(), p.span))
        .collect();
    let global_names = check_coords_cover(&raw.coords, &patch_list, raw.span, &ft_ctx)?;

    let mut seen_patches = HashSet::new();
    let mut patches = Vec::with_capacity(raw.patches.len());
    for p in &raw.patches {
        E::checkpoint(control, Checkpoint::LawSemantics)?;
        if !seen_patches.insert(p.id.name.as_str()) {
            return duplicate(
                p.id.span,
                format!("duplicate patch `{}` in {ft_ctx}", p.id.name),
            );
        }
        let n_coords = p.coords.len();
        if p.rows.is_empty() {
            return p4_type_err(
                p.span,
                format!(
                    "patch `{}` must contain at least one row in {ft_ctx}",
                    p.id.name
                ),
            );
        }
        let mut seen_rows = HashSet::new();
        let mut eval_arity: Option<usize> = None;
        let mut pub_arity: Option<usize> = None;
        let mut rows_out = Vec::with_capacity(p.rows.len());
        for r in &p.rows {
            if !seen_rows.insert(r.id.name.as_str()) {
                return duplicate(
                    r.id.span,
                    format!("duplicate row `{}` in patch `{}`", r.id.name, p.id.name),
                );
            }
            if r.values.len() != n_coords {
                return p4_type_err(
                    r.span,
                    format!(
                        "row `{}` values len {} != patch `{}` coords len {n_coords}",
                        r.id.name,
                        r.values.len(),
                        p.id.name
                    ),
                );
            }
            if let Some(ea) = eval_arity {
                if r.eval.len() != ea {
                    return p4_type_err(r.span, format!("row `{}` eval arity mismatch", r.id.name));
                }
            } else {
                eval_arity = Some(r.eval.len());
            }
            if let Some(pa) = pub_arity {
                if r.pub_vals.len() != pa {
                    return p4_type_err(r.span, format!("row `{}` pub arity mismatch", r.id.name));
                }
            } else {
                pub_arity = Some(r.pub_vals.len());
            }
            rows_out.push(ShigureVisibilityTableRow {
                id: r.id.name.clone(),
                values: r.values.iter().map(|(s, _)| s.clone()).collect(),
                eval: r.eval.iter().map(|(s, _)| s.clone()).collect(),
                ok: r.ok,
                pub_vals: r.pub_vals.iter().map(|(s, _)| s.clone()).collect(),
                span: r.span,
            });
        }
        patches.push(ShigureVisibilityTablePatch {
            id: p.id.name.clone(),
            coords: p.coords.iter().map(|c| c.name.clone()).collect(),
            rows: rows_out,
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
        &ft_ctx,
    )?;

    let patch_coord_order: HashMap<&str, &[String]> = patches
        .iter()
        .map(|p| (p.id.as_str(), p.coords.as_slice()))
        .collect();
    let patch_rows: PatchRowLookup<'_> = patches
        .iter()
        .map(|p| {
            (
                p.id.as_str(),
                p.rows
                    .iter()
                    .map(|r| (r.id.as_str(), r.values.as_slice()))
                    .collect(),
            )
        })
        .collect();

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
        let (left_map, right_map) = check_table_shared_pair(
            &sr.p1,
            &sr.p2,
            sr.left_patch.as_ref(),
            &sr.left_map,
            sr.right_patch.as_ref(),
            &sr.right_map,
            &patch_coord_order,
            &patch_rows,
            sr.span,
            &sr_ctx,
        )?;
        shared_readouts.push(ShigureVisibilityTableSharedReadout {
            id: sr.id.name.clone(),
            p1: sr.p1.name.clone(),
            p2: sr.p2.name.clone(),
            left_map,
            right_map,
            span: sr.span,
        });
    }

    let cost_refs: Vec<Option<&(ShigureScalarLit, Span)>> =
        raw.candidates.iter().map(|c| c.cost.as_ref()).collect();
    check_partial_costs(&cost_refs, raw.span, &ft_ctx)?;

    let mut seen_cands = HashSet::new();
    let mut candidates = Vec::with_capacity(raw.candidates.len());
    for cand in &raw.candidates {
        if !seen_cands.insert(cand.id.name.as_str()) {
            return duplicate(
                cand.id.span,
                format!("duplicate candidate `{}` in {ft_ctx}", cand.id.name),
            );
        }
        let c_ctx = format!("{ft_ctx}.candidate `{}`", cand.id.name);
        let origin = check_single_origin(cand.origin.as_ref(), cand.span, &c_ctx)?;
        let kind = match &cand.kind {
            RawVisibilityTableCandidateKind::Local { patch, map } => {
                let (m, _) = check_row_map(&patch.name, map, &patch_rows, cand.span, &c_ctx)?;
                ShigureVisibilityTableCandidateKind::Local {
                    patch: patch.name.clone(),
                    map: m,
                }
            }
            RawVisibilityTableCandidateKind::Shared {
                p1,
                p2,
                left_patch,
                left_map,
                right_patch,
                right_map,
            } => {
                let (l_map, r_map) = check_table_shared_pair(
                    p1,
                    p2,
                    left_patch.as_ref(),
                    left_map,
                    right_patch.as_ref(),
                    right_map,
                    &patch_coord_order,
                    &patch_rows,
                    cand.span,
                    &c_ctx,
                )?;
                ShigureVisibilityTableCandidateKind::Shared {
                    p1: p1.name.clone(),
                    p2: p2.name.clone(),
                    left_map: l_map,
                    right_map: r_map,
                }
            }
        };
        candidates.push(ShigureVisibilityTableCandidate {
            id: cand.id.name.clone(),
            cost: cand.cost.as_ref().map(|(l, _)| l.clone()),
            origin,
            kind,
            span: cand.span,
        });
    }

    Ok(ShigureVisibilityFiniteTableSpec {
        coords: global_names,
        patches,
        supports,
        shared_readouts,
        candidates,
        span: raw.span,
    })
}
