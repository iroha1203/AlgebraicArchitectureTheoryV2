//! `shigure open_repair` 宣言（AAT 第11章 §11.12）の静的意味検査。

use super::ast_ch11::*;
use super::check::{
    CResult, CoordCheckCtx, LiteralDomainRule, check_coeff_domain, check_member_coord_value,
    check_poly_literals, check_poly_vars,
};
use super::check_phase4_lift_artin::{check_p4_origins, p4_type_err};
use super::*;
use crate::law::ast::{Ident, Span};
use crate::law::check::{Checker, duplicate, reference};
use archsig_common::control::{Checkpoint, Control};
use archsig_common::json::InputError;
use std::collections::{BTreeMap, HashMap, HashSet};

pub(super) fn check_all_ch11_tasks<E: InputError>(
    checker: &Checker<'_, E>,
    out: &mut CheckedShigureDecls,
    control: &Control,
) -> CResult<(), E> {
    let readings = checker.ast.clone();
    for (r_idx, r) in readings.iter().enumerate() {
        for d in &r.shigure_decls {
            if let ShigureDeclAst::OpenRepair(raw) = d {
                E::checkpoint(control, Checkpoint::LawSemantics)?;
                let checked =
                    check_open_repair(raw.as_ref(), r_idx, &r.name.name, checker, control)?;
                out.open_repair_tasks.insert(checked.name.clone(), checked);
            }
        }
    }
    Ok(())
}

fn check_open_repair<E: InputError>(
    raw: &RawOpenRepairTask,
    r_idx: usize,
    reading_name: &str,
    checker: &Checker<'_, E>,
    control: &Control,
) -> CResult<ShigureOpenRepairTask, E> {
    let full_name = crate::law::check::full(reading_name, &[&raw.name.name]);
    let context = format!("`shigure open_repair` `{}`", raw.name.name);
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
    let mut coord_names = HashSet::new();
    let mut observed_coords = Vec::with_capacity(raw.observed_coords.len());
    for c in &raw.observed_coords {
        E::checkpoint(control, Checkpoint::LawSemantics)?;
        if !seen_coords.insert(c.id.name.as_str()) {
            return duplicate(
                c.id.span,
                format!("duplicate coord `{}` in {context}", c.id.name),
            );
        }
        coord_names.insert(c.id.name.clone());
        let val = check_member_coord_value(&c.value, &coord_ctx, c.span)?;
        observed_coords.push(ShigureOpenRepairCoordSpec {
            id: c.id.name.clone(),
            value: val,
            span: c.span,
        });
    }

    let closed_impossibility = match &raw.closed_impossibility {
        Some(ci) => Some(check_closed_impossibility(ci, &coord_ctx, control)?),
        None => None,
    };
    let internal_replace = match &raw.internal_replace {
        Some(ir) => Some(check_internal_replace(
            ir,
            &coord_names,
            &coord_ctx,
            &coeff_domain,
            control,
        )?),
        None => None,
    };
    if closed_impossibility.is_none() && internal_replace.is_none() {
        return p4_type_err(
            raw.span,
            format!("{context} requires `closed_impossibility` or `internal_replace`"),
        );
    }

    Ok(ShigureOpenRepairTask {
        name: full_name,
        reading: reading_name.to_owned(),
        coeff_domain,
        origins,
        observed_coords,
        closed_impossibility,
        internal_replace,
        span: raw.span,
    })
}

fn check_unique_idents<E: InputError>(
    items: &[Ident],
    label: &str,
) -> CResult<(Vec<String>, HashSet<String>), E> {
    let mut set = HashSet::new();
    let mut out = Vec::with_capacity(items.len());
    for id in items {
        if !set.insert(id.name.clone()) {
            return duplicate(id.span, format!("duplicate `{}` in {label}", id.name));
        }
        out.push(id.name.clone());
    }
    Ok((out, set))
}

struct EdgeCheckState<'a> {
    vertex_set: &'a HashSet<String>,
    edge_names: &'a mut HashSet<String>,
    edge_endpoints: &'a mut HashMap<String, (String, String)>,
    d: usize,
    label: &'a str,
}

fn check_edges<E: InputError>(
    raw_edges: &[RawOpenRepairEdge],
    state: &mut EdgeCheckState<'_>,
    coord_ctx: &CoordCheckCtx<'_, '_, E>,
    control: &Control,
) -> CResult<Vec<ShigureOpenRepairEdge>, E> {
    let mut out = Vec::with_capacity(raw_edges.len());
    for e in raw_edges {
        E::checkpoint(control, Checkpoint::LawSemantics)?;
        if !state.edge_names.insert(e.name.name.clone()) {
            return duplicate(
                e.name.span,
                format!("duplicate edge `{}` in {}", e.name.name, state.label),
            );
        }
        if e.role == OpenRepairEdgeRole::Fixed {
            if e.allowed_local == Some(true) {
                return p4_type_err(
                    e.span,
                    format!(
                        "fixed edge `{}` cannot set `local_allowed = true`",
                        e.name.name
                    ),
                );
            }
            if e.allowed_ambient == Some(true) {
                return p4_type_err(
                    e.span,
                    format!(
                        "fixed edge `{}` cannot set `ambient_allowed = true`",
                        e.name.name
                    ),
                );
            }
        }
        if !state.vertex_set.contains(&e.src.name) {
            return reference(
                e.src.span,
                format!(
                    "unknown source vertex `{}` on edge `{}`",
                    e.src.name, e.name.name
                ),
            );
        }
        if !state.vertex_set.contains(&e.dst.name) {
            return reference(
                e.dst.span,
                format!(
                    "unknown target vertex `{}` on edge `{}`",
                    e.dst.name, e.name.name
                ),
            );
        }
        let transport = match &e.transport {
            Some(rows) => {
                if rows.len() != state.d {
                    return p4_type_err(
                        e.span,
                        format!(
                            "edge `{}` transport matrix has {} rows, expected kernel_dim={}",
                            e.name.name,
                            rows.len(),
                            state.d
                        ),
                    );
                }
                let mut checked_rows = Vec::with_capacity(state.d);
                for (r_idx, row) in rows.iter().enumerate() {
                    if row.len() != state.d {
                        return p4_type_err(
                            e.span,
                            format!(
                                "edge `{}` transport row {r_idx} has length {}, expected {}",
                                e.name.name,
                                row.len(),
                                state.d
                            ),
                        );
                    }
                    let mut checked_row = Vec::with_capacity(state.d);
                    for val in row {
                        checked_row.push(check_member_coord_value(val, coord_ctx, e.span)?);
                    }
                    checked_rows.push(checked_row);
                }
                Some(checked_rows)
            }
            None => None,
        };
        state.edge_endpoints.insert(
            e.name.name.clone(),
            (e.src.name.clone(), e.dst.name.clone()),
        );
        out.push(ShigureOpenRepairEdge {
            name: e.name.name.clone(),
            src: e.src.name.clone(),
            dst: e.dst.name.clone(),
            role: e.role,
            allowed_local: e.allowed_local,
            allowed_ambient: e.allowed_ambient,
            transport,
            span: e.span,
        });
    }
    Ok(out)
}

fn check_path_endpoints<E: InputError>(
    path: &[Ident],
    edge_endpoints: &HashMap<String, (String, String)>,
    face_name: &str,
    side: &str,
    face_span: Span,
) -> CResult<(String, String), E> {
    if path.is_empty() {
        return p4_type_err(
            face_span,
            format!("face `{face_name}` {side} path cannot be empty"),
        );
    }
    let mut cur_start = String::new();
    let mut cur_end = String::new();
    for (idx, eid) in path.iter().enumerate() {
        let Some((src, dst)) = edge_endpoints.get(&eid.name) else {
            return reference(
                eid.span,
                format!(
                    "non-closed sub-presentation: face `{face_name}` {side} references undeclared edge `{}`",
                    eid.name
                ),
            );
        };
        if idx == 0 {
            cur_start = src.clone();
            cur_end = dst.clone();
        } else {
            if &cur_end != src {
                return p4_type_err(
                    eid.span,
                    format!(
                        "face `{face_name}` {side} path discontinuity before `{}`: expected vertex `{cur_end}`, got `{src}`",
                        eid.name
                    ),
                );
            }
            cur_end = dst.clone();
        }
    }
    Ok((cur_start, cur_end))
}

fn check_faces<E: InputError>(
    raw_faces: &[RawOpenRepairFace],
    edge_endpoints: &HashMap<String, (String, String)>,
    existing_face_names: &mut HashSet<String>,
    d: usize,
    coord_ctx: &CoordCheckCtx<'_, '_, E>,
    control: &Control,
    label: &str,
) -> CResult<Vec<ShigureOpenRepairFace>, E> {
    let mut out = Vec::with_capacity(raw_faces.len());
    for f in raw_faces {
        E::checkpoint(control, Checkpoint::LawSemantics)?;
        if !existing_face_names.insert(f.name.name.clone()) {
            return duplicate(
                f.name.span,
                format!("duplicate face `{}` in {label}", f.name.name),
            );
        }
        let (l_s, l_t) =
            check_path_endpoints(&f.lhs_path, edge_endpoints, &f.name.name, "lhs", f.span)?;
        let (r_s, r_t) =
            check_path_endpoints(&f.rhs_path, edge_endpoints, &f.name.name, "rhs", f.span)?;
        if l_s != r_s || l_t != r_t {
            return p4_type_err(
                f.span,
                format!(
                    "face `{}` boundary vertices disagree: lhs ({l_s} -> {l_t}) != rhs ({r_s} -> {r_t})",
                    f.name.name
                ),
            );
        }
        if f.defect.len() != d {
            return p4_type_err(
                f.span,
                format!(
                    "face `{}` defect length {} does not match kernel_dim={d}",
                    f.name.name,
                    f.defect.len()
                ),
            );
        }
        let mut defect = Vec::with_capacity(d);
        for val in &f.defect {
            defect.push(check_member_coord_value(val, coord_ctx, f.span)?);
        }
        out.push(ShigureOpenRepairFace {
            name: f.name.name.clone(),
            lhs_path: f.lhs_path.iter().map(|i| i.name.clone()).collect(),
            rhs_path: f.rhs_path.iter().map(|i| i.name.clone()).collect(),
            fixed: f.fixed,
            defect,
            span: f.span,
        });
    }
    Ok(out)
}

fn check_closed_impossibility<E: InputError>(
    raw: &RawClosedImpossibilitySpec,
    coord_ctx: &CoordCheckCtx<'_, '_, E>,
    control: &Control,
) -> CResult<ShigureClosedImpossibilitySpec, E> {
    let kernel_dim = match raw.kernel_dim {
        Some((0, sp)) => return p4_type_err(sp, "`kernel_dim` must be >= 1"),
        Some((d, _)) => d as usize,
        None => 1,
    };
    let Some((raw_verts, v_span)) = &raw.vertices else {
        return p4_type_err(raw.span, "`closed_impossibility` requires `vertices`");
    };
    if raw_verts.is_empty() {
        return p4_type_err(*v_span, "`closed_impossibility` `vertices` cannot be empty");
    }
    let (vertices, mut vertex_set) =
        check_unique_idents(raw_verts, "`closed_impossibility` `vertices`")?;
    let (fixed_vertices, _) = check_unique_idents(
        &raw.fixed_vertices,
        "`closed_impossibility` `fixed_vertices`",
    )?;
    for fv in &fixed_vertices {
        if !vertex_set.contains(fv) {
            return reference(
                raw.span,
                format!("unknown fixed vertex `{fv}` in `closed_impossibility`"),
            );
        }
    }

    let mut edge_names = HashSet::new();
    let mut edge_endpoints = HashMap::new();
    let mut edge_state = EdgeCheckState {
        vertex_set: &vertex_set,
        edge_names: &mut edge_names,
        edge_endpoints: &mut edge_endpoints,
        d: kernel_dim,
        label: "`closed_impossibility`",
    };
    let edges = check_edges(&raw.edges, &mut edge_state, coord_ctx, control)?;
    let mut face_names = HashSet::new();
    let faces = check_faces(
        &raw.faces,
        &edge_endpoints,
        &mut face_names,
        kernel_dim,
        coord_ctx,
        control,
        "`closed_impossibility`",
    )?;

    let ambient_extension = if let Some(ext) = &raw.ambient_extension {
        for v in &ext.extra_vertices {
            if !vertex_set.insert(v.name.clone()) {
                return duplicate(v.span, format!("extra vertex `{}` already exists", v.name));
            }
        }
        let extra_vertices: Vec<String> =
            ext.extra_vertices.iter().map(|i| i.name.clone()).collect();
        let (extra_fixed_vertices, _) = check_unique_idents(
            &ext.extra_fixed_vertices,
            "`ambient_extension` `extra_fixed_vertices`",
        )?;
        for fv in &extra_fixed_vertices {
            if !vertex_set.contains(fv) {
                return reference(
                    ext.span,
                    format!("unknown extra fixed vertex `{fv}` in `ambient_extension`"),
                );
            }
        }
        let mut ext_edge_state = EdgeCheckState {
            vertex_set: &vertex_set,
            edge_names: &mut edge_names,
            edge_endpoints: &mut edge_endpoints,
            d: kernel_dim,
            label: "`ambient_extension`",
        };
        let extra_edges = check_edges(&ext.extra_edges, &mut ext_edge_state, coord_ctx, control)?;
        let extra_faces = check_faces(
            &ext.extra_faces,
            &edge_endpoints,
            &mut face_names,
            kernel_dim,
            coord_ctx,
            control,
            "`ambient_extension`",
        )?;
        Some(ShigureAmbientExtension {
            extra_vertices,
            extra_fixed_vertices,
            extra_edges,
            extra_faces,
            span: ext.span,
        })
    } else {
        None
    };

    Ok(ShigureClosedImpossibilitySpec {
        kernel_dim,
        vertices,
        fixed_vertices,
        permission_inclusion: raw.permission_inclusion.unwrap_or(true),
        edges,
        faces,
        ambient_extension,
        span: raw.span,
    })
}

struct SideCheckCtx<'a> {
    parent_span: Span,
    shared_set: &'a HashSet<String>,
    ext_set: &'a HashSet<String>,
    coord_names: &'a HashSet<String>,
    coeff_domain: &'a ShigureCoeffDomain,
}

fn check_side<E: InputError>(
    raw: Option<&RawInternalSideSpec>,
    side_label: &str,
    ctx: &SideCheckCtx<'_>,
    control: &Control,
) -> CResult<ShigureInternalSideSpec, E> {
    let Some(s) = raw else {
        return p4_type_err(
            ctx.parent_span,
            format!("`internal_replace` requires `{side_label}`"),
        );
    };
    let (internal_vars, int_set) =
        check_unique_idents(&s.internal_vars, &format!("`{side_label}` `internal_vars`"))?;
    for v in &s.internal_vars {
        if ctx.coord_names.contains(&v.name) {
            return duplicate(
                v.span,
                format!("internal var `{}` conflicts with `coord`", v.name),
            );
        }
        if ctx.shared_set.contains(&v.name) || ctx.ext_set.contains(&v.name) {
            return duplicate(
                v.span,
                format!(
                    "internal var `{}` overlaps `shared_vars` or `external_vars`",
                    v.name
                ),
            );
        }
    }
    let (internal_candidates, _) = check_unique_idents(
        &s.internal_candidates,
        &format!("`{side_label}` `internal_candidates`"),
    )?;
    for c in &s.internal_candidates {
        if !int_set.contains(&c.name) {
            return reference(
                c.span,
                format!(
                    "`{side_label}` candidate `{}` must be in `internal_vars`",
                    c.name
                ),
            );
        }
    }

    let mut allowed: HashSet<&str> = int_set.iter().map(String::as_str).collect();
    for v in ctx.shared_set {
        allowed.insert(v.as_str());
    }
    for v in ctx.ext_set {
        allowed.insert(v.as_str());
    }
    for c in ctx.coord_names {
        allowed.insert(c.as_str());
    }

    let mut seen_laws = HashSet::new();
    let mut laws = Vec::with_capacity(s.laws.len());
    for l in &s.laws {
        if !seen_laws.insert(l.name.name.as_str()) {
            return duplicate(
                l.name.span,
                format!("duplicate law `{}` in `{side_label}`", l.name.name),
            );
        }
        check_poly_vars(
            &l.poly,
            &allowed,
            l.span,
            &format!("`internal_replace` `{side_label}` law `{}`", l.name.name),
            control,
        )?;
        check_poly_literals(
            &l.poly,
            LiteralDomainRule::Exact(ctx.coeff_domain),
            l.span,
            control,
        )?;
        laws.push(ShigureOpenRepairLawDecl {
            name: l.name.name.clone(),
            poly: l.poly.clone(),
            span: l.span,
        });
    }

    Ok(ShigureInternalSideSpec {
        internal_vars,
        internal_candidates,
        laws,
        span: s.span,
    })
}

fn check_internal_replace<E: InputError>(
    raw: &RawInternalReplaceSpec,
    coord_names: &HashSet<String>,
    coord_ctx: &CoordCheckCtx<'_, '_, E>,
    coeff_domain: &ShigureCoeffDomain,
    control: &Control,
) -> CResult<ShigureInternalReplaceSpec, E> {
    let (shared_vars, shared_set) =
        check_unique_idents(&raw.shared_vars, "`internal_replace` `shared_vars`")?;
    let (shared_candidates, _) = check_unique_idents(
        &raw.shared_candidates,
        "`internal_replace` `shared_candidates`",
    )?;
    let (external_vars, ext_set) =
        check_unique_idents(&raw.external_vars, "`internal_replace` `external_vars`")?;
    for v in &raw.shared_vars {
        if coord_names.contains(&v.name) {
            return duplicate(
                v.span,
                format!("shared_var `{}` conflicts with `coord`", v.name),
            );
        }
    }
    for v in &raw.external_vars {
        if shared_set.contains(&v.name) || coord_names.contains(&v.name) {
            return duplicate(
                v.span,
                format!(
                    "external_var `{}` conflicts with `shared_vars` or `coord`",
                    v.name
                ),
            );
        }
    }
    for c in &raw.shared_candidates {
        if !shared_set.contains(&c.name) {
            return reference(
                c.span,
                format!(
                    "`shared_candidates` `{}` must be declared in `shared_vars`",
                    c.name
                ),
            );
        }
    }

    let side_ctx = SideCheckCtx {
        parent_span: raw.span,
        shared_set: &shared_set,
        ext_set: &ext_set,
        coord_names,
        coeff_domain,
    };
    let before_side = check_side(raw.before_side.as_ref(), "before", &side_ctx, control)?;
    let after_side = check_side(raw.after_side.as_ref(), "after", &side_ctx, control)?;

    let shared_cand_set: HashSet<&str> = shared_candidates.iter().map(String::as_str).collect();
    let before_cand_set: HashSet<&str> = before_side
        .internal_candidates
        .iter()
        .map(String::as_str)
        .collect();
    let after_cand_set: HashSet<&str> = after_side
        .internal_candidates
        .iter()
        .map(String::as_str)
        .collect();
    let mut seen_scopes = HashSet::new();
    let mut scopes = Vec::with_capacity(raw.scopes.len());
    for sc in &raw.scopes {
        if !seen_scopes.insert(sc.name.name.as_str()) {
            return duplicate(sc.name.span, format!("duplicate scope `{}`", sc.name.name));
        }
        let (sa, _) = check_unique_idents(&sc.shared_allowed, "`scope` `shared_allowed`")?;
        for x in &sc.shared_allowed {
            if !shared_cand_set.contains(x.name.as_str()) {
                return reference(
                    x.span,
                    format!(
                        "`{}` in `shared_allowed` is not in `shared_candidates`",
                        x.name
                    ),
                );
            }
        }
        let (ba, _) = check_unique_idents(&sc.before_allowed, "`scope` `before_allowed`")?;
        for x in &sc.before_allowed {
            if !before_cand_set.contains(x.name.as_str()) {
                return reference(
                    x.span,
                    format!(
                        "`{}` in `before_allowed` is not in `before.internal_candidates`",
                        x.name
                    ),
                );
            }
        }
        let (aa, _) = check_unique_idents(&sc.after_allowed, "`scope` `after_allowed`")?;
        for x in &sc.after_allowed {
            if !after_cand_set.contains(x.name.as_str()) {
                return reference(
                    x.span,
                    format!(
                        "`{}` in `after_allowed` is not in `after.internal_candidates`",
                        x.name
                    ),
                );
            }
        }
        scopes.push(ShigureOpenRepairScopeSpec {
            name: sc.name.name.clone(),
            shared_allowed: sa,
            before_allowed: ba,
            after_allowed: aa,
            span: sc.span,
        });
    }

    let subdivision = if let Some(sub) = &raw.subdivision {
        let b_int: HashSet<&str> = before_side
            .internal_vars
            .iter()
            .map(String::as_str)
            .collect();
        let a_int: HashSet<&str> = after_side
            .internal_vars
            .iter()
            .map(String::as_str)
            .collect();
        if !b_int.contains(sub.replaced_edge.name.as_str()) {
            return reference(
                sub.replaced_edge.span,
                format!(
                    "`replaced_edge` `{}` must be in `before.internal_vars`",
                    sub.replaced_edge.name
                ),
            );
        }
        if sub.split_edges[0].name == sub.split_edges[1].name {
            return duplicate(
                sub.split_edges[1].span,
                "`split_edges` must reference two distinct `after` internal variables",
            );
        }
        for e in &sub.split_edges {
            if !a_int.contains(e.name.as_str()) {
                return reference(
                    e.span,
                    format!("split edge `{}` must be in `after.internal_vars`", e.name),
                );
            }
        }
        let tf = check_member_coord_value(&sub.transport_factor, coord_ctx, sub.span)?;
        Some(ShigureSubdivisionWitness {
            replaced_edge: sub.replaced_edge.name.clone(),
            split_edges: [
                sub.split_edges[0].name.clone(),
                sub.split_edges[1].name.clone(),
            ],
            transport_factor: tf,
            new_vertex_fixed: sub.new_vertex_fixed,
            span: sub.span,
        })
    } else {
        None
    };

    let strict_iso = if let Some(iso) = &raw.strict_iso {
        let mut b_lhs_allowed: HashSet<&str> = shared_set.iter().map(String::as_str).collect();
        for v in &before_side.internal_vars {
            b_lhs_allowed.insert(v.as_str());
        }
        let mut b_rhs_allowed = b_lhs_allowed.clone();
        for c in coord_names {
            b_rhs_allowed.insert(c.as_str());
        }
        let mut a_lhs_allowed: HashSet<&str> = shared_set.iter().map(String::as_str).collect();
        for v in &after_side.internal_vars {
            a_lhs_allowed.insert(v.as_str());
        }
        let mut a_rhs_allowed = a_lhs_allowed.clone();
        for c in coord_names {
            a_rhs_allowed.insert(c.as_str());
        }
        let mut forward = BTreeMap::new();
        for (k, expr, sp) in &iso.forward {
            if !a_lhs_allowed.contains(k.name.as_str()) {
                return reference(
                    k.span,
                    format!("unknown `after` var `{}` in `forward`", k.name),
                );
            }
            if forward.contains_key(&k.name) {
                return duplicate(
                    k.span,
                    format!("duplicate `forward` mapping for `{}`", k.name),
                );
            }
            check_poly_vars(expr, &b_rhs_allowed, *sp, "`strict_iso` `forward`", control)?;
            check_poly_literals(expr, LiteralDomainRule::Exact(coeff_domain), *sp, control)?;
            forward.insert(k.name.clone(), expr.clone());
        }
        let mut backward = BTreeMap::new();
        for (k, expr, sp) in &iso.backward {
            if !b_lhs_allowed.contains(k.name.as_str()) {
                return reference(
                    k.span,
                    format!("unknown `before` var `{}` in `backward`", k.name),
                );
            }
            if backward.contains_key(&k.name) {
                return duplicate(
                    k.span,
                    format!("duplicate `backward` mapping for `{}`", k.name),
                );
            }
            check_poly_vars(
                expr,
                &a_rhs_allowed,
                *sp,
                "`strict_iso` `backward`",
                control,
            )?;
            check_poly_literals(expr, LiteralDomainRule::Exact(coeff_domain), *sp, control)?;
            backward.insert(k.name.clone(), expr.clone());
        }
        Some(ShigureStrictIsoWitness {
            forward,
            backward,
            span: iso.span,
        })
    } else {
        None
    };

    Ok(ShigureInternalReplaceSpec {
        shared_vars,
        shared_candidates,
        external_vars,
        nonlinear_out_of_scope: raw.nonlinear_out_of_scope,
        before_side,
        after_side,
        scopes,
        subdivision,
        strict_iso,
        span: raw.span,
    })
}

#[cfg(test)]
mod tests {
    use crate::definition::check_definitions;
    use crate::law::check_law;

    fn sample_defs() -> (crate::definition::CheckedDefinitions, String) {
        let defs_json = br#"{
          "format": "archsig.atom-definition/1",
          "semantics": "archsig/0.6.0",
          "vocabularies": [{
            "semantics": "archsig/0.6.0",
            "namespace": "M",
            "version": "1",
            "dependencies": [],
            "declarations": []
          }]
        }"#;
        let defs = check_definitions(&[("def", defs_json.as_slice())]).unwrap();
        let digest = defs.vocabularies()["M"].digest.clone();
        (defs, digest)
    }

    fn wrap(digest: &str, body: &str) -> String {
        format!(
            "law \"archsig.law/2\" semantics \"archsig/0.6.0\";\nreading Ch11R {{\n  use vocabulary M version \"1\" digest \"{digest}\";\n  {body}\n}}"
        )
    }

    #[test]
    fn ch11_parses_closed_impossibility_and_internal_replace() {
        let (defs, digest) = sample_defs();
        let law = wrap(
            &digest,
            r#"
  shigure open_repair Or1 {
    domain Q;
    origin static_analysis "src/mod.rs";
    closed_impossibility {
      kernel_dim 1;
      vertices [v0, v1];
      fixed_vertices [v0];
      permission_inclusion = true;
      edge e1: v0 -> v1 candidate local_allowed = false ambient_allowed = false;
      edge e2: v0 -> v1 fixed;
      face f1: [e1] = [e2] defect [1];
    }
    internal_replace {
      shared_vars [z];
      before {
        internal_vars [y];
        law l1: z - y = 0;
      }
      after {
        internal_vars [y];
        law l1: z - 2 * y = 0;
      }
      strict_iso {
        forward { z = z; y = y; }
        backward { z = z; y = y; }
      }
    }
  }
"#,
        );
        let checked = check_law(law.as_bytes(), &defs).expect("valid ch11 open_repair");
        let task = &checked.shigure().open_repair_tasks["Ch11R.Or1"];
        assert!(task.closed_impossibility.is_some());
        assert!(task.internal_replace.is_some());
    }

    #[test]
    fn ch11_rejects_non_closed_face_dim_mismatch_and_conclusion_injection() {
        let (defs, digest) = sample_defs();
        for bad in [
            // Non-closed sub-presentation: face uses undeclared edge
            r#"shigure open_repair BadNonClosed {
                origin static_analysis "a.rs";
                closed_impossibility {
                  vertices [v0, v1];
                  edge e1: v0 -> v1 fixed;
                  face f1: [e1] = [external_e] defect [1];
                }
            }"#,
            // Transport matrix dim mismatch
            r#"shigure open_repair BadDim {
                origin static_analysis "a.rs";
                closed_impossibility {
                  kernel_dim 2;
                  vertices [v0, v1];
                  edge e1: v0 -> v1 fixed transport [[1]];
                }
            }"#,
            // Conclusion injection
            r#"shigure open_repair BadInj {
                origin static_analysis "a.rs";
                closed_impossibility {
                  vertices [impossibility_confirmed];
                }
            }"#,
            // Contradictory permission flags on fixed edge
            r#"shigure open_repair BadFixedFlag {
                origin static_analysis "a.rs";
                closed_impossibility {
                  vertices [v0, v1];
                  edge e1: v0 -> v1 fixed ambient_allowed = true;
                }
            }"#,
        ] {
            let src = wrap(&digest, bad);
            assert!(
                check_law(src.as_bytes(), &defs).is_err(),
                "expected failure for:\n{bad}"
            );
        }
        // Coord variable as strict_iso LHS assignment target (must hit semantic check, not coord syntax)
        let bad_iso_coord = wrap(
            &digest,
            r#"shigure open_repair BadIsoCoord {
                origin static_analysis "a.rs";
                coord k 1;
                internal_replace {
                  shared_vars [z];
                  before { internal_vars [y]; law l1: z = y; }
                  after { internal_vars [w]; law l2: z = w; }
                  strict_iso {
                    forward { k = 1; w = y; }
                    backward { y = w; }
                  }
                }
            }"#,
        );
        let err = check_law(bad_iso_coord.as_bytes(), &defs)
            .expect_err("coord LHS in strict_iso must be rejected");
        assert!(
            format!("{err:?}").contains("unknown `after` var `k` in `forward`"),
            "unexpected error: {err:?}"
        );
    }
}
