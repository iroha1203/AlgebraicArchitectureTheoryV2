//! `shigure migration_plan` 宣言（AAT 付録 E §E.1–E.5）の静的意味検査。

use super::ast_app_e::*;
use super::check::{CResult, CoordCheckCtx, check_coeff_domain, check_member_coord_value};
use super::check_phase4_lift_artin::{check_p4_origins, p4_type_err};
use super::check_phase5_common::check_nonnegative_cost_lit;
use super::*;
use crate::law::ast::Span;
use crate::law::check::{Checker, duplicate, full, reference};
use archsig_common::control::{Checkpoint, Control};
use archsig_common::json::InputError;
use num_bigint::BigInt;
use num_traits::{Signed, ToPrimitive};
use std::collections::{HashMap, HashSet, VecDeque};

pub(super) fn check_all_app_e_tasks<E: InputError>(
    checker: &Checker<'_, E>,
    out: &mut CheckedShigureDecls,
    control: &Control,
) -> CResult<(), E> {
    let readings = checker.ast.clone();
    for (r_idx, r) in readings.iter().enumerate() {
        for d in &r.shigure_decls {
            if let ShigureDeclAst::MigrationPlan(raw) = d {
                E::checkpoint(control, Checkpoint::LawSemantics)?;
                let checked =
                    check_migration_plan(raw.as_ref(), r_idx, &r.name.name, checker, control)?;
                out.migration_plan_tasks
                    .insert(checked.name.clone(), checked);
            }
        }
    }
    Ok(())
}

fn check_migration_plan<E: InputError>(
    raw: &RawMigrationPlanTask,
    r_idx: usize,
    reading_name: &str,
    checker: &Checker<'_, E>,
    control: &Control,
) -> CResult<ShigureMigrationPlanTask, E> {
    let full_name = full(reading_name, &[&raw.name.name]);
    let context = format!("`shigure migration_plan` `{}`", raw.name.name);
    let coeff_domain = match &raw.domain {
        Some(dom) => check_coeff_domain(dom, control)?,
        None => ShigureCoeffDomain::Z,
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
        observed_coords.push(ShigureMigrationCoordSpec {
            id: c.id.name.clone(),
            value: val,
            span: c.span,
        });
    }

    let named_bridges = raw
        .named_bridges
        .as_ref()
        .map(|nb| check_named_bridges(nb, control, &context))
        .transpose()?;
    let state_graph = raw
        .state_graph
        .as_ref()
        .map(|sg| check_state_graph(sg, control, &context))
        .transpose()?;
    let tree_groupoid = raw
        .tree_groupoid
        .as_ref()
        .map(|tg| check_tree_groupoid(tg, control, &context))
        .transpose()?;

    Ok(ShigureMigrationPlanTask {
        name: full_name,
        reading: reading_name.to_owned(),
        coeff_domain,
        origins,
        observed_coords,
        unbounded_paths: raw.unbounded_paths,
        infinite_candidates: raw.infinite_candidates,
        named_bridges,
        state_graph,
        tree_groupoid,
        span: raw.span,
    })
}

fn bigint_to_u64_nonneg<E: InputError>(val: &BigInt, span: Span, label: &str) -> CResult<u64, E> {
    if val.is_negative() {
        return p4_type_err(span, format!("{label} must be nonnegative"));
    }
    val.to_u64()
        .ok_or_else(|| {
            archsig_common::issue::Issue::law(
                archsig_common::issue::Code::Type,
                span,
                format!("{label} exceeds u64 range"),
            )
        })
        .map_err(|e| Box::new(e).into())
}

fn check_named_bridges<E: InputError>(
    raw: &RawNamedBridgesSpec,
    control: &Control,
    context: &str,
) -> CResult<ShigureNamedBridgesSpec, E> {
    let mut vert_set = HashSet::new();
    let mut vertices = Vec::with_capacity(raw.vertices.len());
    for v in &raw.vertices {
        E::checkpoint(control, Checkpoint::LawSemantics)?;
        if !vert_set.insert(v.name.clone()) {
            return duplicate(
                v.span,
                format!("duplicate vertex `{}` in {context}.named_bridges", v.name),
            );
        }
        vertices.push(v.name.clone());
    }

    let mut edge_ids = HashSet::new();
    let mut edge_pairs: HashSet<(String, String)> = HashSet::new();
    let mut edges = Vec::with_capacity(raw.edges.len());
    for e in &raw.edges {
        E::checkpoint(control, Checkpoint::LawSemantics)?;
        if !edge_ids.insert(e.id.name.clone()) {
            return duplicate(
                e.id.span,
                format!("duplicate edge `{}` in {context}.named_bridges", e.id.name),
            );
        }
        if !vert_set.contains(&e.u.name) {
            return reference(
                e.u.span,
                format!("unknown vertex `{}` in edge `{}`", e.u.name, e.id.name),
            );
        }
        if !vert_set.contains(&e.v.name) {
            return reference(
                e.v.span,
                format!("unknown vertex `{}` in edge `{}`", e.v.name, e.id.name),
            );
        }
        if e.u.name == e.v.name {
            return p4_type_err(
                e.span,
                format!(
                    "self-loop on vertex `{}` is invalid for simple graph in `named_bridges`",
                    e.u.name
                ),
            );
        }
        let pair = if e.u.name <= e.v.name {
            (e.u.name.clone(), e.v.name.clone())
        } else {
            (e.v.name.clone(), e.u.name.clone())
        };
        if !edge_pairs.insert(pair) {
            return duplicate(
                e.span,
                format!(
                    "duplicate undirected edge between `{}` and `{}` in `named_bridges`",
                    e.u.name, e.v.name
                ),
            );
        }
        edges.push(ShigureNamedBridgeEdge {
            id: e.id.name.clone(),
            u: e.u.name.clone(),
            v: e.v.name.clone(),
            span: e.span,
        });
    }

    let max_width = match &raw.max_width {
        Some((w, span)) => {
            if *w <= BigInt::from(0) {
                return p4_type_err(*span, "`named_bridges.max_width` must be >= 1");
            }
            Some(bigint_to_u64_nonneg(w, *span, "named_bridges.max_width")?)
        }
        None => None,
    };
    let bridge_budget = raw
        .bridge_budget
        .as_ref()
        .map(|(b, span)| bigint_to_u64_nonneg(b, *span, "named_bridges.bridge_budget"))
        .transpose()?;

    let fixed_stages = if let Some(stages) = &raw.fixed_stages {
        let mut seen_in_stages = HashSet::new();
        let mut out_stages = Vec::with_capacity(stages.len());
        for (idx, st) in stages.iter().enumerate() {
            E::checkpoint(control, Checkpoint::LawSemantics)?;
            if st.is_empty() {
                return p4_type_err(
                    raw.span,
                    format!("`named_bridges.fixed_stages[{idx}]` must be non-empty"),
                );
            }
            let mut stage_names = Vec::with_capacity(st.len());
            for v in st {
                if !vert_set.contains(&v.name) {
                    return reference(
                        v.span,
                        format!("unknown vertex `{}` in `fixed_stages`", v.name),
                    );
                }
                if !seen_in_stages.insert(v.name.clone()) {
                    return duplicate(
                        v.span,
                        format!(
                            "vertex `{}` appears more than once in `fixed_stages`",
                            v.name
                        ),
                    );
                }
                stage_names.push(v.name.clone());
            }
            out_stages.push(stage_names);
        }
        if seen_in_stages.len() != vertices.len() {
            return p4_type_err(
                raw.span,
                "`named_bridges.fixed_stages` must cover every declared vertex",
            );
        }
        Some(out_stages)
    } else {
        None
    };

    if max_width.is_none() && bridge_budget.is_none() && fixed_stages.is_none() {
        return p4_type_err(
            raw.span,
            "`named_bridges` requires at least one of `max_width`, `bridge_budget`, or `fixed_stages`",
        );
    }

    Ok(ShigureNamedBridgesSpec {
        vertices,
        edges,
        max_width,
        bridge_budget,
        fixed_stages,
        span: raw.span,
    })
}

fn check_state_graph<E: InputError>(
    raw: &RawStateGraphSpec,
    control: &Control,
    context: &str,
) -> CResult<ShigureStateGraphSpec, E> {
    let mut state_set = HashSet::new();
    let mut states = Vec::with_capacity(raw.states.len());
    for s in &raw.states {
        E::checkpoint(control, Checkpoint::LawSemantics)?;
        if !state_set.insert(s.id.name.clone()) {
            return duplicate(
                s.id.span,
                format!("duplicate state `{}` in {context}.state_graph", s.id.name),
            );
        }
        let res = bigint_to_u64_nonneg(
            &s.resource,
            s.span,
            &format!("state `{}` resource", s.id.name),
        )?;
        states.push(ShigureStateGraphState {
            id: s.id.name.clone(),
            resource: res,
            span: s.span,
        });
    }
    if !state_set.contains(&raw.start.name) {
        return reference(
            raw.start.span,
            format!(
                "unknown `start` state `{}` in `state_graph`",
                raw.start.name
            ),
        );
    }
    if !state_set.contains(&raw.goal.name) {
        return reference(
            raw.goal.span,
            format!("unknown `goal` state `{}` in `state_graph`", raw.goal.name),
        );
    }

    let mut edge_ids = HashSet::new();
    let mut edges = Vec::with_capacity(raw.edges.len());
    for e in &raw.edges {
        E::checkpoint(control, Checkpoint::LawSemantics)?;
        if !edge_ids.insert(e.id.name.clone()) {
            return duplicate(
                e.id.span,
                format!("duplicate edge `{}` in {context}.state_graph", e.id.name),
            );
        }
        if !state_set.contains(&e.from.name) {
            return reference(
                e.from.span,
                format!(
                    "unknown `from` state `{}` in edge `{}`",
                    e.from.name, e.id.name
                ),
            );
        }
        if !state_set.contains(&e.to.name) {
            return reference(
                e.to.span,
                format!("unknown `to` state `{}` in edge `{}`", e.to.name, e.id.name),
            );
        }
        check_nonnegative_cost_lit(
            &e.cost,
            e.span,
            &format!("state_graph edge `{}`", e.id.name),
        )?;
        let width = bigint_to_u64_nonneg(&e.width, e.span, &format!("edge `{}` width", e.id.name))?;
        edges.push(ShigureStateGraphEdge {
            id: e.id.name.clone(),
            from: e.from.name.clone(),
            to: e.to.name.clone(),
            cost: e.cost.clone(),
            width,
            span: e.span,
        });
    }

    let max_width =
        bigint_to_u64_nonneg(&raw.max_width.0, raw.max_width.1, "state_graph.max_width")?;
    Ok(ShigureStateGraphSpec {
        states,
        edges,
        start: raw.start.name.clone(),
        goal: raw.goal.name.clone(),
        max_width,
        span: raw.span,
    })
}

fn check_tree_groupoid<E: InputError>(
    raw: &RawTreeGroupoidSpec,
    control: &Control,
    context: &str,
) -> CResult<ShigureTreeGroupoidSpec, E> {
    if raw.steps.0.is_negative() {
        return p4_type_err(raw.steps.1, "`tree_groupoid.steps` must be >= 0");
    }
    let steps = raw
        .steps
        .0
        .to_usize()
        .ok_or_else(|| {
            archsig_common::issue::Issue::law(
                archsig_common::issue::Code::Type,
                raw.steps.1,
                "`tree_groupoid.steps` exceeds usize range",
            )
        })
        .map_err(Box::new)?;

    let mut var_domains: HashMap<String, HashSet<String>> = HashMap::new();
    let mut vars = Vec::with_capacity(raw.vars.len());
    for v in &raw.vars {
        E::checkpoint(control, Checkpoint::LawSemantics)?;
        if var_domains.contains_key(&v.id.name) {
            return duplicate(
                v.id.span,
                format!("duplicate var `{}` in {context}.tree_groupoid", v.id.name),
            );
        }
        if v.domain.is_empty() {
            return p4_type_err(
                v.span,
                format!("var `{}` domain must be non-empty", v.id.name),
            );
        }
        let mut dom_set = HashSet::new();
        let mut dom_vals = Vec::with_capacity(v.domain.len());
        for (sym, sym_span) in &v.domain {
            if !dom_set.insert(sym.clone()) {
                return duplicate(
                    *sym_span,
                    format!("duplicate domain value `{sym}` in var `{}`", v.id.name),
                );
            }
            dom_vals.push(sym.clone());
        }
        var_domains.insert(v.id.name.clone(), dom_set);
        vars.push(ShigureTreeVarDecl {
            id: v.id.name.clone(),
            domain: dom_vals,
            span: v.span,
        });
    }

    let mut rel_ids = HashSet::new();
    let mut relations = Vec::with_capacity(raw.relations.len());
    for rel in &raw.relations {
        E::checkpoint(control, Checkpoint::LawSemantics)?;
        if !rel_ids.insert(rel.id.name.clone()) {
            return duplicate(
                rel.id.span,
                format!("duplicate relation `{}` in `tree_groupoid`", rel.id.name),
            );
        }
        let rel_vars = check_distinct_var_refs(&rel.vars, &var_domains, &rel.id.name)?;
        let mut tuples = Vec::with_capacity(rel.tuples.len());
        for tup in &rel.tuples {
            check_tuple_domain(tup, &rel_vars, &var_domains, rel.span, &rel.id.name)?;
            tuples.push(tup.iter().map(|(s, _)| s.clone()).collect());
        }
        relations.push(ShigureTreeRelationDecl {
            id: rel.id.name.clone(),
            vars: rel_vars,
            tuples,
            span: rel.span,
        });
    }

    let mut cf_ids = HashSet::new();
    let mut cost_fns = Vec::with_capacity(raw.cost_fns.len());
    for cf in &raw.cost_fns {
        E::checkpoint(control, Checkpoint::LawSemantics)?;
        if !cf_ids.insert(cf.id.name.clone()) {
            return duplicate(
                cf.id.span,
                format!("duplicate cost_fn `{}` in `tree_groupoid`", cf.id.name),
            );
        }
        let cf_vars = check_distinct_var_refs(&cf.vars, &var_domains, &cf.id.name)?;
        let default_cost = match &cf.default_cost {
            Some((lit, span)) => {
                check_nonnegative_cost_lit(
                    lit,
                    *span,
                    &format!("cost_fn `{}` default", cf.id.name),
                )?;
                Some(lit.clone())
            }
            None => None,
        };
        let mut seen_entries = HashSet::new();
        let mut entries = Vec::with_capacity(cf.entries.len());
        for ent in &cf.entries {
            check_tuple_domain(&ent.tuple, &cf_vars, &var_domains, ent.span, &cf.id.name)?;
            check_nonnegative_cost_lit(&ent.cost, ent.span, &format!("cost_fn `{}`", cf.id.name))?;
            let tup: Vec<String> = ent.tuple.iter().map(|(s, _)| s.clone()).collect();
            if !seen_entries.insert(tup.clone()) {
                return duplicate(
                    ent.span,
                    format!("duplicate entry tuple in cost_fn `{}`", cf.id.name),
                );
            }
            entries.push(ShigureTreeCostEntry {
                tuple: tup,
                cost: ent.cost.clone(),
                span: ent.span,
            });
        }
        cost_fns.push(ShigureTreeCostFnDecl {
            id: cf.id.name.clone(),
            vars: cf_vars,
            default_cost,
            entries,
            span: cf.span,
        });
    }

    // 袋と木構造・running-intersection・support 包含検査
    if raw.bags.is_empty() {
        return p4_type_err(raw.span, "`tree_groupoid` requires at least one `bag`");
    }
    let mut bag_idx: HashMap<String, usize> = HashMap::new();
    let mut bags = Vec::with_capacity(raw.bags.len());
    let mut var_bags: HashMap<String, Vec<usize>> = HashMap::new();
    for (idx, b) in raw.bags.iter().enumerate() {
        E::checkpoint(control, Checkpoint::LawSemantics)?;
        if bag_idx.contains_key(&b.id.name) {
            return duplicate(
                b.id.span,
                format!("duplicate bag `{}` in `tree_groupoid`", b.id.name),
            );
        }
        let b_vars = check_distinct_var_refs(&b.vars, &var_domains, &b.id.name)?;
        for vn in &b_vars {
            var_bags.entry(vn.clone()).or_default().push(idx);
        }
        bag_idx.insert(b.id.name.clone(), idx);
        bags.push(ShigureTreeBagDecl {
            id: b.id.name.clone(),
            vars: b_vars,
            span: b.span,
        });
    }

    for v in &vars {
        if !var_bags.contains_key(&v.id) {
            return p4_type_err(
                v.span,
                format!("var `{}` does not appear in any `bag`", v.id),
            );
        }
    }

    for rel in &relations {
        if !bags
            .iter()
            .any(|b| rel.vars.iter().all(|rv| b.vars.contains(rv)))
        {
            return p4_type_err(
                rel.span,
                format!(
                    "relation `{}` support is not contained in any `bag`",
                    rel.id
                ),
            );
        }
    }
    for cf in &cost_fns {
        if !bags
            .iter()
            .any(|b| cf.vars.iter().all(|cv| b.vars.contains(cv)))
        {
            return p4_type_err(
                cf.span,
                format!("cost_fn `{}` support is not contained in any `bag`", cf.id),
            );
        }
    }

    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); bags.len()];
    let mut edge_pairs: HashSet<(usize, usize)> = HashSet::new();
    let mut tree_edges = Vec::with_capacity(raw.tree_edges.len());
    for te in &raw.tree_edges {
        let &ia = bag_idx.get(&te.a.name).ok_or_else(|| {
            Box::new(archsig_common::issue::Issue::law(
                archsig_common::issue::Code::Reference,
                te.a.span,
                format!("unknown bag `{}` in `tree_edge`", te.a.name),
            ))
        })?;
        let &ib = bag_idx.get(&te.b.name).ok_or_else(|| {
            Box::new(archsig_common::issue::Issue::law(
                archsig_common::issue::Code::Reference,
                te.b.span,
                format!("unknown bag `{}` in `tree_edge`", te.b.name),
            ))
        })?;
        if ia == ib {
            return p4_type_err(te.span, "self-loop `tree_edge` is invalid in bag tree");
        }
        let pair = if ia < ib { (ia, ib) } else { (ib, ia) };
        if !edge_pairs.insert(pair) {
            return duplicate(te.span, "duplicate `tree_edge` between bags");
        }
        adj[ia].push(ib);
        adj[ib].push(ia);
        tree_edges.push(ShigureTreeEdgeDecl {
            a: te.a.name.clone(),
            b: te.b.name.clone(),
            span: te.span,
        });
    }

    if tree_edges.len() + 1 != bags.len() {
        return p4_type_err(
            raw.span,
            "`tree_groupoid` bags and `tree_edge`s do not form a tree (edge count mismatch)",
        );
    }
    let visited = bfs_bag_subset(&adj, 0, None);
    if visited.len() != bags.len() {
        return p4_type_err(raw.span, "`tree_groupoid` bag tree is disconnected");
    }
    for (vname, b_list) in &var_bags {
        let allowed: HashSet<usize> = b_list.iter().copied().collect();
        let reached = bfs_bag_subset(&adj, b_list[0], Some(&allowed));
        if reached.len() != allowed.len() {
            return p4_type_err(
                raw.span,
                format!(
                    "running-intersection violation: bags containing var `{vname}` do not form a connected subtree"
                ),
            );
        }
    }

    let groupoid = raw
        .groupoid
        .as_ref()
        .map(|g| check_groupoid_spec(g, steps, &var_domains, control))
        .transpose()?;

    Ok(ShigureTreeGroupoidSpec {
        steps,
        vars,
        relations,
        cost_fns,
        bags,
        tree_edges,
        groupoid,
        span: raw.span,
    })
}

fn bfs_bag_subset(
    adj: &[Vec<usize>],
    start: usize,
    allowed: Option<&HashSet<usize>>,
) -> HashSet<usize> {
    let mut visited = HashSet::new();
    let mut q = VecDeque::new();
    visited.insert(start);
    q.push_back(start);
    while let Some(u) = q.pop_front() {
        for &v in &adj[u] {
            if allowed.is_none_or(|s| s.contains(&v)) && visited.insert(v) {
                q.push_back(v);
            }
        }
    }
    visited
}

fn check_distinct_var_refs<E: InputError>(
    refs: &[crate::law::ast::Ident],
    var_domains: &HashMap<String, HashSet<String>>,
    owner: &str,
) -> CResult<Vec<String>, E> {
    let mut seen = HashSet::new();
    let mut out = Vec::with_capacity(refs.len());
    for id in refs {
        if !var_domains.contains_key(&id.name) {
            return reference(
                id.span,
                format!("unknown var `{}` referenced in `{owner}`", id.name),
            );
        }
        if !seen.insert(id.name.clone()) {
            return duplicate(id.span, format!("duplicate var `{}` in `{owner}`", id.name));
        }
        out.push(id.name.clone());
    }
    Ok(out)
}

fn check_tuple_domain<E: InputError>(
    tup: &[(String, Span)],
    vars: &[String],
    var_domains: &HashMap<String, HashSet<String>>,
    span: Span,
    owner: &str,
) -> CResult<(), E> {
    if tup.len() != vars.len() {
        return p4_type_err(
            span,
            format!(
                "tuple arity {} does not match {} vars in `{owner}`",
                tup.len(),
                vars.len()
            ),
        );
    }
    for ((val, vspan), var_name) in tup.iter().zip(vars) {
        let dom = &var_domains[var_name];
        if !dom.contains(val) {
            return p4_type_err(
                *vspan,
                format!("value `{val}` is not in domain of var `{var_name}` in `{owner}`"),
            );
        }
    }
    Ok(())
}

fn check_groupoid_spec<E: InputError>(
    raw: &RawGroupoidSpec,
    steps: usize,
    var_domains: &HashMap<String, HashSet<String>>,
    control: &Control,
) -> CResult<ShigureGroupoidSpec, E> {
    let mut iso_ids = HashSet::new();
    let mut state_isos = Vec::with_capacity(raw.state_isos.len());
    for iso in &raw.state_isos {
        E::checkpoint(control, Checkpoint::LawSemantics)?;
        if !iso_ids.insert(iso.id.name.clone()) {
            return duplicate(
                iso.id.span,
                format!("duplicate `state_iso` `{}`", iso.id.name),
            );
        }
        state_isos.push(ShigureGroupoidStateIso {
            id: iso.id.name.clone(),
            from: iso.from.0.clone(),
            to: iso.to.0.clone(),
            span: iso.span,
        });
    }

    let mut seen_state_id = HashSet::new();
    let mut state_identities = Vec::with_capacity(raw.state_identities.len());
    for ((obj, _), iso, sp) in &raw.state_identities {
        if !iso_ids.contains(&iso.name) {
            return reference(
                iso.span,
                format!("unknown `state_iso` `{}` in `state_identity`", iso.name),
            );
        }
        if !seen_state_id.insert(obj.clone()) {
            return duplicate(*sp, format!("duplicate `state_identity` for `{obj}`"));
        }
        state_identities.push((obj.clone(), iso.name.clone()));
    }

    let mut seen_state_comp = HashSet::new();
    let mut state_compositions = Vec::with_capacity(raw.state_compositions.len());
    for (g, f, h, sp) in &raw.state_compositions {
        for (id, role) in [(g, "left"), (f, "right"), (h, "result")] {
            if !iso_ids.contains(&id.name) {
                return reference(
                    id.span,
                    format!(
                        "unknown `state_iso` `{}` ({role}) in `state_compose`",
                        id.name
                    ),
                );
            }
        }
        if !seen_state_comp.insert((g.name.clone(), f.name.clone())) {
            return duplicate(
                *sp,
                format!("duplicate `state_compose` for `{} * {}`", g.name, f.name),
            );
        }
        state_compositions.push((g.name.clone(), f.name.clone(), h.name.clone()));
    }

    let check_var_ref = |id: &crate::law::ast::Ident, must_be_iso: bool| -> CResult<String, E> {
        let Some(dom) = var_domains.get(&id.name) else {
            return reference(id.span, format!("unknown var `{}` in `groupoid`", id.name));
        };
        if must_be_iso {
            for val in dom {
                if !iso_ids.contains(val) {
                    return p4_type_err(
                        id.span,
                        format!(
                            "var `{}` value `{val}` is not a declared `state_iso`",
                            id.name
                        ),
                    );
                }
            }
        }
        Ok(id.name.clone())
    };

    let alpha_var = raw
        .alpha_var
        .as_ref()
        .map(|v| check_var_ref(v, true))
        .transpose()?;
    let beta_var = raw
        .beta_var
        .as_ref()
        .map(|v| check_var_ref(v, true))
        .transpose()?;
    let state_var = raw
        .state_var
        .as_ref()
        .map(|v| check_var_ref(v, false))
        .transpose()?;

    let mut step_vars = Vec::with_capacity(raw.step_vars.len());
    for v in &raw.step_vars {
        step_vars.push(check_var_ref(v, false)?);
    }
    let mut conn_vars = Vec::with_capacity(raw.conn_vars.len());
    for v in &raw.conn_vars {
        conn_vars.push(check_var_ref(v, true)?);
    }
    let mut fixed_vars = Vec::with_capacity(raw.fixed_vars.len());
    for v in &raw.fixed_vars {
        fixed_vars.push(check_var_ref(v, false)?);
    }

    if steps == 0 {
        if state_var.is_none() || alpha_var.is_none() || beta_var.is_none() {
            return p4_type_err(
                raw.span,
                "`groupoid` with `steps = 0` requires `state_var`, `alpha_var`, and `beta_var`",
            );
        }
        if !step_vars.is_empty() || !conn_vars.is_empty() || !raw.step_mors.is_empty() {
            return p4_type_err(
                raw.span,
                "`groupoid` with `steps = 0` cannot specify `step_vars`, `conn_vars`, or `step_mor`",
            );
        }
    } else {
        if alpha_var.is_none() || beta_var.is_none() {
            return p4_type_err(
                raw.span,
                "`groupoid` with `steps >= 1` requires `alpha_var` and `beta_var`",
            );
        }
        if step_vars.len() != steps || conn_vars.len() + 1 != steps {
            return p4_type_err(
                raw.span,
                format!(
                    "`groupoid` requires `step_vars` len == {steps} and `conn_vars` len == {}",
                    steps - 1
                ),
            );
        }
    }

    let mut mor_ids = HashSet::new();
    let mut step_mors = Vec::with_capacity(raw.step_mors.len());
    for m in &raw.step_mors {
        if !mor_ids.insert(m.id.name.clone()) {
            return duplicate(m.id.span, format!("duplicate `step_mor` `{}`", m.id.name));
        }
        if !iso_ids.contains(&m.src_iso.name) {
            return reference(
                m.src_iso.span,
                format!(
                    "unknown `state_iso` `{}` in `step_mor` `{}`",
                    m.src_iso.name, m.id.name
                ),
            );
        }
        if !iso_ids.contains(&m.dst_iso.name) {
            return reference(
                m.dst_iso.span,
                format!(
                    "unknown `state_iso` `{}` in `step_mor` `{}`",
                    m.dst_iso.name, m.id.name
                ),
            );
        }
        step_mors.push(ShigureGroupoidStepMor {
            id: m.id.name.clone(),
            from: m.from.0.clone(),
            to: m.to.0.clone(),
            src_iso: m.src_iso.name.clone(),
            dst_iso: m.dst_iso.name.clone(),
            span: m.span,
        });
    }

    let mut seen_step_id = HashSet::new();
    let mut step_identities = Vec::with_capacity(raw.step_identities.len());
    for ((obj, _), mor, sp) in &raw.step_identities {
        if !mor_ids.contains(&mor.name) {
            return reference(
                mor.span,
                format!("unknown `step_mor` `{}` in `step_identity`", mor.name),
            );
        }
        if !seen_step_id.insert(obj.clone()) {
            return duplicate(*sp, format!("duplicate `step_identity` for `{obj}`"));
        }
        step_identities.push((obj.clone(), mor.name.clone()));
    }

    let mut seen_step_comp = HashSet::new();
    let mut step_compositions = Vec::with_capacity(raw.step_compositions.len());
    for (g, f, h, sp) in &raw.step_compositions {
        for id in [g, f, h] {
            if !mor_ids.contains(&id.name) {
                return reference(
                    id.span,
                    format!("unknown `step_mor` `{}` in `step_compose`", id.name),
                );
            }
        }
        if !seen_step_comp.insert((g.name.clone(), f.name.clone())) {
            return duplicate(
                *sp,
                format!("duplicate `step_compose` for `{} * {}`", g.name, f.name),
            );
        }
        step_compositions.push((g.name.clone(), f.name.clone(), h.name.clone()));
    }

    Ok(ShigureGroupoidSpec {
        state_isos,
        state_identities,
        state_compositions,
        state_var,
        alpha_var,
        beta_var,
        step_vars,
        conn_vars,
        fixed_vars,
        step_mors,
        step_identities,
        step_compositions,
        span: raw.span,
    })
}
