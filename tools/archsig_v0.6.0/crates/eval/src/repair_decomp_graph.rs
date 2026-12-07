//! 大規模有限修復向けの参照グラフ連結成分解析と保守的型結合。

use crate::repair_decomp::DecomposedRepairArgs;
use crate::repair_helpers::{FixedViewBaseline, type_qname};
use archsig_ir::{FieldState, IrChange, IrInvariant, IrSnapshot, IrValue, UnifiedIr};
use archsig_lang::ast::expr::{Expr, ExprKind, QuantDomain};
use std::collections::{BTreeMap, BTreeSet, HashMap};

pub(crate) struct DisjointSet {
    parent: Vec<usize>,
}

impl DisjointSet {
    pub(crate) fn new(n: usize) -> Self {
        Self {
            parent: (0..n).collect(),
        }
    }

    pub(crate) fn find(&mut self, mut x: usize) -> usize {
        while self.parent[x] != x {
            let p = self.parent[x];
            self.parent[x] = self.parent[p];
            x = p;
        }
        x
    }

    pub(crate) fn union(&mut self, a: usize, b: usize) {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra != rb {
            self.parent[rb] = ra;
        }
    }
}

fn collect_subject_refs(val: &IrValue, snap_id: &str, out: &mut Vec<String>) {
    match val {
        IrValue::SubjectRef { snapshot, subject } if snapshot == snap_id => {
            out.push(subject.clone());
        }
        IrValue::Some(inner) => collect_subject_refs(inner, snap_id, out),
        IrValue::Tuple(items) | IrValue::List(items) | IrValue::Set(items) => {
            for item in items {
                collect_subject_refs(item, snap_id, out);
            }
        }
        IrValue::Map(entries) => {
            for (k, v) in entries {
                collect_subject_refs(k, snap_id, out);
                collect_subject_refs(v, snap_id, out);
            }
        }
        IrValue::Ctor { args, .. } => {
            for arg in args {
                collect_subject_refs(arg, snap_id, out);
            }
        }
        _ => {}
    }
}

fn collect_quant_domain_types(
    ir: &UnifiedIr,
    expr: &Expr,
    using_schemas: &[String],
    visited_views: &mut BTreeSet<String>,
    out_types: &mut BTreeSet<String>,
) {
    match &expr.kind {
        ExprKind::Quant { domain, body, .. } => {
            match domain {
                QuantDomain::Collection(c) => {
                    collect_quant_domain_types(ir, c, using_schemas, visited_views, out_types);
                }
                QuantDomain::Type(ty) => {
                    if let Ok(rty) = crate::verify_eval::resolve_quant_type(ty, using_schemas, ir)
                        && let Some(tq) = type_qname(&rty)
                    {
                        out_types.insert(tq);
                    }
                }
            }
            collect_quant_domain_types(ir, body, using_schemas, visited_views, out_types);
        }
        ExprKind::Var(name) => {
            for (vq, view) in &ir.visibility_cover.views {
                if view.name == *name && visited_views.insert(vq.clone()) {
                    collect_quant_domain_types(
                        ir,
                        &view.raw_ast.body,
                        using_schemas,
                        visited_views,
                        out_types,
                    );
                }
            }
        }
        ExprKind::QualDecl(dref) => {
            let joined = dref.joined();
            if let Some(view) = ir.visibility_cover.views.get(&joined)
                && visited_views.insert(joined)
            {
                collect_quant_domain_types(
                    ir,
                    &view.raw_ast.body,
                    using_schemas,
                    visited_views,
                    out_types,
                );
            }
        }
        ExprKind::Some(inner)
        | ExprKind::Annotated { expr: inner, .. }
        | ExprKind::OwnedAll { owner: inner, .. }
        | ExprKind::Count(inner)
        | ExprKind::Sum(inner)
        | ExprKind::Rem { expr: inner, .. }
        | ExprKind::FieldAccess { target: inner, .. }
        | ExprKind::TupleIndex { target: inner, .. }
        | ExprKind::Pow { base: inner, .. }
        | ExprKind::Unary { expr: inner, .. } => {
            collect_quant_domain_types(ir, inner, using_schemas, visited_views, out_types);
        }
        ExprKind::Tuple(xs) | ExprKind::ListLit(xs) | ExprKind::SetLit(xs) => {
            for x in xs {
                collect_quant_domain_types(ir, x, using_schemas, visited_views, out_types);
            }
        }
        ExprKind::ListComp {
            elem, iter, filter, ..
        }
        | ExprKind::SetComp {
            elem, iter, filter, ..
        } => {
            collect_quant_domain_types(ir, iter, using_schemas, visited_views, out_types);
            if let Some(f) = filter {
                collect_quant_domain_types(ir, f, using_schemas, visited_views, out_types);
            }
            collect_quant_domain_types(ir, elem, using_schemas, visited_views, out_types);
        }
        ExprKind::Call { callee, args } => {
            collect_quant_domain_types(ir, callee, using_schemas, visited_views, out_types);
            for a in args {
                collect_quant_domain_types(ir, a, using_schemas, visited_views, out_types);
            }
        }
        ExprKind::Index { target, index }
        | ExprKind::Binary {
            lhs: target,
            rhs: index,
            ..
        } => {
            collect_quant_domain_types(ir, target, using_schemas, visited_views, out_types);
            collect_quant_domain_types(ir, index, using_schemas, visited_views, out_types);
        }
        ExprKind::Let { value, body, .. } => {
            collect_quant_domain_types(ir, value, using_schemas, visited_views, out_types);
            collect_quant_domain_types(ir, body, using_schemas, visited_views, out_types);
        }
        ExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_quant_domain_types(ir, cond, using_schemas, visited_views, out_types);
            collect_quant_domain_types(ir, then_branch, using_schemas, visited_views, out_types);
            collect_quant_domain_types(ir, else_branch, using_schemas, visited_views, out_types);
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_quant_domain_types(ir, scrutinee, using_schemas, visited_views, out_types);
            for arm in arms {
                collect_quant_domain_types(ir, &arm.body, using_schemas, visited_views, out_types);
            }
        }
        ExprKind::Unit
        | ExprKind::Bool(_)
        | ExprKind::String(_)
        | ExprKind::Int(_)
        | ExprKind::Rat { .. }
        | ExprKind::Fp(_)
        | ExprKind::None
        | ExprKind::Ctor(_) => {}
    }
}

struct CoupledConstraints {
    merge_all_mutable: bool,
    type_groups: Vec<Vec<String>>,
}

/// 1 つの不変条件について、パラメータ型と量化ドメイン型（`view` 展開込み・独立 `visited`）を収集する。
pub(crate) fn invariant_support_types(
    ir: &UnifiedIr,
    snap: &IrSnapshot,
    inv: &IrInvariant,
) -> (BTreeSet<String>, BTreeSet<String>) {
    let mut visited_views = BTreeSet::new();
    let mut quant_types = BTreeSet::new();
    if let Some(w) = &inv.raw_ast.when_expr {
        collect_quant_domain_types(ir, w, &snap.using_schemas, &mut visited_views, &mut quant_types);
    }
    collect_quant_domain_types(
        ir,
        &inv.raw_ast.body,
        &snap.using_schemas,
        &mut visited_views,
        &mut quant_types,
    );
    let param_types: BTreeSet<String> = inv
        .entity_params
        .iter()
        .filter_map(|(_, ty)| type_qname(ty))
        .collect();
    (param_types, quant_types)
}

fn collect_coupled_type_groups(
    ir: &UnifiedIr,
    snap: &IrSnapshot,
    ch: &IrChange,
    invs: &[&IrInvariant],
    fixed_views: &[FixedViewBaseline<'_>],
) -> CoupledConstraints {
    let mut type_groups: Vec<Vec<String>> = Vec::new();
    let mut merge_all_mutable = false;

    for inv in invs {
        let (param_types_set, quant_types) = invariant_support_types(ir, snap, inv);
        let param_types: Vec<String> = param_types_set.into_iter().collect();

        // 0 変数制約や多変数全称は成分横断結合の恐れがあるため保守的に結合する
        if inv.entity_params.len() != 1 || !inv.scalar_params.is_empty() {
            let mut group = param_types.clone();
            group.extend(quant_types.iter().cloned());
            if group.is_empty() {
                merge_all_mutable = true;
            } else {
                type_groups.push(group);
            }
        }
        // QuantDomain::Type(qt) は不変型 qt であっても同一 UF 成分に可変スロットがあれば結合対象とする
        for qt in quant_types {
            let mut group = vec![qt];
            group.extend(param_types.iter().cloned());
            type_groups.push(group);
        }
    }

    let mut ch_visited = BTreeSet::new();
    let mut ch_quant_types = BTreeSet::new();
    if let Some(w) = &ch.raw_ast.when_expr {
        collect_quant_domain_types(
            ir,
            w,
            &snap.using_schemas,
            &mut ch_visited,
            &mut ch_quant_types,
        );
    }
    for g in &ch.goal_exprs {
        collect_quant_domain_types(
            ir,
            g,
            &snap.using_schemas,
            &mut ch_visited,
            &mut ch_quant_types,
        );
    }
    let ch_param_types: Vec<String> = ch
        .params
        .iter()
        .filter_map(|(_, ty)| type_qname(ty))
        .collect();
    if !ch.goal_exprs.is_empty() && ch_param_types.len() != 1 {
        merge_all_mutable = true;
    }
    for qt in ch_quant_types {
        let mut group = vec![qt];
        group.extend(ch_param_types.iter().cloned());
        type_groups.push(group);
    }

    for fv in fixed_views {
        let mut fv_visited = BTreeSet::new();
        let mut fv_quant_types = BTreeSet::new();
        collect_quant_domain_types(
            ir,
            &fv.view.raw_ast.body,
            &snap.using_schemas,
            &mut fv_visited,
            &mut fv_quant_types,
        );
        let fv_param_types: Vec<String> = fv
            .view
            .params
            .iter()
            .filter_map(|(_, ty)| type_qname(ty))
            .collect();
        if fv.view.params.len() != 1 {
            let mut group = fv_param_types.clone();
            group.extend(fv_quant_types.iter().cloned());
            if group.is_empty() {
                merge_all_mutable = true;
            } else {
                type_groups.push(group);
            }
        }
        for qt in fv_quant_types {
            let mut group = vec![qt];
            group.extend(fv_param_types.iter().cloned());
            type_groups.push(group);
        }
    }

    CoupledConstraints {
        merge_all_mutable,
        type_groups,
    }
}

pub(crate) fn build_slot_components(
    args: &DecomposedRepairArgs<'_>,
    snap: &IrSnapshot,
    invs: &[&IrInvariant],
) -> (DisjointSet, HashMap<String, usize>, Vec<Vec<usize>>) {
    let mut subj_to_idx: HashMap<String, usize> = HashMap::with_capacity(snap.subjects.len());
    let mut idx_to_subj: Vec<String> = Vec::with_capacity(snap.subjects.len());
    for sid in snap.subjects.keys() {
        let idx = idx_to_subj.len();
        subj_to_idx.insert(sid.clone(), idx);
        idx_to_subj.push(sid.clone());
    }

    let mut dsu = DisjointSet::new(idx_to_subj.len());
    for (idx, sid) in idx_to_subj.iter().enumerate() {
        let subj = &snap.subjects[sid];
        if let Some(owner) = &subj.owned_by
            && let Some(&oi) = subj_to_idx.get(owner)
        {
            dsu.union(idx, oi);
        }
        for child in &subj.children {
            if let Some(&ci) = subj_to_idx.get(child) {
                dsu.union(idx, ci);
            }
        }
        let mut refs = Vec::new();
        for fstate in subj.fields.values() {
            if let FieldState::Known { value, .. } = fstate {
                collect_subject_refs(value, args.snap_id, &mut refs);
            }
        }
        for target in refs {
            if let Some(&ti) = subj_to_idx.get(&target) {
                dsu.union(idx, ti);
            }
        }
    }

    let mut mutable_subjs = Vec::new();
    for slot in args.slots {
        if let Some(&si) = subj_to_idx.get(&slot.subject_id) {
            mutable_subjs.push(si);
            let mut choice_refs = Vec::new();
            for (val, _) in &slot.choices {
                collect_subject_refs(val, args.snap_id, &mut choice_refs);
            }
            for target in choice_refs {
                if let Some(&ti) = subj_to_idx.get(&target) {
                    dsu.union(si, ti);
                }
            }
        }
    }

    let mutable_reps: BTreeSet<usize> = mutable_subjs.iter().map(|&si| dsu.find(si)).collect();
    let mut mutable_reps_by_type: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for (idx, sid) in idx_to_subj.iter().enumerate() {
        let rep = dsu.find(idx);
        if mutable_reps.contains(&rep) {
            let tq = &snap.subjects[sid].type_qname;
            mutable_reps_by_type.entry(tq.clone()).or_default().push(rep);
        }
    }

    let coupled = collect_coupled_type_groups(args.ir, snap, args.ch, invs, args.fixed_views);
    if coupled.merge_all_mutable {
        let mut first: Option<usize> = None;
        for &rep in &mutable_reps {
            match first {
                Some(f) => dsu.union(f, rep),
                None => first = Some(rep),
            }
        }
    } else {
        for group in coupled.type_groups {
            let mut first_idx: Option<usize> = None;
            for tq in group {
                if let Some(reps) = mutable_reps_by_type.get(&tq) {
                    for &rep in reps {
                        match first_idx {
                            Some(f) => dsu.union(f, rep),
                            None => first_idx = Some(rep),
                        }
                    }
                }
            }
        }
    }

    let mut comp_map: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for (slot_idx, slot) in args.slots.iter().enumerate() {
        let rep = subj_to_idx
            .get(&slot.subject_id)
            .map(|&si| dsu.find(si))
            .unwrap_or(0);
        comp_map.entry(rep).or_default().push(slot_idx);
    }

    (dsu, subj_to_idx, comp_map.into_values().collect())
}
