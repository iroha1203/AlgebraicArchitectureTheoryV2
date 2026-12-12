//! 大規模有限修復向けの参照グラフ連結成分解析と保守的型結合。

use crate::solve::finite_repair_decomp::DecomposedRepairArgs;
use crate::solve::finite_repair_helpers::FixedViewBaseline;
use archsig_ir::{
    IrChange, IrInvariant, IrSnapshot, IrValue, SnapshotOverlay, TypedExpr, TypedExprKind,
    TypedQuantDomain, UnifiedIr, visit_typed_expr,
};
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
        IrValue::SelfSubjectRef(subject) => {
            out.push(subject.clone());
        }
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
    expr: &TypedExpr,
    visited_views: &mut BTreeSet<String>,
    out_types: &mut BTreeSet<String>,
) {
    let mut called_views = Vec::new();
    visit_typed_expr(expr, &mut |node| match &node.kind {
        TypedExprKind::Quant {
            domain: TypedQuantDomain::Type(rty),
            ..
        } => {
            if let Some(tq) = rty.target_qname() {
                out_types.insert(tq.to_owned());
            }
        }
        TypedExprKind::ViewCall { view_qname, .. } => {
            called_views.push(view_qname.clone());
        }
        _ => {}
    });
    for vq in called_views {
        if visited_views.insert(vq.clone())
            && let Some(view) = ir.visibility_cover.views.get(&vq)
        {
            collect_quant_domain_types(ir, &view.body, visited_views, out_types);
        }
    }
}

struct CoupledConstraints {
    merge_all_mutable: bool,
    type_groups: Vec<Vec<String>>,
}

/// 1 つの不変条件について、パラメータ型と量化ドメイン型（`view` 展開込み・独立 `visited`）を収集する。
pub(crate) fn invariant_support_types(
    ir: &UnifiedIr,
    _snap: &IrSnapshot,
    inv: &IrInvariant,
) -> (BTreeSet<String>, BTreeSet<String>) {
    let mut visited_views = BTreeSet::new();
    let mut quant_types = BTreeSet::new();
    if let Some(w) = &inv.when_expr {
        collect_quant_domain_types(ir, w, &mut visited_views, &mut quant_types);
    }
    collect_quant_domain_types(ir, &inv.body, &mut visited_views, &mut quant_types);
    let param_types: BTreeSet<String> = inv
        .entity_params
        .iter()
        .filter_map(|(_, ty)| ty.target_qname().map(str::to_owned))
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
    if let Some(w) = &ch.when_expr {
        collect_quant_domain_types(ir, w, &mut ch_visited, &mut ch_quant_types);
    }
    for g in &ch.goal_exprs {
        collect_quant_domain_types(ir, g, &mut ch_visited, &mut ch_quant_types);
    }
    let ch_param_types: Vec<String> = ch
        .params
        .iter()
        .filter_map(|(_, ty)| ty.target_qname().map(str::to_owned))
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
        collect_quant_domain_types(ir, &fv.view.body, &mut fv_visited, &mut fv_quant_types);
        let fv_param_types: Vec<String> = fv
            .view
            .params
            .iter()
            .filter_map(|(_, ty)| ty.target_qname().map(str::to_owned))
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
        for fname in subj.fields.keys() {
            if let Some(value) = SnapshotOverlay::lookup_field_opt(
                args.base_overlay,
                args.ir,
                args.snap_id,
                sid,
                fname,
            )
            .known_value()
            {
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
            mutable_reps_by_type
                .entry(tq.clone())
                .or_default()
                .push(rep);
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
