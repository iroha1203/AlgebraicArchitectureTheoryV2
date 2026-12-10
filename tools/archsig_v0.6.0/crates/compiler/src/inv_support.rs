//! 型付きクロスエンティティ不変条件サポート解析および `expose` サポート収集。

use archsig_ir::model::{IrExpose, IrSubject};
use archsig_ir::typed_walk::{
    ExprPolarity, PolarityMode, collect_free_var_polarities_memo, collect_let_bound_polarities,
    collect_pattern_bound_names, expr_has_free_var_in, for_each_scoped_child,
};
use archsig_ir::{
    BinaryOp, IrExposeClause, IrInvariant, QuantKind, TypedExpr, TypedExprKind, TypedQuantDomain,
    UnifiedIr, visit_typed_expr,
};
use archsig_lang::check::schema::ResolvedType;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

/// 式中から指定パラメータ `param` の直接フィールド参照を収集する。
pub(crate) fn collect_direct_param_fields(expr: &TypedExpr, param: &str, out: &mut Vec<String>) {
    visit_typed_expr(expr, &mut |node| {
        if let TypedExprKind::FieldAccess { target, field, .. } = &node.kind
            && let TypedExprKind::Var(v) = &target.kind
            && v == param
        {
            out.push(field.clone());
        }
    });
}

fn collect_resolved_type_entities(ty: &ResolvedType, out: &mut BTreeSet<String>) {
    match ty {
        ResolvedType::Entity(q)
        | ResolvedType::Ref(q)
        | ResolvedType::Owned { target: q, .. }
        | ResolvedType::Arrow(q) => {
            out.insert(q.clone());
        }
        ResolvedType::Option(inner) | ResolvedType::List(inner) | ResolvedType::Set(inner) => {
            collect_resolved_type_entities(inner, out);
        }
        ResolvedType::Tuple(elems) => {
            for e in elems {
                collect_resolved_type_entities(e, out);
            }
        }
        ResolvedType::Map(k, v) => {
            collect_resolved_type_entities(k, out);
            collect_resolved_type_entities(v, out);
        }
        ResolvedType::Fn { params, ret } => {
            for p in params {
                collect_resolved_type_entities(p, out);
            }
            collect_resolved_type_entities(ret, out);
        }
        ResolvedType::Unit
        | ResolvedType::Bool
        | ResolvedType::Text
        | ResolvedType::Z
        | ResolvedType::Q
        | ResolvedType::Fp(_)
        | ResolvedType::Data(_) => {}
    }
}

/// 依存解析（1-param 不変条件の subject 収集）における枝刈りモード。
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum DepAnalysisMode {
    /// 単調データフロー＋1-shot 依存プローブによる安全な枝刈りを行う既定モード。
    #[default]
    Pruned,
    /// 枝刈りを行わず全個体を保持する素朴オラクル（差分検証・比較用）。
    NaiveOracle,
}

/// 量化ドメイン枝刈りの安全性判定（fail-closed 単調データフロー結果）。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum QuantPruningSafety {
    /// 循環ビューなし・到達型量化子が正位置 `forall` 1 個のみであり、1-shot プローブ枝刈りが健全。
    SafeSinglePositive,
    /// 循環・複数量化・非正極性・存在量化・`when` 内量化を含むため枝刈りせず全ドメインを保持する。
    FullQuantDomain,
}

#[derive(Clone, Debug)]
pub(crate) struct InvSupportInfo {
    pub support_fields: BTreeSet<(String, String)>,
    pub guard_cond_fields: BTreeSet<(String, String)>,
    pub non_guard_fields: BTreeSet<(String, String)>,
    pub has_quant: bool,
    pub quant_domain_entities: BTreeSet<String>,
    pub has_nested_root_owned_all: bool,
    pub quant_pruning_safety: QuantPruningSafety,
}

impl Default for InvSupportInfo {
    fn default() -> Self {
        Self {
            support_fields: BTreeSet::new(),
            guard_cond_fields: BTreeSet::new(),
            non_guard_fields: BTreeSet::new(),
            has_quant: false,
            quant_domain_entities: BTreeSet::new(),
            has_nested_root_owned_all: false,
            quant_pruning_safety: QuantPruningSafety::FullQuantDomain,
        }
    }
}

pub(crate) fn entity_matches_qname(subj_tq: &str, target_ent: &str) -> bool {
    target_ent == subj_tq
        || subj_tq
            .strip_suffix(target_ent)
            .is_some_and(|prefix| prefix.ends_with('.'))
}

pub(crate) fn subject_matches_inv(subj: &IrSubject, inv: &IrInvariant) -> bool {
    if inv.entity_params.len() == 1 {
        return inv.entity_params[0]
            .1
            .target_qname()
            .is_some_and(|param_tq| entity_matches_qname(&subj.type_qname, param_tq));
    }
    inv.support_fields
        .iter()
        .any(|(ent, _)| entity_matches_qname(&subj.type_qname, ent))
}

pub(crate) fn field_matches_support_set(
    subj: &IrSubject,
    fname: &str,
    support_fields: &BTreeSet<(String, String)>,
) -> bool {
    support_fields
        .iter()
        .any(|(ent, fld)| fld == fname && entity_matches_qname(&subj.type_qname, ent))
}

struct SupportWalkState<'a> {
    ir: &'a UnifiedIr,
    root_tq: Option<&'a str>,
    support_fields: BTreeSet<(String, String)>,
    guard_cond_fields: BTreeSet<(String, String)>,
    non_guard_fields: BTreeSet<(String, String)>,
    quant_domain_entities: BTreeSet<String>,
    has_quant: bool,
    has_nested_root_owned_all: bool,
    type_quant_count: usize,
    has_non_positive_type_quant: bool,
    has_cyclic_view: bool,
    expansion_steps: usize,
    view_stack: Vec<String>,
    view_memo: BTreeMap<(String, PolarityMode), BTreeMap<String, ExprPolarity>>,
    let_pols: HashMap<usize, Option<ExprPolarity>>,
    let_pols_views: HashSet<String>,
}

const MAX_SUPPORT_VIEW_EXPANSIONS: usize = 1024;

impl<'a> SupportWalkState<'a> {
    fn walk(
        &mut self,
        expr: &TypedExpr,
        positive: bool,
        in_guard_cond: bool,
        direct_roots: &BTreeSet<String>,
    ) {
        match &expr.kind {
            TypedExprKind::FieldAccess {
                target,
                owner_type_qname,
                field,
                ..
            } => {
                if !owner_type_qname.is_empty() {
                    let key = (owner_type_qname.clone(), field.clone());
                    self.support_fields.insert(key.clone());
                    if in_guard_cond {
                        self.guard_cond_fields.insert(key);
                    } else {
                        self.non_guard_fields.insert(key);
                    }
                }
                self.walk(target, false, in_guard_cond, direct_roots);
            }
            TypedExprKind::OwnedAll { owner, .. } => {
                if let Some(rtq) = self.root_tq
                    && owner
                        .ty
                        .target_qname()
                        .is_some_and(|otq| entity_matches_qname(otq, rtq))
                {
                    let is_direct_root = matches!(
                        &owner.kind,
                        TypedExprKind::Var(v) if direct_roots.contains(v)
                    );
                    if !is_direct_root {
                        self.has_nested_root_owned_all = true;
                    }
                }
                self.walk(owner, false, in_guard_cond, direct_roots);
            }
            TypedExprKind::ViewCall { view_qname, args } => {
                let arg_positions: Vec<bool> = if positive
                    && !self.view_stack.iter().any(|s| s == view_qname)
                    && let Some(view) = self.ir.visibility_cover.views.get(view_qname)
                {
                    let memo_key = (view_qname.clone(), PolarityMode::StrictPositiveForall);
                    if !self.view_memo.contains_key(&memo_key) {
                        let computed = collect_free_var_polarities_memo(
                            &view.body,
                            &self.ir.visibility_cover.views,
                            PolarityMode::StrictPositiveForall,
                            &mut self.view_memo,
                        );
                        self.view_memo.insert(memo_key.clone(), computed);
                    }
                    let param_pols = &self.view_memo[&memo_key];
                    (0..args.len())
                        .map(|idx| {
                            view.params.get(idx).is_some_and(|(pname, _)| {
                                param_pols
                                    .get(pname)
                                    .is_none_or(|p| p.is_strictly_positive())
                            })
                        })
                        .collect()
                } else {
                    vec![false; args.len()]
                };
                for (a, arg_pos) in args.iter().zip(arg_positions) {
                    self.walk(a, arg_pos, in_guard_cond, direct_roots);
                }
                if self.view_stack.iter().any(|s| s == view_qname) {
                    self.has_cyclic_view = true;
                    return;
                }
                if self.expansion_steps >= MAX_SUPPORT_VIEW_EXPANSIONS {
                    self.has_non_positive_type_quant = true;
                    return;
                }
                self.expansion_steps += 1;
                if let Some(view) = self.ir.visibility_cover.views.get(view_qname) {
                    if self.let_pols_views.insert(view_qname.clone()) {
                        let view_lets = collect_let_bound_polarities(
                            &view.body,
                            &self.ir.visibility_cover.views,
                            PolarityMode::StrictPositiveForall,
                            &mut self.view_memo,
                        );
                        self.let_pols.extend(view_lets);
                    }
                    let mut child_roots = BTreeSet::new();
                    for ((pname, _), arg) in view.params.iter().zip(args.iter()) {
                        if let TypedExprKind::Var(av) = &arg.kind
                            && direct_roots.contains(av)
                        {
                            child_roots.insert(pname.clone());
                        }
                    }
                    self.view_stack.push(view_qname.clone());
                    self.walk(&view.body, positive, in_guard_cond, &child_roots);
                    self.view_stack.pop();
                }
            }
            TypedExprKind::ListComp {
                elem,
                var,
                iter,
                filter,
                ..
            }
            | TypedExprKind::SetComp {
                elem,
                var,
                iter,
                filter,
                ..
            } => {
                self.walk(iter, false, in_guard_cond, direct_roots);
                let mut child_roots = direct_roots.clone();
                child_roots.remove(var);
                if let Some(f) = filter {
                    let f_guard = in_guard_cond || expr_has_free_var_in(f, &child_roots);
                    self.walk(f, false, f_guard, &child_roots);
                }
                self.walk(elem, false, in_guard_cond, &child_roots);
            }
            TypedExprKind::Binary {
                op: BinaryOp::Implies,
                lhs,
                rhs,
            } => {
                let lhs_guard = in_guard_cond || expr_has_free_var_in(lhs, direct_roots);
                self.walk(lhs, false, lhs_guard, direct_roots);
                self.walk(rhs, positive, in_guard_cond, direct_roots);
            }
            TypedExprKind::Let { name, value, body } => {
                let name_pol = self
                    .let_pols
                    .get(&(expr as *const TypedExpr as usize))
                    .copied()
                    .flatten();
                let val_pos = positive && name_pol.is_none_or(|p| p.is_strictly_positive());
                self.walk(value, val_pos, in_guard_cond, direct_roots);
                let mut child_roots = direct_roots.clone();
                if let TypedExprKind::Var(v) = &value.kind
                    && direct_roots.contains(v)
                {
                    child_roots.insert(name.clone());
                } else {
                    child_roots.remove(name);
                }
                self.walk(body, positive, in_guard_cond, &child_roots);
            }
            TypedExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let cond_guard = in_guard_cond || expr_has_free_var_in(cond, direct_roots);
                self.walk(cond, false, cond_guard, direct_roots);
                self.walk(then_branch, positive, in_guard_cond, direct_roots);
                self.walk(else_branch, positive, in_guard_cond, direct_roots);
            }
            TypedExprKind::Match { scrutinee, arms } => {
                let scr_guard = in_guard_cond || expr_has_free_var_in(scrutinee, direct_roots);
                self.walk(scrutinee, false, scr_guard, direct_roots);
                for arm in arms {
                    let mut child_roots = direct_roots.clone();
                    let mut bound = Vec::new();
                    collect_pattern_bound_names(&arm.pattern, &mut bound);
                    for b in &bound {
                        child_roots.remove(b);
                    }
                    self.walk(&arm.body, positive, in_guard_cond, &child_roots);
                }
            }
            TypedExprKind::Quant {
                kind,
                var,
                domain,
                body,
                ..
            } => {
                self.has_quant = true;
                match domain {
                    TypedQuantDomain::Type(rty) => {
                        self.type_quant_count += 1;
                        if !positive || !matches!(kind, QuantKind::Forall) {
                            self.has_non_positive_type_quant = true;
                        }
                        collect_resolved_type_entities(rty, &mut self.quant_domain_entities);
                    }
                    TypedQuantDomain::Collection(col) => {
                        self.walk(col, false, in_guard_cond, direct_roots);
                    }
                }
                let mut child_roots = direct_roots.clone();
                child_roots.remove(var);
                let body_pos = positive && matches!(kind, QuantKind::Forall);
                self.walk(body, body_pos, in_guard_cond, &child_roots);
            }
            TypedExprKind::Binary {
                op: BinaryOp::Eq | BinaryOp::NotEq,
                lhs,
                rhs,
            } => {
                self.walk(lhs, false, in_guard_cond, direct_roots);
                self.walk(rhs, false, in_guard_cond, direct_roots);
            }
            _ => {
                for_each_scoped_child(expr, &mut |child| {
                    let child_pos = positive && child.rel_polarity.is_strictly_positive();
                    if child.newly_bound.is_empty() {
                        self.walk(child.expr, child_pos, in_guard_cond, direct_roots);
                    } else {
                        let mut child_roots = direct_roots.clone();
                        for b in &child.newly_bound {
                            child_roots.remove(b);
                        }
                        self.walk(child.expr, child_pos, in_guard_cond, &child_roots);
                    }
                });
            }
        }
    }
}

pub(crate) fn analyze_invariant_support(ir: &UnifiedIr, inv: &IrInvariant) -> InvSupportInfo {
    let root_tq = (inv.entity_params.len() == 1)
        .then(|| inv.entity_params[0].1.target_qname())
        .flatten();
    let mut direct_roots = BTreeSet::new();
    if inv.entity_params.len() == 1 {
        direct_roots.insert(inv.entity_params[0].0.clone());
    }
    let mut state = SupportWalkState {
        ir,
        root_tq,
        support_fields: inv.support_fields.clone(),
        guard_cond_fields: BTreeSet::new(),
        non_guard_fields: BTreeSet::new(),
        quant_domain_entities: BTreeSet::new(),
        has_quant: false,
        has_nested_root_owned_all: false,
        type_quant_count: 0,
        has_non_positive_type_quant: false,
        has_cyclic_view: false,
        expansion_steps: 0,
        view_stack: Vec::new(),
        view_memo: BTreeMap::new(),
        let_pols: HashMap::new(),
        let_pols_views: HashSet::new(),
    };
    state.let_pols.extend(collect_let_bound_polarities(
        &inv.body,
        &ir.visibility_cover.views,
        PolarityMode::StrictPositiveForall,
        &mut state.view_memo,
    ));
    state.walk(&inv.body, true, false, &direct_roots);
    if let Some(w) = &inv.when_expr {
        state.let_pols.extend(collect_let_bound_polarities(
            w,
            &ir.visibility_cover.views,
            PolarityMode::StrictPositiveForall,
            &mut state.view_memo,
        ));
        let w_guard = expr_has_free_var_in(w, &direct_roots);
        state.walk(w, false, w_guard, &direct_roots);
    }
    let quant_pruning_safety = if !state.has_cyclic_view
        && state.type_quant_count == 1
        && !state.has_non_positive_type_quant
    {
        QuantPruningSafety::SafeSinglePositive
    } else {
        QuantPruningSafety::FullQuantDomain
    };
    InvSupportInfo {
        support_fields: state.support_fields,
        guard_cond_fields: state.guard_cond_fields,
        non_guard_fields: state.non_guard_fields,
        has_quant: state.has_quant,
        quant_domain_entities: state.quant_domain_entities,
        has_nested_root_owned_all: state.has_nested_root_owned_all,
        quant_pruning_safety,
    }
}

pub(crate) fn analyze_expose_support(ir: &UnifiedIr, exp: &IrExpose) -> BTreeSet<(String, String)> {
    let mut state = SupportWalkState {
        ir,
        root_tq: None,
        support_fields: exp.reads_fields.clone(),
        guard_cond_fields: BTreeSet::new(),
        non_guard_fields: BTreeSet::new(),
        quant_domain_entities: BTreeSet::new(),
        has_quant: false,
        has_nested_root_owned_all: false,
        type_quant_count: 0,
        has_non_positive_type_quant: false,
        has_cyclic_view: false,
        expansion_steps: 0,
        view_stack: Vec::new(),
        view_memo: BTreeMap::new(),
        let_pols: HashMap::new(),
        let_pols_views: HashSet::new(),
    };
    let empty_roots = BTreeSet::new();
    if let Some(w) = &exp.when_expr {
        state.let_pols.extend(collect_let_bound_polarities(
            w,
            &ir.visibility_cover.views,
            PolarityMode::StrictPositiveForall,
            &mut state.view_memo,
        ));
        state.walk(w, false, true, &empty_roots);
    }
    for clause in &exp.clauses {
        match clause {
            IrExposeClause::Reads(exprs) => {
                for e in exprs {
                    state.let_pols.extend(collect_let_bound_polarities(
                        e,
                        &ir.visibility_cover.views,
                        PolarityMode::StrictPositiveForall,
                        &mut state.view_memo,
                    ));
                    state.walk(e, false, false, &empty_roots);
                }
            }
            IrExposeClause::OptionalReads { expr, .. }
            | IrExposeClause::ObserveCost { expr, .. } => {
                state.let_pols.extend(collect_let_bound_polarities(
                    expr,
                    &ir.visibility_cover.views,
                    PolarityMode::StrictPositiveForall,
                    &mut state.view_memo,
                ));
                state.walk(expr, false, false, &empty_roots);
            }
        }
    }
    state.support_fields
}

#[cfg(test)]
mod tests {
    use super::*;
    use archsig_lang::check::check_bundle;
    use archsig_lang::parser::{
        archmap::parse_archmap_file, law::parse_law_file, schema::parse_schema_file,
        workspace::parse_workspace_file,
    };
    use archsig_lang::span::SourceFile;

    #[test]
    fn exists_collection_over_forall_forces_full_quant_domain() {
        let ws = "workspace T {\n  root \".\";\n  schemas [\"a.atoms\"];\n  laws [\"a.law\"];\n  maps [\"a.archmap\"];\n}\n"
            .to_owned();
        let sch = r#"
schema S version 1 {
  entity Parent "pa" { cap: Z "cap"; }
  entity Child "ch" { parent: Ref<Parent> "parent"; k: Z "k"; }
}
"#
        .to_owned();
        let law = r#"
law L using S {
  invariant required ex_coll_forall(p: Parent) {
    exists x in [1, 2] . forall c: Child . (c.k + x) <= p.cap
  }
}
"#
        .to_owned();
        let map = r#"
archmap M using S {
  origin o0 observed via runtime_observation @ "s.rs:1";
  snapshot s1 by o0 {
    subject p1: Parent { cap = 10; }
    subject ch1: Child { parent = @s1/p1; k = 1; }
  }
}
"#
        .to_owned();
        let f0 = SourceFile::new(0, "archsig.workspace".to_owned(), ws);
        let f1 = SourceFile::new(1, "a.atoms".to_owned(), sch);
        let f2 = SourceFile::new(2, "a.law".to_owned(), law);
        let f3 = SourceFile::new(3, "a.archmap".to_owned(), map);
        let checked = check_bundle(
            vec![f0.clone(), f1.clone(), f2.clone(), f3.clone()],
            &parse_workspace_file(&f0).unwrap(),
            &[parse_schema_file(&f1).unwrap()],
            &[parse_law_file(&f2).unwrap()],
            &[parse_archmap_file(&f3).unwrap()],
            None,
        )
        .unwrap();
        let ir = archsig_ir::lower_bundle(&checked, None).unwrap();
        let inv = &ir.constraint_system.invariants["L.ex_coll_forall"];
        let info = analyze_invariant_support(&ir, inv);
        assert_eq!(
            info.quant_pruning_safety,
            QuantPruningSafety::FullQuantDomain
        );
    }
}
