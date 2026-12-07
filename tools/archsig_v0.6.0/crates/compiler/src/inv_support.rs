//! 型付きクロスエンティティ不変条件サポート解析および `expose` サポート収集。

use crate::inv_subject_collect::collect_pat_bound_names;
use crate::poly_lower::entity_or_arrow_qname;
use archsig_ir::model::{IrExpose, IrSubject};
use archsig_ir::{
    BinaryOp, IrExposeClause, IrInvariant, QuantKind, TypedExpr, TypedExprKind, TypedQuantDomain,
    UnifiedIr,
};
use archsig_lang::check::schema::ResolvedType;
use std::collections::BTreeSet;

fn expr_mentions_any_var(expr: &TypedExpr, vars: &BTreeSet<String>) -> bool {
    if vars.is_empty() {
        return false;
    }
    match &expr.kind {
        TypedExprKind::Unit
        | TypedExprKind::Bool(_)
        | TypedExprKind::String(_)
        | TypedExprKind::Int(_)
        | TypedExprKind::Rat { .. }
        | TypedExprKind::Fp { .. }
        | TypedExprKind::None => false,
        TypedExprKind::Var(v) => vars.contains(v),
        TypedExprKind::Some(inner)
        | TypedExprKind::Count(inner)
        | TypedExprKind::Sum(inner)
        | TypedExprKind::Rem { expr: inner, .. }
        | TypedExprKind::TupleIndex { target: inner, .. }
        | TypedExprKind::Pow { base: inner, .. }
        | TypedExprKind::Unary { expr: inner, .. }
        | TypedExprKind::FieldAccess { target: inner, .. }
        | TypedExprKind::OwnedAll { owner: inner, .. } => expr_mentions_any_var(inner, vars),
        TypedExprKind::Ctor { args, .. }
        | TypedExprKind::Tuple(args)
        | TypedExprKind::ListLit(args)
        | TypedExprKind::SetLit(args)
        | TypedExprKind::ViewCall { args, .. } => {
            args.iter().any(|a| expr_mentions_any_var(a, vars))
        }
        TypedExprKind::FnCall { callee, args } => {
            expr_mentions_any_var(callee, vars)
                || args.iter().any(|a| expr_mentions_any_var(a, vars))
        }
        TypedExprKind::Index { target, index }
        | TypedExprKind::Binary {
            lhs: target,
            rhs: index,
            ..
        } => expr_mentions_any_var(target, vars) || expr_mentions_any_var(index, vars),
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            expr_mentions_any_var(cond, vars)
                || expr_mentions_any_var(then_branch, vars)
                || expr_mentions_any_var(else_branch, vars)
        }
        TypedExprKind::Let { name, value, body } => {
            if expr_mentions_any_var(value, vars) {
                return true;
            }
            if vars.contains(name) {
                let mut inner = vars.clone();
                inner.remove(name);
                expr_mentions_any_var(body, &inner)
            } else {
                expr_mentions_any_var(body, vars)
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
            if expr_mentions_any_var(iter, vars) {
                return true;
            }
            let inner;
            let scope = if vars.contains(var) {
                inner = {
                    let mut s = vars.clone();
                    s.remove(var);
                    s
                };
                &inner
            } else {
                vars
            };
            filter
                .as_ref()
                .is_some_and(|f| expr_mentions_any_var(f, scope))
                || expr_mentions_any_var(elem, scope)
        }
        TypedExprKind::Match { scrutinee, arms } => {
            if expr_mentions_any_var(scrutinee, vars) {
                return true;
            }
            arms.iter().any(|arm| {
                let mut bound = Vec::new();
                collect_pat_bound_names(&arm.pattern, &mut bound);
                let mut inner = vars.clone();
                for b in &bound {
                    inner.remove(b);
                }
                expr_mentions_any_var(&arm.body, &inner)
            })
        }
        TypedExprKind::Quant {
            var, domain, body, ..
        } => {
            let col_hit = match domain {
                TypedQuantDomain::Type(_) => false,
                TypedQuantDomain::Collection(col) => expr_mentions_any_var(col, vars),
            };
            if col_hit {
                return true;
            }
            if vars.contains(var) {
                let mut inner = vars.clone();
                inner.remove(var);
                expr_mentions_any_var(body, &inner)
            } else {
                expr_mentions_any_var(body, vars)
            }
        }
    }
}

fn expr_uses_var_non_positively(
    expr: &TypedExpr,
    target_var: &str,
    positive: bool,
    ir: &UnifiedIr,
    view_stack: &mut Vec<String>,
) -> bool {
    match &expr.kind {
        TypedExprKind::Unit
        | TypedExprKind::Bool(_)
        | TypedExprKind::String(_)
        | TypedExprKind::Int(_)
        | TypedExprKind::Rat { .. }
        | TypedExprKind::Fp { .. }
        | TypedExprKind::None => false,
        TypedExprKind::Var(v) => v == target_var && !positive,
        TypedExprKind::Binary { op, lhs, rhs } => match op {
            BinaryOp::And | BinaryOp::Or => {
                expr_uses_var_non_positively(lhs, target_var, positive, ir, view_stack)
                    || expr_uses_var_non_positively(rhs, target_var, positive, ir, view_stack)
            }
            BinaryOp::Implies => {
                expr_uses_var_non_positively(lhs, target_var, false, ir, view_stack)
                    || expr_uses_var_non_positively(rhs, target_var, positive, ir, view_stack)
            }
            _ => {
                expr_uses_var_non_positively(lhs, target_var, false, ir, view_stack)
                    || expr_uses_var_non_positively(rhs, target_var, false, ir, view_stack)
            }
        },
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            expr_uses_var_non_positively(cond, target_var, false, ir, view_stack)
                || expr_uses_var_non_positively(then_branch, target_var, positive, ir, view_stack)
                || expr_uses_var_non_positively(else_branch, target_var, positive, ir, view_stack)
        }
        TypedExprKind::Match { scrutinee, arms } => {
            if expr_uses_var_non_positively(scrutinee, target_var, false, ir, view_stack) {
                return true;
            }
            arms.iter().any(|arm| {
                let mut bound = Vec::new();
                collect_pat_bound_names(&arm.pattern, &mut bound);
                if bound.iter().any(|b| b == target_var) {
                    false
                } else {
                    expr_uses_var_non_positively(&arm.body, target_var, positive, ir, view_stack)
                }
            })
        }
        TypedExprKind::Let { name, value, body } => {
            let val_pos = positive
                && !expr_uses_var_non_positively(body, name, positive, ir, view_stack);
            if expr_uses_var_non_positively(value, target_var, val_pos, ir, view_stack) {
                return true;
            }
            name != target_var
                && expr_uses_var_non_positively(body, target_var, positive, ir, view_stack)
        }
        TypedExprKind::Quant {
            kind,
            var,
            domain,
            body,
            ..
        } => {
            if let TypedQuantDomain::Collection(col) = domain
                && expr_uses_var_non_positively(col, target_var, false, ir, view_stack)
            {
                return true;
            }
            let body_pos = positive && matches!(kind, QuantKind::Forall);
            var != target_var
                && expr_uses_var_non_positively(body, target_var, body_pos, ir, view_stack)
        }
        TypedExprKind::ViewCall { view_qname, args } => {
            if view_stack.iter().any(|s| s == view_qname) {
                let vset = BTreeSet::from([target_var.to_owned()]);
                return args.iter().any(|a| expr_mentions_any_var(a, &vset));
            }
            let Some(view) = ir.visibility_cover.views.get(view_qname) else {
                let vset = BTreeSet::from([target_var.to_owned()]);
                return args.iter().any(|a| expr_mentions_any_var(a, &vset));
            };
            view_stack.push(view_qname.clone());
            let mut non_pos = false;
            for (idx, arg) in args.iter().enumerate() {
                let arg_pos = view.params.get(idx).is_some_and(|(pname, _)| {
                    positive
                        && !expr_uses_var_non_positively(
                            &view.body,
                            pname,
                            positive,
                            ir,
                            view_stack,
                        )
                });
                if expr_uses_var_non_positively(arg, target_var, arg_pos, ir, view_stack) {
                    non_pos = true;
                    break;
                }
            }
            view_stack.pop();
            non_pos
        }
        TypedExprKind::Some(inner)
        | TypedExprKind::Count(inner)
        | TypedExprKind::Sum(inner)
        | TypedExprKind::Rem { expr: inner, .. }
        | TypedExprKind::TupleIndex { target: inner, .. }
        | TypedExprKind::Pow { base: inner, .. }
        | TypedExprKind::Unary { expr: inner, .. }
        | TypedExprKind::FieldAccess { target: inner, .. }
        | TypedExprKind::OwnedAll { owner: inner, .. } => {
            expr_uses_var_non_positively(inner, target_var, false, ir, view_stack)
        }
        TypedExprKind::Ctor { args, .. }
        | TypedExprKind::Tuple(args)
        | TypedExprKind::ListLit(args)
        | TypedExprKind::SetLit(args) => args
            .iter()
            .any(|a| expr_uses_var_non_positively(a, target_var, false, ir, view_stack)),
        TypedExprKind::FnCall { callee, args } => {
            expr_uses_var_non_positively(callee, target_var, false, ir, view_stack)
                || args
                    .iter()
                    .any(|a| expr_uses_var_non_positively(a, target_var, false, ir, view_stack))
        }
        TypedExprKind::Index { target, index } => {
            expr_uses_var_non_positively(target, target_var, false, ir, view_stack)
                || expr_uses_var_non_positively(index, target_var, false, ir, view_stack)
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
            if expr_uses_var_non_positively(iter, target_var, false, ir, view_stack) {
                return true;
            }
            if var == target_var {
                return false;
            }
            filter
                .as_ref()
                .is_some_and(|f| expr_uses_var_non_positively(f, target_var, false, ir, view_stack))
                || expr_uses_var_non_positively(elem, target_var, false, ir, view_stack)
        }
    }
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
        return entity_or_arrow_qname(&inv.entity_params[0].1)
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
            TypedExprKind::Unit
            | TypedExprKind::Bool(_)
            | TypedExprKind::String(_)
            | TypedExprKind::Int(_)
            | TypedExprKind::Rat { .. }
            | TypedExprKind::Fp { .. }
            | TypedExprKind::None
            | TypedExprKind::Var(_) => {}
            TypedExprKind::Some(inner)
            | TypedExprKind::Count(inner)
            | TypedExprKind::Sum(inner)
            | TypedExprKind::Rem { expr: inner, .. }
            | TypedExprKind::TupleIndex { target: inner, .. }
            | TypedExprKind::Pow { base: inner, .. } => {
                self.walk(inner, false, in_guard_cond, direct_roots);
            }
            TypedExprKind::Unary { expr: inner, .. } => {
                self.walk(inner, false, in_guard_cond, direct_roots);
            }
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
                    && entity_or_arrow_qname(&owner.ty)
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
            TypedExprKind::Ctor { args, .. }
            | TypedExprKind::Tuple(args)
            | TypedExprKind::ListLit(args)
            | TypedExprKind::SetLit(args) => {
                for a in args {
                    self.walk(a, false, in_guard_cond, direct_roots);
                }
            }
            TypedExprKind::FnCall { callee, args } => {
                self.walk(callee, false, in_guard_cond, direct_roots);
                for a in args {
                    self.walk(a, false, in_guard_cond, direct_roots);
                }
            }
            TypedExprKind::ViewCall { view_qname, args } => {
                for (idx, a) in args.iter().enumerate() {
                    let arg_pos = if positive
                        && !self.view_stack.iter().any(|s| s == view_qname)
                        && let Some(view) = self.ir.visibility_cover.views.get(view_qname)
                        && let Some((pname, _)) = view.params.get(idx)
                    {
                        let mut vs = self.view_stack.clone();
                        vs.push(view_qname.clone());
                        !expr_uses_var_non_positively(
                            &view.body,
                            pname,
                            positive,
                            self.ir,
                            &mut vs,
                        )
                    } else {
                        false
                    };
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
                iter,
                filter,
                ..
            }
            | TypedExprKind::SetComp {
                elem,
                iter,
                filter,
                ..
            } => {
                self.walk(iter, false, in_guard_cond, direct_roots);
                if let Some(f) = filter {
                    let f_guard = in_guard_cond || expr_mentions_any_var(f, direct_roots);
                    self.walk(f, false, f_guard, direct_roots);
                }
                self.walk(elem, false, in_guard_cond, direct_roots);
            }
            TypedExprKind::Index { target, index } => {
                self.walk(target, false, in_guard_cond, direct_roots);
                self.walk(index, false, in_guard_cond, direct_roots);
            }
            TypedExprKind::Binary { op, lhs, rhs } => match op {
                BinaryOp::And | BinaryOp::Or => {
                    self.walk(lhs, positive, in_guard_cond, direct_roots);
                    self.walk(rhs, positive, in_guard_cond, direct_roots);
                }
                BinaryOp::Implies => {
                    let lhs_guard = in_guard_cond || expr_mentions_any_var(lhs, direct_roots);
                    self.walk(lhs, false, lhs_guard, direct_roots);
                    self.walk(rhs, positive, in_guard_cond, direct_roots);
                }
                _ => {
                    self.walk(lhs, false, in_guard_cond, direct_roots);
                    self.walk(rhs, false, in_guard_cond, direct_roots);
                }
            },
            TypedExprKind::Let { name, value, body } => {
                let mut vs = self.view_stack.clone();
                let val_pos = positive
                    && !expr_uses_var_non_positively(body, name, positive, self.ir, &mut vs);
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
                let cond_guard = in_guard_cond || expr_mentions_any_var(cond, direct_roots);
                self.walk(cond, false, cond_guard, direct_roots);
                self.walk(then_branch, positive, in_guard_cond, direct_roots);
                self.walk(else_branch, positive, in_guard_cond, direct_roots);
            }
            TypedExprKind::Match { scrutinee, arms } => {
                let scr_guard = in_guard_cond || expr_mentions_any_var(scrutinee, direct_roots);
                self.walk(scrutinee, false, scr_guard, direct_roots);
                for arm in arms {
                    let mut child_roots = direct_roots.clone();
                    let mut bound = Vec::new();
                    collect_pat_bound_names(&arm.pattern, &mut bound);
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
        }
    }
}

pub(crate) fn analyze_invariant_support(
    ir: &UnifiedIr,
    _using_schemas: &[String],
    inv: &IrInvariant,
) -> InvSupportInfo {
    let root_tq = (inv.entity_params.len() == 1)
        .then(|| entity_or_arrow_qname(&inv.entity_params[0].1))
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
    };
    state.walk(&inv.body, true, false, &direct_roots);
    if let Some(w) = &inv.when_expr {
        let w_guard = expr_mentions_any_var(w, &direct_roots);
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

pub(crate) fn analyze_expose_support(
    ir: &UnifiedIr,
    _using_schemas: &[String],
    exp: &IrExpose,
) -> BTreeSet<(String, String)> {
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
    };
    let empty_roots = BTreeSet::new();
    if let Some(w) = &exp.when_expr {
        state.walk(w, false, true, &empty_roots);
    }
    for clause in &exp.clauses {
        match clause {
            IrExposeClause::Reads(exprs) => {
                for e in exprs {
                    state.walk(e, false, false, &empty_roots);
                }
            }
            IrExposeClause::OptionalReads { expr, .. } | IrExposeClause::ObserveCost { expr, .. } => {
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
        let using = ["S".to_owned()];
        let info = analyze_invariant_support(&ir, &using, inv);
        assert_eq!(info.quant_pruning_safety, QuantPruningSafety::FullQuantDomain);
    }
}
