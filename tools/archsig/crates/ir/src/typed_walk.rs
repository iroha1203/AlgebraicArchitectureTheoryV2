//! `TypedExpr` の束縛・極性つき走査・capture-avoiding 変数置換・`view` 展開の共通基盤。
//!
//! #7005 P-9 および #7012（項目 2・3）の単一の真実源として、`Match`・`Let`・`Quant`・
//! `ListComp`・`SetComp` の束縛除去、論理極性伝播、および衝突回避 α-変換を一元化する。

use crate::model::IrView;
pub use crate::typed_subst::{
    inline_views_capture_avoiding, map_typed_expr_children, substitute_typed_expr,
};
use archsig_lang::ast::expr::{BinaryOp, QuantKind, UnaryOp};
use archsig_lang::typed::{
    TypedExpr, TypedExprKind, TypedPattern, TypedPatternKind, TypedQuantDomain,
};
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// 式の評価文脈における極性。
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ExprPolarity {
    /// 肯定文脈のみ（例: 結論側・`and`/`or` の下）。
    Positive,
    /// 否定文脈のみ（例: `not` の下・`==>` の左辺・`== false`）。
    Negative,
    /// 肯定・否定の両文脈（例: `if` 条件、`Bool == Bool`、非単調演算）。
    Both,
}

impl ExprPolarity {
    #[must_use]
    pub const fn from_bool(positive: bool) -> Self {
        if positive {
            Self::Positive
        } else {
            Self::Negative
        }
    }

    #[must_use]
    pub const fn flip(self) -> Self {
        match self {
            Self::Positive => Self::Negative,
            Self::Negative => Self::Positive,
            Self::Both => Self::Both,
        }
    }

    #[must_use]
    pub const fn compose(self, inner: Self) -> Self {
        match (self, inner) {
            (Self::Both, _) | (_, Self::Both) => Self::Both,
            (Self::Positive, x) => x,
            (Self::Negative, x) => x.flip(),
        }
    }

    #[must_use]
    pub const fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Positive, Self::Positive) => Self::Positive,
            (Self::Negative, Self::Negative) => Self::Negative,
            _ => Self::Both,
        }
    }

    #[must_use]
    pub const fn includes_positive(self) -> bool {
        matches!(self, Self::Positive | Self::Both)
    }

    #[must_use]
    pub const fn includes_negative(self) -> bool {
        matches!(self, Self::Negative | Self::Both)
    }

    #[must_use]
    pub const fn is_strictly_positive(self) -> bool {
        matches!(self, Self::Positive)
    }
}

/// 極性伝播の規則モード。
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PolarityMode {
    /// 論理単調性に基づく極性（`forall`/`exists` の本体は親極性を維持、`not` / `==>` 左辺 / `== false` で反転）。
    Logical,
    /// 単一正位置 `forall` 枝刈り安全性検査用（`exists` 本体・否定・等式をすべて非正 `Both` へ潰す）。
    StrictPositiveForall,
}

/// `TypedExpr` の直接子ノードと、そのスコープで新たに束縛される変数・相対極性。
#[derive(Clone, Debug)]
pub struct ScopedChild<'a> {
    pub expr: &'a TypedExpr,
    pub newly_bound: Vec<String>,
    pub rel_polarity: ExprPolarity,
}

/// パターンが束縛する全変数名を集合へ収集する。
pub fn collect_pattern_bound_vars(pat: &TypedPattern, out: &mut BTreeSet<String>) {
    match &pat.kind {
        TypedPatternKind::Var(name) => {
            out.insert(name.clone());
        }
        TypedPatternKind::Some(inner) => collect_pattern_bound_vars(inner, out),
        TypedPatternKind::Tuple(ps) | TypedPatternKind::Ctor { args: ps, .. } => {
            for p in ps {
                collect_pattern_bound_vars(p, out);
            }
        }
        TypedPatternKind::Wildcard
        | TypedPatternKind::Unit
        | TypedPatternKind::Bool(_)
        | TypedPatternKind::String(_)
        | TypedPatternKind::Int(_)
        | TypedPatternKind::Rat { .. }
        | TypedPatternKind::Fp { .. }
        | TypedPatternKind::None => {}
    }
}

/// パターンが束縛する全変数名を出現順で収集する。
pub fn collect_pattern_bound_names(pat: &TypedPattern, out: &mut Vec<String>) {
    match &pat.kind {
        TypedPatternKind::Var(name) => out.push(name.clone()),
        TypedPatternKind::Some(inner) => collect_pattern_bound_names(inner, out),
        TypedPatternKind::Tuple(ps) | TypedPatternKind::Ctor { args: ps, .. } => {
            for p in ps {
                collect_pattern_bound_names(p, out);
            }
        }
        TypedPatternKind::Wildcard
        | TypedPatternKind::Unit
        | TypedPatternKind::Bool(_)
        | TypedPatternKind::String(_)
        | TypedPatternKind::Int(_)
        | TypedPatternKind::Rat { .. }
        | TypedPatternKind::Fp { .. }
        | TypedPatternKind::None => {}
    }
}

/// パターン内の束縛変数名を `renames` に従って改名する。
#[must_use]
pub fn rename_pattern_vars(pat: &TypedPattern, renames: &BTreeMap<String, String>) -> TypedPattern {
    let kind = match &pat.kind {
        TypedPatternKind::Var(name) => {
            TypedPatternKind::Var(renames.get(name).cloned().unwrap_or_else(|| name.clone()))
        }
        TypedPatternKind::Some(inner) => {
            TypedPatternKind::Some(Box::new(rename_pattern_vars(inner, renames)))
        }
        TypedPatternKind::Tuple(ps) => {
            TypedPatternKind::Tuple(ps.iter().map(|p| rename_pattern_vars(p, renames)).collect())
        }
        TypedPatternKind::Ctor {
            data_qname,
            ctor_qname,
            ctor_short,
            args,
        } => TypedPatternKind::Ctor {
            data_qname: data_qname.clone(),
            ctor_qname: ctor_qname.clone(),
            ctor_short: ctor_short.clone(),
            args: args
                .iter()
                .map(|p| rename_pattern_vars(p, renames))
                .collect(),
        },
        other => other.clone(),
    };
    TypedPattern {
        kind,
        ty: pat.ty.clone(),
    }
}

/// `TypedExpr` の直接子ノードを束縛変数・論理相対極性付きで列挙する単一ヘルパ。
pub fn for_each_scoped_child<'a>(expr: &'a TypedExpr, on_child: &mut impl FnMut(ScopedChild<'a>)) {
    let mut emit = |child: &'a TypedExpr, newly_bound: Vec<String>, rel_polarity: ExprPolarity| {
        on_child(ScopedChild {
            expr: child,
            newly_bound,
            rel_polarity,
        });
    };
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
        | TypedExprKind::Pow { base: inner, .. }
        | TypedExprKind::FieldAccess { target: inner, .. }
        | TypedExprKind::OwnedAll { owner: inner, .. } => {
            emit(inner, Vec::new(), ExprPolarity::Both);
        }
        TypedExprKind::Unary { op, expr: inner } => {
            let rel = match op {
                UnaryOp::Not => ExprPolarity::Negative,
                UnaryOp::Neg => ExprPolarity::Both,
            };
            emit(inner, Vec::new(), rel);
        }
        TypedExprKind::Ctor { args, .. }
        | TypedExprKind::Tuple(args)
        | TypedExprKind::ListLit(args)
        | TypedExprKind::SetLit(args)
        | TypedExprKind::ViewCall { args, .. } => {
            for a in args {
                emit(a, Vec::new(), ExprPolarity::Both);
            }
        }
        TypedExprKind::FnCall { callee, args } => {
            emit(callee, Vec::new(), ExprPolarity::Both);
            for a in args {
                emit(a, Vec::new(), ExprPolarity::Both);
            }
        }
        TypedExprKind::Index { target, index } => {
            emit(target, Vec::new(), ExprPolarity::Both);
            emit(index, Vec::new(), ExprPolarity::Both);
        }
        TypedExprKind::Binary { op, lhs, rhs } => match op {
            BinaryOp::And | BinaryOp::Or => {
                emit(lhs, Vec::new(), ExprPolarity::Positive);
                emit(rhs, Vec::new(), ExprPolarity::Positive);
            }
            BinaryOp::Implies => {
                emit(lhs, Vec::new(), ExprPolarity::Negative);
                emit(rhs, Vec::new(), ExprPolarity::Positive);
            }
            BinaryOp::Eq | BinaryOp::NotEq => {
                let is_eq = *op == BinaryOp::Eq;
                if let TypedExprKind::Bool(b) = rhs.kind {
                    let rel = if b == is_eq {
                        ExprPolarity::Positive
                    } else {
                        ExprPolarity::Negative
                    };
                    emit(lhs, Vec::new(), rel);
                    emit(rhs, Vec::new(), ExprPolarity::Both);
                } else if let TypedExprKind::Bool(b) = lhs.kind {
                    let rel = if b == is_eq {
                        ExprPolarity::Positive
                    } else {
                        ExprPolarity::Negative
                    };
                    emit(lhs, Vec::new(), ExprPolarity::Both);
                    emit(rhs, Vec::new(), rel);
                } else {
                    emit(lhs, Vec::new(), ExprPolarity::Both);
                    emit(rhs, Vec::new(), ExprPolarity::Both);
                }
            }
            _ => {
                emit(lhs, Vec::new(), ExprPolarity::Both);
                emit(rhs, Vec::new(), ExprPolarity::Both);
            }
        },
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            emit(cond, Vec::new(), ExprPolarity::Both);
            emit(then_branch, Vec::new(), ExprPolarity::Positive);
            emit(else_branch, Vec::new(), ExprPolarity::Positive);
        }
        TypedExprKind::Let { name, value, body } => {
            emit(value, Vec::new(), ExprPolarity::Both);
            emit(body, vec![name.clone()], ExprPolarity::Positive);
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
            emit(iter, Vec::new(), ExprPolarity::Both);
            if let Some(f) = filter {
                emit(f, vec![var.clone()], ExprPolarity::Both);
            }
            emit(elem, vec![var.clone()], ExprPolarity::Both);
        }
        TypedExprKind::Match { scrutinee, arms } => {
            emit(scrutinee, Vec::new(), ExprPolarity::Both);
            for arm in arms {
                let mut bound = Vec::new();
                collect_pattern_bound_names(&arm.pattern, &mut bound);
                emit(&arm.body, bound, ExprPolarity::Positive);
            }
        }
        TypedExprKind::Quant {
            var, domain, body, ..
        } => {
            if let TypedQuantDomain::Collection(col) = domain {
                emit(col, Vec::new(), ExprPolarity::Both);
            }
            emit(body, vec![var.clone()], ExprPolarity::Positive);
        }
    }
}

/// 式中の自由変数集合を収集する（全束縛構文を統一的に考慮）。
pub fn collect_free_vars(expr: &TypedExpr, out: &mut BTreeSet<String>) {
    fn rec(expr: &TypedExpr, shadowed: &BTreeSet<String>, out: &mut BTreeSet<String>) {
        if let TypedExprKind::Var(name) = &expr.kind {
            if !shadowed.contains(name) {
                out.insert(name.clone());
            }
            return;
        }
        for_each_scoped_child(expr, &mut |child| {
            if child.newly_bound.is_empty() {
                rec(child.expr, shadowed, out);
            } else {
                let mut inner = shadowed.clone();
                inner.extend(child.newly_bound);
                rec(child.expr, &inner, out);
            }
        });
    }
    rec(expr, &BTreeSet::new(), out);
}

/// 式中の自由変数と型を深さ上限つきで収集する（深さ超過時は `false` を返す）。
pub fn collect_free_vars_typed(
    expr: &TypedExpr,
    out: &mut BTreeMap<String, archsig_lang::check::schema::ResolvedType>,
    max_depth: usize,
) -> bool {
    fn rec(
        expr: &TypedExpr,
        shadowed: &BTreeSet<String>,
        out: &mut BTreeMap<String, archsig_lang::check::schema::ResolvedType>,
        depth: usize,
        max_depth: usize,
    ) -> bool {
        if depth > max_depth {
            return false;
        }
        archsig_common::maybe_grow_stack(|| {
            if let TypedExprKind::Var(name) = &expr.kind {
                if !shadowed.contains(name.as_str()) {
                    out.entry(name.clone()).or_insert_with(|| expr.ty.clone());
                }
                return true;
            }
            let mut ok = true;
            for_each_scoped_child(expr, &mut |child| {
                if !ok {
                    return;
                }
                if child.newly_bound.is_empty() {
                    if !rec(child.expr, shadowed, out, depth + 1, max_depth) {
                        ok = false;
                    }
                } else {
                    let mut inner = shadowed.clone();
                    inner.extend(child.newly_bound);
                    if !rec(child.expr, &inner, out, depth + 1, max_depth) {
                        ok = false;
                    }
                }
            });
            ok
        })
    }
    rec(expr, &BTreeSet::new(), out, 0, max_depth)
}

/// 式中に出現する全変数名（自由変数＋束縛変数）を収集する。
pub fn collect_all_vars(expr: &TypedExpr, out: &mut BTreeSet<String>) {
    if let TypedExprKind::Var(name) = &expr.kind {
        out.insert(name.clone());
        return;
    }
    for_each_scoped_child(expr, &mut |child| {
        for b in child.newly_bound {
            out.insert(b);
        }
        collect_all_vars(child.expr, out);
    });
}

/// 式が `targets` に含まれる変数を自由参照するか判定する。
#[must_use]
pub fn expr_has_free_var_in(expr: &TypedExpr, targets: &BTreeSet<String>) -> bool {
    if targets.is_empty() {
        return false;
    }
    if let TypedExprKind::Var(name) = &expr.kind {
        return targets.contains(name);
    }
    let mut found = false;
    for_each_scoped_child(expr, &mut |child| {
        if found {
            return;
        }
        if child.newly_bound.is_empty() {
            if expr_has_free_var_in(child.expr, targets) {
                found = true;
            }
        } else if child.newly_bound.iter().any(|b| targets.contains(b)) {
            let mut inner = targets.clone();
            for b in &child.newly_bound {
                inner.remove(b);
            }
            if expr_has_free_var_in(child.expr, &inner) {
                found = true;
            }
        } else if expr_has_free_var_in(child.expr, targets) {
            found = true;
        }
    });
    found
}

fn merge_pol_map(
    dst: &mut BTreeMap<String, ExprPolarity>,
    src: BTreeMap<String, ExprPolarity>,
    outer: ExprPolarity,
) {
    for (k, v) in src {
        let eff = outer.compose(v);
        dst.entry(k)
            .and_modify(|cur| *cur = cur.join(eff))
            .or_insert(eff);
    }
}

/// ボトムアップ 1 パスで、式中の各自由変数がどの極性で利用されるかを計算する。
///
/// `Let` の入れ子でも式ノードあたり 1 回しか走査しないため指数爆発を起こさない。
/// 循環 `ViewCall` または未定義 `ViewCall` は安全側（`ExprPolarity::Both`）へ倒す。
#[must_use]
pub fn collect_free_var_polarities(
    expr: &TypedExpr,
    views: &BTreeMap<String, IrView>,
    mode: PolarityMode,
) -> BTreeMap<String, ExprPolarity> {
    let mut view_memo = BTreeMap::new();
    let mut view_stack = Vec::new();
    collect_fvp_inner(expr, views, mode, &mut view_memo, &mut view_stack, None)
}

/// メモ化キャッシュを共有するボトムアップ自由変数極性解析。
#[must_use]
pub fn collect_free_var_polarities_memo(
    expr: &TypedExpr,
    views: &BTreeMap<String, IrView>,
    mode: PolarityMode,
    view_memo: &mut BTreeMap<(String, PolarityMode), BTreeMap<String, ExprPolarity>>,
) -> BTreeMap<String, ExprPolarity> {
    let mut view_stack = Vec::new();
    collect_fvp_inner(expr, views, mode, view_memo, &mut view_stack, None)
}

/// 式中の全 `Let` ノード（ノードアドレス `expr as *const TypedExpr as usize`）に対する
/// 束縛変数極性マップをボトムアップ 1 パスで収集する。
#[must_use]
pub fn collect_let_bound_polarities(
    expr: &TypedExpr,
    views: &BTreeMap<String, IrView>,
    mode: PolarityMode,
    view_memo: &mut BTreeMap<(String, PolarityMode), BTreeMap<String, ExprPolarity>>,
) -> HashMap<usize, Option<ExprPolarity>> {
    let mut let_pols = HashMap::new();
    let mut view_stack = Vec::new();
    let _ = collect_fvp_inner(
        expr,
        views,
        mode,
        view_memo,
        &mut view_stack,
        Some(&mut let_pols),
    );
    let_pols
}

fn collect_fvp_inner(
    expr: &TypedExpr,
    views: &BTreeMap<String, IrView>,
    mode: PolarityMode,
    view_memo: &mut BTreeMap<(String, PolarityMode), BTreeMap<String, ExprPolarity>>,
    view_stack: &mut Vec<String>,
    mut let_out: Option<&mut HashMap<usize, Option<ExprPolarity>>>,
) -> BTreeMap<String, ExprPolarity> {
    match &expr.kind {
        TypedExprKind::Var(name) => BTreeMap::from([(name.clone(), ExprPolarity::Positive)]),
        TypedExprKind::Let { name, value, body } => {
            let mut body_map = collect_fvp_inner(
                body,
                views,
                mode,
                view_memo,
                view_stack,
                let_out.as_deref_mut(),
            );
            let name_pol = body_map.remove(name);
            if let Some(out) = let_out.as_deref_mut() {
                out.insert(expr as *const TypedExpr as usize, name_pol);
            }
            let val_outer = match (mode, name_pol) {
                (PolarityMode::Logical, None) => return body_map,
                (PolarityMode::Logical, Some(p)) => p,
                (PolarityMode::StrictPositiveForall, None) => ExprPolarity::Positive,
                (PolarityMode::StrictPositiveForall, Some(p)) => {
                    if p.is_strictly_positive() {
                        ExprPolarity::Positive
                    } else {
                        ExprPolarity::Both
                    }
                }
            };
            let val_map = collect_fvp_inner(value, views, mode, view_memo, view_stack, let_out);
            merge_pol_map(&mut body_map, val_map, val_outer);
            body_map
        }
        TypedExprKind::ViewCall { view_qname, args } => {
            let mut out = BTreeMap::new();
            let memo_key = (view_qname.clone(), mode);
            let view_param_pols = if view_stack.iter().any(|v| v == view_qname) {
                None
            } else if let Some(cached) = view_memo.get(&memo_key) {
                Some(cached.clone())
            } else if let Some(view) = views.get(view_qname) {
                view_stack.push(view_qname.clone());
                let body_map =
                    collect_fvp_inner(&view.body, views, mode, view_memo, view_stack, None);
                view_stack.pop();
                view_memo.insert(memo_key, body_map.clone());
                Some(body_map)
            } else {
                None
            };
            let Some(view) = views.get(view_qname) else {
                for a in args {
                    let am = collect_fvp_inner(
                        a,
                        views,
                        mode,
                        view_memo,
                        view_stack,
                        let_out.as_deref_mut(),
                    );
                    merge_pol_map(&mut out, am, ExprPolarity::Both);
                }
                return out;
            };
            for (idx, a) in args.iter().enumerate() {
                let param_pol = match (&view_param_pols, view.params.get(idx)) {
                    (Some(vmap), Some((pname, _))) => match (mode, vmap.get(pname).copied()) {
                        (PolarityMode::Logical, None) => None,
                        (PolarityMode::Logical, Some(p)) => Some(p),
                        (PolarityMode::StrictPositiveForall, None) => Some(ExprPolarity::Positive),
                        (PolarityMode::StrictPositiveForall, Some(p)) => {
                            Some(if p.is_strictly_positive() {
                                ExprPolarity::Positive
                            } else {
                                ExprPolarity::Both
                            })
                        }
                    },
                    _ => Some(ExprPolarity::Both),
                };
                if let Some(p) = param_pol {
                    let am = collect_fvp_inner(
                        a,
                        views,
                        mode,
                        view_memo,
                        view_stack,
                        let_out.as_deref_mut(),
                    );
                    merge_pol_map(&mut out, am, p);
                }
            }
            out
        }
        TypedExprKind::Quant {
            kind,
            var,
            domain,
            body,
            ..
        } => {
            let mut out = BTreeMap::new();
            if let TypedQuantDomain::Collection(col) = domain {
                let cm = collect_fvp_inner(
                    col,
                    views,
                    mode,
                    view_memo,
                    view_stack,
                    let_out.as_deref_mut(),
                );
                merge_pol_map(&mut out, cm, ExprPolarity::Both);
            }
            let mut bm = collect_fvp_inner(body, views, mode, view_memo, view_stack, let_out);
            bm.remove(var);
            let body_rel = match mode {
                PolarityMode::Logical => ExprPolarity::Positive,
                PolarityMode::StrictPositiveForall => {
                    if matches!(kind, QuantKind::Forall) {
                        ExprPolarity::Positive
                    } else {
                        ExprPolarity::Both
                    }
                }
            };
            merge_pol_map(&mut out, bm, body_rel);
            out
        }
        TypedExprKind::Unary {
            op: UnaryOp::Not,
            expr: inner,
        } => {
            let mut out = BTreeMap::new();
            let im = collect_fvp_inner(inner, views, mode, view_memo, view_stack, let_out);
            let rel = match mode {
                PolarityMode::Logical => ExprPolarity::Negative,
                PolarityMode::StrictPositiveForall => ExprPolarity::Both,
            };
            merge_pol_map(&mut out, im, rel);
            out
        }
        TypedExprKind::Binary {
            op: BinaryOp::Eq | BinaryOp::NotEq,
            lhs,
            rhs,
        } if mode == PolarityMode::StrictPositiveForall => {
            let mut out = BTreeMap::new();
            let lm = collect_fvp_inner(
                lhs,
                views,
                mode,
                view_memo,
                view_stack,
                let_out.as_deref_mut(),
            );
            let rm = collect_fvp_inner(rhs, views, mode, view_memo, view_stack, let_out);
            merge_pol_map(&mut out, lm, ExprPolarity::Both);
            merge_pol_map(&mut out, rm, ExprPolarity::Both);
            out
        }
        TypedExprKind::Binary {
            op: BinaryOp::Implies,
            lhs,
            rhs,
        } if mode == PolarityMode::StrictPositiveForall => {
            let mut out = BTreeMap::new();
            let lm = collect_fvp_inner(
                lhs,
                views,
                mode,
                view_memo,
                view_stack,
                let_out.as_deref_mut(),
            );
            let rm = collect_fvp_inner(rhs, views, mode, view_memo, view_stack, let_out);
            merge_pol_map(&mut out, lm, ExprPolarity::Both);
            merge_pol_map(&mut out, rm, ExprPolarity::Positive);
            out
        }
        _ => {
            let mut out = BTreeMap::new();
            for_each_scoped_child(expr, &mut |child| {
                let mut cm = collect_fvp_inner(
                    child.expr,
                    views,
                    mode,
                    view_memo,
                    view_stack,
                    let_out.as_deref_mut(),
                );
                for b in &child.newly_bound {
                    cm.remove(b);
                }
                let rel = match mode {
                    PolarityMode::Logical => child.rel_polarity,
                    PolarityMode::StrictPositiveForall => {
                        if child.rel_polarity.is_strictly_positive() {
                            ExprPolarity::Positive
                        } else {
                            ExprPolarity::Both
                        }
                    }
                };
                merge_pol_map(&mut out, cm, rel);
            });
            out
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use archsig_lang::check::schema::ResolvedType;
    use archsig_lang::typed::TypedMatchArm;

    fn var_bool(name: &str) -> TypedExpr {
        TypedExpr {
            kind: TypedExprKind::Var(name.to_owned()),
            ty: ResolvedType::Bool,
        }
    }

    fn bool_lit(b: bool) -> TypedExpr {
        TypedExpr {
            kind: TypedExprKind::Bool(b),
            ty: ResolvedType::Bool,
        }
    }

    #[test]
    fn capture_avoiding_subst_renames_colliding_let_binder() {
        // let flag = false in b   with  [b := flag]
        // 期待: let flag__alpha_0 = false in flag（元の b が自由変数 flag のまま残る）
        let expr = TypedExpr {
            kind: TypedExprKind::Let {
                name: "flag".to_owned(),
                value: Box::new(bool_lit(false)),
                body: Box::new(TypedExpr {
                    kind: TypedExprKind::Binary {
                        op: BinaryOp::Or,
                        lhs: Box::new(var_bool("flag")),
                        rhs: Box::new(var_bool("b")),
                    },
                    ty: ResolvedType::Bool,
                }),
            },
            ty: ResolvedType::Bool,
        };
        let subst = BTreeMap::from([("b".to_owned(), var_bool("flag"))]);
        let res = substitute_typed_expr(&expr, &subst);
        let TypedExprKind::Let { name, body, .. } = &res.kind else {
            panic!("expected Let");
        };
        assert_ne!(name, "flag", "colliding let binder must be alpha-renamed");
        let TypedExprKind::Binary { lhs, rhs, .. } = &body.kind else {
            panic!("expected Binary");
        };
        assert_eq!(lhs.kind, TypedExprKind::Var(name.clone()));
        assert_eq!(rhs.kind, TypedExprKind::Var("flag".to_owned()));
        let mut fvs = BTreeSet::new();
        collect_free_vars(&res, &mut fvs);
        assert_eq!(fvs, BTreeSet::from(["flag".to_owned()]));
    }

    #[test]
    fn capture_avoiding_subst_renames_colliding_match_and_quant_binders() {
        // match x { flag => b }  with [b := flag]
        let m_expr = TypedExpr {
            kind: TypedExprKind::Match {
                scrutinee: Box::new(var_bool("x")),
                arms: vec![TypedMatchArm {
                    pattern: TypedPattern {
                        kind: TypedPatternKind::Var("flag".to_owned()),
                        ty: ResolvedType::Bool,
                    },
                    body: var_bool("b"),
                }],
            },
            ty: ResolvedType::Bool,
        };
        let subst = BTreeMap::from([("b".to_owned(), var_bool("flag"))]);
        let res = substitute_typed_expr(&m_expr, &subst);
        let TypedExprKind::Match { arms, .. } = &res.kind else {
            panic!("expected Match");
        };
        assert_ne!(
            arms[0].pattern.kind,
            TypedPatternKind::Var("flag".to_owned())
        );
        assert_eq!(arms[0].body.kind, TypedExprKind::Var("flag".to_owned()));

        // forall flag: Bool . b  with [b := flag]
        let q_expr = TypedExpr {
            kind: TypedExprKind::Quant {
                kind: QuantKind::Forall,
                var: "flag".to_owned(),
                var_ty: ResolvedType::Bool,
                domain: TypedQuantDomain::Type(ResolvedType::Bool),
                body: Box::new(var_bool("b")),
            },
            ty: ResolvedType::Bool,
        };
        let q_res = substitute_typed_expr(&q_expr, &subst);
        let TypedExprKind::Quant { var, body, .. } = &q_res.kind else {
            panic!("expected Quant");
        };
        assert_ne!(var, "flag");
        assert_eq!(body.kind, TypedExprKind::Var("flag".to_owned()));
    }

    #[test]
    fn free_var_polarities_tracks_let_and_bool_eq_negation() {
        // let b = x in (b == false)  => x has Negative polarity
        let expr = TypedExpr {
            kind: TypedExprKind::Let {
                name: "b".to_owned(),
                value: Box::new(var_bool("x")),
                body: Box::new(TypedExpr {
                    kind: TypedExprKind::Binary {
                        op: BinaryOp::Eq,
                        lhs: Box::new(var_bool("b")),
                        rhs: Box::new(bool_lit(false)),
                    },
                    ty: ResolvedType::Bool,
                }),
            },
            ty: ResolvedType::Bool,
        };
        let map = collect_free_var_polarities(&expr, &BTreeMap::new(), PolarityMode::Logical);
        assert_eq!(map.get("x"), Some(&ExprPolarity::Negative));
        assert!(!map.contains_key("b"));
    }

    #[test]
    fn collect_let_bound_polarities_handles_deep_chain_in_single_pass() {
        let mut chain = var_bool("v0");
        for i in 1..=200usize {
            let name = format!("v{i}");
            let mut next_body = TypedExpr {
                kind: TypedExprKind::Let {
                    name: name.clone(),
                    value: Box::new(var_bool(&format!("v{}", i - 1))),
                    body: Box::new(chain),
                },
                ty: ResolvedType::Bool,
            };
            if i == 200 {
                next_body = TypedExpr {
                    kind: TypedExprKind::Let {
                        name: name.clone(),
                        value: Box::new(var_bool("x")),
                        body: Box::new(TypedExpr {
                            kind: TypedExprKind::Unary {
                                op: UnaryOp::Not,
                                expr: Box::new(var_bool(&name)),
                            },
                            ty: ResolvedType::Bool,
                        }),
                    },
                    ty: ResolvedType::Bool,
                };
            }
            chain = next_body;
        }
        let mut memo = BTreeMap::new();
        let let_map = collect_let_bound_polarities(
            &chain,
            &BTreeMap::new(),
            PolarityMode::Logical,
            &mut memo,
        );
        let root_addr = &chain as *const TypedExpr as usize;
        assert_eq!(let_map.get(&root_addr), Some(&Some(ExprPolarity::Negative)));
        assert!(!let_map.is_empty());
    }
}
