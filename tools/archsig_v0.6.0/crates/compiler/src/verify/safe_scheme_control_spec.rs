//! 第24章 問題 24.8：有限制御区分多項式操作系の層別・命題 24.7 検査・状態位置列挙・式特化。

use crate::verify::safe_scheme::type_qname;
use crate::verify::safe_scheme_control_specialize::{
    collect_pattern_vars, inline_views_with_limit,
};
use archsig_common::control::{Checkpoint, Control, Signal};
use archsig_eval::format_ir_value;
use archsig_ir::{
    BinaryOp, IrInvariant, IrOperation, IrValue, TypedExpr, TypedExprKind, TypedQuantDomain,
    UnaryOp, UnifiedIr,
};
use archsig_lang::check::schema::ResolvedType;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug)]
pub(super) enum ControlEnumError {
    LimitExceeded {
        limit_name: &'static str,
        limit: usize,
        observed: usize,
        detail: String,
    },
    Interrupted(Signal, String),
}

pub(super) enum StratifyOutcome {
    NotFiniteControl,
    Prop24_7Guarded {
        offending_ops: Vec<String>,
        reason: String,
    },
    InvApplicabilityOutOfScope(String),
    FiniteControl {
        /// 操作上で参照または更新される関連有限制御フィールド（キー順＝位置直積の軸順）。
        control_fields: Vec<(String, ResolvedType)>,
    },
}

/// 型 `ty` が第24章 問題24.8 の有限制御領域（`Unit`, `Bool`, 非再帰有限 `Data`, `Option`, `Tuple`）に属するかを判定する。
/// 数値型（`Z`, `Q`, `Fp`）や無限・参照型は `false` とする。
pub(super) fn is_finite_control_type(ty: &ResolvedType, ir: &UnifiedIr) -> bool {
    let mut visiting = BTreeSet::new();
    is_finite_control_type_rec(ty, ir, &mut visiting)
}

fn is_finite_control_type_rec(
    ty: &ResolvedType,
    ir: &UnifiedIr,
    visiting: &mut BTreeSet<String>,
) -> bool {
    match ty {
        ResolvedType::Unit | ResolvedType::Bool => true,
        ResolvedType::Data(dq) => {
            if !visiting.insert(dq.clone()) {
                return false;
            }
            let ok = ir.object_model.data_types.get(dq).is_some_and(|dt| {
                dt.is_finite
                    && dt.ctors.iter().all(|c| {
                        c.args
                            .iter()
                            .all(|a| is_finite_control_type_rec(a, ir, visiting))
                    })
            });
            visiting.remove(dq);
            ok
        }
        ResolvedType::Option(inner) => is_finite_control_type_rec(inner, ir, visiting),
        ResolvedType::Tuple(ts) => ts
            .iter()
            .all(|t| is_finite_control_type_rec(t, ir, visiting)),
        ResolvedType::Z
        | ResolvedType::Q
        | ResolvedType::Fp(_)
        | ResolvedType::Text
        | ResolvedType::Ref(_)
        | ResolvedType::Owned { .. }
        | ResolvedType::List(_)
        | ResolvedType::Set(_)
        | ResolvedType::Map(_, _)
        | ResolvedType::Fn { .. }
        | ResolvedType::Entity(_)
        | ResolvedType::Arrow(_) => false,
    }
}

/// 有限制御型 `ty` の全値を上限 `limit` 以内で再帰列挙する。
pub(super) fn enumerate_finite_control_values(
    ir: &UnifiedIr,
    ty: &ResolvedType,
    limit: usize,
    control: Option<&Control>,
) -> Result<Vec<IrValue>, ControlEnumError> {
    if let Some(ctl) = control {
        ctl.checkpoint(Checkpoint::FiniteIteration).map_err(|sig| {
            ControlEnumError::Interrupted(sig, "finite control enumeration cancelled".to_owned())
        })?;
    }
    let cap = limit.max(1);
    match ty {
        ResolvedType::Unit => Ok(vec![IrValue::Unit]),
        ResolvedType::Bool => Ok(vec![IrValue::Bool(false), IrValue::Bool(true)]),
        ResolvedType::Data(dq) => {
            let Some(dt) = ir.object_model.data_types.get(dq) else {
                return Err(ControlEnumError::LimitExceeded {
                    limit_name: "max_enum_points",
                    limit: cap,
                    observed: 0,
                    detail: format!("unknown finite data type `{dq}`"),
                });
            };
            let mut out = Vec::new();
            for ctor in &dt.ctors {
                if ctor.args.is_empty() {
                    out.push(IrValue::Ctor {
                        path: ctor.qname.clone(),
                        args: Vec::new(),
                    });
                    if out.len() > cap {
                        return Err(ControlEnumError::LimitExceeded {
                            limit_name: "max_enum_points",
                            limit: cap,
                            observed: out.len(),
                            detail: format!(
                                "finite data `{dq}` values exceed max_enum_points ({cap})"
                            ),
                        });
                    }
                } else {
                    let arg_vecs: Vec<Vec<IrValue>> = ctor
                        .args
                        .iter()
                        .map(|a| enumerate_finite_control_values(ir, a, cap, control))
                        .collect::<Result<Vec<_>, _>>()?;
                    for prod in bounded_cartesian_product(&arg_vecs, cap, control)? {
                        out.push(IrValue::Ctor {
                            path: ctor.qname.clone(),
                            args: prod,
                        });
                        if out.len() > cap {
                            return Err(ControlEnumError::LimitExceeded {
                                limit_name: "max_enum_points",
                                limit: cap,
                                observed: out.len(),
                                detail: format!(
                                    "finite data `{dq}` values exceed max_enum_points ({cap})"
                                ),
                            });
                        }
                    }
                }
            }
            Ok(out)
        }
        ResolvedType::Option(inner) => {
            let mut out = vec![IrValue::None];
            for iv in enumerate_finite_control_values(ir, inner, cap, control)? {
                out.push(IrValue::Some(Box::new(iv)));
                if out.len() > cap {
                    return Err(ControlEnumError::LimitExceeded {
                        limit_name: "max_enum_points",
                        limit: cap,
                        observed: out.len(),
                        detail: format!("Option<control> values exceed max_enum_points ({cap})"),
                    });
                }
            }
            Ok(out)
        }
        ResolvedType::Tuple(ts) => {
            if ts.is_empty() {
                return Ok(vec![IrValue::Tuple(Vec::new())]);
            }
            let item_vecs: Vec<Vec<IrValue>> = ts
                .iter()
                .map(|t| enumerate_finite_control_values(ir, t, cap, control))
                .collect::<Result<Vec<_>, _>>()?;
            let prods = bounded_cartesian_product(&item_vecs, cap, control)?;
            Ok(prods.into_iter().map(IrValue::Tuple).collect())
        }
        other => Err(ControlEnumError::LimitExceeded {
            limit_name: "max_enum_points",
            limit: cap,
            observed: 0,
            detail: format!(
                "non-finite control type `{}`",
                archsig_lang::digest::format_resolved_type(other)
            ),
        }),
    }
}

pub(super) fn bounded_cartesian_product(
    axes: &[Vec<IrValue>],
    limit: usize,
    control: Option<&Control>,
) -> Result<Vec<Vec<IrValue>>, ControlEnumError> {
    let cap = limit.max(1);
    let mut acc = vec![Vec::new()];
    for axis in axes {
        if let Some(ctl) = control {
            ctl.checkpoint(Checkpoint::FiniteIteration).map_err(|sig| {
                ControlEnumError::Interrupted(
                    sig,
                    "control product enumeration cancelled".to_owned(),
                )
            })?;
        }
        if axis.is_empty() {
            return Ok(Vec::new());
        }
        let next_len = acc.len().saturating_mul(axis.len());
        if next_len > cap {
            return Err(ControlEnumError::LimitExceeded {
                limit_name: "max_enum_points",
                limit: cap,
                observed: next_len,
                detail: format!(
                    "control location product size {next_len} exceeds max_enum_points ({cap})"
                ),
            });
        }
        let mut next = Vec::with_capacity(next_len);
        for prefix in &acc {
            for item in axis {
                let mut row = prefix.clone();
                row.push(item.clone());
                next.push(row);
            }
        }
        acc = next;
    }
    Ok(acc)
}

pub(super) fn format_control_location_id(
    field_names: &[(String, ResolvedType)],
    vals: &[IrValue],
) -> String {
    if field_names.is_empty() {
        return "__default".to_owned();
    }
    field_names
        .iter()
        .zip(vals)
        .map(|((f, _), v)| format!("{f}={}", format_ir_value(v)))
        .collect::<Vec<_>>()
        .join(", ")
}

/// 対象エンティティ上の `operation` 群・`invariant` 群を静的走査し、
/// 無ガード全域系／命題 24.7 数値ガード系／問題 24.8 有限制御区分多項式系へ自動分類する。
pub(super) fn stratify_safe_scheme_system(
    ir: &UnifiedIr,
    entity_qname: &str,
    ops: &[&IrOperation],
    invs: &[&IrInvariant],
    param_vals: &BTreeMap<String, String>,
) -> StratifyOutcome {
    let ent = &ir.object_model.entities[entity_qname];
    let control_field_map: BTreeMap<String, ResolvedType> = ent
        .fields
        .iter()
        .filter(|f| is_finite_control_type(&f.ty, ir))
        .map(|f| (f.name.clone(), f.ty.clone()))
        .collect();

    let has_unbound_scalar_arg = ops.iter().any(|op| {
        let ep = op_entity_param(op, entity_qname);
        op.params.iter().any(|(pn, ty)| {
            Some(pn.as_str()) != ep.as_deref()
                && !is_finite_control_type(ty, ir)
                && !has_param_val(op, pn, param_vals)
        })
    });
    let has_finite_arg = ops.iter().any(|op| {
        let ep = op_entity_param(op, entity_qname);
        op.params
            .iter()
            .any(|(pn, ty)| Some(pn.as_str()) != ep.as_deref() && is_finite_control_type(ty, ir))
    });
    let touches_control_field = ops.iter().any(|op| {
        op.mutated_fields
            .iter()
            .any(|(tq, fnm)| tq == entity_qname && control_field_map.contains_key(fnm))
            || op
                .read_fields
                .iter()
                .any(|(tq, fnm)| tq == entity_qname && control_field_map.contains_key(fnm))
    }) || invs.iter().any(|inv| {
        inv.support_fields
            .iter()
            .any(|(tq, fnm)| tq == entity_qname && control_field_map.contains_key(fnm))
    });
    let has_branches_in_op = ops.iter().any(|op| {
        op.post_assigns
            .iter()
            .any(|pa| expr_has_if_or_match(&pa.value, ir))
    });
    let has_any_guard =
        ops.iter().any(|op| op.is_guarded) || invs.iter().any(|inv| inv.when_expr.is_some());

    if !has_any_guard
        && !touches_control_field
        && !has_finite_arg
        && !has_branches_in_op
        && !has_unbound_scalar_arg
    {
        return StratifyOutcome::NotFiniteControl;
    }

    // 命題 24.7 検査: 操作の when・制御変数更新・分岐条件に数値変数/無限型が混入していないかを確認する。
    let mut prop24_7_ops = Vec::new();
    for op in ops {
        let Some(ep) = op_entity_param(op, entity_qname) else {
            prop24_7_ops.push(op.qname.clone());
            continue;
        };
        let finite_args: BTreeSet<String> = op
            .params
            .iter()
            .filter(|(pn, ty)| pn != &ep && is_finite_control_type(ty, ir))
            .map(|(pn, _)| pn.clone())
            .collect();
        let mut ok = true;
        if let Some(w) = &op.when_expr
            && !is_pure_finite_control_expr(w, &ep, &control_field_map, &finite_args, ir)
        {
            ok = false;
        }
        for pa in &op.post_assigns {
            if control_field_map.contains_key(&pa.field) {
                if !is_pure_finite_control_expr(
                    &pa.value,
                    &ep,
                    &control_field_map,
                    &finite_args,
                    ir,
                ) {
                    ok = false;
                }
            } else if !all_branch_conditions_finite_control(
                &pa.value,
                &ep,
                &control_field_map,
                &finite_args,
                ir,
            ) {
                ok = false;
            }
        }
        if !ok {
            prop24_7_ops.push(op.qname.clone());
        }
    }
    if !prop24_7_ops.is_empty() {
        let msg = format!(
            "guarded operation(s) [{}] depend on unbounded numeric/non-finite state in guard or branch; uniform word-length bound does not exist (Prop 24.7)",
            prop24_7_ops.join(", ")
        );
        return StratifyOutcome::Prop24_7Guarded {
            offending_ops: prop24_7_ops,
            reason: msg,
        };
    }

    // 不変条件側の when ガードが有限制御だけで構成されているかも厳格検査する。
    for inv in invs {
        if let Some(w) = &inv.when_expr {
            let ep = &inv.entity_params[0].0;
            let empty_args = BTreeSet::new();
            if !is_pure_finite_control_expr(w, ep, &control_field_map, &empty_args, ir) {
                return StratifyOutcome::InvApplicabilityOutOfScope(format!(
                    "invariant `{}` has a non-finite-control `when` guard outside safe_scheme scope",
                    inv.qname
                ));
            }
        }
    }

    // 実際に使用される有限制御フィールドのみを収集し、無関係な未使用フィールドによる直積爆発を避ける。
    let mut used_fields = BTreeSet::new();
    for op in ops {
        if let Some(ep) = op_entity_param(op, entity_qname) {
            if let Some(w) = &op.when_expr {
                collect_used_control_fields(w, &ep, &control_field_map, ir, &mut used_fields);
            }
            for pa in &op.post_assigns {
                if pa.owner_type_qname == entity_qname && control_field_map.contains_key(&pa.field)
                {
                    used_fields.insert(pa.field.clone());
                }
                collect_used_control_fields(
                    &pa.value,
                    &ep,
                    &control_field_map,
                    ir,
                    &mut used_fields,
                );
            }
        }
    }
    for inv in invs {
        let ep = &inv.entity_params[0].0;
        if let Some(w) = &inv.when_expr {
            collect_used_control_fields(w, ep, &control_field_map, ir, &mut used_fields);
        }
        collect_used_control_fields(&inv.body, ep, &control_field_map, ir, &mut used_fields);
    }

    let control_fields: Vec<(String, ResolvedType)> = used_fields
        .into_iter()
        .filter_map(|fname| control_field_map.get(&fname).map(|ty| (fname, ty.clone())))
        .collect();
    StratifyOutcome::FiniteControl { control_fields }
}

pub(super) fn has_param_val(
    op: &IrOperation,
    param_name: &str,
    param_vals: &BTreeMap<String, String>,
) -> bool {
    let full = format!("{}.{param_name}", op.name);
    let q = format!("{}.{param_name}", op.qname);
    param_vals.contains_key(&full)
        || param_vals.contains_key(&q)
        || param_vals.contains_key(param_name)
}

pub(super) fn op_entity_param(op: &IrOperation, entity_qname: &str) -> Option<String> {
    op.params
        .iter()
        .find(|(_, t)| type_qname(t).as_deref() == Some(entity_qname))
        .map(|(n, _)| n.clone())
}

fn expr_has_if_or_match(expr: &TypedExpr, ir: &UnifiedIr) -> bool {
    let mut visited_views = BTreeSet::new();
    let inlined = inline_views_with_limit(expr, ir, &mut visited_views);
    expr_has_if_or_match_inlined(&inlined)
}

fn expr_has_if_or_match_inlined(expr: &TypedExpr) -> bool {
    match &expr.kind {
        TypedExprKind::If { .. } | TypedExprKind::Match { .. } => true,
        TypedExprKind::Some(e)
        | TypedExprKind::Count(e)
        | TypedExprKind::Sum(e)
        | TypedExprKind::Rem { expr: e, .. }
        | TypedExprKind::FieldAccess { target: e, .. }
        | TypedExprKind::TupleIndex { target: e, .. }
        | TypedExprKind::Pow { base: e, .. }
        | TypedExprKind::Unary { expr: e, .. }
        | TypedExprKind::OwnedAll { owner: e, .. } => expr_has_if_or_match_inlined(e),
        TypedExprKind::Ctor { args, .. }
        | TypedExprKind::ViewCall { args, .. }
        | TypedExprKind::Tuple(args)
        | TypedExprKind::ListLit(args)
        | TypedExprKind::SetLit(args) => args.iter().any(expr_has_if_or_match_inlined),
        TypedExprKind::FnCall { callee, args } => {
            expr_has_if_or_match_inlined(callee) || args.iter().any(expr_has_if_or_match_inlined)
        }
        TypedExprKind::Index { target, index } => {
            expr_has_if_or_match_inlined(target) || expr_has_if_or_match_inlined(index)
        }
        TypedExprKind::Binary { lhs, rhs, .. } => {
            expr_has_if_or_match_inlined(lhs) || expr_has_if_or_match_inlined(rhs)
        }
        TypedExprKind::Let { value, body, .. } => {
            expr_has_if_or_match_inlined(value) || expr_has_if_or_match_inlined(body)
        }
        TypedExprKind::ListComp {
            elem, iter, filter, ..
        }
        | TypedExprKind::SetComp {
            elem, iter, filter, ..
        } => {
            expr_has_if_or_match_inlined(elem)
                || expr_has_if_or_match_inlined(iter)
                || filter.as_deref().is_some_and(expr_has_if_or_match_inlined)
        }
        TypedExprKind::Quant { domain, body, .. } => {
            let dom_has = match domain {
                TypedQuantDomain::Collection(c) => expr_has_if_or_match_inlined(c),
                TypedQuantDomain::Type(_) => false,
            };
            dom_has || expr_has_if_or_match_inlined(body)
        }
        TypedExprKind::Unit
        | TypedExprKind::Bool(_)
        | TypedExprKind::String(_)
        | TypedExprKind::Int(_)
        | TypedExprKind::Rat { .. }
        | TypedExprKind::Fp { .. }
        | TypedExprKind::None
        | TypedExprKind::Var(_) => false,
    }
}

fn is_pure_finite_control_expr(
    expr: &TypedExpr,
    entity_param: &str,
    control_fields: &BTreeMap<String, ResolvedType>,
    finite_locals: &BTreeSet<String>,
    ir: &UnifiedIr,
) -> bool {
    let mut visited_views = BTreeSet::new();
    let inlined = inline_views_with_limit(expr, ir, &mut visited_views);
    is_pure_finite_control_inlined(&inlined, entity_param, control_fields, finite_locals, ir)
}

fn is_pure_finite_control_inlined(
    expr: &TypedExpr,
    entity_param: &str,
    control_fields: &BTreeMap<String, ResolvedType>,
    finite_locals: &BTreeSet<String>,
    ir: &UnifiedIr,
) -> bool {
    match &expr.kind {
        TypedExprKind::Unit | TypedExprKind::Bool(_) | TypedExprKind::None => true,
        TypedExprKind::Some(inner) => {
            is_pure_finite_control_inlined(inner, entity_param, control_fields, finite_locals, ir)
        }
        TypedExprKind::Ctor { args, .. } | TypedExprKind::Tuple(args) => args.iter().all(|a| {
            is_pure_finite_control_inlined(a, entity_param, control_fields, finite_locals, ir)
        }),
        TypedExprKind::TupleIndex { target, .. } => {
            is_pure_finite_control_inlined(target, entity_param, control_fields, finite_locals, ir)
        }
        TypedExprKind::Var(name) => finite_locals.contains(name),
        TypedExprKind::FieldAccess {
            target,
            field,
            primed: false,
            ..
        } => {
            matches!(&target.kind, TypedExprKind::Var(v) if v == entity_param)
                && control_fields.contains_key(field)
        }
        TypedExprKind::Unary {
            op: UnaryOp::Not,
            expr: inner,
        } => is_pure_finite_control_inlined(inner, entity_param, control_fields, finite_locals, ir),
        TypedExprKind::Binary {
            op: BinaryOp::And | BinaryOp::Or | BinaryOp::Implies | BinaryOp::Eq | BinaryOp::NotEq,
            lhs,
            rhs,
        } => {
            is_pure_finite_control_inlined(lhs, entity_param, control_fields, finite_locals, ir)
                && is_pure_finite_control_inlined(
                    rhs,
                    entity_param,
                    control_fields,
                    finite_locals,
                    ir,
                )
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            is_pure_finite_control_inlined(cond, entity_param, control_fields, finite_locals, ir)
                && is_pure_finite_control_inlined(
                    then_branch,
                    entity_param,
                    control_fields,
                    finite_locals,
                    ir,
                )
                && is_pure_finite_control_inlined(
                    else_branch,
                    entity_param,
                    control_fields,
                    finite_locals,
                    ir,
                )
        }
        TypedExprKind::Match { scrutinee, arms } => {
            if !is_pure_finite_control_inlined(
                scrutinee,
                entity_param,
                control_fields,
                finite_locals,
                ir,
            ) {
                return false;
            }
            arms.iter().all(|arm| {
                let mut inner_locals = finite_locals.clone();
                collect_pattern_vars(&arm.pattern, &mut inner_locals);
                is_pure_finite_control_inlined(
                    &arm.body,
                    entity_param,
                    control_fields,
                    &inner_locals,
                    ir,
                )
            })
        }
        TypedExprKind::Let { name, value, body } => {
            if !is_pure_finite_control_inlined(
                value,
                entity_param,
                control_fields,
                finite_locals,
                ir,
            ) {
                return false;
            }
            let mut inner_locals = finite_locals.clone();
            if is_finite_control_type(&value.ty, ir) {
                inner_locals.insert(name.clone());
            } else {
                inner_locals.remove(name);
            }
            is_pure_finite_control_inlined(body, entity_param, control_fields, &inner_locals, ir)
        }
        _ => false,
    }
}

fn all_branch_conditions_finite_control(
    expr: &TypedExpr,
    entity_param: &str,
    control_fields: &BTreeMap<String, ResolvedType>,
    finite_locals: &BTreeSet<String>,
    ir: &UnifiedIr,
) -> bool {
    let mut visited_views = BTreeSet::new();
    let inlined = inline_views_with_limit(expr, ir, &mut visited_views);
    all_branch_conditions_inlined(&inlined, entity_param, control_fields, finite_locals, ir)
}

fn all_branch_conditions_inlined(
    expr: &TypedExpr,
    entity_param: &str,
    control_fields: &BTreeMap<String, ResolvedType>,
    finite_locals: &BTreeSet<String>,
    ir: &UnifiedIr,
) -> bool {
    match &expr.kind {
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            is_pure_finite_control_inlined(cond, entity_param, control_fields, finite_locals, ir)
                && all_branch_conditions_inlined(
                    then_branch,
                    entity_param,
                    control_fields,
                    finite_locals,
                    ir,
                )
                && all_branch_conditions_inlined(
                    else_branch,
                    entity_param,
                    control_fields,
                    finite_locals,
                    ir,
                )
        }
        TypedExprKind::Match { scrutinee, arms } => {
            if !is_pure_finite_control_inlined(
                scrutinee,
                entity_param,
                control_fields,
                finite_locals,
                ir,
            ) {
                return false;
            }
            arms.iter().all(|arm| {
                let mut inner_locals = finite_locals.clone();
                collect_pattern_vars(&arm.pattern, &mut inner_locals);
                all_branch_conditions_inlined(
                    &arm.body,
                    entity_param,
                    control_fields,
                    &inner_locals,
                    ir,
                )
            })
        }
        TypedExprKind::Some(e)
        | TypedExprKind::Count(e)
        | TypedExprKind::Sum(e)
        | TypedExprKind::Rem { expr: e, .. }
        | TypedExprKind::FieldAccess { target: e, .. }
        | TypedExprKind::TupleIndex { target: e, .. }
        | TypedExprKind::Pow { base: e, .. }
        | TypedExprKind::Unary { expr: e, .. }
        | TypedExprKind::OwnedAll { owner: e, .. } => {
            all_branch_conditions_inlined(e, entity_param, control_fields, finite_locals, ir)
        }
        TypedExprKind::Ctor { args, .. }
        | TypedExprKind::ViewCall { args, .. }
        | TypedExprKind::Tuple(args)
        | TypedExprKind::ListLit(args)
        | TypedExprKind::SetLit(args) => args.iter().all(|a| {
            all_branch_conditions_inlined(a, entity_param, control_fields, finite_locals, ir)
        }),
        TypedExprKind::FnCall { callee, args } => {
            all_branch_conditions_inlined(callee, entity_param, control_fields, finite_locals, ir)
                && args.iter().all(|a| {
                    all_branch_conditions_inlined(
                        a,
                        entity_param,
                        control_fields,
                        finite_locals,
                        ir,
                    )
                })
        }
        TypedExprKind::Index { target, index } => {
            all_branch_conditions_inlined(target, entity_param, control_fields, finite_locals, ir)
                && all_branch_conditions_inlined(
                    index,
                    entity_param,
                    control_fields,
                    finite_locals,
                    ir,
                )
        }
        TypedExprKind::ListComp {
            elem,
            var,
            var_ty: _,
            iter,
            filter,
        }
        | TypedExprKind::SetComp {
            elem,
            var,
            var_ty: _,
            iter,
            filter,
        } => {
            if !all_branch_conditions_inlined(iter, entity_param, control_fields, finite_locals, ir)
            {
                return false;
            }
            let mut inner_locals = finite_locals.clone();
            inner_locals.remove(var);
            all_branch_conditions_inlined(elem, entity_param, control_fields, &inner_locals, ir)
                && filter.as_deref().is_none_or(|f| {
                    all_branch_conditions_inlined(
                        f,
                        entity_param,
                        control_fields,
                        &inner_locals,
                        ir,
                    )
                })
        }
        TypedExprKind::Binary { lhs, rhs, .. } => {
            all_branch_conditions_inlined(lhs, entity_param, control_fields, finite_locals, ir)
                && all_branch_conditions_inlined(
                    rhs,
                    entity_param,
                    control_fields,
                    finite_locals,
                    ir,
                )
        }
        TypedExprKind::Let { name, value, body } => {
            if !all_branch_conditions_inlined(
                value,
                entity_param,
                control_fields,
                finite_locals,
                ir,
            ) {
                return false;
            }
            let mut inner_locals = finite_locals.clone();
            if is_pure_finite_control_inlined(
                value,
                entity_param,
                control_fields,
                finite_locals,
                ir,
            ) && is_finite_control_type(&value.ty, ir)
            {
                inner_locals.insert(name.clone());
            } else {
                inner_locals.remove(name);
            }
            all_branch_conditions_inlined(body, entity_param, control_fields, &inner_locals, ir)
        }
        TypedExprKind::Quant {
            var, domain, body, ..
        } => {
            let dom_ok = match domain {
                TypedQuantDomain::Collection(c) => all_branch_conditions_inlined(
                    c,
                    entity_param,
                    control_fields,
                    finite_locals,
                    ir,
                ),
                TypedQuantDomain::Type(_) => true,
            };
            if !dom_ok {
                return false;
            }
            let mut inner_locals = finite_locals.clone();
            inner_locals.remove(var);
            all_branch_conditions_inlined(body, entity_param, control_fields, &inner_locals, ir)
        }
        TypedExprKind::Unit
        | TypedExprKind::Bool(_)
        | TypedExprKind::String(_)
        | TypedExprKind::Int(_)
        | TypedExprKind::Rat { .. }
        | TypedExprKind::Fp { .. }
        | TypedExprKind::None
        | TypedExprKind::Var(_) => true,
    }
}

fn collect_used_control_fields(
    expr: &TypedExpr,
    entity_param: &str,
    control_fields: &BTreeMap<String, ResolvedType>,
    ir: &UnifiedIr,
    out: &mut BTreeSet<String>,
) {
    let mut visited_views = BTreeSet::new();
    let inlined = inline_views_with_limit(expr, ir, &mut visited_views);
    collect_used_fields_inlined(&inlined, entity_param, control_fields, out);
}

fn collect_used_fields_inlined(
    expr: &TypedExpr,
    entity_param: &str,
    control_fields: &BTreeMap<String, ResolvedType>,
    out: &mut BTreeSet<String>,
) {
    match &expr.kind {
        TypedExprKind::FieldAccess {
            target,
            field,
            primed: false,
            ..
        } => {
            if matches!(&target.kind, TypedExprKind::Var(v) if v == entity_param)
                && control_fields.contains_key(field)
            {
                out.insert(field.clone());
            }
            collect_used_fields_inlined(target, entity_param, control_fields, out);
        }
        TypedExprKind::Some(e)
        | TypedExprKind::Count(e)
        | TypedExprKind::Sum(e)
        | TypedExprKind::Rem { expr: e, .. }
        | TypedExprKind::FieldAccess { target: e, .. }
        | TypedExprKind::TupleIndex { target: e, .. }
        | TypedExprKind::Pow { base: e, .. }
        | TypedExprKind::Unary { expr: e, .. }
        | TypedExprKind::OwnedAll { owner: e, .. } => {
            collect_used_fields_inlined(e, entity_param, control_fields, out);
        }
        TypedExprKind::Ctor { args, .. }
        | TypedExprKind::ViewCall { args, .. }
        | TypedExprKind::Tuple(args)
        | TypedExprKind::ListLit(args)
        | TypedExprKind::SetLit(args) => {
            for a in args {
                collect_used_fields_inlined(a, entity_param, control_fields, out);
            }
        }
        TypedExprKind::FnCall { callee, args } => {
            collect_used_fields_inlined(callee, entity_param, control_fields, out);
            for a in args {
                collect_used_fields_inlined(a, entity_param, control_fields, out);
            }
        }
        TypedExprKind::Index { target, index } => {
            collect_used_fields_inlined(target, entity_param, control_fields, out);
            collect_used_fields_inlined(index, entity_param, control_fields, out);
        }
        TypedExprKind::Binary { lhs, rhs, .. } => {
            collect_used_fields_inlined(lhs, entity_param, control_fields, out);
            collect_used_fields_inlined(rhs, entity_param, control_fields, out);
        }
        TypedExprKind::Let { value, body, .. } => {
            collect_used_fields_inlined(value, entity_param, control_fields, out);
            collect_used_fields_inlined(body, entity_param, control_fields, out);
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_used_fields_inlined(cond, entity_param, control_fields, out);
            collect_used_fields_inlined(then_branch, entity_param, control_fields, out);
            collect_used_fields_inlined(else_branch, entity_param, control_fields, out);
        }
        TypedExprKind::Match { scrutinee, arms } => {
            collect_used_fields_inlined(scrutinee, entity_param, control_fields, out);
            for arm in arms {
                collect_used_fields_inlined(&arm.body, entity_param, control_fields, out);
            }
        }
        TypedExprKind::ListComp {
            elem, iter, filter, ..
        }
        | TypedExprKind::SetComp {
            elem, iter, filter, ..
        } => {
            collect_used_fields_inlined(elem, entity_param, control_fields, out);
            collect_used_fields_inlined(iter, entity_param, control_fields, out);
            if let Some(f) = filter {
                collect_used_fields_inlined(f, entity_param, control_fields, out);
            }
        }
        TypedExprKind::Quant { domain, body, .. } => {
            if let TypedQuantDomain::Collection(c) = domain {
                collect_used_fields_inlined(c, entity_param, control_fields, out);
            }
            collect_used_fields_inlined(body, entity_param, control_fields, out);
        }
        _ => {}
    }
}

pub(super) fn ctor_paths_match(a: &str, b: &str) -> bool {
    a == b || a.ends_with(&format!(".{b}")) || b.ends_with(&format!(".{a}"))
}

/// 有限制御 `IrValue`（特に `.archmap` 由来の短縮コンストラクタ名）をスキーマの完全修飾 `ctor.qname` へ正規化する。
pub(super) fn canonicalize_control_value(
    ir: &UnifiedIr,
    val: &IrValue,
    ty: &ResolvedType,
) -> Option<IrValue> {
    match (ty, val) {
        (ResolvedType::Unit, IrValue::Unit) => Some(IrValue::Unit),
        (ResolvedType::Bool, IrValue::Bool(b)) => Some(IrValue::Bool(*b)),
        (ResolvedType::Option(_), IrValue::None) => Some(IrValue::None),
        (ResolvedType::Option(inner), IrValue::Some(iv)) => {
            canonicalize_control_value(ir, iv, inner).map(|c| IrValue::Some(Box::new(c)))
        }
        (ResolvedType::Tuple(ts), IrValue::Tuple(vs)) if ts.len() == vs.len() => ts
            .iter()
            .zip(vs)
            .map(|(t, v)| canonicalize_control_value(ir, v, t))
            .collect::<Option<Vec<_>>>()
            .map(IrValue::Tuple),
        (ResolvedType::Data(dq), IrValue::Ctor { path, args }) => {
            let dt = ir.object_model.data_types.get(dq)?;
            let ctor = dt.ctors.iter().find(|c| ctor_paths_match(&c.qname, path))?;
            if ctor.args.len() != args.len() {
                return None;
            }
            let canon_args = ctor
                .args
                .iter()
                .zip(args)
                .map(|(t, a)| canonicalize_control_value(ir, a, t))
                .collect::<Option<Vec<_>>>()?;
            Some(IrValue::Ctor {
                path: ctor.qname.clone(),
                args: canon_args,
            })
        }
        _ => None,
    }
}
