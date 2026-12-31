//! 式からの境界値候補抽出・依存解析・アフィン判定（Group B7）。

use super::ExtractedPoint;
use crate::plan_obs::goal::type_qname_matches;
use crate::shigure_bridge::CompileCtx;
use archsig_eval::expr::{EvalCtx, eval_expr};
use archsig_eval::value_ops::EvalTrace;
use archsig_eval::{EvalVal, SlotKey};
use archsig_ir::model::{FieldState, IrRat, IrValue};
use archsig_ir::overlay::SnapshotOverlay;
use archsig_lang::ast::expr::{BinaryOp, UnaryOp};
use archsig_lang::check::schema::ResolvedType;
use archsig_lang::typed::{TypedExpr, TypedExprKind, TypedPattern, TypedPatternKind};
use num_bigint::BigInt;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, Default)]
pub(super) struct ExprParamDeps {
    fields: BTreeSet<String>,
    opaque: bool,
}

#[derive(Clone, Copy)]
pub(super) struct BoundaryExtractCtx<'a> {
    pub(super) ctx: &'a CompileCtx<'a>,
    pub(super) snap_id: &'a str,
    pub(super) sid: &'a str,
    pub(super) subj: &'a archsig_ir::model::IrSubject,
    pub(super) pname: &'a str,
}

pub(super) struct BoundaryExtractAcc<'a> {
    pub(super) out: &'a mut Vec<ExtractedPoint>,
    pub(super) had_unbounded: &'a mut bool,
    pub(super) missing_slots: &'a mut BTreeSet<SlotKey>,
}

pub(super) fn extract_boundary_candidates_from_expr(
    bctx: &BoundaryExtractCtx<'_>,
    local_env: &BTreeMap<String, EvalVal>,
    let_deps: &BTreeMap<String, ExprParamDeps>,
    expr: &TypedExpr,
    acc: &mut BoundaryExtractAcc<'_>,
) -> archsig_eval::EvalResult<()> {
    let BoundaryExtractCtx {
        ctx,
        snap_id,
        sid,
        subj,
        pname,
    } = *bctx;
    match &expr.kind {
        TypedExprKind::Binary { op, lhs, rhs } => match op {
            BinaryOp::And | BinaryOp::Or | BinaryOp::Implies => {
                extract_boundary_candidates_from_expr(bctx, local_env, let_deps, lhs, acc)?;
                extract_boundary_candidates_from_expr(bctx, local_env, let_deps, rhs, acc)?;
            }
            BinaryOp::Eq
            | BinaryOp::NotEq
            | BinaryOp::Lt
            | BinaryOp::LtEq
            | BinaryOp::Gt
            | BinaryOp::GtEq
                if !try_extract_atomic_comparison(
                    bctx, local_env, let_deps, *op, lhs, rhs, acc,
                )? =>
            {
                *acc.had_unbounded = true;
            }
            BinaryOp::In => {
                *acc.had_unbounded = true;
            }
            _ => {}
        },
        TypedExprKind::Unary {
            op: UnaryOp::Not,
            expr: inner,
        } => {
            extract_boundary_candidates_from_expr(bctx, local_env, let_deps, inner, acc)?;
        }
        TypedExprKind::FieldAccess {
            target,
            field,
            primed: false,
            ..
        } if matches!(&target.kind, TypedExprKind::Var(v) if v == pname) => {
            // Bare Bool field predicate (e.g., `a.enabled`)
            if matches!(expr.ty, ResolvedType::Bool) {
                if matches!(subj.fields.get(field), Some(FieldState::Missing { .. })) {
                    acc.missing_slots.insert(SlotKey::new(snap_id, sid, field));
                }
                acc.out.push((
                    sid.to_owned(),
                    field.clone(),
                    IrValue::Bool(true),
                    "boundary_on_point",
                ));
                acc.out.push((
                    sid.to_owned(),
                    field.clone(),
                    IrValue::Bool(false),
                    "boundary_off_point",
                ));
            }
        }
        TypedExprKind::FieldAccess {
            target,
            field,
            primed: false,
            ..
        } if matches!(expr.ty, ResolvedType::Bool) => {
            if let TypedExprKind::FieldAccess {
                target: root_target,
                field: ref_fld,
                primed: false,
                ..
            } = &target.kind
                && matches!(&root_target.kind, TypedExprKind::Var(v) if v == pname)
            {
                match resolve_ref_subject_id(subj, ref_fld, snap_id) {
                    RefSubjectLookup::Found(ref_sid) => {
                        if ctx
                            .ir
                            .object_model
                            .snapshots
                            .get(snap_id)
                            .and_then(|sn| sn.subjects.get(&ref_sid))
                            .and_then(|rs| rs.fields.get(field))
                            .is_some_and(|fs| matches!(fs, FieldState::Missing { .. }))
                        {
                            acc.missing_slots
                                .insert(SlotKey::new(snap_id, &ref_sid, field));
                        }
                        acc.out.push((
                            ref_sid.clone(),
                            field.clone(),
                            IrValue::Bool(true),
                            "boundary_on_point",
                        ));
                        acc.out.push((
                            ref_sid,
                            field.clone(),
                            IrValue::Bool(false),
                            "boundary_off_point",
                        ));
                    }
                    RefSubjectLookup::Missing => {
                        acc.missing_slots
                            .insert(SlotKey::new(snap_id, sid, ref_fld));
                    }
                    RefSubjectLookup::Other => {
                        *acc.had_unbounded = true;
                    }
                }
            } else {
                *acc.had_unbounded = true;
            }
        }
        TypedExprKind::Match { scrutinee, arms } => {
            if let TypedExprKind::FieldAccess {
                target,
                field,
                primed: false,
                ..
            } = &scrutinee.kind
                && matches!(&target.kind, TypedExprKind::Var(v) if v == pname)
                && let ResolvedType::Data(dq) = &scrutinee.ty
                && let Some(data_decl) = ctx.ir.object_model.data_types.get(dq)
            {
                if matches!(subj.fields.get(field), Some(FieldState::Missing { .. })) {
                    acc.missing_slots.insert(SlotKey::new(snap_id, sid, field));
                }
                for ctor in &data_decl.ctors {
                    if ctor.args.is_empty() {
                        acc.out.push((
                            sid.to_owned(),
                            field.clone(),
                            IrValue::Ctor {
                                path: ctor.qname.clone(),
                                args: Vec::new(),
                            },
                            "enum_partition",
                        ));
                    } else {
                        *acc.had_unbounded = true;
                    }
                }
            } else {
                *acc.had_unbounded = true;
            }
            for arm in arms {
                let mut pat_vars = BTreeSet::new();
                collect_pattern_vars(&arm.pattern, &mut pat_vars);
                if pat_vars.is_empty() {
                    extract_boundary_candidates_from_expr(
                        bctx, local_env, let_deps, &arm.body, acc,
                    )?;
                } else {
                    *acc.had_unbounded = true;
                    if pat_vars.contains(pname) {
                        continue;
                    }
                    let mut child_env = local_env.clone();
                    let mut child_let_deps = let_deps.clone();
                    for v in &pat_vars {
                        child_env.remove(v);
                        child_let_deps.remove(v);
                    }
                    extract_boundary_candidates_from_expr(
                        bctx,
                        &child_env,
                        &child_let_deps,
                        &arm.body,
                        acc,
                    )?;
                }
            }
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            extract_boundary_candidates_from_expr(bctx, local_env, let_deps, cond, acc)?;
            extract_boundary_candidates_from_expr(bctx, local_env, let_deps, then_branch, acc)?;
            extract_boundary_candidates_from_expr(bctx, local_env, let_deps, else_branch, acc)?;
        }
        TypedExprKind::Let { name, value, body } => {
            if name == pname {
                *acc.had_unbounded = true;
            } else {
                let mut child_env = local_env.clone();
                let mut child_let_deps = let_deps.clone();
                let val_deps =
                    collect_expr_param_deps_root(ctx, &subj.type_qname, pname, let_deps, value);
                match eval_side_expr(ctx, snap_id, local_env, value, acc.missing_slots)? {
                    Some(val) => {
                        child_env.insert(name.clone(), EvalVal::Known(val));
                        child_let_deps.insert(name.clone(), val_deps);
                    }
                    None => {
                        child_env.remove(name);
                        child_let_deps.remove(name);
                        *acc.had_unbounded = true;
                    }
                }
                extract_boundary_candidates_from_expr(
                    bctx,
                    &child_env,
                    &child_let_deps,
                    body,
                    acc,
                )?;
            }
        }
        TypedExprKind::ViewCall { view_qname, args } => {
            if args.len() == 1
                && let TypedExprKind::Var(arg_var) = &args[0].kind
                && arg_var == pname
                && let Some(vdecl) = ctx.ir.visibility_cover.views.get(view_qname)
                && vdecl.params.len() == 1
            {
                let v_pname = &vdecl.params[0].0;
                let mut child_env = local_env.clone();
                if let Some(pv) = local_env.get(pname).cloned() {
                    child_env.insert(v_pname.clone(), pv);
                }
                let child_bctx = BoundaryExtractCtx {
                    pname: v_pname,
                    ..*bctx
                };
                extract_boundary_candidates_from_expr(
                    &child_bctx,
                    &child_env,
                    &BTreeMap::new(),
                    &vdecl.body,
                    acc,
                )?;
            } else if args.len() == 1
                && let TypedExprKind::FieldAccess {
                    target,
                    field,
                    primed: false,
                    ..
                } = &args[0].kind
                && matches!(&target.kind, TypedExprKind::Var(v) if v == pname)
            {
                if ctx
                    .ir
                    .visibility_cover
                    .views
                    .get(view_qname)
                    .is_some_and(|vdecl| expr_contains_quant(ctx, &vdecl.body, 0))
                {
                    *acc.had_unbounded = true;
                }
                if matches!(subj.fields.get(field), Some(FieldState::Missing { .. })) {
                    acc.missing_slots.insert(SlotKey::new(snap_id, sid, field));
                }
                match &args[0].ty {
                    ResolvedType::Bool => {
                        for b in [true, false] {
                            acc.out.push((
                                sid.to_owned(),
                                field.clone(),
                                IrValue::Bool(b),
                                "enum_partition",
                            ));
                        }
                    }
                    ResolvedType::Data(dq)
                        if ctx.ir.object_model.data_types.get(dq).is_some_and(|d| {
                            !d.ctors.is_empty() && d.ctors.iter().all(|c| c.args.is_empty())
                        }) =>
                    {
                        let data_decl = &ctx.ir.object_model.data_types[dq];
                        for ctor in &data_decl.ctors {
                            acc.out.push((
                                sid.to_owned(),
                                field.clone(),
                                IrValue::Ctor {
                                    path: ctor.qname.clone(),
                                    args: Vec::new(),
                                },
                                "enum_partition",
                            ));
                        }
                    }
                    _ => {
                        if matches!(expr.ty, ResolvedType::Bool) {
                            *acc.had_unbounded = true;
                        }
                    }
                }
            } else if matches!(expr.ty, ResolvedType::Bool) {
                *acc.had_unbounded = true;
            }
        }
        TypedExprKind::Quant { .. } => {
            *acc.had_unbounded = true;
        }
        TypedExprKind::Bool(_) => {}
        _ => {
            if matches!(expr.ty, ResolvedType::Bool) {
                *acc.had_unbounded = true;
            }
        }
    }
    Ok(())
}

enum RefSubjectLookup {
    Found(String),
    Missing,
    Other,
}

fn resolve_ref_subject_id(
    subj: &archsig_ir::model::IrSubject,
    ref_fld: &str,
    snap_id: &str,
) -> RefSubjectLookup {
    match subj.fields.get(ref_fld) {
        Some(FieldState::Known { value, .. }) => match value.resolve_self_snap(snap_id).as_ref() {
            IrValue::SubjectRef { snapshot, subject } if snapshot == snap_id => {
                RefSubjectLookup::Found(subject.clone())
            }
            _ => RefSubjectLookup::Other,
        },
        Some(FieldState::Missing { .. }) => RefSubjectLookup::Missing,
        None => RefSubjectLookup::Other,
    }
}

fn match_one_hop_ref_field<'a>(expr: &'a TypedExpr, pname: &str) -> Option<(&'a str, &'a str)> {
    if let TypedExprKind::FieldAccess {
        target: inner_target,
        field: ref_target_fld,
        primed: false,
        ..
    } = &expr.kind
        && let TypedExprKind::FieldAccess {
            target: root_target,
            field: ref_fld,
            primed: false,
            ..
        } = &inner_target.kind
        && matches!(&root_target.kind, TypedExprKind::Var(v) if v == pname)
    {
        return Some((ref_fld.as_str(), ref_target_fld.as_str()));
    }
    None
}

fn try_extract_atomic_comparison(
    bctx: &BoundaryExtractCtx<'_>,
    local_env: &BTreeMap<String, EvalVal>,
    let_deps: &BTreeMap<String, ExprParamDeps>,
    op: BinaryOp,
    lhs: &TypedExpr,
    rhs: &TypedExpr,
    acc: &mut BoundaryExtractAcc<'_>,
) -> archsig_eval::EvalResult<bool> {
    let BoundaryExtractCtx {
        ctx,
        snap_id,
        sid,
        subj,
        pname,
    } = *bctx;
    let out = &mut *acc.out;
    let had_unbounded = &mut *acc.had_unbounded;
    let missing_slots = &mut *acc.missing_slots;
    let flip = |b: BinaryOp| match b {
        BinaryOp::Lt => BinaryOp::Gt,
        BinaryOp::LtEq => BinaryOp::GtEq,
        BinaryOp::Gt => BinaryOp::Lt,
        BinaryOp::GtEq => BinaryOp::LtEq,
        other => other,
    };

    let mut case_a_skip_field: Option<&str> = None;
    let mut case_a_derived = false;

    // Case A: direct `p.field <op> rhs` or `lhs <op> p.field`
    if let Some((fld, eff_op, self_expr, other_expr)) = match (&lhs.kind, &rhs.kind) {
        (
            TypedExprKind::FieldAccess {
                target,
                field,
                primed: false,
                ..
            },
            _,
        ) if matches!(&target.kind, TypedExprKind::Var(v) if v == pname) => {
            Some((field.as_str(), op, lhs, rhs))
        }
        (
            _,
            TypedExprKind::FieldAccess {
                target,
                field,
                primed: false,
                ..
            },
        ) if matches!(&target.kind, TypedExprKind::Var(v) if v == pname) => {
            Some((field.as_str(), flip(op), rhs, lhs))
        }
        _ => None,
    } {
        // Case A1: 1-hop `Ref<T>` comparison `p.fld <op> p.ref_fld.ref_target_fld`
        if let Some((ref_fld, ref_target_fld)) = match_one_hop_ref_field(other_expr, pname) {
            if matches!(subj.fields.get(fld), Some(FieldState::Missing { .. })) {
                missing_slots.insert(SlotKey::new(snap_id, sid, fld));
            }
            match resolve_ref_subject_id(subj, ref_fld, snap_id) {
                RefSubjectLookup::Found(ref_sid) if ref_sid != sid => {
                    let before_len = out.len();
                    let other_val =
                        eval_side_expr(ctx, snap_id, local_env, other_expr, missing_slots)?;
                    let self_val =
                        eval_side_expr(ctx, snap_id, local_env, self_expr, missing_slots)?;
                    if let Some(ref ov) = other_val {
                        push_boundary_points_for_val(ctx, sid, fld, eff_op, ov, out, had_unbounded);
                    }
                    if let Some(ref sv) = self_val {
                        push_boundary_points_for_val(
                            ctx,
                            &ref_sid,
                            ref_target_fld,
                            flip(eff_op),
                            sv,
                            out,
                            had_unbounded,
                        );
                    }
                    return Ok(out.len() > before_len);
                }
                RefSubjectLookup::Missing => {
                    missing_slots.insert(SlotKey::new(snap_id, sid, ref_fld));
                    return Ok(false);
                }
                _ => {
                    return Ok(false);
                }
            }
        }

        // Case A2: `p.fld <op> other_expr` where `other_expr` does NOT depend on `fld` and is not opaque.
        // If `other_expr` depends on other fields of `p` (e.g., `o.amount <= o.limit`), do NOT early-return:
        // extract `fld` here and fall through to Case B so every other participating field is also extracted.
        let other_deps =
            collect_expr_param_deps_root(ctx, &subj.type_qname, pname, let_deps, other_expr);
        if !other_deps.opaque && !other_deps.fields.contains(fld) {
            if matches!(subj.fields.get(fld), Some(FieldState::Missing { .. })) {
                missing_slots.insert(SlotKey::new(snap_id, sid, fld));
            }
            let val = eval_side_expr(ctx, snap_id, local_env, other_expr, missing_slots)?;
            if let Some(bound_val) = val {
                let before_len = out.len();
                push_boundary_points_for_val(ctx, sid, fld, eff_op, &bound_val, out, had_unbounded);
                let derived_here = out.len() > before_len;
                if other_deps.fields.is_empty() {
                    return Ok(derived_here);
                }
                // Direct non-numeric two-field comparison `p.fld == p.fld2` (Bool / Data enum / Str):
                // extract both sides symmetrically and return.
                if let TypedExprKind::FieldAccess {
                    target: ot,
                    field: other_fld,
                    primed: false,
                    ..
                } = &other_expr.kind
                    && matches!(&ot.kind, TypedExprKind::Var(v) if v == pname)
                    && !matches!(bound_val, IrValue::Int(_) | IrValue::Rat(_))
                {
                    if let Some(self_val) =
                        eval_side_expr(ctx, snap_id, local_env, self_expr, missing_slots)?
                    {
                        push_boundary_points_for_val(
                            ctx,
                            sid,
                            other_fld,
                            flip(eff_op),
                            &self_val,
                            out,
                            had_unbounded,
                        );
                    }
                    return Ok(out.len() > before_len);
                }
                if derived_here {
                    case_a_skip_field = Some(fld);
                    case_a_derived = true;
                }
            } else if other_deps.fields.is_empty() {
                return Ok(false);
            }
        }
    } else if let Some(((ref_fld, ref_target_fld), eff_op, other_expr)) = match (
        match_one_hop_ref_field(lhs, pname),
        match_one_hop_ref_field(rhs, pname),
    ) {
        (Some(rf), None) => Some((rf, op, rhs)),
        (None, Some(rf)) => Some((rf, flip(op), lhs)),
        _ => None,
    } {
        // Case A3: 1-hop `Ref<T>` field compared against a constant / field-free expression (e.g., `o.acct.balance >= 0`)
        let other_deps =
            collect_expr_param_deps_root(ctx, &subj.type_qname, pname, let_deps, other_expr);
        if !other_deps.opaque && other_deps.fields.is_empty() {
            match resolve_ref_subject_id(subj, ref_fld, snap_id) {
                RefSubjectLookup::Found(ref_sid) => {
                    if ctx
                        .ir
                        .object_model
                        .snapshots
                        .get(snap_id)
                        .and_then(|sn| sn.subjects.get(&ref_sid))
                        .and_then(|rs| rs.fields.get(ref_target_fld))
                        .is_some_and(|fs| matches!(fs, FieldState::Missing { .. }))
                    {
                        missing_slots.insert(SlotKey::new(snap_id, &ref_sid, ref_target_fld));
                    }
                    if let Some(bound_val) =
                        eval_side_expr(ctx, snap_id, local_env, other_expr, missing_slots)?
                    {
                        let before_len = out.len();
                        push_boundary_points_for_val(
                            ctx,
                            &ref_sid,
                            ref_target_fld,
                            eff_op,
                            &bound_val,
                            out,
                            had_unbounded,
                        );
                        return Ok(out.len() > before_len);
                    }
                    return Ok(false);
                }
                RefSubjectLookup::Missing => {
                    missing_slots.insert(SlotKey::new(snap_id, sid, ref_fld));
                    return Ok(false);
                }
                RefSubjectLookup::Other => {
                    return Ok(false);
                }
            }
        }
    }

    // Case B: syntactically affine 1D form in each participating field `p.fld` (including self-referential affine forms like `i.x <= 10 - i.x`
    // and multi-field linear comparisons like `o.amount <= o.limit` or `o.amount <= o.limit - o.fee`),
    // rejecting nonlinear forms (`i.x == i.x * i.x`), opaque `pname` calls, and stale `let`-bound dependencies on `fld`.
    let lhs_deps = collect_expr_param_deps_root(ctx, &subj.type_qname, pname, let_deps, lhs);
    let rhs_deps = collect_expr_param_deps_root(ctx, &subj.type_qname, pname, let_deps, rhs);
    if lhs_deps.opaque || rhs_deps.opaque {
        if case_a_derived {
            *had_unbounded = true;
            return Ok(true);
        }
        return Ok(false);
    }
    let mut touched_fields = lhs_deps.fields;
    touched_fields.extend(rhs_deps.fields);
    if touched_fields.is_empty() {
        return Ok(case_a_derived);
    }

    let mut derived_any = case_a_derived;
    let mut skipped_non_affine = false;
    for fld in &touched_fields {
        if case_a_skip_field == Some(fld.as_str()) {
            continue;
        }
        if !is_syntactically_affine_in_field(ctx, &subj.type_qname, lhs, pname, fld, let_deps)
            || !is_syntactically_affine_in_field(ctx, &subj.type_qname, rhs, pname, fld, let_deps)
        {
            skipped_non_affine = true;
            continue;
        }
        let l_opt = eval_side_expr(ctx, snap_id, local_env, lhs, missing_slots)?;
        let r_opt = eval_side_expr(ctx, snap_id, local_env, rhs, missing_slots)?;
        if let (Some(lhs_val), Some(rhs_val)) = (l_opt, r_opt)
            && let Some(FieldState::Known { value: cur_f, .. }) = subj.fields.get(fld)
        {
            match (cur_f, &lhs_val, &rhs_val) {
                (IrValue::Int(cur_i), IrValue::Int(li), IrValue::Int(ri)) => {
                    let one = BigInt::from(1);
                    let f0 = li - ri;
                    let mut ov_step = SnapshotOverlay::for_snapshot(snap_id);
                    ov_step.insert_known((sid.to_owned(), fld.clone()), IrValue::Int(cur_i + &one));
                    let s_l = eval_side_expr_with_ov(
                        ctx,
                        snap_id,
                        local_env,
                        lhs,
                        Some(&ov_step),
                        missing_slots,
                    )?;
                    let s_r = eval_side_expr_with_ov(
                        ctx,
                        snap_id,
                        local_env,
                        rhs,
                        Some(&ov_step),
                        missing_slots,
                    )?;
                    let (Some(IrValue::Int(sl)), Some(IrValue::Int(sr))) = (s_l, s_r) else {
                        skipped_non_affine = true;
                        continue;
                    };
                    let f1 = sl - sr;
                    let slope = &f1 - &f0;
                    let zero = BigInt::from(0);
                    if slope == zero || (&f0 % &slope) != zero {
                        skipped_non_affine = true;
                        continue;
                    }
                    let target_i = cur_i - (&f0 / &slope);
                    let mut ov = SnapshotOverlay::for_snapshot(snap_id);
                    ov.insert_known(
                        (sid.to_owned(), fld.clone()),
                        IrValue::Int(target_i.clone()),
                    );
                    let ev_l = eval_side_expr_with_ov(
                        ctx,
                        snap_id,
                        local_env,
                        lhs,
                        Some(&ov),
                        missing_slots,
                    )?;
                    let ev_r = eval_side_expr_with_ov(
                        ctx,
                        snap_id,
                        local_env,
                        rhs,
                        Some(&ov),
                        missing_slots,
                    )?;
                    if ev_l.is_some() && ev_l == ev_r {
                        let mut ov_probe = SnapshotOverlay::for_snapshot(snap_id);
                        ov_probe.insert_known(
                            (sid.to_owned(), fld.clone()),
                            IrValue::Int(&target_i + &one),
                        );
                        let p_l = eval_side_expr_with_ov(
                            ctx,
                            snap_id,
                            local_env,
                            lhs,
                            Some(&ov_probe),
                            missing_slots,
                        )?;
                        let p_r = eval_side_expr_with_ov(
                            ctx,
                            snap_id,
                            local_env,
                            rhs,
                            Some(&ov_probe),
                            missing_slots,
                        )?;
                        if let (Some(IrValue::Int(pl)), Some(IrValue::Int(pr))) = (p_l, p_r) {
                            let eff_op = match pl.cmp(&pr) {
                                std::cmp::Ordering::Greater => op,
                                std::cmp::Ordering::Less => flip(op),
                                std::cmp::Ordering::Equal => {
                                    skipped_non_affine = true;
                                    continue;
                                }
                            };
                            push_int_boundaries(sid, fld, eff_op, &target_i, out);
                            derived_any = true;
                        } else {
                            skipped_non_affine = true;
                        }
                    } else {
                        skipped_non_affine = true;
                    }
                }
                (IrValue::Rat(cur_q), IrValue::Rat(lq), IrValue::Rat(rq)) => {
                    let one = IrRat::from_int(BigInt::from(1));
                    let Some(f0) = sub_ir_rat(lq, rq) else {
                        skipped_non_affine = true;
                        continue;
                    };
                    let Some(step_q) = cur_q.checked_add(&one) else {
                        skipped_non_affine = true;
                        continue;
                    };
                    let mut ov_step = SnapshotOverlay::for_snapshot(snap_id);
                    ov_step.insert_known((sid.to_owned(), fld.clone()), IrValue::Rat(step_q));
                    let s_l = eval_side_expr_with_ov(
                        ctx,
                        snap_id,
                        local_env,
                        lhs,
                        Some(&ov_step),
                        missing_slots,
                    )?;
                    let s_r = eval_side_expr_with_ov(
                        ctx,
                        snap_id,
                        local_env,
                        rhs,
                        Some(&ov_step),
                        missing_slots,
                    )?;
                    let (Some(IrValue::Rat(sl)), Some(IrValue::Rat(sr))) = (s_l, s_r) else {
                        skipped_non_affine = true;
                        continue;
                    };
                    let Some(f1) = sub_ir_rat(&sl, &sr) else {
                        skipped_non_affine = true;
                        continue;
                    };
                    let Some(slope) = sub_ir_rat(&f1, &f0) else {
                        skipped_non_affine = true;
                        continue;
                    };
                    let Some(delta) = div_ir_rat(&f0, &slope) else {
                        skipped_non_affine = true;
                        continue;
                    };
                    let Some(target_q) = sub_ir_rat(cur_q, &delta) else {
                        skipped_non_affine = true;
                        continue;
                    };
                    let mut ov = SnapshotOverlay::for_snapshot(snap_id);
                    ov.insert_known(
                        (sid.to_owned(), fld.clone()),
                        IrValue::Rat(target_q.clone()),
                    );
                    let ev_l = eval_side_expr_with_ov(
                        ctx,
                        snap_id,
                        local_env,
                        lhs,
                        Some(&ov),
                        missing_slots,
                    )?;
                    let ev_r = eval_side_expr_with_ov(
                        ctx,
                        snap_id,
                        local_env,
                        rhs,
                        Some(&ov),
                        missing_slots,
                    )?;
                    if ev_l.is_some()
                        && ev_l == ev_r
                        && let Some(probe_q) = target_q.checked_add(&one)
                    {
                        let mut ov_probe = SnapshotOverlay::for_snapshot(snap_id);
                        ov_probe.insert_known((sid.to_owned(), fld.clone()), IrValue::Rat(probe_q));
                        let p_l = eval_side_expr_with_ov(
                            ctx,
                            snap_id,
                            local_env,
                            lhs,
                            Some(&ov_probe),
                            missing_slots,
                        )?;
                        let p_r = eval_side_expr_with_ov(
                            ctx,
                            snap_id,
                            local_env,
                            rhs,
                            Some(&ov_probe),
                            missing_slots,
                        )?;
                        if let (Some(IrValue::Rat(pl)), Some(IrValue::Rat(pr))) = (p_l, p_r) {
                            let eff_op = match pl.cmp(&pr) {
                                std::cmp::Ordering::Greater => op,
                                std::cmp::Ordering::Less => flip(op),
                                std::cmp::Ordering::Equal => {
                                    skipped_non_affine = true;
                                    continue;
                                }
                            };
                            push_rat_boundaries(sid, fld, eff_op, &target_q, out);
                            derived_any = true;
                        } else {
                            skipped_non_affine = true;
                        }
                    } else {
                        skipped_non_affine = true;
                    }
                }
                _ => {
                    skipped_non_affine = true;
                }
            }
        }
    }
    if skipped_non_affine {
        *had_unbounded = true;
    }
    Ok(derived_any)
}

fn sub_ir_rat(a: &IrRat, b: &IrRat) -> Option<IrRat> {
    let neg_b = IrRat::try_new(-b.num(), b.den().clone())?;
    a.checked_add(&neg_b)
}

fn div_ir_rat(a: &IrRat, b: &IrRat) -> Option<IrRat> {
    IrRat::try_new(a.num() * b.den(), a.den() * b.num())
}

fn push_boundary_points_for_val(
    ctx: &CompileCtx<'_>,
    target_sid: &str,
    fld: &str,
    op: BinaryOp,
    bound_val: &IrValue,
    out: &mut Vec<ExtractedPoint>,
    had_unbounded: &mut bool,
) {
    match bound_val {
        IrValue::Int(n) => push_int_boundaries(target_sid, fld, op, n, out),
        IrValue::Rat(q) => push_rat_boundaries(target_sid, fld, op, q, out),
        IrValue::Bool(b) => {
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Bool(*b),
                "boundary_on_point",
            ));
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Bool(!b),
                "boundary_off_point",
            ));
        }
        IrValue::Ctor { path, .. } => {
            // Data enum: emit ALL nullary constructors of this data type for full equivalence partitioning!
            let data_qname = path.rsplit_once('.').map(|(d, _)| d).unwrap_or("");
            if let Some(dd) = ctx.ir.object_model.data_types.get(data_qname) {
                for ctor in &dd.ctors {
                    if ctor.args.is_empty() {
                        out.push((
                            target_sid.to_owned(),
                            fld.to_owned(),
                            IrValue::Ctor {
                                path: ctor.qname.clone(),
                                args: Vec::new(),
                            },
                            "enum_partition",
                        ));
                    } else {
                        *had_unbounded = true;
                    }
                }
            } else {
                out.push((
                    target_sid.to_owned(),
                    fld.to_owned(),
                    bound_val.clone(),
                    "enum_partition",
                ));
            }
        }
        IrValue::Str(s) => {
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Str(s.clone()),
                "boundary_on_point",
            ));
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Str(format!("{s}_off")),
                "boundary_off_point",
            ));
        }
        _ => {}
    }
}

fn push_int_boundaries(
    target_sid: &str,
    fld: &str,
    op: BinaryOp,
    c: &BigInt,
    out: &mut Vec<ExtractedPoint>,
) {
    let one = BigInt::from(1);
    match op {
        BinaryOp::LtEq => {
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Int(c.clone()),
                "boundary_on_point",
            ));
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Int(c + &one),
                "boundary_off_point",
            ));
        }
        BinaryOp::Lt => {
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Int(c - &one),
                "boundary_on_point",
            ));
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Int(c.clone()),
                "boundary_off_point",
            ));
        }
        BinaryOp::GtEq => {
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Int(c.clone()),
                "boundary_on_point",
            ));
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Int(c - &one),
                "boundary_off_point",
            ));
        }
        BinaryOp::Gt => {
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Int(c + &one),
                "boundary_on_point",
            ));
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Int(c.clone()),
                "boundary_off_point",
            ));
        }
        BinaryOp::Eq | BinaryOp::NotEq => {
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Int(c.clone()),
                "boundary_on_point",
            ));
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Int(c + &one),
                "boundary_off_point",
            ));
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Int(c - &one),
                "boundary_off_point",
            ));
        }
        _ => {}
    }
}

fn push_rat_boundaries(
    target_sid: &str,
    fld: &str,
    op: BinaryOp,
    c: &IrRat,
    out: &mut Vec<ExtractedPoint>,
) {
    let one = IrRat::from_int(BigInt::from(1));
    let plus_one = c.checked_add(&one).unwrap_or_else(|| c.clone());
    let minus_one = sub_ir_rat(c, &one).unwrap_or_else(|| c.clone());
    match op {
        BinaryOp::LtEq => {
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Rat(c.clone()),
                "boundary_on_point",
            ));
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Rat(plus_one),
                "boundary_off_point",
            ));
        }
        BinaryOp::Lt => {
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Rat(minus_one),
                "boundary_on_point",
            ));
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Rat(c.clone()),
                "boundary_off_point",
            ));
        }
        BinaryOp::GtEq => {
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Rat(c.clone()),
                "boundary_on_point",
            ));
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Rat(minus_one),
                "boundary_off_point",
            ));
        }
        BinaryOp::Gt => {
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Rat(plus_one),
                "boundary_on_point",
            ));
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Rat(c.clone()),
                "boundary_off_point",
            ));
        }
        BinaryOp::Eq | BinaryOp::NotEq => {
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Rat(c.clone()),
                "boundary_on_point",
            ));
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Rat(plus_one),
                "boundary_off_point",
            ));
            out.push((
                target_sid.to_owned(),
                fld.to_owned(),
                IrValue::Rat(minus_one),
                "boundary_off_point",
            ));
        }
        _ => {}
    }
}

fn collect_pattern_vars(pat: &TypedPattern, out: &mut BTreeSet<String>) {
    match &pat.kind {
        TypedPatternKind::Var(v) => {
            out.insert(v.clone());
        }
        TypedPatternKind::Some(inner) => collect_pattern_vars(inner, out),
        TypedPatternKind::Tuple(items) => {
            for item in items {
                collect_pattern_vars(item, out);
            }
        }
        TypedPatternKind::Ctor { args, .. } => {
            for arg in args {
                collect_pattern_vars(arg, out);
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

fn expr_has_only_bound_vars(expr: &TypedExpr, bound: &BTreeSet<String>) -> bool {
    match &expr.kind {
        TypedExprKind::Unit
        | TypedExprKind::Bool(_)
        | TypedExprKind::String(_)
        | TypedExprKind::Int(_)
        | TypedExprKind::Rat { .. }
        | TypedExprKind::Fp { .. }
        | TypedExprKind::None => true,
        TypedExprKind::Var(name) => bound.contains(name),
        TypedExprKind::Some(inner)
        | TypedExprKind::OwnedAll { owner: inner, .. }
        | TypedExprKind::Count(inner)
        | TypedExprKind::Sum(inner)
        | TypedExprKind::Rem { expr: inner, .. }
        | TypedExprKind::FieldAccess { target: inner, .. }
        | TypedExprKind::TupleIndex { target: inner, .. }
        | TypedExprKind::Pow { base: inner, .. }
        | TypedExprKind::Unary { expr: inner, .. } => expr_has_only_bound_vars(inner, bound),
        TypedExprKind::ViewCall { args, .. }
        | TypedExprKind::Ctor { args, .. }
        | TypedExprKind::Tuple(args)
        | TypedExprKind::ListLit(args)
        | TypedExprKind::SetLit(args) => args.iter().all(|a| expr_has_only_bound_vars(a, bound)),
        TypedExprKind::FnCall { callee, args } => {
            expr_has_only_bound_vars(callee, bound)
                && args.iter().all(|a| expr_has_only_bound_vars(a, bound))
        }
        TypedExprKind::Index { target, index } => {
            expr_has_only_bound_vars(target, bound) && expr_has_only_bound_vars(index, bound)
        }
        TypedExprKind::Binary { lhs, rhs, .. } => {
            expr_has_only_bound_vars(lhs, bound) && expr_has_only_bound_vars(rhs, bound)
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            expr_has_only_bound_vars(cond, bound)
                && expr_has_only_bound_vars(then_branch, bound)
                && expr_has_only_bound_vars(else_branch, bound)
        }
        TypedExprKind::Let { name, value, body } => {
            if !expr_has_only_bound_vars(value, bound) {
                return false;
            }
            let mut inner_bound = bound.clone();
            inner_bound.insert(name.clone());
            expr_has_only_bound_vars(body, &inner_bound)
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
            if !expr_has_only_bound_vars(iter, bound) {
                return false;
            }
            let mut inner_bound = bound.clone();
            inner_bound.insert(var.clone());
            expr_has_only_bound_vars(elem, &inner_bound)
                && filter
                    .as_deref()
                    .is_none_or(|f| expr_has_only_bound_vars(f, &inner_bound))
        }
        TypedExprKind::Match { scrutinee, arms } => {
            if !expr_has_only_bound_vars(scrutinee, bound) {
                return false;
            }
            arms.iter().all(|arm| {
                let mut inner_bound = bound.clone();
                collect_pattern_vars(&arm.pattern, &mut inner_bound);
                expr_has_only_bound_vars(&arm.body, &inner_bound)
            })
        }
        TypedExprKind::Quant {
            var, domain, body, ..
        } => {
            let domain_ok = match domain {
                archsig_lang::typed::TypedQuantDomain::Collection(e) => {
                    expr_has_only_bound_vars(e, bound)
                }
                archsig_lang::typed::TypedQuantDomain::Type(_) => true,
            };
            if !domain_ok {
                return false;
            }
            let mut inner_bound = bound.clone();
            inner_bound.insert(var.clone());
            expr_has_only_bound_vars(body, &inner_bound)
        }
    }
}

fn eval_side_expr(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    local_env: &BTreeMap<String, EvalVal>,
    expr: &TypedExpr,
    missing_slots: &mut BTreeSet<SlotKey>,
) -> archsig_eval::EvalResult<Option<IrValue>> {
    eval_side_expr_with_ov(ctx, snap_id, local_env, expr, None, missing_slots)
}

fn eval_side_expr_with_ov(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    local_env: &BTreeMap<String, EvalVal>,
    expr: &TypedExpr,
    overlay: Option<&SnapshotOverlay>,
    missing_slots: &mut BTreeSet<SlotKey>,
) -> archsig_eval::EvalResult<Option<IrValue>> {
    let bound_vars: BTreeSet<String> = local_env.keys().cloned().collect();
    if !expr_has_only_bound_vars(expr, &bound_vars) {
        return Ok(None);
    }
    let ev_ctx = EvalCtx {
        ir: ctx.ir,
        snapshot_id: snap_id,
        overlay,
        post_overlay: None,
        control: Some(ctx.control),
        excluded_subjects: None,
    };
    let mut trace = EvalTrace::default();
    match eval_expr(&ev_ctx, expr, local_env, &mut trace, 0)? {
        EvalVal::Known(v) => Ok(Some(v)),
        EvalVal::Unknown { missing_slots: ms } => {
            missing_slots.extend(ms);
            Ok(None)
        }
    }
}

pub(crate) fn collect_when_guard_fields(
    ctx: &CompileCtx<'_>,
    subj_type_qname: &str,
    pname: &str,
    expr: &TypedExpr,
) -> BTreeSet<String> {
    collect_expr_param_deps_root(ctx, subj_type_qname, pname, &BTreeMap::new(), expr).fields
}

fn expr_contains_quant(ctx: &CompileCtx<'_>, expr: &TypedExpr, depth: usize) -> bool {
    if depth >= 8 {
        return true;
    }
    match &expr.kind {
        TypedExprKind::Quant { .. } => true,
        TypedExprKind::ViewCall { view_qname, args } => {
            args.iter().any(|a| expr_contains_quant(ctx, a, depth + 1))
                || ctx
                    .ir
                    .visibility_cover
                    .views
                    .get(view_qname)
                    .is_some_and(|v| expr_contains_quant(ctx, &v.body, depth + 1))
        }
        TypedExprKind::Unary { expr: inner, .. }
        | TypedExprKind::FieldAccess { target: inner, .. }
        | TypedExprKind::TupleIndex { target: inner, .. }
        | TypedExprKind::Some(inner)
        | TypedExprKind::Count(inner)
        | TypedExprKind::Sum(inner)
        | TypedExprKind::Rem { expr: inner, .. }
        | TypedExprKind::Pow { base: inner, .. } => expr_contains_quant(ctx, inner, depth + 1),
        TypedExprKind::Binary { lhs, rhs, .. }
        | TypedExprKind::Index {
            target: lhs,
            index: rhs,
        } => expr_contains_quant(ctx, lhs, depth + 1) || expr_contains_quant(ctx, rhs, depth + 1),
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            expr_contains_quant(ctx, cond, depth + 1)
                || expr_contains_quant(ctx, then_branch, depth + 1)
                || expr_contains_quant(ctx, else_branch, depth + 1)
        }
        TypedExprKind::Let { value, body, .. } => {
            expr_contains_quant(ctx, value, depth + 1) || expr_contains_quant(ctx, body, depth + 1)
        }
        TypedExprKind::Match { scrutinee, arms } => {
            expr_contains_quant(ctx, scrutinee, depth + 1)
                || arms
                    .iter()
                    .any(|a| expr_contains_quant(ctx, &a.body, depth + 1))
        }
        TypedExprKind::Tuple(items)
        | TypedExprKind::ListLit(items)
        | TypedExprKind::SetLit(items)
        | TypedExprKind::Ctor { args: items, .. } => {
            items.iter().any(|x| expr_contains_quant(ctx, x, depth + 1))
        }
        TypedExprKind::ListComp {
            elem, iter, filter, ..
        }
        | TypedExprKind::SetComp {
            elem, iter, filter, ..
        } => {
            expr_contains_quant(ctx, elem, depth + 1)
                || expr_contains_quant(ctx, iter, depth + 1)
                || filter
                    .as_deref()
                    .is_some_and(|f| expr_contains_quant(ctx, f, depth + 1))
        }
        TypedExprKind::FnCall { callee, args } => {
            expr_contains_quant(ctx, callee, depth + 1)
                || args.iter().any(|a| expr_contains_quant(ctx, a, depth + 1))
        }
        TypedExprKind::OwnedAll { owner, .. } => expr_contains_quant(ctx, owner, depth + 1),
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

fn collect_expr_param_deps_root(
    ctx: &CompileCtx<'_>,
    subj_type_qname: &str,
    pname: &str,
    let_deps: &BTreeMap<String, ExprParamDeps>,
    expr: &TypedExpr,
) -> ExprParamDeps {
    let mut out = ExprParamDeps::default();
    let entity_vars = BTreeSet::from([pname.to_owned()]);
    collect_expr_param_deps(
        ctx,
        subj_type_qname,
        &entity_vars,
        let_deps,
        expr,
        &mut out,
        0,
    );
    out
}

fn collect_expr_param_deps(
    ctx: &CompileCtx<'_>,
    subj_type_qname: &str,
    entity_vars: &BTreeSet<String>,
    let_deps: &BTreeMap<String, ExprParamDeps>,
    expr: &TypedExpr,
    out: &mut ExprParamDeps,
    depth: usize,
) {
    match &expr.kind {
        TypedExprKind::Unit
        | TypedExprKind::Bool(_)
        | TypedExprKind::String(_)
        | TypedExprKind::Int(_)
        | TypedExprKind::Rat { .. }
        | TypedExprKind::Fp { .. }
        | TypedExprKind::None => {}
        TypedExprKind::Var(v) => {
            if let Some(d) = let_deps.get(v) {
                out.fields.extend(d.fields.iter().cloned());
                out.opaque |= d.opaque;
            } else if entity_vars.contains(v) {
                out.opaque = true;
            }
        }
        TypedExprKind::FieldAccess {
            target,
            field,
            primed,
            owner_type_qname,
        } => {
            if !*primed && matches!(&target.kind, TypedExprKind::Var(v) if entity_vars.contains(v))
            {
                out.fields.insert(field.clone());
            } else {
                if type_qname_matches(owner_type_qname, subj_type_qname) {
                    out.opaque = true;
                }
                collect_expr_param_deps(
                    ctx,
                    subj_type_qname,
                    entity_vars,
                    let_deps,
                    target,
                    out,
                    depth,
                );
            }
        }
        TypedExprKind::Some(inner)
        | TypedExprKind::OwnedAll { owner: inner, .. }
        | TypedExprKind::Count(inner)
        | TypedExprKind::Sum(inner)
        | TypedExprKind::Rem { expr: inner, .. }
        | TypedExprKind::TupleIndex { target: inner, .. }
        | TypedExprKind::Pow { base: inner, .. }
        | TypedExprKind::Unary { expr: inner, .. } => {
            collect_expr_param_deps(
                ctx,
                subj_type_qname,
                entity_vars,
                let_deps,
                inner,
                out,
                depth,
            );
        }
        TypedExprKind::ViewCall { view_qname, args } => {
            if depth < 8
                && let Some(view_decl) = ctx.ir.visibility_cover.views.get(view_qname)
                && view_decl.params.len() == args.len()
            {
                let mut child_entity_vars = BTreeSet::new();
                let mut child_let_deps = BTreeMap::new();
                for ((vp_name, _), arg) in view_decl.params.iter().zip(args) {
                    if matches!(&arg.kind, TypedExprKind::Var(v) if entity_vars.contains(v)) {
                        child_entity_vars.insert(vp_name.clone());
                    } else {
                        let mut arg_deps = ExprParamDeps::default();
                        collect_expr_param_deps(
                            ctx,
                            subj_type_qname,
                            entity_vars,
                            let_deps,
                            arg,
                            &mut arg_deps,
                            depth + 1,
                        );
                        out.fields.extend(arg_deps.fields.iter().cloned());
                        out.opaque |= arg_deps.opaque;
                        child_let_deps.insert(vp_name.clone(), arg_deps);
                    }
                }
                collect_expr_param_deps(
                    ctx,
                    subj_type_qname,
                    &child_entity_vars,
                    &child_let_deps,
                    &view_decl.body,
                    out,
                    depth + 1,
                );
            } else {
                out.opaque = true;
                for a in args {
                    collect_expr_param_deps(
                        ctx,
                        subj_type_qname,
                        entity_vars,
                        let_deps,
                        a,
                        out,
                        depth,
                    );
                }
            }
        }
        TypedExprKind::Ctor { args, .. }
        | TypedExprKind::Tuple(args)
        | TypedExprKind::ListLit(args)
        | TypedExprKind::SetLit(args) => {
            for a in args {
                collect_expr_param_deps(ctx, subj_type_qname, entity_vars, let_deps, a, out, depth);
            }
        }
        TypedExprKind::FnCall { callee, args } => {
            collect_expr_param_deps(
                ctx,
                subj_type_qname,
                entity_vars,
                let_deps,
                callee,
                out,
                depth,
            );
            for a in args {
                collect_expr_param_deps(ctx, subj_type_qname, entity_vars, let_deps, a, out, depth);
            }
        }
        TypedExprKind::Index { target, index } => {
            collect_expr_param_deps(
                ctx,
                subj_type_qname,
                entity_vars,
                let_deps,
                target,
                out,
                depth,
            );
            collect_expr_param_deps(
                ctx,
                subj_type_qname,
                entity_vars,
                let_deps,
                index,
                out,
                depth,
            );
        }
        TypedExprKind::Binary { lhs, rhs, .. } => {
            collect_expr_param_deps(ctx, subj_type_qname, entity_vars, let_deps, lhs, out, depth);
            collect_expr_param_deps(ctx, subj_type_qname, entity_vars, let_deps, rhs, out, depth);
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_expr_param_deps(
                ctx,
                subj_type_qname,
                entity_vars,
                let_deps,
                cond,
                out,
                depth,
            );
            collect_expr_param_deps(
                ctx,
                subj_type_qname,
                entity_vars,
                let_deps,
                then_branch,
                out,
                depth,
            );
            collect_expr_param_deps(
                ctx,
                subj_type_qname,
                entity_vars,
                let_deps,
                else_branch,
                out,
                depth,
            );
        }
        TypedExprKind::Let { name, value, body } => {
            let mut val_deps = ExprParamDeps::default();
            collect_expr_param_deps(
                ctx,
                subj_type_qname,
                entity_vars,
                let_deps,
                value,
                &mut val_deps,
                depth,
            );
            out.fields.extend(val_deps.fields.iter().cloned());
            out.opaque |= val_deps.opaque;
            let mut child_entity_vars = entity_vars.clone();
            child_entity_vars.remove(name);
            let mut child_let_deps = let_deps.clone();
            child_let_deps.insert(name.clone(), val_deps);
            collect_expr_param_deps(
                ctx,
                subj_type_qname,
                &child_entity_vars,
                &child_let_deps,
                body,
                out,
                depth,
            );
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
            let mut iter_deps = ExprParamDeps::default();
            collect_expr_param_deps(
                ctx,
                subj_type_qname,
                entity_vars,
                let_deps,
                iter,
                &mut iter_deps,
                depth,
            );
            out.fields.extend(iter_deps.fields.iter().cloned());
            out.opaque |= iter_deps.opaque;
            let mut child_entity_vars = entity_vars.clone();
            child_entity_vars.remove(var);
            let mut child_let_deps = let_deps.clone();
            child_let_deps.insert(var.clone(), iter_deps);
            collect_expr_param_deps(
                ctx,
                subj_type_qname,
                &child_entity_vars,
                &child_let_deps,
                elem,
                out,
                depth,
            );
            if let Some(f) = filter {
                collect_expr_param_deps(
                    ctx,
                    subj_type_qname,
                    &child_entity_vars,
                    &child_let_deps,
                    f,
                    out,
                    depth,
                );
            }
        }
        TypedExprKind::Match { scrutinee, arms } => {
            let mut scrut_deps = ExprParamDeps::default();
            collect_expr_param_deps(
                ctx,
                subj_type_qname,
                entity_vars,
                let_deps,
                scrutinee,
                &mut scrut_deps,
                depth,
            );
            out.fields.extend(scrut_deps.fields.iter().cloned());
            out.opaque |= scrut_deps.opaque;
            for arm in arms {
                let mut pat_vars = BTreeSet::new();
                collect_pattern_vars(&arm.pattern, &mut pat_vars);
                let mut child_entity_vars = entity_vars.clone();
                let mut child_let_deps = let_deps.clone();
                for v in &pat_vars {
                    child_entity_vars.remove(v);
                    child_let_deps.insert(v.clone(), scrut_deps.clone());
                }
                collect_expr_param_deps(
                    ctx,
                    subj_type_qname,
                    &child_entity_vars,
                    &child_let_deps,
                    &arm.body,
                    out,
                    depth,
                );
            }
        }
        TypedExprKind::Quant {
            var, domain, body, ..
        } => {
            let mut dom_deps = ExprParamDeps::default();
            match domain {
                archsig_lang::typed::TypedQuantDomain::Collection(e) => {
                    collect_expr_param_deps(
                        ctx,
                        subj_type_qname,
                        entity_vars,
                        let_deps,
                        e,
                        &mut dom_deps,
                        depth,
                    );
                }
                archsig_lang::typed::TypedQuantDomain::Type(_) => {
                    dom_deps.opaque = true;
                }
            }
            out.fields.extend(dom_deps.fields.iter().cloned());
            out.opaque |= dom_deps.opaque;
            let mut child_entity_vars = entity_vars.clone();
            child_entity_vars.remove(var);
            let mut child_let_deps = let_deps.clone();
            child_let_deps.insert(var.clone(), dom_deps);
            collect_expr_param_deps(
                ctx,
                subj_type_qname,
                &child_entity_vars,
                &child_let_deps,
                body,
                out,
                depth,
            );
        }
    }
}

fn is_syntactically_affine_in_field(
    ctx: &CompileCtx<'_>,
    subj_type_qname: &str,
    expr: &TypedExpr,
    pname: &str,
    fld: &str,
    let_deps: &BTreeMap<String, ExprParamDeps>,
) -> bool {
    let deps = collect_expr_param_deps_root(ctx, subj_type_qname, pname, let_deps, expr);
    if !deps.opaque && !deps.fields.contains(fld) {
        return true;
    }
    match &expr.kind {
        TypedExprKind::FieldAccess {
            target,
            field,
            primed: false,
            ..
        } if matches!(&target.kind, TypedExprKind::Var(v) if v == pname) && field == fld => true,
        TypedExprKind::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => is_syntactically_affine_in_field(ctx, subj_type_qname, inner, pname, fld, let_deps),
        TypedExprKind::Binary {
            op: BinaryOp::Add | BinaryOp::Sub,
            lhs,
            rhs,
        } => {
            is_syntactically_affine_in_field(ctx, subj_type_qname, lhs, pname, fld, let_deps)
                && is_syntactically_affine_in_field(ctx, subj_type_qname, rhs, pname, fld, let_deps)
        }
        TypedExprKind::Binary {
            op: BinaryOp::Mul,
            lhs,
            rhs,
        } => {
            let l_deps = collect_expr_param_deps_root(ctx, subj_type_qname, pname, let_deps, lhs);
            let r_deps = collect_expr_param_deps_root(ctx, subj_type_qname, pname, let_deps, rhs);
            (!l_deps.opaque
                && l_deps.fields.is_empty()
                && is_syntactically_affine_in_field(
                    ctx,
                    subj_type_qname,
                    rhs,
                    pname,
                    fld,
                    let_deps,
                ))
                || (!r_deps.opaque
                    && r_deps.fields.is_empty()
                    && is_syntactically_affine_in_field(
                        ctx,
                        subj_type_qname,
                        lhs,
                        pname,
                        fld,
                        let_deps,
                    ))
        }
        _ => false,
    }
}
