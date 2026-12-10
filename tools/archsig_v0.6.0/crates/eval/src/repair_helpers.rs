//! 有限修復核の補助関数（`when` ガード評価・固定宣言抽出・`view` 保持検算・有限パラメータ展開）。

use crate::error::{EvalError, EvalResult};
use crate::expr::{EvalCtx, eval_expr, eval_view_call};
use crate::overlay::SnapshotOverlay;
use crate::repair::{
    AllowSlotsArgs, AllowSlotsResult, GoalCheck, check_goal_tuples, collect_finite_allow_slots,
    collect_fixed_slots,
};
use crate::value_ops::{EvalTrace, EvalVal, SlotKey, normalize_value_for_type, values_equal};
use crate::verify_eval::{enumerate_domain_values, resolve_invariant, resolve_view_decl};
use archsig_common::control::{Checkpoint, Control};
use archsig_ir::{
    InvariantRole, IrChange, IrRat, IrValue, IrView, UndeterminedCode, UnifiedIr, format_typed_expr,
};
use std::collections::{BTreeMap, BTreeSet};

pub(crate) struct FixedViewBaseline<'a> {
    pub(crate) view: &'a IrView,
    pub(crate) tuples: Vec<(Vec<IrValue>, IrValue)>,
}

pub(crate) fn type_qname(ty: &archsig_lang::check::schema::ResolvedType) -> Option<String> {
    use archsig_lang::check::schema::ResolvedType::*;
    match ty {
        Entity(q) | Ref(q) | Owned { target: q, .. } | Arrow(q) => Some(q.clone()),
        _ => None,
    }
}

pub(crate) fn add_rat(a: &IrRat, b: &IrRat) -> IrRat {
    IrRat::try_new(a.num() * b.den() + b.num() * a.den(), a.den() * b.den())
        .expect("nonzero IrRat denominators")
}

pub type WhenTuples = Vec<BTreeMap<String, IrValue>>;

fn resolve_bound_subject_or_domain(
    ir: &UnifiedIr,
    snap_id: &str,
    pname: &str,
    pty: &archsig_lang::check::schema::ResolvedType,
    bindings: Option<&BTreeMap<String, (String, String)>>,
    control: Option<&Control>,
) -> EvalResult<Vec<IrValue>> {
    if let Some((bsnap, bsubj)) = bindings.and_then(|b| b.get(pname))
        && let Some(expected_tq) = type_qname(pty)
    {
        if bsnap != snap_id {
            return Err(EvalError::usage(format!(
                "`--bind {pname}=@{bsnap}/{bsubj}` does not match snapshot `{snap_id}`"
            )));
        }
        let snap = &ir.object_model.snapshots[snap_id];
        let subj = snap.subjects.get(bsubj).ok_or_else(|| {
            EvalError::usage(format!("unknown bound subject `{bsubj}` in `{snap_id}`"))
        })?;
        if subj.type_qname != expected_tq {
            return Err(EvalError::usage(format!(
                "`--bind {pname}=@{bsnap}/{bsubj}` has type `{}`, expected `{expected_tq}`",
                subj.type_qname
            )));
        }
        return Ok(vec![IrValue::SubjectRef {
            snapshot: bsnap.clone(),
            subject: bsubj.clone(),
        }]);
    }
    enumerate_domain_values(ir, snap_id, pty, control)
}

pub(crate) fn collect_change_entity_domains(
    ir: &UnifiedIr,
    snap_id: &str,
    ch: &IrChange,
    bindings: &BTreeMap<String, (String, String)>,
    control: Option<&Control>,
    context_label: &str,
) -> EvalResult<Vec<(String, Vec<IrValue>)>> {
    let mut domains: Vec<(String, Vec<IrValue>)> = Vec::new();
    let max_pts = ir.limits.max_enum_points;
    let mut total = 1usize;
    for (pname, pty) in &ch.params {
        if type_qname(pty).is_none() {
            continue;
        }
        let vals =
            resolve_bound_subject_or_domain(ir, snap_id, pname, pty, Some(bindings), control)?;
        total = total.saturating_mul(vals.len());
        if total > max_pts {
            return Err(EvalError::resource_limit(
                archsig_ir::ResourceLimitInfo::new("max_enum_points", max_pts as u64, total as u64),
                format!(
                    "change `{}` {context_label} {total} exceeds max_enum_points={max_pts}",
                    ch.qname
                ),
            ));
        }
        domains.push((pname.clone(), vals));
    }
    Ok(domains)
}

pub fn collect_finite_entity_tuples(
    ir: &UnifiedIr,
    snap_id: &str,
    ch: &IrChange,
    bindings: &BTreeMap<String, (String, String)>,
    control: Option<&Control>,
) -> EvalResult<WhenTuples> {
    let domains =
        collect_change_entity_domains(ir, snap_id, ch, bindings, control, "entity enumeration")?;
    let mut out = vec![BTreeMap::new()];
    for (pname, vals) in domains {
        if let Some(ctl) = control {
            ctl.checkpoint(archsig_common::control::Checkpoint::FiniteIteration)
                .map_err(|s| EvalError::interrupted(s, "finite entity enumeration cancelled"))?;
        }
        let mut next = Vec::with_capacity(out.len().saturating_mul(vals.len()));
        for base in &out {
            for v in &vals {
                let mut m = base.clone();
                m.insert(pname.clone(), v.clone());
                next.push(m);
            }
        }
        out = next;
    }
    Ok(out)
}

pub fn evaluate_change_when(
    ir: &UnifiedIr,
    snap_id: &str,
    ch: &IrChange,
    bindings: &BTreeMap<String, (String, String)>,
    control: Option<&Control>,
) -> EvalResult<(Option<WhenTuples>, BTreeSet<SlotKey>)> {
    let empty = BTreeMap::new();
    evaluate_change_when_with_scalar(ir, snap_id, ch, bindings, &empty, control)
}

pub(crate) fn evaluate_change_when_with_scalar(
    ir: &UnifiedIr,
    snap_id: &str,
    ch: &IrChange,
    bindings: &BTreeMap<String, (String, String)>,
    extra_scalar_env: &BTreeMap<String, IrValue>,
    control: Option<&Control>,
) -> EvalResult<(Option<WhenTuples>, BTreeSet<SlotKey>)> {
    let Some(wexpr) = &ch.when_expr else {
        return Ok((None, BTreeSet::new()));
    };
    let snap = &ir.object_model.snapshots[snap_id];
    let domains =
        collect_change_entity_domains(ir, snap_id, ch, bindings, control, "when enumeration")?;
    let ctx = EvalCtx {
        ir,
        snapshot_id: snap_id,
        overlay: None,
        post_overlay: None,
        module_name: &ch.module,
        using_schemas: &snap.using_schemas,
        control,
        excluded_subjects: None,
    };
    let mut acc = WhenTupleAcc {
        ctx: &ctx,
        wexpr,
        domains: &domains,
        active: Vec::new(),
        missing: BTreeSet::new(),
    };
    let mut env: BTreeMap<String, EvalVal> = extra_scalar_env
        .iter()
        .map(|(k, v)| (k.clone(), EvalVal::Known(v.clone())))
        .collect();
    eval_when_tuples(&mut acc, 0, &mut env)?;
    Ok((Some(acc.active), acc.missing))
}

struct WhenTupleAcc<'a> {
    ctx: &'a EvalCtx<'a>,
    wexpr: &'a archsig_ir::TypedExpr,
    domains: &'a [(String, Vec<IrValue>)],
    active: Vec<BTreeMap<String, IrValue>>,
    missing: BTreeSet<SlotKey>,
}

fn eval_when_tuples(
    acc: &mut WhenTupleAcc<'_>,
    idx: usize,
    env: &mut BTreeMap<String, EvalVal>,
) -> EvalResult<()> {
    if idx == acc.domains.len() {
        if let Some(ctl) = acc.ctx.control {
            ctl.checkpoint(Checkpoint::FiniteIteration)
                .map_err(|s| EvalError::interrupted(s, "change when evaluation cancelled"))?;
        }
        let mut trace = EvalTrace::default();
        match eval_expr(acc.ctx, acc.wexpr, env, &mut trace, 0)? {
            EvalVal::Known(IrValue::Bool(true)) => {
                let mut tuple = BTreeMap::new();
                for (k, v) in env.iter() {
                    if let Some(iv) = v.clone().into_ir_value() {
                        tuple.insert(k.clone(), iv);
                    }
                }
                acc.active.push(tuple);
            }
            EvalVal::Known(IrValue::Bool(false)) => {}
            EvalVal::Unknown { missing_slots } => {
                acc.missing.extend(missing_slots);
            }
            _ => {
                return Err(EvalError::invalid(
                    "`when` guard on change must evaluate to Bool",
                ));
            }
        }
        return Ok(());
    }
    let (pname, vals) = &acc.domains[idx];
    for val in vals {
        env.insert(pname.clone(), EvalVal::Known(val.clone()));
        eval_when_tuples(acc, idx + 1, env)?;
    }
    env.remove(pname);
    Ok(())
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FiniteChangeSlotInfo {
    pub fixed_slots: BTreeSet<(String, String)>,
    pub effective_targets: Vec<String>,
    pub allow_domains: BTreeMap<(String, String), Vec<IrValue>>,
    pub when_active_tuples: Option<Vec<BTreeMap<String, IrValue>>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FiniteOverlayCheckOutcome {
    Ready {
        failed_views: Vec<String>,
        failed_goals: Vec<String>,
    },
    Undetermined {
        code: UndeterminedCode,
        detail: String,
        missing_slots: BTreeSet<SlotKey>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ChangeSlotInfoOutcome {
    Ready(Box<FiniteChangeSlotInfo>),
    Undetermined {
        code: UndeterminedCode,
        detail: String,
        missing_slots: BTreeSet<SlotKey>,
    },
}

pub struct OverlayGoalCheckArgs<'a> {
    pub ir: &'a UnifiedIr,
    pub snap_id: &'a str,
    pub ch: &'a IrChange,
    pub bindings: &'a BTreeMap<String, (String, String)>,
    pub overlay: &'a SnapshotOverlay,
    pub when_active_tuples: Option<&'a [BTreeMap<String, IrValue>]>,
    pub extra_scalar_env: &'a BTreeMap<String, IrValue>,
    pub control: Option<&'a Control>,
}

pub fn collect_change_slot_info(
    ir: &UnifiedIr,
    snap_id: &str,
    ch: &IrChange,
    targets: &[String],
    bindings: &BTreeMap<String, (String, String)>,
    allow_finite_enum: bool,
    control: Option<&Control>,
) -> EvalResult<ChangeSlotInfoOutcome> {
    let snap = &ir.object_model.snapshots[snap_id];
    for (pname, (bsnap, bsubj)) in bindings {
        if let Some((_, pty)) = ch.params.iter().find(|(n, _)| n == pname)
            && let Some(expected_tq) = type_qname(pty)
        {
            if bsnap != snap_id {
                return Err(EvalError::usage(format!(
                    "`--bind {pname}=@{bsnap}/{bsubj}` does not match snapshot `{snap_id}`"
                )));
            }
            let subj = snap.subjects.get(bsubj).ok_or_else(|| {
                EvalError::usage(format!("unknown bound subject `{bsubj}` in `{snap_id}`"))
            })?;
            if subj.type_qname != expected_tq {
                return Err(EvalError::usage(format!(
                    "`--bind {pname}=@{bsnap}/{bsubj}` has type `{}`, expected `{expected_tq}`",
                    subj.type_qname
                )));
            }
        }
    }

    let (when_active_tuples, when_missing) =
        evaluate_change_when(ir, snap_id, ch, bindings, control)?;
    if !when_missing.is_empty() {
        return Ok(ChangeSlotInfoOutcome::Undetermined {
            code: UndeterminedCode::UnobservedDependency,
            detail: format!(
                "change `{}` `when` guard depends on unobserved slot(s)",
                ch.qname
            ),
            missing_slots: when_missing,
        });
    }
    if let Some(active) = &when_active_tuples
        && active.is_empty()
    {
        return Ok(ChangeSlotInfoOutcome::Undetermined {
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            detail: format!(
                "change `{}` `when` guard does not hold for any subject tuple in `{snap_id}`",
                ch.qname
            ),
            missing_slots: BTreeSet::new(),
        });
    }

    let effective_targets = collect_effective_targets(ir, ch, targets)?;
    let fixed_slots = collect_fixed_slots(snap, ch);
    let mut allow_domains = BTreeMap::new();
    if allow_finite_enum {
        let default_cost = ch
            .default_cost
            .clone()
            .unwrap_or_else(|| IrRat::from_int(1.into()));
        match collect_finite_allow_slots(AllowSlotsArgs {
            ir,
            snap_id,
            ch,
            fixed_slots: &fixed_slots,
            active_when_tuples: when_active_tuples.as_deref(),
            scalar_env: None,
            bindings,
            default_cost: &default_cost,
            control,
        })? {
            AllowSlotsResult::Ready(slots) => {
                for slot in slots {
                    allow_domains.insert(
                        (slot.subject_id, slot.field_name),
                        slot.choices.into_iter().map(|(v, _)| v).collect(),
                    );
                }
            }
            AllowSlotsResult::Undetermined {
                code,
                limit_info: _,
                detail,
                missing_slots,
            } => {
                return Ok(ChangeSlotInfoOutcome::Undetermined {
                    code,
                    detail,
                    missing_slots,
                });
            }
        }
    }

    Ok(ChangeSlotInfoOutcome::Ready(Box::new(
        FiniteChangeSlotInfo {
            fixed_slots,
            effective_targets,
            allow_domains,
            when_active_tuples,
        },
    )))
}

pub fn check_fixed_views_and_goals_on_overlay(
    args: OverlayGoalCheckArgs<'_>,
) -> EvalResult<FiniteOverlayCheckOutcome> {
    check_fixed_views_and_goals_inner(args, false)
}

/// 明示的な `--bind` を `fixed` 宣言のエンティティ引数にも適用してオーバーレイ上の固定ビュー・目標式を検査する。
pub fn check_fixed_views_and_goals_with_bound_views(
    args: OverlayGoalCheckArgs<'_>,
) -> EvalResult<FiniteOverlayCheckOutcome> {
    check_fixed_views_and_goals_inner(args, true)
}

fn check_fixed_views_and_goals_inner(
    args: OverlayGoalCheckArgs<'_>,
    filter_fixed_view_params: bool,
) -> EvalResult<FiniteOverlayCheckOutcome> {
    let OverlayGoalCheckArgs {
        ir,
        snap_id,
        ch,
        bindings,
        overlay,
        when_active_tuples,
        extra_scalar_env,
        control,
    } = args;
    let view_bindings = filter_fixed_view_params.then_some(bindings);
    let (fixed_views, view_missing) =
        collect_fixed_views_with_bindings(ir, snap_id, ch, view_bindings, control)?;
    if !view_missing.is_empty() {
        return Ok(FiniteOverlayCheckOutcome::Undetermined {
            code: UndeterminedCode::UnobservedDependency,
            detail: format!(
                "change `{}` fixed view depends on unobserved slot(s)",
                ch.qname
            ),
            missing_slots: view_missing,
        });
    }

    let mut failed_views = Vec::new();
    let mut unknown = BTreeSet::new();
    for fv in &fixed_views {
        match check_fixed_views_preserved(
            ir,
            snap_id,
            std::slice::from_ref(fv),
            Some(overlay),
            control,
        )? {
            GoalCheck::True => {}
            GoalCheck::False => failed_views.push(fv.view.qname.clone()),
            GoalCheck::Unknown(ms) => unknown.extend(ms),
        }
    }

    let mut failed_goals = Vec::new();
    if !ch.goal_exprs.is_empty() {
        let snap = &ir.object_model.snapshots[snap_id];
        let ctx = EvalCtx {
            ir,
            snapshot_id: snap_id,
            overlay: None,
            post_overlay: Some(overlay),
            module_name: &ch.module,
            using_schemas: &snap.using_schemas,
            control,
            excluded_subjects: None,
        };
        if let Some(active) = when_active_tuples {
            for g in &ch.goal_exprs {
                let mut refuted = false;
                for tup in active {
                    if let Some(ctl) = control {
                        ctl.checkpoint(Checkpoint::FiniteIteration)
                            .map_err(|s| EvalError::interrupted(s, "goal check cancelled"))?;
                    }
                    let mut env: BTreeMap<String, EvalVal> = tup
                        .iter()
                        .map(|(k, v)| (k.clone(), EvalVal::Known(v.clone())))
                        .collect();
                    for (k, v) in extra_scalar_env {
                        env.insert(k.clone(), EvalVal::Known(v.clone()));
                    }
                    let mut trace = EvalTrace::default();
                    match eval_expr(&ctx, g, &env, &mut trace, 0)? {
                        EvalVal::Known(IrValue::Bool(true)) => {}
                        EvalVal::Known(IrValue::Bool(false)) => {
                            failed_goals.push(format_typed_expr(g));
                            refuted = true;
                            break;
                        }
                        EvalVal::Unknown { missing_slots } => unknown.extend(missing_slots),
                        _ => {
                            return Err(EvalError::invalid(
                                "`goal` expression must evaluate to Bool",
                            ));
                        }
                    }
                }
                let _ = refuted;
            }
        } else {
            let domains =
                collect_change_entity_domains(ir, snap_id, ch, bindings, control, "why-not goal")?;
            for g in &ch.goal_exprs {
                let mut env: BTreeMap<String, EvalVal> = extra_scalar_env
                    .iter()
                    .map(|(k, v)| (k.clone(), EvalVal::Known(v.clone())))
                    .collect();
                match check_goal_tuples(
                    &ctx,
                    &domains,
                    0,
                    std::slice::from_ref(g),
                    &mut env,
                    control,
                )? {
                    GoalCheck::True => {}
                    GoalCheck::False => failed_goals.push(format_typed_expr(g)),
                    GoalCheck::Unknown(ms) => unknown.extend(ms),
                }
            }
        }
    }

    if failed_views.is_empty() && failed_goals.is_empty() && !unknown.is_empty() {
        return Ok(FiniteOverlayCheckOutcome::Undetermined {
            code: UndeterminedCode::UnobservedDependency,
            detail: format!(
                "change `{}` fix/goal check depends on unobserved slot(s)",
                ch.qname
            ),
            missing_slots: unknown,
        });
    }

    Ok(FiniteOverlayCheckOutcome::Ready {
        failed_views,
        failed_goals,
    })
}

pub fn collect_effective_targets(
    ir: &UnifiedIr,
    ch: &IrChange,
    explicit: &[String],
) -> EvalResult<Vec<String>> {
    let mut fixed_invs = Vec::new();
    for decl in &ch.fixed_decls {
        if let Ok(inv) = resolve_invariant(ir, decl) {
            fixed_invs.push(inv.qname.clone());
        }
    }
    if fixed_invs.is_empty() {
        return Ok(explicit.to_vec());
    }
    let mut set: BTreeSet<String> = if explicit.is_empty() {
        ir.constraint_system
            .invariants
            .values()
            .filter(|i| i.role == InvariantRole::Required)
            .map(|i| i.qname.clone())
            .collect()
    } else {
        explicit
            .iter()
            .map(|t| resolve_invariant(ir, t).map(|i| i.qname.clone()))
            .collect::<EvalResult<BTreeSet<_>>>()?
    };
    set.extend(fixed_invs);
    Ok(set.into_iter().collect())
}

pub(crate) fn collect_fixed_views<'a>(
    ir: &'a UnifiedIr,
    snap_id: &str,
    ch: &IrChange,
    control: Option<&Control>,
) -> EvalResult<(Vec<FixedViewBaseline<'a>>, BTreeSet<SlotKey>)> {
    collect_fixed_views_with_bindings(ir, snap_id, ch, None, control)
}

pub(crate) fn collect_fixed_views_with_bindings<'a>(
    ir: &'a UnifiedIr,
    snap_id: &str,
    ch: &IrChange,
    bindings: Option<&BTreeMap<String, (String, String)>>,
    control: Option<&Control>,
) -> EvalResult<(Vec<FixedViewBaseline<'a>>, BTreeSet<SlotKey>)> {
    let snap = &ir.object_model.snapshots[snap_id];
    let ctx = EvalCtx {
        ir,
        snapshot_id: snap_id,
        overlay: None,
        post_overlay: None,
        module_name: &ch.module,
        using_schemas: &snap.using_schemas,
        control,
        excluded_subjects: None,
    };
    let mut out = Vec::new();
    let mut missing = BTreeSet::new();
    for decl in &ch.fixed_decls {
        let Ok(view) = resolve_view_decl(ir, decl) else {
            continue;
        };
        let mut param_domains = Vec::with_capacity(view.params.len());
        let mut total = 1usize;
        let max_pts = ir.limits.max_enum_points;
        for (pname, pty) in &view.params {
            let vals = resolve_bound_subject_or_domain(ir, snap_id, pname, pty, bindings, control)?;
            total = total.saturating_mul(vals.len());
            if total > max_pts {
                return Err(EvalError::resource_limit(
                    archsig_ir::ResourceLimitInfo::new(
                        "max_enum_points",
                        max_pts as u64,
                        total as u64,
                    ),
                    format!(
                        "fixed view `{}` tuple enumeration {total} exceeds max_enum_points={max_pts}",
                        view.qname
                    ),
                ));
            }
            param_domains.push(vals);
        }
        let mut vacc = ViewTupleAcc {
            ctx: &ctx,
            view,
            domains: &param_domains,
            tuples: Vec::new(),
            missing: &mut missing,
        };
        let mut cur = Vec::with_capacity(view.params.len());
        eval_view_tuples(&mut vacc, 0, &mut cur)?;
        out.push(FixedViewBaseline {
            view,
            tuples: vacc.tuples,
        });
    }
    Ok((out, missing))
}

struct ViewTupleAcc<'a> {
    ctx: &'a EvalCtx<'a>,
    view: &'a IrView,
    domains: &'a [Vec<IrValue>],
    tuples: Vec<(Vec<IrValue>, IrValue)>,
    missing: &'a mut BTreeSet<SlotKey>,
}

fn eval_view_tuples(
    acc: &mut ViewTupleAcc<'_>,
    idx: usize,
    cur: &mut Vec<IrValue>,
) -> EvalResult<()> {
    if idx == acc.domains.len() {
        if let Some(ctl) = acc.ctx.control {
            ctl.checkpoint(Checkpoint::FiniteIteration)
                .map_err(|s| EvalError::interrupted(s, "fixed view evaluation cancelled"))?;
        }
        let args: Vec<EvalVal> = cur.iter().cloned().map(EvalVal::Known).collect();
        let mut trace = EvalTrace::default();
        match eval_view_call(acc.ctx, acc.view, &args, &mut trace, 0)? {
            EvalVal::Known(v) => {
                let norm = normalize_value_for_type(&v, &acc.view.ret_ty);
                acc.tuples.push((cur.clone(), norm));
            }
            EvalVal::LitInt(n) => {
                let norm = normalize_value_for_type(&IrValue::Int(n), &acc.view.ret_ty);
                acc.tuples.push((cur.clone(), norm));
            }
            EvalVal::Unknown { missing_slots } => {
                acc.missing.extend(missing_slots);
            }
        }
        return Ok(());
    }
    for v in &acc.domains[idx] {
        cur.push(v.clone());
        eval_view_tuples(acc, idx + 1, cur)?;
        cur.pop();
    }
    Ok(())
}

pub(crate) fn check_fixed_views_preserved(
    ir: &UnifiedIr,
    snap_id: &str,
    fixed_views: &[FixedViewBaseline<'_>],
    overlay: Option<&SnapshotOverlay>,
    control: Option<&Control>,
) -> EvalResult<GoalCheck> {
    if fixed_views.is_empty() {
        return Ok(GoalCheck::True);
    }
    let snap = &ir.object_model.snapshots[snap_id];
    let mut unknown = BTreeSet::new();
    for fv in fixed_views {
        let ctx = EvalCtx {
            ir,
            snapshot_id: snap_id,
            overlay,
            post_overlay: None,
            module_name: &fv.view.module,
            using_schemas: &snap.using_schemas,
            control,
            excluded_subjects: None,
        };
        for (arg_vals, base_val) in &fv.tuples {
            let args: Vec<EvalVal> = arg_vals.iter().cloned().map(EvalVal::Known).collect();
            let mut trace = EvalTrace::default();
            match eval_view_call(&ctx, fv.view, &args, &mut trace, 0)? {
                EvalVal::Known(v) => {
                    let norm = normalize_value_for_type(&v, &fv.view.ret_ty);
                    if !values_equal(&norm, base_val) {
                        return Ok(GoalCheck::False);
                    }
                }
                EvalVal::LitInt(n) => {
                    let norm = normalize_value_for_type(&IrValue::Int(n), &fv.view.ret_ty);
                    if !values_equal(&norm, base_val) {
                        return Ok(GoalCheck::False);
                    }
                }
                EvalVal::Unknown { missing_slots } => {
                    unknown.extend(missing_slots);
                }
            }
        }
    }
    if unknown.is_empty() {
        Ok(GoalCheck::True)
    } else {
        Ok(GoalCheck::Unknown(unknown))
    }
}

pub(crate) fn collect_finite_scalar_envs(
    ir: &UnifiedIr,
    snap_id: &str,
    ch: &IrChange,
    control: Option<&Control>,
) -> EvalResult<Vec<BTreeMap<String, IrValue>>> {
    let mut scalar_domains: Vec<(String, Vec<IrValue>)> = Vec::new();
    let max_pts = ir.limits.max_enum_points;
    let mut total = 1usize;
    for (pname, pty) in &ch.params {
        if type_qname(pty).is_some() {
            continue;
        }
        let vals = enumerate_domain_values(ir, snap_id, pty, control)?;
        total = total.saturating_mul(vals.len());
        if total > max_pts {
            return Err(EvalError::resource_limit(
                archsig_ir::ResourceLimitInfo::new("max_enum_points", max_pts as u64, total as u64),
                format!(
                    "change `{}` parameter enumeration {total} exceeds max_enum_points={max_pts}",
                    ch.qname
                ),
            ));
        }
        scalar_domains.push((pname.clone(), vals));
    }
    let mut out = vec![BTreeMap::new()];
    for (pname, vals) in scalar_domains {
        let mut next = Vec::with_capacity(out.len().saturating_mul(vals.len()));
        for base in &out {
            for v in &vals {
                let mut m = base.clone();
                m.insert(pname.clone(), v.clone());
                next.push(m);
            }
        }
        out = next;
    }
    Ok(out)
}
