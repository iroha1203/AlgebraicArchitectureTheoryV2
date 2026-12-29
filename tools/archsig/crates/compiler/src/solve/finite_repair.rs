//! 有限修復核（部品表現＋`scopes`・費用計算・独立再評価検算）。

use crate::solve::finite_repair_helpers::{
    FixedViewBaseline, check_fixed_views_preserved, collect_effective_targets_in_module,
    collect_finite_entity_tuples, collect_finite_scalar_envs, collect_fixed_views,
    evaluate_change_when_with_scalar, overlay_with_base,
};
use archsig_common::control::{Checkpoint, Control};
use archsig_eval::{
    EvalCtx, EvalError, EvalResult, EvalTrace, EvalVal, InvariantStatus, SlotKey,
    VerifyEvalOptions, eval_expr, evaluate_invariants, format_ir_value, normalize_value_for_type,
    resolve_target_snapshot, values_equal,
};
use archsig_ir::{
    FieldState, IrChange, IrChangeClause, IrRat, IrValue, SnapshotOverlay, UndeterminedCode,
    UnifiedIr,
};
use num_bigint::BigInt;
use std::collections::{BTreeMap, BTreeSet};

/// 有限修復の個別解候補。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FiniteRepairSolution {
    pub snapshot_id: String,
    pub assignments: BTreeMap<(String, String), IrValue>,
    pub changed_scope: BTreeSet<(String, String)>,
    pub total_cost: IrRat,
    pub reevaluation_verified: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FiniteRepairStatus {
    Established {
        solutions: Vec<FiniteRepairSolution>,
        minimal_scopes: Vec<BTreeSet<(String, String)>>,
        unique: bool,
    },
    Refuted {
        detail: String,
    },
    Undetermined {
        code: UndeterminedCode,
        limit_info: Option<archsig_ir::ResourceLimitInfo>,
        detail: String,
        missing_slots: BTreeSet<SlotKey>,
    },
}

pub(crate) type RepairUndet = (
    UndeterminedCode,
    Option<archsig_ir::ResourceLimitInfo>,
    String,
    BTreeSet<SlotKey>,
);

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FiniteRepairOutcome {
    pub change_qname: String,
    pub snapshot_id: String,
    pub status: FiniteRepairStatus,
}

/// 対象 `change` を完全修飾または短縮名から解決する。
pub fn resolve_change_decl<'a>(ir: &'a UnifiedIr, target: &str) -> EvalResult<&'a IrChange> {
    archsig_ir::resolve_named_decl_fmt(
        &ir.change_model.changes,
        target,
        "change",
        "change",
        Some("use `Module.name`"),
    )
    .map(|(_, ch)| ch)
    .map_err(|e| EvalError::usage(e.message))
}

/// 有限修復探索オプション。
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FiniteRepairOptions<'a> {
    pub max_candidates: Option<usize>,
    pub base_overlay: Option<&'a SnapshotOverlay>,
    pub law_module: Option<&'a str>,
    /// `true` のときは解集合の完全列挙を要求し、上限超過や一部 `Undetermined` があれば暗黙打ち切りせず `Undetermined` を返す。
    pub require_complete: bool,
}

/// 変更可能スロット定義。
pub(crate) struct AllowedSlotChoice {
    pub(crate) subject_id: String,
    pub(crate) field_name: String,
    pub(crate) choices: Vec<(IrValue, IrRat)>,
    pub(crate) baseline: Option<IrValue>,
}

#[cfg(test)]
pub(crate) fn solve_finite_repair(
    ir: &UnifiedIr,
    change_target: &str,
    snapshot_opt: Option<&str>,
    targets: &[String],
    control: Option<&Control>,
) -> EvalResult<FiniteRepairOutcome> {
    solve_finite_repair_with_options(
        ir,
        change_target,
        snapshot_opt,
        targets,
        &BTreeMap::new(),
        FiniteRepairOptions::default(),
        control,
    )
}

/// 候補上限等の探索オプション付きで有限修復を計算する。
pub fn solve_finite_repair_with_options(
    ir: &UnifiedIr,
    change_target: &str,
    snapshot_opt: Option<&str>,
    targets: &[String],
    bindings: &BTreeMap<String, (String, String)>,
    options: FiniteRepairOptions<'_>,
    control: Option<&Control>,
) -> EvalResult<FiniteRepairOutcome> {
    let snap_id = resolve_target_snapshot(ir, snapshot_opt)?;
    let ch = resolve_change_decl(ir, change_target)?;
    let snap = &ir.object_model.snapshots[&snap_id];

    for (pname, (bsnap, bsubj)) in bindings {
        if let Some((_, pty)) = ch.params.iter().find(|(n, _)| n == pname)
            && let Some(expected_tq) = pty.target_qname()
        {
            if bsnap != &snap_id {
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

    if !ch.invertible_exprs.is_empty() {
        return Ok(FiniteRepairOutcome {
            change_qname: ch.qname.clone(),
            snapshot_id: snap_id,
            status: FiniteRepairStatus::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                limit_info: None,
                detail: format!(
                    "change `{}` contains `invertible` ring-unit clauses; algebraic backend required",
                    ch.qname
                ),
                missing_slots: BTreeSet::new(),
            },
        });
    }

    let effective_targets =
        collect_effective_targets_in_module(ir, ch, targets, options.law_module)?;
    let skip_invariants = options.law_module.is_some() && effective_targets.is_empty();
    let (fixed_views, view_missing) =
        collect_fixed_views(ir, &snap_id, ch, options.base_overlay, control)?;
    if !view_missing.is_empty() {
        return Ok(FiniteRepairOutcome {
            change_qname: ch.qname.clone(),
            snapshot_id: snap_id,
            status: FiniteRepairStatus::Undetermined {
                code: UndeterminedCode::UnobservedDependency,
                limit_info: None,
                detail: format!(
                    "change `{}` fixed view depends on unobserved slot(s)",
                    ch.qname
                ),
                missing_slots: view_missing,
            },
        });
    }

    let fixed_slots = collect_fixed_slots(snap, ch);
    let default_cost = ch
        .default_cost
        .clone()
        .unwrap_or_else(|| IrRat::from_int(1.into()));

    let has_scalar_params = ch
        .params
        .iter()
        .any(|(_, pty)| pty.target_qname().is_none());
    let scalar_envs = if has_scalar_params {
        collect_finite_scalar_envs(ir, &snap_id, ch, control)?
    } else {
        vec![BTreeMap::new()]
    };
    if scalar_envs.is_empty() {
        return Ok(FiniteRepairOutcome {
            change_qname: ch.qname.clone(),
            snapshot_id: snap_id,
            status: FiniteRepairStatus::Refuted {
                detail: format!("change `{}` has empty finite parameter domain", ch.qname),
            },
        });
    }

    let max_pts = ir.limits.max_enum_points;
    let mut all_solutions: Vec<FiniteRepairSolution> = Vec::new();
    let mut first_undet: Option<RepairUndet> = None;
    let mut any_when_active = false;
    let mut any_allow_slots = false;

    for senv in &scalar_envs {
        let senv_opt = if has_scalar_params { Some(senv) } else { None };
        let (when_active_tuples, when_missing) = evaluate_change_when_with_scalar(
            ir,
            &snap_id,
            ch,
            bindings,
            senv,
            options.base_overlay,
            control,
        )?;
        if !when_missing.is_empty() {
            if first_undet.is_none() {
                first_undet = Some((
                    UndeterminedCode::UnobservedDependency,
                    None,
                    format!(
                        "change `{}` `when` guard depends on unobserved slot(s)",
                        ch.qname
                    ),
                    when_missing,
                ));
            }
            continue;
        }
        if let Some(active) = &when_active_tuples
            && active.is_empty()
        {
            continue;
        }
        any_when_active = true;

        let slots = match collect_finite_allow_slots(AllowSlotsArgs {
            ir,
            snap_id: &snap_id,
            ch,
            fixed_slots: &fixed_slots,
            active_when_tuples: when_active_tuples.as_deref(),
            scalar_env: senv_opt,
            bindings,
            base_overlay: options.base_overlay,
            default_cost: &default_cost,
            control,
        })? {
            AllowSlotsResult::Ready(s) => s,
            AllowSlotsResult::Undetermined {
                code,
                limit_info,
                detail,
                missing_slots,
            } => {
                if first_undet.is_none() {
                    first_undet = Some((code, limit_info, detail, missing_slots));
                }
                continue;
            }
        };
        if slots.is_empty() {
            continue;
        }
        any_allow_slots = true;

        let total_cartesian = slots
            .iter()
            .try_fold(1usize, |acc, s| acc.checked_mul(s.choices.len()))
            .unwrap_or(usize::MAX);
        if total_cartesian > max_pts {
            if options.require_complete {
                return Ok(FiniteRepairOutcome {
                    change_qname: ch.qname.clone(),
                    snapshot_id: snap_id.clone(),
                    status: FiniteRepairStatus::Undetermined {
                        code: UndeterminedCode::ResourceLimitExceeded,
                        limit_info: Some(archsig_ir::ResourceLimitInfo::new(
                            "max_enum_points",
                            max_pts as u64,
                            total_cartesian as u64,
                        )),
                        detail: format!(
                            "complete finite repair enumeration for `{}` requires {total_cartesian} point(s) exceeding max_enum_points={max_pts}",
                            ch.qname
                        ),
                        missing_slots: BTreeSet::new(),
                    },
                });
            }
            let dec = crate::solve::finite_repair_decomp::solve_decomposed_finite_repair(
                crate::solve::finite_repair_decomp::DecomposedRepairArgs {
                    ir,
                    snap_id: &snap_id,
                    ch,
                    effective_targets: &effective_targets,
                    skip_invariants,
                    bindings,
                    base_overlay: options.base_overlay,
                    when_active_tuples: when_active_tuples.as_deref(),
                    scalar_env: senv_opt,
                    fixed_views: &fixed_views,
                    slots: &slots,
                    max_pts,
                    max_candidates: options.max_candidates,
                    control,
                },
            )?;
            match dec.status {
                FiniteRepairStatus::Established { solutions, .. } => {
                    all_solutions.extend(solutions);
                }
                FiniteRepairStatus::Undetermined {
                    code,
                    limit_info,
                    detail,
                    missing_slots,
                } => {
                    if first_undet.is_none() {
                        first_undet = Some((code, limit_info, detail, missing_slots));
                    }
                }
                FiniteRepairStatus::Refuted { .. } => {}
            }
            continue;
        }

        let mut rctx = RepairSearchCtx {
            ir,
            snap_id: &snap_id,
            ch,
            targets: &effective_targets,
            skip_invariants,
            bindings,
            base_overlay: options.base_overlay,
            when_active_tuples: when_active_tuples.as_deref(),
            scalar_env: senv_opt,
            fixed_views: &fixed_views,
            slots: &slots,
            max_pts,
            control,
            visited_count: 0,
            valid_solutions: Vec::new(),
            saw_undetermined: None,
        };
        let mut current: BTreeMap<(String, String), (IrValue, IrRat, bool)> = BTreeMap::new();
        enumerate_repairs(&mut rctx, 0, &mut current)?;
        all_solutions.extend(rctx.valid_solutions);
        if first_undet.is_none()
            && let Some(u) = rctx.saw_undetermined
        {
            first_undet = Some(u);
        }
    }

    if options.require_complete
        && let Some((code, limit_info, detail, missing_slots)) = first_undet
    {
        return Ok(FiniteRepairOutcome {
            change_qname: ch.qname.clone(),
            snapshot_id: snap_id.clone(),
            status: FiniteRepairStatus::Undetermined {
                code,
                limit_info,
                detail,
                missing_slots,
            },
        });
    }

    if all_solutions.is_empty() {
        if let Some((code, limit_info, detail, missing_slots)) = first_undet {
            return Ok(FiniteRepairOutcome {
                change_qname: ch.qname.clone(),
                snapshot_id: snap_id.clone(),
                status: FiniteRepairStatus::Undetermined {
                    code,
                    limit_info,
                    detail,
                    missing_slots,
                },
            });
        }
        if !any_when_active {
            return Ok(FiniteRepairOutcome {
                change_qname: ch.qname.clone(),
                snapshot_id: snap_id.clone(),
                status: FiniteRepairStatus::Undetermined {
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    limit_info: None,
                    detail: format!(
                        "change `{}` `when` guard does not hold for any subject tuple in `{snap_id}`",
                        ch.qname
                    ),
                    missing_slots: BTreeSet::new(),
                },
            });
        }
        if !any_allow_slots {
            return Ok(FiniteRepairOutcome {
                change_qname: ch.qname.clone(),
                snapshot_id: snap_id.clone(),
                status: FiniteRepairStatus::Undetermined {
                    code: UndeterminedCode::FiniteEnumerationOutOfScope,
                    limit_info: None,
                    detail: format!("change `{}` exposes no finite mutable slots", ch.qname),
                    missing_slots: BTreeSet::new(),
                },
            });
        }
        return Ok(FiniteRepairOutcome {
            change_qname: ch.qname.clone(),
            snapshot_id: snap_id,
            status: FiniteRepairStatus::Refuted {
                detail: format!("no finite repair satisfies targets for `{}`", ch.qname),
            },
        });
    }

    all_solutions.sort_by(|a, b| {
        a.total_cost
            .cmp_math(&b.total_cost)
            .then_with(|| a.changed_scope.len().cmp(&b.changed_scope.len()))
            .then_with(|| a.assignments.cmp(&b.assignments))
    });
    let mut valid_solutions: Vec<FiniteRepairSolution> = Vec::with_capacity(all_solutions.len());
    for sol in all_solutions {
        if !valid_solutions
            .iter()
            .any(|prev| prev.assignments == sol.assignments)
        {
            valid_solutions.push(sol);
        }
    }
    let mut minimal_scopes = compute_minimal_scopes(&valid_solutions);
    minimal_scopes.sort();
    minimal_scopes.dedup();
    let unique = valid_solutions.len() == 1;

    Ok(FiniteRepairOutcome {
        change_qname: ch.qname.clone(),
        snapshot_id: snap_id,
        status: FiniteRepairStatus::Established {
            solutions: valid_solutions,
            minimal_scopes,
            unique,
        },
    })
}

pub fn collect_fixed_slots(
    snap: &archsig_ir::IrSnapshot,
    ch: &IrChange,
) -> BTreeSet<(String, String)> {
    let mut out = BTreeSet::new();
    for (sid, subj) in &snap.subjects {
        for (tq, fname) in &ch.fixed_fields {
            if &subj.type_qname == tq {
                out.insert((sid.clone(), fname.clone()));
            }
        }
    }
    out
}

pub(crate) struct AllowSlotsArgs<'a> {
    pub(crate) ir: &'a UnifiedIr,
    pub(crate) snap_id: &'a str,
    pub(crate) ch: &'a IrChange,
    pub(crate) fixed_slots: &'a BTreeSet<(String, String)>,
    pub(crate) active_when_tuples: Option<&'a [BTreeMap<String, IrValue>]>,
    pub(crate) scalar_env: Option<&'a BTreeMap<String, IrValue>>,
    pub(crate) bindings: &'a BTreeMap<String, (String, String)>,
    pub(crate) base_overlay: Option<&'a SnapshotOverlay>,
    pub(crate) default_cost: &'a IrRat,
    pub(crate) control: Option<&'a Control>,
}

pub(crate) enum AllowSlotsResult {
    Ready(Vec<AllowedSlotChoice>),
    Undetermined {
        code: UndeterminedCode,
        limit_info: Option<archsig_ir::ResourceLimitInfo>,
        detail: String,
        missing_slots: BTreeSet<SlotKey>,
    },
}

pub(crate) fn collect_finite_allow_slots(args: AllowSlotsArgs<'_>) -> EvalResult<AllowSlotsResult> {
    let AllowSlotsArgs {
        ir,
        snap_id,
        ch,
        fixed_slots,
        active_when_tuples,
        scalar_env,
        bindings,
        base_overlay,
        default_cost,
        control,
    } = args;
    let snap = &ir.object_model.snapshots[snap_id];
    let mut slot_map: BTreeMap<(String, String), AllowedSlotChoice> = BTreeMap::new();
    let owned_scalar_envs;
    let scalar_envs: &[BTreeMap<String, IrValue>] = match scalar_env {
        Some(se) => std::slice::from_ref(se),
        None => {
            owned_scalar_envs = collect_finite_scalar_envs(ir, snap_id, ch, control)?;
            &owned_scalar_envs
        }
    };
    let owned_tuples;
    let entity_tuples: &[BTreeMap<String, IrValue>] = match active_when_tuples {
        Some(t) => t,
        None => {
            owned_tuples = collect_finite_entity_tuples(ir, snap_id, ch, bindings, control)?;
            &owned_tuples
        }
    };

    let ctx = EvalCtx {
        ir,
        snapshot_id: snap_id,
        overlay: base_overlay,
        post_overlay: None,
        control,
        excluded_subjects: None,
    };

    for cl in &ch.clauses {
        let IrChangeClause::Allow {
            target,
            field,
            value,
            cost,
            ..
        } = cl
        else {
            continue;
        };
        let Some((_, param_ty)) = ch.params.iter().find(|(p, _)| p == target) else {
            continue;
        };
        let Some(type_q) = param_ty.target_qname() else {
            continue;
        };
        let allow_cost = cost.clone().unwrap_or_else(|| default_cost.clone());

        for etup in entity_tuples {
            let Some(IrValue::SubjectRef { subject: sid, .. }) = etup.get(target) else {
                continue;
            };
            let Some(subj) = snap.subjects.get(sid) else {
                continue;
            };
            if subj.type_qname != type_q || fixed_slots.contains(&(sid.clone(), field.clone())) {
                continue;
            }
            let baseline = SnapshotOverlay::lookup_field_opt(base_overlay, ir, snap_id, sid, field)
                .known_value()
                .map(|v| {
                    let resolved = v.resolve_self_snap(snap_id);
                    match subj.fields.get(field) {
                        Some(FieldState::Known { ty, .. } | FieldState::Missing { ty }) => {
                            normalize_value_for_type(&resolved, ty)
                        }
                        None => resolved.into_owned(),
                    }
                });
            let key = (sid.clone(), field.clone());
            let mut choices = Vec::new();
            for senv in scalar_envs {
                let mut env = BTreeMap::new();
                for (k, v) in senv {
                    env.insert(k.clone(), EvalVal::Known(v.clone()));
                }
                for (k, v) in etup {
                    env.insert(k.clone(), EvalVal::Known(v.clone()));
                }
                let mut trace = EvalTrace::default();
                match eval_expr(&ctx, value, &env, &mut trace, 0)? {
                    EvalVal::Known(v) => {
                        let norm = match subj.fields.get(field) {
                            Some(FieldState::Known { ty, .. } | FieldState::Missing { ty }) => {
                                normalize_value_for_type(&v, ty)
                            }
                            None => v,
                        };
                        choices.push((norm, allow_cost.clone()));
                    }
                    EvalVal::Unknown { missing_slots } => {
                        return Ok(AllowSlotsResult::Undetermined {
                            code: UndeterminedCode::UnobservedDependency,
                            limit_info: None,
                            detail: format!(
                                "change `{}` allow `{target}.{field}` depends on unobserved slot(s)",
                                ch.qname
                            ),
                            missing_slots,
                        });
                    }
                }
            }
            if !choices.is_empty() {
                let entry = slot_map.entry(key).or_insert_with(|| AllowedSlotChoice {
                    subject_id: sid.clone(),
                    field_name: field.clone(),
                    choices: Vec::new(),
                    baseline: baseline.clone(),
                });
                if let Some(b) = &baseline
                    && !entry.choices.iter().any(|(v, _)| values_equal(v, b))
                {
                    entry.choices.push((b.clone(), IrRat::from_int(0.into())));
                }
                for (cv, cc) in choices {
                    if !entry.choices.iter().any(|(v, _)| values_equal(v, &cv)) {
                        entry.choices.push((cv, cc));
                    }
                }
            }
        }
    }
    Ok(AllowSlotsResult::Ready(slot_map.into_values().collect()))
}

struct RepairSearchCtx<'a> {
    ir: &'a UnifiedIr,
    snap_id: &'a str,
    ch: &'a IrChange,
    targets: &'a [String],
    skip_invariants: bool,
    bindings: &'a BTreeMap<String, (String, String)>,
    base_overlay: Option<&'a SnapshotOverlay>,
    when_active_tuples: Option<&'a [BTreeMap<String, IrValue>]>,
    scalar_env: Option<&'a BTreeMap<String, IrValue>>,
    fixed_views: &'a [FixedViewBaseline<'a>],
    slots: &'a [AllowedSlotChoice],
    max_pts: usize,
    control: Option<&'a Control>,
    visited_count: usize,
    valid_solutions: Vec<FiniteRepairSolution>,
    saw_undetermined: Option<RepairUndet>,
}

fn enumerate_repairs(
    rctx: &mut RepairSearchCtx<'_>,
    idx: usize,
    current: &mut BTreeMap<(String, String), (IrValue, IrRat, bool)>,
) -> EvalResult<()> {
    if let Some(ctl) = rctx.control {
        ctl.checkpoint(Checkpoint::FiniteIteration)
            .map_err(|s| EvalError::interrupted(s, "finite repair enumeration cancelled"))?;
    }
    if idx == rctx.slots.len() {
        rctx.visited_count += 1;
        if rctx.visited_count > rctx.max_pts {
            return Err(EvalError::resource_limit(
                archsig_ir::ResourceLimitInfo::new(
                    "max_enum_points",
                    rctx.max_pts as u64,
                    rctx.visited_count as u64,
                ),
                format!(
                    "finite repair space exceeded max_enum_points={}",
                    rctx.max_pts
                ),
            ));
        }

        let mut overlay = overlay_with_base(rctx.snap_id, rctx.base_overlay);
        let mut assignments = BTreeMap::new();
        let mut changed_scope = BTreeSet::new();
        let mut total_cost = IrRat::from_int(BigInt::from(0));

        for (k, (val, c, is_changed)) in current.iter() {
            overlay.insert_known(k.clone(), val.clone());
            assignments.insert(k.clone(), val.clone());
            if *is_changed {
                changed_scope.insert(k.clone());
                total_cost = total_cost
                    .checked_add(c)
                    .expect("nonzero IrRat denominators");
            }
        }

        let opts = VerifyEvalOptions {
            snapshot: Some(rctx.snap_id.to_owned()),
            targets: rctx.targets.to_vec(),
            bindings: rctx.bindings.clone(),
            overlay: Some(overlay),
            excluded_subjects: None,
        };
        let inv_outcomes = if rctx.skip_invariants {
            Vec::new()
        } else {
            evaluate_invariants(rctx.ir, &opts, rctx.control)?
        };
        if inv_outcomes
            .iter()
            .any(|o| matches!(o.status, InvariantStatus::Refuted { .. }))
        {
            return Ok(());
        }
        if let Some(undet) = inv_outcomes.iter().find_map(|o| match &o.status {
            InvariantStatus::Undetermined {
                code,
                limit_info,
                detail,
                missing_slots,
                ..
            } => Some((
                *code,
                limit_info.clone(),
                detail.clone(),
                missing_slots.clone(),
            )),
            _ => None,
        }) {
            if rctx.saw_undetermined.is_none() {
                rctx.saw_undetermined = Some(undet);
            }
            return Ok(());
        }

        match check_goal_exprs(GoalExprCheckArgs {
            ir: rctx.ir,
            snap_id: rctx.snap_id,
            ch: rctx.ch,
            base_overlay: rctx.base_overlay,
            opts: &opts,
            when_active_tuples: rctx.when_active_tuples,
            scalar_env: rctx.scalar_env,
            control: rctx.control,
        })? {
            GoalCheck::True => {}
            GoalCheck::False => return Ok(()),
            GoalCheck::Unknown(missing) => {
                if rctx.saw_undetermined.is_none() {
                    rctx.saw_undetermined = Some((
                        UndeterminedCode::UnobservedDependency,
                        None,
                        format!(
                            "change `{}` goal expression depends on {} unobserved slot(s)",
                            rctx.ch.qname,
                            missing.len()
                        ),
                        missing,
                    ));
                }
                return Ok(());
            }
        }

        match check_fixed_views_preserved(
            rctx.ir,
            rctx.snap_id,
            rctx.fixed_views,
            opts.overlay.as_ref(),
            rctx.control,
        )? {
            GoalCheck::True => {}
            GoalCheck::False => return Ok(()),
            GoalCheck::Unknown(missing) => {
                if rctx.saw_undetermined.is_none() {
                    rctx.saw_undetermined = Some((
                        UndeterminedCode::UnobservedDependency,
                        None,
                        format!(
                            "change `{}` fixed view preservation depends on {} unobserved slot(s)",
                            rctx.ch.qname,
                            missing.len()
                        ),
                        missing,
                    ));
                }
                return Ok(());
            }
        }

        rctx.valid_solutions.push(FiniteRepairSolution {
            snapshot_id: rctx.snap_id.to_owned(),
            assignments,
            changed_scope,
            total_cost,
            reevaluation_verified: true,
        });
        return Ok(());
    }

    let slot = &rctx.slots[idx];
    for (val, cost) in &slot.choices {
        let is_changed = !slot.baseline.as_ref().is_some_and(|b| values_equal(b, val));
        let eff_cost = if is_changed {
            cost.clone()
        } else {
            IrRat::from_int(0.into())
        };
        current.insert(
            (slot.subject_id.clone(), slot.field_name.clone()),
            (val.clone(), eff_cost, is_changed),
        );
        enumerate_repairs(rctx, idx + 1, current)?;
    }
    current.remove(&(slot.subject_id.clone(), slot.field_name.clone()));
    Ok(())
}

pub(crate) enum GoalCheck {
    True,
    False,
    Unknown(BTreeSet<SlotKey>),
}

pub(crate) struct GoalExprCheckArgs<'a> {
    pub(crate) ir: &'a UnifiedIr,
    pub(crate) snap_id: &'a str,
    pub(crate) ch: &'a IrChange,
    pub(crate) base_overlay: Option<&'a SnapshotOverlay>,
    pub(crate) opts: &'a VerifyEvalOptions,
    pub(crate) when_active_tuples: Option<&'a [BTreeMap<String, IrValue>]>,
    pub(crate) scalar_env: Option<&'a BTreeMap<String, IrValue>>,
    pub(crate) control: Option<&'a Control>,
}

pub(crate) fn check_goal_exprs(args: GoalExprCheckArgs<'_>) -> EvalResult<GoalCheck> {
    let GoalExprCheckArgs {
        ir,
        snap_id,
        ch,
        base_overlay,
        opts,
        when_active_tuples,
        scalar_env,
        control,
    } = args;
    if ch.goal_exprs.is_empty() {
        return Ok(GoalCheck::True);
    }
    let snap = &ir.object_model.snapshots[snap_id];
    let ctx = EvalCtx {
        ir,
        snapshot_id: snap_id,
        overlay: base_overlay,
        post_overlay: opts.overlay.as_ref(),
        control,
        excluded_subjects: None,
    };
    if let Some(active) = when_active_tuples {
        let mut agg_unknown = BTreeSet::new();
        for tup in active {
            if let Some(ctl) = control {
                ctl.checkpoint(Checkpoint::FiniteIteration)
                    .map_err(|s| EvalError::interrupted(s, "goal check cancelled"))?;
            }
            let mut env: BTreeMap<String, EvalVal> = tup
                .iter()
                .map(|(k, v)| (k.clone(), EvalVal::Known(v.clone())))
                .collect();
            if let Some(se) = scalar_env {
                for (k, v) in se {
                    env.insert(k.clone(), EvalVal::Known(v.clone()));
                }
            }
            let mut trace = EvalTrace::default();
            for g in &ch.goal_exprs {
                match eval_expr(&ctx, g, &env, &mut trace, 0)? {
                    EvalVal::Known(IrValue::Bool(true)) => {}
                    EvalVal::Known(IrValue::Bool(false)) => return Ok(GoalCheck::False),
                    EvalVal::Unknown { missing_slots } => {
                        agg_unknown.extend(missing_slots);
                    }
                    _ => {
                        return Err(EvalError::invalid(
                            "`goal` expression must evaluate to Bool",
                        ));
                    }
                }
            }
        }
        return if agg_unknown.is_empty() {
            Ok(GoalCheck::True)
        } else {
            Ok(GoalCheck::Unknown(agg_unknown))
        };
    }
    let mut domains: Vec<(String, Vec<IrValue>)> = Vec::new();
    let max_pts = ir.limits.max_enum_points;
    let mut total_tuples = 1usize;
    for (pname, pty) in &ch.params {
        let Some(tq) = pty.target_qname() else {
            continue;
        };
        let matches: Vec<IrValue> = if let Some((bsnap, bsubj)) = opts.bindings.get(pname) {
            vec![IrValue::SubjectRef {
                snapshot: bsnap.clone(),
                subject: bsubj.clone(),
            }]
        } else {
            snap.subjects
                .iter()
                .filter(|(_, s)| s.type_qname == tq)
                .map(|(sid, _)| IrValue::SubjectRef {
                    snapshot: snap_id.to_owned(),
                    subject: sid.clone(),
                })
                .collect()
        };
        total_tuples = total_tuples.saturating_mul(matches.len());
        if total_tuples > max_pts {
            return Err(EvalError::resource_limit(
                archsig_ir::ResourceLimitInfo::new(
                    "max_enum_points",
                    max_pts as u64,
                    total_tuples as u64,
                ),
                format!(
                    "change `{}` goal enumeration {} exceeds max_enum_points={max_pts}",
                    ch.qname, total_tuples
                ),
            ));
        }
        domains.push((pname.clone(), matches));
    }
    let mut env: BTreeMap<String, EvalVal> = scalar_env
        .map(|se| {
            se.iter()
                .map(|(k, v)| (k.clone(), EvalVal::Known(v.clone())))
                .collect()
        })
        .unwrap_or_default();
    check_goal_tuples(&ctx, &domains, 0, &ch.goal_exprs, &mut env, control)
}

pub(crate) fn check_goal_tuples(
    ctx: &EvalCtx<'_>,
    domains: &[(String, Vec<IrValue>)],
    idx: usize,
    goals: &[archsig_ir::TypedExpr],
    env: &mut BTreeMap<String, EvalVal>,
    control: Option<&Control>,
) -> EvalResult<GoalCheck> {
    if idx == domains.len() {
        if let Some(ctl) = control {
            ctl.checkpoint(Checkpoint::FiniteIteration)
                .map_err(|s| EvalError::interrupted(s, "goal check cancelled"))?;
        }
        let mut trace = EvalTrace::default();
        let mut unknown_slots = BTreeSet::new();
        for g in goals {
            match eval_expr(ctx, g, env, &mut trace, 0)? {
                EvalVal::Known(IrValue::Bool(true)) => {}
                EvalVal::Known(IrValue::Bool(false)) => return Ok(GoalCheck::False),
                EvalVal::Unknown { missing_slots } => {
                    unknown_slots.extend(missing_slots);
                }
                _ => {
                    return Err(EvalError::invalid(
                        "`goal` expression must evaluate to Bool",
                    ));
                }
            }
        }
        return if unknown_slots.is_empty() {
            Ok(GoalCheck::True)
        } else {
            Ok(GoalCheck::Unknown(unknown_slots))
        };
    }
    let (pname, vals) = &domains[idx];
    let mut agg_unknown = BTreeSet::new();
    for val in vals {
        env.insert(pname.clone(), EvalVal::Known(val.clone()));
        match check_goal_tuples(ctx, domains, idx + 1, goals, env, control)? {
            GoalCheck::True => {}
            GoalCheck::False => return Ok(GoalCheck::False),
            GoalCheck::Unknown(ms) => agg_unknown.extend(ms),
        }
    }
    env.remove(pname);
    if agg_unknown.is_empty() {
        Ok(GoalCheck::True)
    } else {
        Ok(GoalCheck::Unknown(agg_unknown))
    }
}

pub(crate) fn compute_minimal_scopes(
    solutions: &[FiniteRepairSolution],
) -> Vec<BTreeSet<(String, String)>> {
    let mut minimal = Vec::new();
    for (i, si) in solutions.iter().enumerate() {
        let strictly_subsumed = solutions.iter().enumerate().any(|(j, sj)| {
            i != j
                && sj.changed_scope.len() < si.changed_scope.len()
                && sj.changed_scope.is_subset(&si.changed_scope)
        });
        if !strictly_subsumed {
            minimal.push(si.changed_scope.clone());
        }
    }
    minimal
}

pub fn format_repair_scope(scope: &BTreeSet<(String, String)>) -> String {
    scope
        .iter()
        .map(|(s, f)| format!("{s}.{f}"))
        .collect::<Vec<_>>()
        .join(", ")
}

pub fn format_repair_assignments(assigns: &BTreeMap<(String, String), IrValue>) -> String {
    assigns
        .iter()
        .map(|((s, f), v)| format!("{s}.{f}={}", format_ir_value(v)))
        .collect::<Vec<_>>()
        .join(", ")
}

#[cfg(test)]
#[path = "finite_repair_tests.rs"]
mod tests;
