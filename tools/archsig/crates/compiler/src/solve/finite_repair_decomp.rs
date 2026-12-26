//! 大規模有限修復向けの連結成分分解・健全部枝刈り・best-first 合成・独立全体再評価。

use crate::solve::finite_repair::{
    AllowedSlotChoice, FiniteRepairOutcome, FiniteRepairSolution, FiniteRepairStatus, GoalCheck,
    GoalExprCheckArgs, check_goal_exprs, compute_minimal_scopes,
};
use crate::solve::finite_repair_decomp_graph::{build_slot_components, invariant_support_types};
use crate::solve::finite_repair_helpers::{
    FixedViewBaseline, check_fixed_views_preserved, overlay_with_base,
};
use archsig_common::control::{Checkpoint, Control};
use archsig_eval::{
    EvalError, EvalResult, InvariantStatus, SlotKey, VerifyEvalOptions, evaluate_invariants,
    resolve_invariant, values_equal,
};
use archsig_ir::{
    InvariantRole, IrChange, IrInvariant, IrRat, IrSnapshot, IrValue, SnapshotOverlay,
    UndeterminedCode, UnifiedIr,
};
use num_bigint::BigInt;
use std::cmp::{Ordering, Reverse};
use std::collections::{BTreeMap, BTreeSet, BinaryHeap};

pub(crate) struct DecomposedRepairArgs<'a> {
    pub ir: &'a UnifiedIr,
    pub snap_id: &'a str,
    pub ch: &'a IrChange,
    pub effective_targets: &'a [String],
    pub skip_invariants: bool,
    pub bindings: &'a BTreeMap<String, (String, String)>,
    pub base_overlay: Option<&'a SnapshotOverlay>,
    pub when_active_tuples: Option<&'a [BTreeMap<String, IrValue>]>,
    pub scalar_env: Option<&'a BTreeMap<String, IrValue>>,
    pub fixed_views: &'a [FixedViewBaseline<'a>],
    pub slots: &'a [AllowedSlotChoice],
    pub max_pts: usize,
    pub max_candidates: Option<usize>,
    pub control: Option<&'a Control>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct ComponentSolution {
    cost: IrRat,
    changed_count: usize,
    assignments: BTreeMap<(String, String), (IrValue, IrRat, bool)>,
}

impl PartialOrd for ComponentSolution {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for ComponentSolution {
    fn cmp(&self, other: &Self) -> Ordering {
        self.cost
            .cmp_math(&other.cost)
            .then_with(|| self.changed_count.cmp(&other.changed_count))
            .then_with(|| self.assignments.cmp(&other.assignments))
    }
}

type UndeterminedInfo = (
    UndeterminedCode,
    Option<archsig_ir::ResourceLimitInfo>,
    String,
    BTreeSet<SlotKey>,
);

struct CompEvalTarget<'a> {
    args: &'a DecomposedRepairArgs<'a>,
    snap: &'a IrSnapshot,
    invs: &'a [&'a IrInvariant],
    inv_all_types: &'a [BTreeSet<String>],
    comp_subjects: &'a BTreeSet<String>,
    comp_types: &'a BTreeSet<String>,
    check_global_goals: bool,
}

fn evaluate_component_candidate(
    ct: &CompEvalTarget<'_>,
    overlay: Option<&SnapshotOverlay>,
) -> EvalResult<Result<(), Option<UndeterminedInfo>>> {
    let args = ct.args;
    let snap = ct.snap;
    let comp_subjects = ct.comp_subjects;
    for (inv_idx, &inv) in ct.invs.iter().enumerate() {
        if !inv.scalar_params.is_empty() {
            return Ok(Err(Some((
                UndeterminedCode::FiniteEnumerationOutOfScope,
                None,
                format!(
                    "invariant `{}` requires symbolic scalar parameter",
                    inv.qname
                ),
                BTreeSet::new(),
            ))));
        }
        if inv.entity_params.len() == 1 {
            let (pname, pty) = &inv.entity_params[0];
            let Some(tq) = pty.target_qname() else {
                continue;
            };
            let roots: Vec<String> = if let Some((bsnap, bsubj)) = args.bindings.get(pname) {
                if bsnap == args.snap_id && comp_subjects.contains(bsubj) {
                    vec![bsubj.clone()]
                } else {
                    Vec::new()
                }
            } else {
                snap.subjects_by_type
                    .get(tq)
                    .map(|ids| {
                        ids.iter()
                            .filter(|id| comp_subjects.contains(*id))
                            .cloned()
                            .collect()
                    })
                    .unwrap_or_default()
            };
            for rid in roots {
                let mut sub_binds = args.bindings.clone();
                sub_binds.insert((*pname).clone(), (args.snap_id.to_owned(), rid));
                let opts = VerifyEvalOptions {
                    snapshot: Some(args.snap_id.to_owned()),
                    targets: vec![inv.qname.clone()],
                    bindings: sub_binds,
                    overlay: overlay.cloned(),
                    excluded_subjects: None,
                };
                let outs = evaluate_invariants(args.ir, &opts, args.control)?;
                if let Some(first) = outs.first() {
                    match &first.status {
                        InvariantStatus::Established { .. } => {}
                        InvariantStatus::Refuted { .. } => return Ok(Err(None)),
                        InvariantStatus::Undetermined {
                            code,
                            limit_info,
                            detail,
                            missing_slots,
                            ..
                        } => {
                            return Ok(Err(Some((
                                *code,
                                limit_info.clone(),
                                detail.clone(),
                                missing_slots.clone(),
                            ))));
                        }
                    }
                }
            }
        } else {
            let inv_types = &ct.inv_all_types[inv_idx];
            if !inv_types.is_empty() && inv_types.is_disjoint(ct.comp_types) {
                continue;
            }
            let opts = VerifyEvalOptions {
                snapshot: Some(args.snap_id.to_owned()),
                targets: vec![inv.qname.clone()],
                bindings: args.bindings.clone(),
                overlay: overlay.cloned(),
                excluded_subjects: None,
            };
            let outs = evaluate_invariants(args.ir, &opts, args.control)?;
            if let Some(first) = outs.first() {
                match &first.status {
                    InvariantStatus::Established { .. } => {}
                    InvariantStatus::Refuted { .. } => return Ok(Err(None)),
                    InvariantStatus::Undetermined {
                        code,
                        limit_info,
                        detail,
                        missing_slots,
                        ..
                    } => {
                        return Ok(Err(Some((
                            *code,
                            limit_info.clone(),
                            detail.clone(),
                            missing_slots.clone(),
                        ))));
                    }
                }
            }
        }
    }

    if ct.check_global_goals && !args.ch.goal_exprs.is_empty() {
        let local_when: Option<Vec<BTreeMap<String, IrValue>>> =
            args.when_active_tuples.map(|tuples| {
                tuples
                    .iter()
                    .filter(|tup| {
                        tup.values().all(|v| match v {
                            IrValue::SubjectRef { snapshot, subject }
                                if snapshot == args.snap_id =>
                            {
                                comp_subjects.contains(subject)
                            }
                            _ => true,
                        })
                    })
                    .cloned()
                    .collect()
            });
        let ch_entity_params: Vec<_> = args
            .ch
            .params
            .iter()
            .filter_map(|(pname, pty)| pty.target_qname().map(|tq| (pname, tq)))
            .collect();
        if ch_entity_params.len() == 1 && local_when.is_none() {
            let (pname, tq) = &ch_entity_params[0];
            let roots: Vec<String> = snap
                .subjects_by_type
                .get(*tq)
                .map(|ids| {
                    ids.iter()
                        .filter(|id| comp_subjects.contains(*id))
                        .cloned()
                        .collect()
                })
                .unwrap_or_default();
            for rid in roots {
                let mut sub_binds = args.bindings.clone();
                sub_binds.insert((*pname).clone(), (args.snap_id.to_owned(), rid));
                let gopts = VerifyEvalOptions {
                    snapshot: Some(args.snap_id.to_owned()),
                    targets: args.effective_targets.to_vec(),
                    bindings: sub_binds,
                    overlay: overlay.cloned(),
                    excluded_subjects: None,
                };
                match check_goal_exprs(GoalExprCheckArgs {
                    ir: args.ir,
                    snap_id: args.snap_id,
                    ch: args.ch,
                    base_overlay: args.base_overlay,
                    opts: &gopts,
                    when_active_tuples: None,
                    scalar_env: args.scalar_env,
                    control: args.control,
                })? {
                    GoalCheck::True => {}
                    GoalCheck::False => return Ok(Err(None)),
                    GoalCheck::Unknown(ms) => {
                        return Ok(Err(Some((
                            UndeterminedCode::UnobservedDependency,
                            None,
                            format!(
                                "change `{}` goal depends on unobserved slot(s)",
                                args.ch.qname
                            ),
                            ms,
                        ))));
                    }
                }
            }
        } else {
            let gopts = VerifyEvalOptions {
                snapshot: Some(args.snap_id.to_owned()),
                targets: args.effective_targets.to_vec(),
                bindings: args.bindings.clone(),
                overlay: overlay.cloned(),
                excluded_subjects: None,
            };
            match check_goal_exprs(GoalExprCheckArgs {
                ir: args.ir,
                snap_id: args.snap_id,
                ch: args.ch,
                base_overlay: args.base_overlay,
                opts: &gopts,
                when_active_tuples: local_when.as_deref(),
                scalar_env: args.scalar_env,
                control: args.control,
            })? {
                GoalCheck::True => {}
                GoalCheck::False => return Ok(Err(None)),
                GoalCheck::Unknown(ms) => {
                    return Ok(Err(Some((
                        UndeterminedCode::UnobservedDependency,
                        None,
                        format!(
                            "change `{}` goal depends on unobserved slot(s)",
                            args.ch.qname
                        ),
                        ms,
                    ))));
                }
            }
        }
    }

    match check_fixed_views_preserved(
        args.ir,
        args.snap_id,
        args.fixed_views,
        overlay,
        args.control,
    )? {
        GoalCheck::True => Ok(Ok(())),
        GoalCheck::False => Ok(Err(None)),
        GoalCheck::Unknown(ms) => Ok(Err(Some((
            UndeterminedCode::UnobservedDependency,
            None,
            format!(
                "change `{}` fixed view preservation depends on unobserved slot(s)",
                args.ch.qname
            ),
            ms,
        )))),
    }
}

struct CompEnumCtx<'a> {
    target: &'a CompEvalTarget<'a>,
    slot_indices: &'a [usize],
    visited: usize,
    valid: Vec<ComponentSolution>,
    saw_undet: Option<UndeterminedInfo>,
}

fn enumerate_component(
    cctx: &mut CompEnumCtx<'_>,
    pos: usize,
    current: &mut BTreeMap<(String, String), (IrValue, IrRat, bool)>,
) -> EvalResult<()> {
    let args = cctx.target.args;
    if let Some(ctl) = args.control {
        ctl.checkpoint(Checkpoint::FiniteIteration)
            .map_err(|s| EvalError::interrupted(s, "component repair enumeration cancelled"))?;
    }
    if pos == cctx.slot_indices.len() {
        cctx.visited += 1;
        if cctx.visited > args.max_pts {
            return Err(EvalError::resource_limit(
                archsig_ir::ResourceLimitInfo::new(
                    "max_enum_points",
                    args.max_pts as u64,
                    cctx.visited as u64,
                ),
                format!(
                    "finite repair component exceeded max_enum_points={}",
                    args.max_pts
                ),
            ));
        }
        let mut ov = overlay_with_base(args.snap_id, args.base_overlay);
        let mut changed_count = 0usize;
        let mut cost = IrRat::from_int(BigInt::from(0));
        for (k, (val, c, chg)) in current.iter() {
            ov.insert_known(k.clone(), val.clone());
            if *chg {
                changed_count += 1;
                cost = cost.checked_add(c).expect("nonzero IrRat denominators");
            }
        }
        match evaluate_component_candidate(cctx.target, Some(&ov))? {
            Ok(()) => cctx.valid.push(ComponentSolution {
                cost,
                changed_count,
                assignments: current.clone(),
            }),
            Err(Some(undet)) => {
                if cctx.saw_undet.is_none() {
                    cctx.saw_undet = Some(undet);
                }
            }
            Err(None) => {}
        }
        return Ok(());
    }

    let slot = &args.slots[cctx.slot_indices[pos]];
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
        enumerate_component(cctx, pos + 1, current)?;
    }
    current.remove(&(slot.subject_id.clone(), slot.field_name.clone()));
    Ok(())
}

pub(crate) fn solve_decomposed_finite_repair(
    args: DecomposedRepairArgs<'_>,
) -> EvalResult<FiniteRepairOutcome> {
    let snap = &args.ir.object_model.snapshots[args.snap_id];
    let invs: Vec<&IrInvariant> = if args.skip_invariants {
        Vec::new()
    } else if args.effective_targets.is_empty() {
        args.ir
            .constraint_system
            .invariants
            .values()
            .filter(|i| i.role == InvariantRole::Required)
            .collect()
    } else {
        args.effective_targets
            .iter()
            .map(|t| resolve_invariant(args.ir, t))
            .collect::<EvalResult<Vec<_>>>()?
    };

    let (mut dsu, subj_to_idx, components) = build_slot_components(&args, snap, &invs);
    if components.len() <= 1 {
        return Err(EvalError::resource_limit(
            archsig_ir::ResourceLimitInfo::new(
                "max_enum_points",
                args.max_pts as u64,
                (args.max_pts + 1) as u64,
            ),
            format!(
                "finite repair space exceeds max_enum_points={} and could not decompose cleanly",
                args.max_pts
            ),
        ));
    }

    let mut comp_subjects_map: BTreeMap<usize, BTreeSet<String>> = BTreeMap::new();
    for (sid, &idx) in &subj_to_idx {
        comp_subjects_map
            .entry(dsu.find(idx))
            .or_default()
            .insert(sid.clone());
    }

    let inv_support: Vec<(BTreeSet<String>, BTreeSet<String>)> = invs
        .iter()
        .map(|inv| invariant_support_types(args.ir, snap, inv))
        .collect();
    let inv_all_types: Vec<BTreeSet<String>> = inv_support
        .iter()
        .map(|(pt, qt)| pt.union(qt).cloned().collect())
        .collect();
    let mut comp_types_map: BTreeMap<usize, BTreeSet<String>> = BTreeMap::new();
    let mut all_comp_subjects: BTreeSet<String> = BTreeSet::new();
    let mut mutable_types: BTreeSet<String> = BTreeSet::new();
    for slot_indices in &components {
        let rep = dsu.find(subj_to_idx[&args.slots[slot_indices[0]].subject_id]);
        if comp_types_map.contains_key(&rep) {
            continue;
        }
        let mut tys = BTreeSet::new();
        for sid in &comp_subjects_map[&rep] {
            all_comp_subjects.insert(sid.clone());
            if let Some(s) = snap.subjects.get(sid) {
                tys.insert(s.type_qname.clone());
                mutable_types.insert(s.type_qname.clone());
            }
        }
        comp_types_map.insert(rep, tys);
    }

    let mut isolated_undet: Option<UndeterminedInfo> = None;
    for (inv_idx, &inv) in invs.iter().enumerate() {
        if !inv.scalar_params.is_empty() {
            continue;
        }
        let (_, quant_types) = &inv_support[inv_idx];
        if inv.entity_params.len() == 1 && quant_types.is_disjoint(&mutable_types) {
            let (pname, pty) = &inv.entity_params[0];
            let Some(tq) = pty.target_qname() else {
                continue;
            };
            let iso_roots: Vec<String> = if let Some((bsnap, bsubj)) = args.bindings.get(pname) {
                if bsnap == args.snap_id && !all_comp_subjects.contains(bsubj) {
                    vec![bsubj.clone()]
                } else {
                    Vec::new()
                }
            } else {
                snap.subjects_by_type
                    .get(tq)
                    .map(|ids| {
                        ids.iter()
                            .filter(|id| !all_comp_subjects.contains(*id))
                            .cloned()
                            .collect()
                    })
                    .unwrap_or_default()
            };
            for rid in iso_roots {
                let mut sub_binds = args.bindings.clone();
                sub_binds.insert(pname.clone(), (args.snap_id.to_owned(), rid));
                let opts = VerifyEvalOptions {
                    snapshot: Some(args.snap_id.to_owned()),
                    targets: vec![inv.qname.clone()],
                    bindings: sub_binds,
                    overlay: args.base_overlay.cloned(),
                    excluded_subjects: None,
                };
                if let Some(first) = evaluate_invariants(args.ir, &opts, args.control)?.first() {
                    match &first.status {
                        InvariantStatus::Established { .. } => {}
                        InvariantStatus::Refuted { .. } => {
                            return Ok(FiniteRepairOutcome {
                                change_qname: args.ch.qname.clone(),
                                snapshot_id: args.snap_id.to_owned(),
                                status: FiniteRepairStatus::Refuted {
                                    detail: format!(
                                        "no finite repair satisfies targets for `{}`",
                                        args.ch.qname
                                    ),
                                },
                            });
                        }
                        InvariantStatus::Undetermined {
                            code,
                            limit_info,
                            detail,
                            missing_slots,
                            ..
                        } if isolated_undet.is_none() => {
                            isolated_undet = Some((
                                *code,
                                limit_info.clone(),
                                detail.clone(),
                                missing_slots.clone(),
                            ));
                        }
                        InvariantStatus::Undetermined { .. } => {}
                    }
                }
            }
        } else if inv.entity_params.len() != 1
            && !inv_all_types[inv_idx].is_empty()
            && inv_all_types[inv_idx].is_disjoint(&mutable_types)
        {
            let opts = VerifyEvalOptions {
                snapshot: Some(args.snap_id.to_owned()),
                targets: vec![inv.qname.clone()],
                bindings: args.bindings.clone(),
                overlay: args.base_overlay.cloned(),
                excluded_subjects: None,
            };
            if let Some(first) = evaluate_invariants(args.ir, &opts, args.control)?.first() {
                match &first.status {
                    InvariantStatus::Established { .. } => {}
                    InvariantStatus::Refuted { .. } => {
                        return Ok(FiniteRepairOutcome {
                            change_qname: args.ch.qname.clone(),
                            snapshot_id: args.snap_id.to_owned(),
                            status: FiniteRepairStatus::Refuted {
                                detail: format!(
                                    "no finite repair satisfies targets for `{}`",
                                    args.ch.qname
                                ),
                            },
                        });
                    }
                    InvariantStatus::Undetermined {
                        code,
                        limit_info,
                        detail,
                        missing_slots,
                        ..
                    } if isolated_undet.is_none() => {
                        isolated_undet = Some((
                            *code,
                            limit_info.clone(),
                            detail.clone(),
                            missing_slots.clone(),
                        ));
                    }
                    InvariantStatus::Undetermined { .. } => {}
                }
            }
        }
    }

    let mut healthy_assignments: BTreeMap<(String, String), IrValue> = BTreeMap::new();
    let mut unhealthy_comp_sols: Vec<Vec<ComponentSolution>> = Vec::new();
    let mut first_comp_undet: Option<UndeterminedInfo> = None;
    let check_global_goals = !args.ch.goal_exprs.is_empty();

    for slot_indices in &components {
        let rep = dsu.find(subj_to_idx[&args.slots[slot_indices[0]].subject_id]);
        let comp_subjs = &comp_subjects_map[&rep];
        let comp_types = &comp_types_map[&rep];
        let target = CompEvalTarget {
            args: &args,
            snap,
            invs: &invs,
            inv_all_types: &inv_all_types,
            comp_subjects: comp_subjs,
            comp_types,
            check_global_goals,
        };
        let all_have_baseline = slot_indices
            .iter()
            .all(|&si| args.slots[si].baseline.is_some());
        let baseline_ok =
            all_have_baseline && matches!(evaluate_component_candidate(&target, None)?, Ok(()));
        if baseline_ok {
            for &si in slot_indices {
                let sl = &args.slots[si];
                if let Some(b) = &sl.baseline {
                    healthy_assignments
                        .insert((sl.subject_id.clone(), sl.field_name.clone()), b.clone());
                }
            }
            continue;
        }

        let mut cctx = CompEnumCtx {
            target: &target,
            slot_indices,
            visited: 0,
            valid: Vec::new(),
            saw_undet: None,
        };
        let mut current = BTreeMap::new();
        enumerate_component(&mut cctx, 0, &mut current)?;
        if cctx.valid.is_empty() {
            if let Some((code, limit_info, detail, missing_slots)) = cctx.saw_undet {
                return Ok(FiniteRepairOutcome {
                    change_qname: args.ch.qname.clone(),
                    snapshot_id: args.snap_id.to_owned(),
                    status: FiniteRepairStatus::Undetermined {
                        code,
                        limit_info,
                        detail,
                        missing_slots,
                    },
                });
            }
            return Ok(FiniteRepairOutcome {
                change_qname: args.ch.qname.clone(),
                snapshot_id: args.snap_id.to_owned(),
                status: FiniteRepairStatus::Refuted {
                    detail: format!("no finite repair satisfies targets for `{}`", args.ch.qname),
                },
            });
        }
        if first_comp_undet.is_none()
            && let Some(undet) = cctx.saw_undet
        {
            first_comp_undet = Some(undet);
        }
        cctx.valid.sort();
        unhealthy_comp_sols.push(cctx.valid);
    }

    let emit_limit = args.max_candidates.unwrap_or(16).max(2).min(args.max_pts);
    let mut verified_solutions: Vec<FiniteRepairSolution> = Vec::new();
    let mut last_undet: Option<UndeterminedInfo> = None;
    let mut budget_hit = false;

    if unhealthy_comp_sols.is_empty() {
        let candidate = build_merged_candidate(&args, &healthy_assignments, &[])?;
        if let Some(sol) = verify_global_candidate(&args, candidate, &mut last_undet)? {
            verified_solutions.push(sol);
        }
    } else {
        let k = unhealthy_comp_sols.len();
        let init_idx = vec![0usize; k];
        let init_cost =
            init_idx
                .iter()
                .enumerate()
                .fold(IrRat::from_int(0.into()), |acc, (i, &j)| {
                    acc.checked_add(&unhealthy_comp_sols[i][j].cost)
                        .expect("nonzero IrRat denominators")
                });
        let mut heap: BinaryHeap<Reverse<(IrRat, Vec<usize>)>> = BinaryHeap::new();
        let mut seen_idx: BTreeSet<Vec<usize>> = BTreeSet::new();
        seen_idx.insert(init_idx.clone());
        heap.push(Reverse((init_cost, init_idx)));

        let max_attempts = emit_limit
            .saturating_mul(8)
            .max(64)
            .min(args.max_pts.max(64));
        let mut attempts = 0usize;
        while let Some(Reverse((_, cur))) = heap.pop() {
            if let Some(ctl) = args.control {
                ctl.checkpoint(Checkpoint::FiniteIteration)
                    .map_err(|s| EvalError::interrupted(s, "decomposed merge cancelled"))?;
            }
            for pos in 0..k {
                if cur[pos] + 1 < unhealthy_comp_sols[pos].len() {
                    let mut nxt = cur.clone();
                    nxt[pos] += 1;
                    if seen_idx.insert(nxt.clone()) {
                        let nxt_cost = nxt.iter().enumerate().fold(
                            IrRat::from_int(0.into()),
                            |acc, (i, &j)| {
                                acc.checked_add(&unhealthy_comp_sols[i][j].cost)
                                    .expect("nonzero IrRat denominators")
                            },
                        );
                        heap.push(Reverse((nxt_cost, nxt)));
                    }
                }
            }
            let picked: Vec<&ComponentSolution> = cur
                .iter()
                .enumerate()
                .map(|(i, &j)| &unhealthy_comp_sols[i][j])
                .collect();
            let candidate = build_merged_candidate(&args, &healthy_assignments, &picked)?;
            attempts += 1;
            if let Some(sol) = verify_global_candidate(&args, candidate, &mut last_undet)? {
                verified_solutions.push(sol);
                if verified_solutions.len() >= emit_limit {
                    break;
                }
            }
            if attempts >= max_attempts && !heap.is_empty() {
                budget_hit = true;
                break;
            }
        }
    }

    if verified_solutions.is_empty() {
        if let Some((code, limit_info, detail, missing_slots)) =
            last_undet.or(first_comp_undet).or(isolated_undet)
        {
            return Ok(FiniteRepairOutcome {
                change_qname: args.ch.qname.clone(),
                snapshot_id: args.snap_id.to_owned(),
                status: FiniteRepairStatus::Undetermined {
                    code,
                    limit_info,
                    detail,
                    missing_slots,
                },
            });
        }
        if !budget_hit {
            return Ok(FiniteRepairOutcome {
                change_qname: args.ch.qname.clone(),
                snapshot_id: args.snap_id.to_owned(),
                status: FiniteRepairStatus::Refuted {
                    detail: format!("no finite repair satisfies targets for `{}`", args.ch.qname),
                },
            });
        }
        return Err(EvalError::resource_limit(
            archsig_ir::ResourceLimitInfo::new(
                "max_enum_points",
                args.max_pts as u64,
                args.max_pts as u64,
            ),
            format!(
                "decomposed finite repair candidates failed global reevaluation within budget for `{}`",
                args.ch.qname
            ),
        ));
    }

    verified_solutions.sort_by(|a, b| {
        a.total_cost
            .cmp_math(&b.total_cost)
            .then_with(|| a.assignments.cmp(&b.assignments))
    });
    let mut minimal_scopes = compute_minimal_scopes(&verified_solutions);
    minimal_scopes.sort();
    minimal_scopes.dedup();
    let unique = verified_solutions.len() == 1;

    Ok(FiniteRepairOutcome {
        change_qname: args.ch.qname.clone(),
        snapshot_id: args.snap_id.to_owned(),
        status: FiniteRepairStatus::Established {
            solutions: verified_solutions,
            minimal_scopes,
            unique,
        },
    })
}

fn build_merged_candidate(
    args: &DecomposedRepairArgs<'_>,
    healthy_assignments: &BTreeMap<(String, String), IrValue>,
    picked: &[&ComponentSolution],
) -> EvalResult<FiniteRepairSolution> {
    let mut assignments = healthy_assignments.clone();
    let mut changed_scope = BTreeSet::new();
    let mut total_cost = IrRat::from_int(BigInt::from(0));
    for sol in picked {
        for (k, (val, c, chg)) in &sol.assignments {
            assignments.insert(k.clone(), val.clone());
            if *chg {
                changed_scope.insert(k.clone());
                total_cost = total_cost
                    .checked_add(c)
                    .expect("nonzero IrRat denominators");
            }
        }
    }
    Ok(FiniteRepairSolution {
        snapshot_id: args.snap_id.to_owned(),
        assignments,
        changed_scope,
        total_cost,
        reevaluation_verified: true,
    })
}

fn verify_global_candidate(
    args: &DecomposedRepairArgs<'_>,
    cand: FiniteRepairSolution,
    last_undet: &mut Option<UndeterminedInfo>,
) -> EvalResult<Option<FiniteRepairSolution>> {
    let mut overlay = overlay_with_base(args.snap_id, args.base_overlay);
    for (k, v) in &cand.assignments {
        overlay.insert_known(k.clone(), v.clone());
    }
    let opts = VerifyEvalOptions {
        snapshot: Some(args.snap_id.to_owned()),
        targets: args.effective_targets.to_vec(),
        bindings: args.bindings.clone(),
        overlay: Some(overlay),
        excluded_subjects: None,
    };
    let inv_outcomes = if args.skip_invariants {
        Vec::new()
    } else {
        evaluate_invariants(args.ir, &opts, args.control)?
    };
    if inv_outcomes
        .iter()
        .any(|o| matches!(o.status, InvariantStatus::Refuted { .. }))
    {
        return Ok(None);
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
        if last_undet.is_none() {
            *last_undet = Some(undet);
        }
        return Ok(None);
    }

    match check_goal_exprs(GoalExprCheckArgs {
        ir: args.ir,
        snap_id: args.snap_id,
        ch: args.ch,
        base_overlay: args.base_overlay,
        opts: &opts,
        when_active_tuples: args.when_active_tuples,
        scalar_env: args.scalar_env,
        control: args.control,
    })? {
        GoalCheck::True => {}
        GoalCheck::False => return Ok(None),
        GoalCheck::Unknown(missing) => {
            if last_undet.is_none() {
                *last_undet = Some((
                    UndeterminedCode::UnobservedDependency,
                    None,
                    format!(
                        "change `{}` goal expression depends on {} unobserved slot(s)",
                        args.ch.qname,
                        missing.len()
                    ),
                    missing,
                ));
            }
            return Ok(None);
        }
    }

    match check_fixed_views_preserved(
        args.ir,
        args.snap_id,
        args.fixed_views,
        opts.overlay.as_ref(),
        args.control,
    )? {
        GoalCheck::True => Ok(Some(cand)),
        GoalCheck::False => Ok(None),
        GoalCheck::Unknown(missing) => {
            if last_undet.is_none() {
                *last_undet = Some((
                    UndeterminedCode::UnobservedDependency,
                    None,
                    format!(
                        "change `{}` fixed view preservation depends on {} unobserved slot(s)",
                        args.ch.qname,
                        missing.len()
                    ),
                    missing,
                ));
            }
            Ok(None)
        }
    }
}
