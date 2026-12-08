//! 基本 Evaluator・全称展開・`--eval` / `--bind` / スナップショット解決。

use crate::error::{EvalError, EvalResult};
use crate::expr::{EvalCtx, GuardedEval, eval_guarded_formula_classified_mut, eval_view_call};
use crate::overlay::SnapshotOverlay;
use crate::value_ops::{EvalTrace, EvalVal, SlotKey, format_ir_value};
use archsig_common::control::{Checkpoint, Control};
use archsig_ir::{
    InvariantRole, IrInvariant, IrValue, IrView, SourceLocation, UndeterminedCode, UnifiedIr,
    provenance_to_location,
};
use archsig_lang::check::archmap::DefaultSnapshotResolution;
use archsig_lang::check::schema::ResolvedType;
use num_bigint::BigInt;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::atomic::{AtomicUsize, Ordering};

/// `archsig verify` の既定 1 `invariant` あたり違反列挙上限（P-14）。
pub const DEFAULT_MAX_VIOLATIONS: usize = 50;

/// 違反タプル収集ポリシー（P-14）。
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum ViolationLimit {
    /// 最初の 1 件で即打ち切り（内部探索・修復候補検算向け）。
    #[default]
    FirstOnly,
    /// `max_enum_points` 内の全タプルを走査し、最大 `n` 件（`n >= 1`）を収集しつつ違反総数・打ち切りを記録する。
    UpTo(usize),
    /// `max_enum_points` 内の全違反タプルを無制限に収集する（`--all-violations`）。
    All,
}

/// 1 違反タプルの反証詳細。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ViolationRecord {
    pub bindings: BTreeMap<String, IrValue>,
    pub detail: String,
    pub locations: Vec<SourceLocation>,
}

/// 基本評価の入力オプション。
#[derive(Clone, Debug, Default)]
pub struct VerifyEvalOptions {
    pub snapshot: Option<String>,
    pub targets: Vec<String>,
    pub bindings: BTreeMap<String, (String, String)>,
    pub overlay: Option<SnapshotOverlay>,
    pub excluded_subjects: Option<BTreeSet<String>>,
}

/// `--eval <view>` の実行結果。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ViewEvalOutcome {
    pub view_qname: String,
    pub snapshot_id: String,
    pub value: EvalVal,
    pub locations: Vec<SourceLocation>,
}

/// 不変条件 1 件の評価結果。
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InvariantStatus {
    Established {
        checked_tuples: usize,
        not_applicable_tuples: usize,
    },
    Refuted {
        bindings: BTreeMap<String, IrValue>,
        detail: String,
        locations: Vec<SourceLocation>,
        violations: Vec<ViolationRecord>,
        total_violations: usize,
        truncated: bool,
    },
    Undetermined {
        code: UndeterminedCode,
        missing_slots: BTreeSet<SlotKey>,
        detail: String,
        locations: Vec<SourceLocation>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InvariantEvalOutcome {
    pub qname: String,
    pub role: InvariantRole,
    pub status: InvariantStatus,
}

/// `--snapshot` 省略時に `UnifiedIr.object_model.default_snapshot` を規約通りに解決する。
pub fn resolve_target_snapshot<'a>(
    ir: &'a UnifiedIr,
    explicit: Option<&'a str>,
) -> EvalResult<String> {
    if let Some(sid) = explicit {
        if !ir.object_model.snapshots.contains_key(sid) {
            return Err(EvalError::usage(format!("unknown snapshot `{sid}`")));
        }
        return Ok(sid.to_owned());
    }
    match &ir.object_model.default_snapshot {
        DefaultSnapshotResolution::Unique(id) => Ok(id.clone()),
        DefaultSnapshotResolution::Ambiguous(ids) => Err(EvalError::usage(format!(
            "ambiguous default snapshot across branches [{}]; pass `--snapshot`",
            ids.join(", ")
        ))),
        DefaultSnapshotResolution::None => Err(EvalError::usage(
            "workspace has no snapshot to select; pass `--snapshot`",
        )),
    }
}

/// 対象 Law の短い名前または完全修飾名を IR 内の `IrInvariant` へ解決する。
pub fn resolve_invariant<'a>(ir: &'a UnifiedIr, target: &str) -> EvalResult<&'a IrInvariant> {
    if let Some(inv) = ir.constraint_system.invariants.get(target) {
        return Ok(inv);
    }
    let matches: Vec<&IrInvariant> = ir
        .constraint_system
        .invariants
        .values()
        .filter(|i| i.name == target)
        .collect();
    match matches.len() {
        1 => Ok(matches[0]),
        0 => Err(EvalError::usage(format!(
            "unknown invariant target `{target}`"
        ))),
        _ => Err(EvalError::usage(format!(
            "ambiguous invariant target `{target}`; use `Module.name`"
        ))),
    }
}

/// 対象 `view` を短い名前または完全修飾名から解決する。
pub fn resolve_view_decl<'a>(ir: &'a UnifiedIr, target: &str) -> EvalResult<&'a IrView> {
    if let Some(v) = ir.visibility_cover.views.get(target) {
        return Ok(v);
    }
    let matches: Vec<&IrView> = ir
        .visibility_cover
        .views
        .values()
        .filter(|v| v.name == target)
        .collect();
    match matches.len() {
        1 => Ok(matches[0]),
        0 => Err(EvalError::usage(format!("unknown view target `{target}`"))),
        _ => Err(EvalError::usage(format!(
            "ambiguous view target `{target}`; use `Module.name`"
        ))),
    }
}

/// `--eval <view>` を指定スナップショット＋`--bind` 下で評価する。
pub fn evaluate_view(
    ir: &UnifiedIr,
    view_target: &str,
    opts: &VerifyEvalOptions,
    control: Option<&Control>,
) -> EvalResult<ViewEvalOutcome> {
    let snap_id = resolve_target_snapshot(ir, opts.snapshot.as_deref())?;
    let view = resolve_view_decl(ir, view_target)?;
    let snap = &ir.object_model.snapshots[&snap_id];
    let mut trace = EvalTrace::default();
    let mut args = Vec::with_capacity(view.params.len());
    for (pname, pty) in &view.params {
        let (bsnap, bsubj) = opts.bindings.get(pname).ok_or_else(|| {
            EvalError::usage(format!(
                "`--eval {}` requires `--bind {pname}=@<snapshot>/<subject>`",
                view.qname
            ))
        })?;
        let s = ir
            .object_model
            .snapshots
            .get(bsnap)
            .ok_or_else(|| EvalError::usage(format!("unknown bound snapshot `{bsnap}`")))?;
        let subj = s.subjects.get(bsubj).ok_or_else(|| {
            EvalError::usage(format!("unknown bound subject `{bsubj}` in `{bsnap}`"))
        })?;
        check_bound_subject_type(pname, bsnap, bsubj, &subj.type_qname, pty)?;
        trace.record(&subj.provenance);
        args.push(EvalVal::Known(IrValue::SubjectRef {
            snapshot: bsnap.clone(),
            subject: bsubj.clone(),
        }));
    }
    let ctx = EvalCtx {
        ir,
        snapshot_id: &snap_id,
        overlay: opts.overlay.as_ref(),
        post_overlay: None,
        module_name: &view.module,
        using_schemas: &snap.using_schemas,
        control,
        excluded_subjects: opts.excluded_subjects.as_ref(),
    };
    let value = eval_view_call(&ctx, view, &args, &mut trace, 0)?;
    Ok(ViewEvalOutcome {
        view_qname: view.qname.clone(),
        snapshot_id: snap_id,
        value,
        locations: trace.to_locations(),
    })
}

/// 全 `required`（または `--target` 指定）不変条件を基本 Evaluator で検証する。
pub fn evaluate_invariants(
    ir: &UnifiedIr,
    opts: &VerifyEvalOptions,
    control: Option<&Control>,
) -> EvalResult<Vec<InvariantEvalOutcome>> {
    evaluate_invariants_with_jobs(ir, opts, control, 1)
}

/// ワーカー数 `--jobs` を指定して全不変条件を評価する（`jobs > 1` かつ大規模タプル空間時は決定的チャンク並列化）。
pub fn evaluate_invariants_with_jobs(
    ir: &UnifiedIr,
    opts: &VerifyEvalOptions,
    control: Option<&Control>,
    jobs: usize,
) -> EvalResult<Vec<InvariantEvalOutcome>> {
    evaluate_invariants_with_limit(ir, opts, control, jobs, ViolationLimit::FirstOnly)
}

/// ワーカー数 `--jobs` と違反列挙上限 `limit` を指定して全不変条件を評価する（P-14）。
pub fn evaluate_invariants_with_limit(
    ir: &UnifiedIr,
    opts: &VerifyEvalOptions,
    control: Option<&Control>,
    jobs: usize,
    limit: ViolationLimit,
) -> EvalResult<Vec<InvariantEvalOutcome>> {
    let snap_id = resolve_target_snapshot(ir, opts.snapshot.as_deref())?;
    let snap = &ir.object_model.snapshots[&snap_id];
    let selected: Vec<&IrInvariant> = if opts.targets.is_empty() {
        ir.constraint_system
            .invariants
            .values()
            .filter(|i| i.role == InvariantRole::Required)
            .collect()
    } else {
        let mut out = Vec::with_capacity(opts.targets.len());
        let mut seen = BTreeSet::new();
        for t in &opts.targets {
            let inv = resolve_invariant(ir, t)?;
            if seen.insert(inv.qname.as_str()) {
                out.push(inv);
            }
        }
        out
    };

    let mut results = Vec::with_capacity(selected.len());
    for inv in selected {
        let status = evaluate_single_invariant(
            ir,
            &snap_id,
            &snap.using_schemas,
            inv,
            opts,
            control,
            jobs.max(1),
            limit,
        )?;
        results.push(InvariantEvalOutcome {
            qname: inv.qname.clone(),
            role: inv.role,
            status,
        });
    }
    Ok(results)
}

#[allow(clippy::too_many_arguments)]
fn evaluate_single_invariant(
    ir: &UnifiedIr,
    snap_id: &str,
    using_schemas: &[String],
    inv: &IrInvariant,
    opts: &VerifyEvalOptions,
    control: Option<&Control>,
    jobs: usize,
    limit: ViolationLimit,
) -> EvalResult<InvariantStatus> {
    if !inv.scalar_params.is_empty() {
        return Ok(InvariantStatus::Undetermined {
            code: UndeterminedCode::FiniteEnumerationOutOfScope,
            missing_slots: BTreeSet::new(),
            detail: format!(
                "invariant `{}` requires symbolic scalar parameter(s); use `--future-req` or `--all-words`",
                inv.qname
            ),
            locations: Vec::new(),
        });
    }

    let mut param_domains: Vec<(String, Vec<IrValue>)> =
        Vec::with_capacity(inv.entity_params.len());
    let snap = &ir.object_model.snapshots[snap_id];
    for (pname, pty) in &inv.entity_params {
        if let Some((bsnap, bsubj)) = opts.bindings.get(pname) {
            let bs = ir
                .object_model
                .snapshots
                .get(bsnap)
                .ok_or_else(|| EvalError::usage(format!("unknown bound snapshot `{bsnap}`")))?;
            let subj = bs.subjects.get(bsubj).ok_or_else(|| {
                EvalError::usage(format!("unknown bound subject `{bsubj}` in `{bsnap}`"))
            })?;
            check_bound_subject_type(pname, bsnap, bsubj, &subj.type_qname, pty)?;
            param_domains.push((
                pname.clone(),
                vec![IrValue::SubjectRef {
                    snapshot: bsnap.clone(),
                    subject: bsubj.clone(),
                }],
            ));
        } else {
            let candidates =
                matching_subjects_filtered(snap, pty, snap_id, opts.excluded_subjects.as_ref())?;
            param_domains.push((pname.clone(), candidates));
        }
    }

    let mut total_tuples = 1usize;
    let max_pts = ir.limits.max_enum_points;
    for (_, vals) in &param_domains {
        total_tuples = total_tuples.saturating_mul(vals.len());
        if total_tuples > max_pts {
            return Ok(InvariantStatus::Undetermined {
                code: UndeterminedCode::ResourceLimitExceeded,
                missing_slots: BTreeSet::new(),
                detail: format!(
                    "invariant `{}` universal expansion {} exceeds max_enum_points={max_pts}",
                    inv.qname, total_tuples
                ),
                locations: Vec::new(),
            });
        }
    }

    #[cfg(test)]
    let has_probe = control.is_some_and(Control::has_probe);
    #[cfg(not(test))]
    let has_probe = false;

    const PARALLEL_TUPLE_THRESHOLD: usize = 256;
    if jobs > 1
        && total_tuples >= PARALLEL_TUPLE_THRESHOLD
        && !has_probe
        && !param_domains.is_empty()
    {
        return evaluate_single_invariant_parallel(
            ir,
            snap_id,
            using_schemas,
            inv,
            opts,
            control,
            &param_domains,
            total_tuples,
            jobs,
            limit,
        );
    }

    let ctx = EvalCtx {
        ir,
        snapshot_id: snap_id,
        overlay: opts.overlay.as_ref(),
        post_overlay: None,
        module_name: &inv.module,
        using_schemas,
        control,
        excluded_subjects: opts.excluded_subjects.as_ref(),
    };

    let mut env = BTreeMap::new();
    let mut rstate = TupleEvalAcc {
        ctx: &ctx,
        inv,
        domains: &param_domains,
        control,
        limit,
        checked: 0,
        not_applicable: 0,
        missing_acc: BTreeSet::new(),
        unknown_locs: BTreeSet::new(),
        refuted: Vec::new(),
        total_violations: 0,
    };
    recurse_tuples(&mut rstate, 0, &mut env)?;
    let checked = rstate.checked;
    let not_applicable = rstate.not_applicable;
    let missing_acc = rstate.missing_acc;
    let unknown_locs = rstate.unknown_locs;
    let refuted = rstate.refuted;
    let total_violations = rstate.total_violations;

    finalize_single_invariant_status(
        inv,
        refuted,
        total_violations,
        checked,
        not_applicable,
        missing_acc,
        unknown_locs,
    )
}

fn build_violation_record(
    inv: &IrInvariant,
    counter_env: BTreeMap<String, EvalVal>,
    trace: EvalTrace,
) -> ViolationRecord {
    let mut pretty_binds = BTreeMap::new();
    for (k, v) in counter_env {
        if let Some(iv) = v.into_ir_value() {
            pretty_binds.insert(k, iv);
        }
    }
    let detail = format!(
        "invariant `{}` violated at {}",
        inv.qname,
        pretty_binds
            .iter()
            .map(|(k, v)| format!("{k}={}", format_ir_value(v)))
            .collect::<Vec<_>>()
            .join(", ")
    );
    ViolationRecord {
        bindings: pretty_binds,
        detail,
        locations: trace.to_locations(),
    }
}

fn finalize_single_invariant_status(
    inv: &IrInvariant,
    refuted: Vec<(BTreeMap<String, EvalVal>, EvalTrace)>,
    total_violations: usize,
    checked: usize,
    not_applicable: usize,
    missing_acc: BTreeSet<SlotKey>,
    unknown_locs: BTreeSet<archsig_ir::ProvenanceRef>,
) -> EvalResult<InvariantStatus> {
    if !refuted.is_empty() {
        let violations: Vec<ViolationRecord> = refuted
            .into_iter()
            .map(|(counter_env, trace)| build_violation_record(inv, counter_env, trace))
            .collect();
        let total = total_violations.max(violations.len());
        let truncated = total > violations.len();
        let first = violations[0].clone();
        return Ok(InvariantStatus::Refuted {
            bindings: first.bindings,
            detail: first.detail,
            locations: first.locations,
            violations,
            total_violations: total,
            truncated,
        });
    }

    if !missing_acc.is_empty() {
        let locs: Vec<SourceLocation> = unknown_locs
            .iter()
            .filter_map(provenance_to_location)
            .collect();
        return Ok(InvariantStatus::Undetermined {
            code: UndeterminedCode::UnobservedDependency,
            missing_slots: missing_acc,
            detail: format!("invariant `{}` depends on missing slot(s)", inv.qname),
            locations: locs,
        });
    }

    Ok(InvariantStatus::Established {
        checked_tuples: checked,
        not_applicable_tuples: not_applicable,
    })
}

#[derive(Default)]
struct ParallelTupleChunkResult {
    checked: usize,
    not_applicable: usize,
    missing_acc: BTreeSet<SlotKey>,
    unknown_locs: BTreeSet<archsig_ir::ProvenanceRef>,
    refuted: Vec<(usize, BTreeMap<String, EvalVal>, EvalTrace)>,
    total_violations: usize,
    first_non_int_err: Option<(usize, EvalError)>,
    interrupted: Option<EvalError>,
}

#[allow(clippy::too_many_arguments)]
fn evaluate_single_invariant_parallel(
    ir: &UnifiedIr,
    snap_id: &str,
    using_schemas: &[String],
    inv: &IrInvariant,
    opts: &VerifyEvalOptions,
    control: Option<&Control>,
    param_domains: &[(String, Vec<IrValue>)],
    total_tuples: usize,
    jobs: usize,
    limit: ViolationLimit,
) -> EvalResult<InvariantStatus> {
    const CHUNK_SIZE: usize = 64;
    let next_chunk = AtomicUsize::new(0);
    let earliest_refuted = AtomicUsize::new(usize::MAX);
    let stop_on_first = matches!(limit, ViolationLimit::FirstOnly);
    let cap = match limit {
        ViolationLimit::FirstOnly => 1,
        ViolationLimit::UpTo(n) => n.max(1),
        ViolationLimit::All => usize::MAX,
    };
    let worker_count = jobs.min(total_tuples.div_ceil(CHUNK_SIZE)).max(1);
    let shared_ctrl = control.map(Control::shared);

    let worker_results: Vec<ParallelTupleChunkResult> = std::thread::scope(|scope| {
        let mut handles = Vec::with_capacity(worker_count);
        for _ in 0..worker_count {
            let shared_c = shared_ctrl.clone();
            let next_ref = &next_chunk;
            let earliest_ref = &earliest_refuted;
            handles.push(scope.spawn(move || {
                let worker_ctrl = shared_c.map(|s| s.into_control());
                let ctx = EvalCtx {
                    ir,
                    snapshot_id: snap_id,
                    overlay: opts.overlay.as_ref(),
                    post_overlay: None,
                    module_name: &inv.module,
                    using_schemas,
                    control: worker_ctrl.as_ref(),
                    excluded_subjects: opts.excluded_subjects.as_ref(),
                };
                let mut res = ParallelTupleChunkResult::default();
                let mut env: BTreeMap<String, EvalVal> = BTreeMap::new();
                'chunk_loop: loop {
                    let chunk_idx = next_ref.fetch_add(1, Ordering::Relaxed);
                    let start = chunk_idx.saturating_mul(CHUNK_SIZE);
                    if start >= total_tuples
                        || (stop_on_first && start >= earliest_ref.load(Ordering::Acquire))
                    {
                        break;
                    }
                    let end = start.saturating_add(CHUNK_SIZE).min(total_tuples);
                    for tuple_idx in start..end {
                        if stop_on_first && tuple_idx >= earliest_ref.load(Ordering::Acquire) {
                            break 'chunk_loop;
                        }
                        if let Some(ctl) = worker_ctrl.as_ref()
                            && let Err(sig) = ctl.checkpoint(Checkpoint::FiniteIteration)
                        {
                            res.interrupted = Some(EvalError::interrupted(
                                sig,
                                "invariant evaluation cancelled",
                            ));
                            break 'chunk_loop;
                        }
                        let mut rem = tuple_idx;
                        for (pname, vals) in param_domains.iter().rev() {
                            let pick = rem % vals.len();
                            rem /= vals.len();
                            env.insert(pname.clone(), EvalVal::Known(vals[pick].clone()));
                        }
                        let mut trace = EvalTrace::default();
                        let val = match eval_guarded_formula_classified_mut(
                            &ctx,
                            inv.when_expr.as_ref(),
                            &inv.body,
                            &mut env,
                            &mut trace,
                        ) {
                            Ok(GuardedEval::NotApplicable) => {
                                res.not_applicable += 1;
                                continue;
                            }
                            Ok(GuardedEval::UnknownGuard { missing_slots }) => {
                                res.missing_acc.extend(missing_slots);
                                res.unknown_locs.extend(trace.accessed_provenances);
                                continue;
                            }
                            Ok(GuardedEval::Evaluated(v)) => {
                                res.checked += 1;
                                v
                            }
                            Err(e @ EvalError::Interrupted { .. }) => {
                                res.interrupted = Some(e);
                                break 'chunk_loop;
                            }
                            Err(e) => {
                                res.first_non_int_err = Some((tuple_idx, e));
                                break 'chunk_loop;
                            }
                        };
                        match val {
                            EvalVal::Known(IrValue::Bool(true)) => {}
                            EvalVal::Known(IrValue::Bool(false)) => {
                                res.total_violations += 1;
                                if stop_on_first {
                                    earliest_ref.fetch_min(tuple_idx, Ordering::AcqRel);
                                    res.refuted.push((tuple_idx, env.clone(), trace));
                                    break 'chunk_loop;
                                } else if res.refuted.len() < cap {
                                    res.refuted.push((tuple_idx, env.clone(), trace));
                                }
                            }
                            EvalVal::Unknown { missing_slots } => {
                                res.missing_acc.extend(missing_slots);
                                res.unknown_locs.extend(trace.accessed_provenances);
                            }
                            _ => {
                                res.first_non_int_err = Some((
                                    tuple_idx,
                                    EvalError::invalid(format!(
                                        "invariant `{}` must evaluate to Bool",
                                        inv.qname
                                    )),
                                ));
                                break 'chunk_loop;
                            }
                        }
                    }
                }
                res
            }));
        }
        handles
            .into_iter()
            .map(|h| {
                h.join().unwrap_or_else(|_| ParallelTupleChunkResult {
                    interrupted: Some(EvalError::Ir("verify tuple worker panicked".to_owned())),
                    ..Default::default()
                })
            })
            .collect()
    });

    let mut checked = 0usize;
    let mut not_applicable = 0usize;
    let mut missing_acc = BTreeSet::new();
    let mut unknown_locs = BTreeSet::new();
    let mut all_refuted: Vec<(usize, BTreeMap<String, EvalVal>, EvalTrace)> = Vec::new();
    let mut total_violations = 0usize;
    let mut first_non_int_err: Option<(usize, EvalError)> = None;

    for w in worker_results {
        if let Some(e) = w.interrupted {
            return Err(e);
        }
        checked += w.checked;
        not_applicable += w.not_applicable;
        missing_acc.extend(w.missing_acc);
        unknown_locs.extend(w.unknown_locs);
        total_violations += w.total_violations;
        all_refuted.extend(w.refuted);
        if let Some((idx, e)) = w.first_non_int_err
            && first_non_int_err
                .as_ref()
                .is_none_or(|(b_idx, _)| idx < *b_idx)
        {
            first_non_int_err = Some((idx, e));
        }
    }

    all_refuted.sort_by_key(|(idx, _, _)| *idx);
    let min_refuted_idx = all_refuted.first().map_or(usize::MAX, |(i, _, _)| *i);
    if let Some((e_idx, e)) = first_non_int_err
        && (!stop_on_first || e_idx < min_refuted_idx)
    {
        return Err(e);
    }
    let kept: Vec<(BTreeMap<String, EvalVal>, EvalTrace)> = all_refuted
        .into_iter()
        .take(cap)
        .map(|(_, env, trace)| (env, trace))
        .collect();
    let eff_total = if stop_on_first {
        kept.len()
    } else {
        total_violations
    };
    finalize_single_invariant_status(
        inv,
        kept,
        eff_total,
        checked,
        not_applicable,
        missing_acc,
        unknown_locs,
    )
}

struct TupleEvalAcc<'a> {
    ctx: &'a EvalCtx<'a>,
    inv: &'a IrInvariant,
    domains: &'a [(String, Vec<IrValue>)],
    control: Option<&'a Control>,
    limit: ViolationLimit,
    checked: usize,
    not_applicable: usize,
    missing_acc: BTreeSet<SlotKey>,
    unknown_locs: BTreeSet<archsig_ir::ProvenanceRef>,
    refuted: Vec<(BTreeMap<String, EvalVal>, EvalTrace)>,
    total_violations: usize,
}

fn recurse_tuples(
    acc: &mut TupleEvalAcc<'_>,
    idx: usize,
    env: &mut BTreeMap<String, EvalVal>,
) -> EvalResult<bool> {
    if let Some(ctl) = acc.control {
        ctl.checkpoint(Checkpoint::FiniteIteration)
            .map_err(|s| EvalError::interrupted(s, "invariant evaluation cancelled"))?;
    }
    if idx == acc.domains.len() {
        let mut trace = EvalTrace::default();
        let val = match eval_guarded_formula_classified_mut(
            acc.ctx,
            acc.inv.when_expr.as_ref(),
            &acc.inv.body,
            env,
            &mut trace,
        )? {
            GuardedEval::NotApplicable => {
                acc.not_applicable += 1;
                return Ok(false);
            }
            GuardedEval::UnknownGuard { missing_slots } => {
                acc.missing_acc.extend(missing_slots);
                acc.unknown_locs.extend(trace.accessed_provenances);
                return Ok(false);
            }
            GuardedEval::Evaluated(v) => {
                acc.checked += 1;
                v
            }
        };
        match val {
            EvalVal::Known(IrValue::Bool(true)) => return Ok(false),
            EvalVal::Known(IrValue::Bool(false)) => {
                acc.total_violations += 1;
                match acc.limit {
                    ViolationLimit::FirstOnly => {
                        acc.refuted.push((env.clone(), trace));
                        return Ok(true);
                    }
                    ViolationLimit::UpTo(n) => {
                        if acc.refuted.len() < n.max(1) {
                            acc.refuted.push((env.clone(), trace));
                        }
                        return Ok(false);
                    }
                    ViolationLimit::All => {
                        acc.refuted.push((env.clone(), trace));
                        return Ok(false);
                    }
                }
            }
            EvalVal::Unknown { missing_slots } => {
                acc.missing_acc.extend(missing_slots);
                acc.unknown_locs.extend(trace.accessed_provenances);
                return Ok(false);
            }
            _ => {
                return Err(EvalError::invalid(format!(
                    "invariant `{}` must evaluate to Bool",
                    acc.inv.qname
                )));
            }
        }
    }

    let (pname, vals) = &acc.domains[idx];
    for val in vals {
        env.insert(pname.clone(), EvalVal::Known(val.clone()));
        if recurse_tuples(acc, idx + 1, env)? {
            return Ok(true);
        }
    }
    env.remove(pname);
    Ok(false)
}

fn check_bound_subject_type(
    pname: &str,
    bsnap: &str,
    bsubj: &str,
    actual_type: &str,
    expected_ty: &ResolvedType,
) -> EvalResult<()> {
    let expected_q = match expected_ty {
        ResolvedType::Entity(q)
        | ResolvedType::Ref(q)
        | ResolvedType::Owned { target: q, .. }
        | ResolvedType::Arrow(q) => q.as_str(),
        other => {
            return Err(EvalError::usage(format!(
                "`--bind {pname}=@{bsnap}/{bsubj}` expected entity/arrow parameter, found `{other:?}`"
            )));
        }
    };
    if actual_type != expected_q {
        return Err(EvalError::usage(format!(
            "`--bind {pname}=@{bsnap}/{bsubj}` has type `{actual_type}`, expected `{expected_q}`"
        )));
    }
    Ok(())
}

fn matching_subjects_filtered(
    snap: &archsig_ir::IrSnapshot,
    ty: &ResolvedType,
    snap_id: &str,
    excluded: Option<&BTreeSet<String>>,
) -> EvalResult<Vec<IrValue>> {
    let target_q = match ty {
        ResolvedType::Entity(q)
        | ResolvedType::Ref(q)
        | ResolvedType::Owned { target: q, .. }
        | ResolvedType::Arrow(q) => q.as_str(),
        other => {
            return Err(EvalError::invalid(format!(
                "expected entity/arrow parameter type, got `{other:?}`"
            )));
        }
    };
    let Some(ids) = snap.subjects_by_type.get(target_q) else {
        return Ok(Vec::new());
    };
    Ok(ids
        .iter()
        .filter(|id| !excluded.is_some_and(|ex| ex.contains(*id)))
        .map(|id| IrValue::SubjectRef {
            snapshot: snap_id.to_owned(),
            subject: id.clone(),
        })
        .collect())
}

/// 有限型・エンティティ型の値集合を列挙する（量化式 `QuantDomain::Type` 用）。
pub fn enumerate_domain_values(
    ir: &UnifiedIr,
    snapshot_id: &str,
    ty: &ResolvedType,
    control: Option<&Control>,
) -> EvalResult<Vec<IrValue>> {
    enumerate_domain_values_filtered(ir, snapshot_id, ty, control, None)
}

/// 除外 subject 集合を適用して有限型・エンティティ型の値集合を列挙する。
pub fn enumerate_domain_values_filtered(
    ir: &UnifiedIr,
    snapshot_id: &str,
    ty: &ResolvedType,
    control: Option<&Control>,
    excluded: Option<&BTreeSet<String>>,
) -> EvalResult<Vec<IrValue>> {
    if let Some(ctl) = control {
        ctl.checkpoint(Checkpoint::FiniteIteration)
            .map_err(|s| EvalError::interrupted(s, "domain enumeration cancelled"))?;
    }
    let max_pts = ir.limits.max_enum_points;
    match ty {
        ResolvedType::Unit => Ok(vec![IrValue::Unit]),
        ResolvedType::Bool => Ok(vec![IrValue::Bool(false), IrValue::Bool(true)]),
        ResolvedType::Fp(p) => {
            let max_fp = ir.limits.max_fp_points.min(max_pts);
            let p_usize = usize::try_from(p).unwrap_or(usize::MAX);
            if p_usize > max_fp {
                return Err(EvalError::Undetermined {
                    code: UndeterminedCode::ResourceLimitExceeded,
                    detail: format!("Fp({p}) exceeds max_fp_points={max_fp}"),
                    missing_slots: BTreeSet::new(),
                });
            }
            Ok((0..p_usize)
                .map(|v| IrValue::Fp {
                    value: BigInt::from(v),
                    modulus: p.clone(),
                })
                .collect())
        }
        ResolvedType::Data(dq) => {
            let dt = ir
                .object_model
                .data_types
                .get(dq)
                .ok_or_else(|| EvalError::usage(format!("unknown data type `{dq}`")))?;
            if !dt.is_finite {
                return Err(EvalError::undetermined(
                    UndeterminedCode::FiniteEnumerationOutOfScope,
                    format!("data type `{dq}` is not finite"),
                ));
            }
            Ok(dt
                .ctors
                .iter()
                .map(|c| IrValue::Ctor {
                    path: c.qname.clone(),
                    args: Vec::new(),
                })
                .collect())
        }
        ResolvedType::Option(inner) => {
            let mut vals = vec![IrValue::None];
            for iv in enumerate_domain_values_filtered(ir, snapshot_id, inner, control, excluded)? {
                vals.push(IrValue::Some(Box::new(iv)));
            }
            Ok(vals)
        }
        ResolvedType::Entity(_)
        | ResolvedType::Ref(_)
        | ResolvedType::Owned { .. }
        | ResolvedType::Arrow(_) => {
            let snap = &ir.object_model.snapshots[snapshot_id];
            matching_subjects_filtered(snap, ty, snapshot_id, excluded)
        }
        other => Err(EvalError::undetermined(
            UndeterminedCode::FiniteEnumerationOutOfScope,
            format!("cannot finitely enumerate type `{other:?}`"),
        )),
    }
}
