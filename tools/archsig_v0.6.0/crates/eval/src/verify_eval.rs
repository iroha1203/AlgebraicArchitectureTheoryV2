//! 基本 Evaluator・全称展開・`--eval` / `--bind` / スナップショット解決。

use crate::domain_enum::{check_bound_subject_type, matching_subjects_filtered};
use crate::error::{EvalError, EvalResult};
use crate::expr::{EvalCtx, GuardedEval, eval_guarded_formula_classified_mut, eval_view_call};
use crate::value_ops::{EvalTrace, EvalVal, SlotKey, format_ir_value};
use archsig_common::control::{Checkpoint, Control};
use archsig_ir::{
    InvariantRole, IrInvariant, IrValue, IrView, ResourceLimitInfo, SnapshotOverlay,
    SourceLocation, UndeterminedCode, UnifiedIr, provenance_to_location,
};
use archsig_lang::check::archmap::DefaultSnapshotResolution;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::atomic::{AtomicUsize, Ordering};

pub use crate::domain_enum::{enumerate_domain_values, enumerate_domain_values_filtered};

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
        limit_info: Option<ResourceLimitInfo>,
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
        DefaultSnapshotResolution::Ambiguous(ids) => {
            Err(EvalError::ambiguous_default_snapshot(format!(
                "ambiguous default snapshot across branches [{}]; pass `--snapshot`",
                ids.join(", ")
            )))
        }
        DefaultSnapshotResolution::None => Err(EvalError::usage(
            "workspace has no snapshot to select; pass `--snapshot`",
        )),
    }
}

/// 対象 Law の短い名前または完全修飾名を IR 内の `IrInvariant` へ解決する。
pub fn resolve_invariant<'a>(ir: &'a UnifiedIr, target: &str) -> EvalResult<&'a IrInvariant> {
    archsig_ir::resolve_named_decl_fmt(
        &ir.constraint_system.invariants,
        target,
        "target",
        "invariant target",
        Some("use `Module.name`"),
    )
    .map(|(_, inv)| inv)
    .map_err(|e| EvalError::usage(e.message))
}

/// 対象 `view` を短い名前または完全修飾名から解決する。
pub fn resolve_view_decl<'a>(ir: &'a UnifiedIr, target: &str) -> EvalResult<&'a IrView> {
    archsig_ir::resolve_named_decl_fmt(
        &ir.visibility_cover.views,
        target,
        "target",
        "view target",
        Some("use `Module.name`"),
    )
    .map(|(_, v)| v)
    .map_err(|e| EvalError::usage(e.message))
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

    let jobs = jobs.max(1);
    let mut results = Vec::with_capacity(selected.len());
    for inv in selected {
        let sctx = SingleInvariantCtx {
            ir,
            snap_id: &snap_id,
            using_schemas: &snap.using_schemas,
            inv,
            opts,
            control,
            jobs,
            limit,
        };
        let status = evaluate_single_invariant(&sctx)?;
        results.push(InvariantEvalOutcome {
            qname: inv.qname.clone(),
            role: inv.role,
            status,
        });
    }
    Ok(results)
}

struct SingleInvariantCtx<'a> {
    ir: &'a UnifiedIr,
    snap_id: &'a str,
    using_schemas: &'a [String],
    inv: &'a IrInvariant,
    opts: &'a VerifyEvalOptions,
    control: Option<&'a Control>,
    jobs: usize,
    limit: ViolationLimit,
}

fn evaluate_single_invariant(sctx: &SingleInvariantCtx<'_>) -> EvalResult<InvariantStatus> {
    let SingleInvariantCtx {
        ir,
        snap_id,
        using_schemas,
        inv,
        opts,
        control,
        jobs,
        limit,
    } = *sctx;
    if !inv.scalar_params.is_empty() {
        return Ok(InvariantStatus::Undetermined {
            code: UndeterminedCode::FiniteEnumerationOutOfScope,
            missing_slots: BTreeSet::new(),
            detail: format!(
                "invariant `{}` requires symbolic scalar parameter(s); use `--future-req` or `--all-words`",
                inv.qname
            ),
            locations: Vec::new(),
            limit_info: None,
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
                limit_info: Some(ResourceLimitInfo::new(
                    "max_enum_points",
                    max_pts as u64,
                    total_tuples as u64,
                )),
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
        return evaluate_single_invariant_parallel(sctx, &param_domains, total_tuples);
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
        undet_acc: None,
        refuted: Vec::new(),
        total_violations: 0,
    };
    recurse_tuples(&mut rstate, 0, &mut env)?;
    let checked = rstate.checked;
    let not_applicable = rstate.not_applicable;
    let missing_acc = rstate.missing_acc;
    let unknown_locs = rstate.unknown_locs;
    let undet_acc = rstate.undet_acc;
    let refuted = rstate.refuted;
    let total_violations = rstate.total_violations;

    finalize_single_invariant_status(FinalizeInvariantInput {
        inv,
        refuted,
        total_violations,
        checked,
        not_applicable,
        missing_acc,
        unknown_locs,
        undet_acc,
    })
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

struct FinalizeInvariantInput<'a> {
    inv: &'a IrInvariant,
    refuted: Vec<(BTreeMap<String, EvalVal>, EvalTrace)>,
    total_violations: usize,
    checked: usize,
    not_applicable: usize,
    missing_acc: BTreeSet<SlotKey>,
    unknown_locs: BTreeSet<archsig_ir::ProvenanceRef>,
    undet_acc: Option<(UndeterminedCode, String, BTreeSet<SlotKey>)>,
}

fn finalize_single_invariant_status(
    input: FinalizeInvariantInput<'_>,
) -> EvalResult<InvariantStatus> {
    let FinalizeInvariantInput {
        inv,
        refuted,
        total_violations,
        checked,
        not_applicable,
        missing_acc,
        unknown_locs,
        undet_acc,
    } = input;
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
            limit_info: None,
        });
    }

    if let Some((code, detail, missing_slots)) = undet_acc {
        let locs: Vec<SourceLocation> = unknown_locs
            .iter()
            .filter_map(provenance_to_location)
            .collect();
        return Ok(InvariantStatus::Undetermined {
            code,
            missing_slots,
            detail,
            locations: locs,
            limit_info: None,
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
    first_undet: Option<(usize, UndeterminedCode, String, BTreeSet<SlotKey>)>,
    refuted: Vec<(usize, BTreeMap<String, EvalVal>, EvalTrace)>,
    total_violations: usize,
    first_non_int_err: Option<(usize, EvalError)>,
    interrupted: Option<EvalError>,
}

fn evaluate_single_invariant_parallel(
    sctx: &SingleInvariantCtx<'_>,
    param_domains: &[(String, Vec<IrValue>)],
    total_tuples: usize,
) -> EvalResult<InvariantStatus> {
    let SingleInvariantCtx {
        ir,
        snap_id,
        using_schemas,
        inv,
        opts,
        control,
        jobs,
        limit,
    } = *sctx;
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
                        match eval_single_invariant_tuple(&ctx, inv, &mut env) {
                            Ok((outcome, trace)) => match outcome {
                                TupleEvalOutcome::NotApplicable => {
                                    res.not_applicable += 1;
                                }
                                TupleEvalOutcome::UnknownGuard(missing_slots) => {
                                    res.missing_acc.extend(missing_slots);
                                    res.unknown_locs.extend(trace.accessed_provenances);
                                }
                                TupleEvalOutcome::Passed => {
                                    res.checked += 1;
                                }
                                TupleEvalOutcome::Violated => {
                                    res.checked += 1;
                                    res.total_violations += 1;
                                    if stop_on_first {
                                        earliest_ref.fetch_min(tuple_idx, Ordering::AcqRel);
                                        res.refuted.push((tuple_idx, env.clone(), trace));
                                        break 'chunk_loop;
                                    } else if res.refuted.len() < cap {
                                        res.refuted.push((tuple_idx, env.clone(), trace));
                                    }
                                }
                                TupleEvalOutcome::UnknownVal(missing_slots) => {
                                    res.checked += 1;
                                    res.missing_acc.extend(missing_slots);
                                    res.unknown_locs.extend(trace.accessed_provenances);
                                }
                                TupleEvalOutcome::SoftUndetermined(code, detail, missing_slots) => {
                                    res.missing_acc.extend(missing_slots.iter().cloned());
                                    res.unknown_locs.extend(trace.accessed_provenances);
                                    if res.first_undet.is_none() {
                                        res.first_undet =
                                            Some((tuple_idx, code, detail, missing_slots));
                                    }
                                }
                            },
                            Err(e @ EvalError::Interrupted { .. }) => {
                                res.interrupted = Some(e);
                                break 'chunk_loop;
                            }
                            Err(e) => {
                                res.first_non_int_err = Some((tuple_idx, e));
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
    let mut first_undet: Option<(usize, UndeterminedCode, String, BTreeSet<SlotKey>)> = None;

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
        if let Some((idx, code, detail, ms)) = w.first_undet
            && first_undet.as_ref().is_none_or(|(b_idx, ..)| idx < *b_idx)
        {
            first_undet = Some((idx, code, detail, ms));
        }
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
    finalize_single_invariant_status(FinalizeInvariantInput {
        inv,
        refuted: kept,
        total_violations: eff_total,
        checked,
        not_applicable,
        missing_acc,
        unknown_locs,
        undet_acc: first_undet.map(|(_, c, d, m)| (c, d, m)),
    })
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
    undet_acc: Option<(UndeterminedCode, String, BTreeSet<SlotKey>)>,
    refuted: Vec<(BTreeMap<String, EvalVal>, EvalTrace)>,
    total_violations: usize,
}

enum TupleEvalOutcome {
    NotApplicable,
    UnknownGuard(BTreeSet<SlotKey>),
    Passed,
    Violated,
    UnknownVal(BTreeSet<SlotKey>),
    SoftUndetermined(UndeterminedCode, String, BTreeSet<SlotKey>),
}

fn eval_single_invariant_tuple(
    ctx: &EvalCtx<'_>,
    inv: &IrInvariant,
    env: &mut BTreeMap<String, EvalVal>,
) -> EvalResult<(TupleEvalOutcome, EvalTrace)> {
    let mut trace = EvalTrace::default();
    let val = match eval_guarded_formula_classified_mut(
        ctx,
        inv.when_expr.as_ref(),
        &inv.body,
        env,
        &mut trace,
    ) {
        Ok(GuardedEval::NotApplicable) => {
            return Ok((TupleEvalOutcome::NotApplicable, trace));
        }
        Ok(GuardedEval::UnknownGuard { missing_slots }) => {
            return Ok((TupleEvalOutcome::UnknownGuard(missing_slots), trace));
        }
        Ok(GuardedEval::Evaluated(v)) => v,
        Err(EvalError::Undetermined {
            code,
            detail,
            missing_slots,
            ..
        }) if code != UndeterminedCode::ResourceLimitExceeded => {
            return Ok((
                TupleEvalOutcome::SoftUndetermined(code, detail, missing_slots),
                trace,
            ));
        }
        Err(e) => return Err(e),
    };
    let outcome = match val {
        EvalVal::Known(IrValue::Bool(true)) => TupleEvalOutcome::Passed,
        EvalVal::Known(IrValue::Bool(false)) => TupleEvalOutcome::Violated,
        EvalVal::Unknown { missing_slots } => TupleEvalOutcome::UnknownVal(missing_slots),
        _ => {
            return Err(EvalError::invalid(format!(
                "invariant `{}` must evaluate to Bool",
                inv.qname
            )));
        }
    };
    Ok((outcome, trace))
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
        let (outcome, trace) = eval_single_invariant_tuple(acc.ctx, acc.inv, env)?;
        match outcome {
            TupleEvalOutcome::NotApplicable => {
                acc.not_applicable += 1;
                return Ok(false);
            }
            TupleEvalOutcome::UnknownGuard(missing_slots) => {
                acc.missing_acc.extend(missing_slots);
                acc.unknown_locs.extend(trace.accessed_provenances);
                return Ok(false);
            }
            TupleEvalOutcome::Passed => {
                acc.checked += 1;
                return Ok(false);
            }
            TupleEvalOutcome::Violated => {
                acc.checked += 1;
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
            TupleEvalOutcome::UnknownVal(missing_slots) => {
                acc.checked += 1;
                acc.missing_acc.extend(missing_slots);
                acc.unknown_locs.extend(trace.accessed_provenances);
                return Ok(false);
            }
            TupleEvalOutcome::SoftUndetermined(code, detail, missing_slots) => {
                acc.missing_acc.extend(missing_slots.iter().cloned());
                acc.unknown_locs.extend(trace.accessed_provenances);
                if acc.undet_acc.is_none() {
                    acc.undet_acc = Some((code, detail, missing_slots));
                }
                return Ok(false);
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
