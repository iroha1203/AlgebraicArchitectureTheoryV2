//! `verify` パス 2：`partial`（全未決不変条件・全個体の三値論理＋超評価＋MUS 抽出）集約エンジン。

use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, actions_for_undetermined, finalize_compute_outcome,
    finalize_interrupted, handle_eval_err_or_undet, map_silence_reason, run_shigure_guarded,
    run_shigure_validated, shigure_checks_to_ir,
};
use crate::verify::partial_lower::{
    PartialSubjectPrep, build_missing_slot_entries, collect_snapshot_locations,
    collect_subject_locations, prepare_invariant_for_subject, resolve_subject_bindings,
};
use archsig_eval::{EvalError, InvariantEvalOutcome, InvariantStatus, SlotKey, VerifyEvalOptions};
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    ApplicabilityCheck, BackendKind, EvidenceDoc, Finding, FindingCode, FindingKind, IrInvariant,
    IrResult, MissingSlot, NextAction, ProofScopeKind, ResourceLimitInfo, ResponseEnvelope,
    Severity, UndeterminedCode, Verdict, WireJson,
};
use archsig_shigure::ir::partial::validate_partial_task;
use archsig_shigure::ir::result::Verdict as ShVerdict;
use archsig_shigure::solve_partial_task;
use std::collections::{BTreeMap, BTreeSet};

pub struct PartialVerifyArgs<'a> {
    pub snap_id: &'a str,
    pub canonical_args: &'a str,
    pub cache_key: Option<&'a CommandCacheKey>,
    pub eval_outcomes: &'a [InvariantEvalOutcome],
    pub all_target_invs: Vec<&'a IrInvariant>,
    pub extra_not_applicable: usize,
    pub extra_certificates: BTreeMap<String, WireJson>,
    pub opts: &'a VerifyEvalOptions,
    pub non_missing_undet: &'a [Finding],
    pub optional_warnings: &'a [Finding],
    pub include_optional: bool,
    pub unpreserved_open_refutation: Option<crate::verify::open_domain::OpenDomainReport>,
    pub jobs: usize,
}

fn build_partial_inputs_doc(snap_id: &str, include_optional: bool) -> WireJson {
    if include_optional {
        WireJson::obj([
            ("snapshot", WireJson::Str(snap_id.to_owned())),
            ("include_optional", WireJson::Bool(true)),
        ])
    } else {
        WireJson::obj([("snapshot", WireJson::Str(snap_id.to_owned()))])
    }
}

pub fn run_verify_partial_with_jobs(
    ctx: &CompileCtx<'_>,
    args: PartialVerifyArgs<'_>,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let PartialVerifyArgs {
        snap_id,
        canonical_args,
        cache_key,
        eval_outcomes,
        mut all_target_invs,
        extra_not_applicable,
        extra_certificates,
        opts,
        non_missing_undet,
        optional_warnings,
        include_optional,
        unpreserved_open_refutation,
        jobs,
    } = args;
    let mut missing_all: BTreeSet<SlotKey> = BTreeSet::new();
    let mut target_invs: Vec<&IrInvariant> = Vec::new();
    let mut seen_target_invs: BTreeSet<&str> = all_target_invs
        .iter()
        .map(|inv| inv.qname.as_str())
        .collect();
    let mut prior_not_applicable = extra_not_applicable;
    for out in eval_outcomes {
        if let Some(inv) = ctx.ir.constraint_system.invariants.get(&out.qname)
            && seen_target_invs.insert(inv.qname.as_str())
        {
            all_target_invs.push(inv);
        }
        if let InvariantStatus::Established {
            not_applicable_tuples,
            ..
        } = &out.status
        {
            prior_not_applicable += not_applicable_tuples;
        } else if let InvariantStatus::Undetermined {
            code,
            missing_slots,
            ..
        } = &out.status
            && (*code == UndeterminedCode::UnobservedDependency || !missing_slots.is_empty())
        {
            missing_all.extend(missing_slots.iter().cloned());
            if let Some(inv) = ctx.ir.constraint_system.invariants.get(&out.qname) {
                target_invs.push(inv);
            }
        }
    }

    let snap = &ctx.ir.object_model.snapshots[snap_id];
    let mut acc = PartialAgg::new(missing_all, prior_not_applicable);
    acc.undet_findings.extend(non_missing_undet.iter().cloned());
    if !non_missing_undet.is_empty() {
        acc.applicability_all = false;
        for out in eval_outcomes {
            if let InvariantStatus::Undetermined {
                code,
                limit_info,
                missing_slots,
                detail,
                ..
            } = &out.status
                && *code != UndeterminedCode::UnobservedDependency
                && missing_slots.is_empty()
            {
                if *code == UndeterminedCode::ResourceLimitExceeded {
                    acc.next_actions.extend(actions_for_undetermined(
                        *code,
                        limit_info.as_ref(),
                        detail,
                    ));
                } else if acc.next_actions.is_empty() {
                    acc.next_actions
                        .extend(actions_for_undetermined(*code, None, detail));
                }
            }
        }
    }

    if target_invs.is_empty() {
        return finalize_partial_result(
            ctx,
            snap_id,
            canonical_args,
            cache_key,
            acc,
            &all_target_invs,
            unpreserved_open_refutation,
            extra_certificates,
            optional_warnings,
            include_optional,
        );
    }

    enum PreparedSubject<'a> {
        BindingLimit {
            inv: &'a IrInvariant,
            limit_info: ResourceLimitInfo,
            detail: String,
        },
        Item {
            inv: &'a IrInvariant,
            subj_bind: Option<(String, String)>,
            outcome: Result<PartialSubjectPrep, String>,
        },
    }

    let mut prepared_items: Vec<PreparedSubject<'_>> = Vec::new();
    for inv in target_invs {
        let bindings =
            match resolve_subject_bindings(snap, inv, opts, ctx.ir.limits.max_enum_points) {
                Ok(bs) => bs,
                Err((limit_info, detail)) => {
                    prepared_items.push(PreparedSubject::BindingLimit {
                        inv,
                        limit_info,
                        detail,
                    });
                    continue;
                }
            };
        for subj_bind in bindings {
            let prep = prepare_invariant_for_subject(ctx, snap_id, inv, subj_bind.as_ref(), opts);
            if let Ok(PartialSubjectPrep::Interrupted { signal, detail }) = prep {
                return finalize_interrupted(
                    ctx,
                    "verify",
                    canonical_args,
                    signal,
                    detail,
                    vec![BackendKind::Partial],
                    build_partial_inputs_doc(snap_id, include_optional),
                );
            }
            prepared_items.push(PreparedSubject::Item {
                inv,
                subj_bind,
                outcome: prep,
            });
        }
    }

    let mut compiled_indices = Vec::new();
    let mut checked_specs = Vec::new();
    for (idx, item) in prepared_items.iter().enumerate() {
        if let PreparedSubject::Item {
            outcome: Ok(PartialSubjectPrep::Compiled(spec)),
            ..
        } = item
        {
            match run_shigure_validated(ctx.ir, ctx.control, "partial_validation_error", || {
                validate_partial_task((**spec).clone())
            }) {
                Ok(checked) => {
                    compiled_indices.push(idx);
                    checked_specs.push(checked);
                }
                Err(e) => {
                    return handle_eval_err_or_undet(
                        ctx,
                        "verify",
                        canonical_args,
                        vec![BackendKind::Partial],
                        WireJson::obj([("snapshot", WireJson::Str(snap_id.to_owned()))]),
                        e,
                    );
                }
            }
        }
    }

    let mut solved_map: BTreeMap<
        usize,
        Result<archsig_shigure::ir::result::SolverOutcome, EvalError>,
    > = BTreeMap::new();
    if jobs > 1 && checked_specs.len() > 1 {
        let worker_count = jobs.min(checked_specs.len());
        let next_idx = std::sync::atomic::AtomicUsize::new(0);
        let results_buf: Vec<
            std::sync::Mutex<Option<Result<archsig_shigure::ir::result::SolverOutcome, EvalError>>>,
        > = (0..checked_specs.len())
            .map(|_| std::sync::Mutex::new(None))
            .collect();
        let shared_ctrl = ctx.control.shared();
        std::thread::scope(|scope| {
            for _ in 0..worker_count {
                let next_ref = &next_idx;
                let specs_ref = &checked_specs;
                let out_ref = &results_buf;
                let worker_shared = shared_ctrl.clone();
                let ir = ctx.ir;
                scope.spawn(move || {
                    let worker_ctrl = worker_shared.into_control();
                    loop {
                        let i = next_ref.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        let Some(checked) = specs_ref.get(i) else {
                            break;
                        };
                        let res =
                            run_shigure_guarded(ir, &worker_ctrl, || solve_partial_task(checked));
                        if let Ok(mut slot) = out_ref[i].lock() {
                            *slot = Some(res);
                        }
                    }
                });
            }
        });
        for (i, cell) in results_buf.into_iter().enumerate() {
            let res = cell
                .into_inner()
                .ok()
                .flatten()
                .unwrap_or_else(|| Err(EvalError::Ir("partial worker panicked".to_owned())));
            solved_map.insert(compiled_indices[i], res);
        }
    } else {
        for (i, checked) in checked_specs.iter().enumerate() {
            let res = run_shigure_guarded(ctx.ir, ctx.control, || solve_partial_task(checked));
            solved_map.insert(compiled_indices[i], res);
        }
    }

    let mut task_counter = 0usize;
    for (idx, item) in prepared_items.into_iter().enumerate() {
        match item {
            PreparedSubject::BindingLimit {
                inv,
                limit_info,
                detail,
            } => {
                acc.next_actions.extend(actions_for_undetermined(
                    UndeterminedCode::ResourceLimitExceeded,
                    Some(&limit_info),
                    &detail,
                ));
                let detail_doc = archsig_ir::finding_detail::undetermined_detail_with_extras(
                    UndeterminedCode::ResourceLimitExceeded,
                    detail,
                    &[
                        ("invariant", WireJson::Str(inv.qname.clone())),
                        ("target_kind", WireJson::Str("invariant".to_owned())),
                        ("limit_name", WireJson::Str(limit_info.limit_name.clone())),
                        ("limit", WireJson::Nat(limit_info.limit)),
                        ("observed", WireJson::Nat(limit_info.observed)),
                    ],
                );
                acc.push_non_contingent(
                    inv,
                    UndeterminedCode::ResourceLimitExceeded,
                    detail_doc,
                    snap_id,
                    None,
                    ctx,
                );
            }
            PreparedSubject::Item {
                inv,
                subj_bind,
                outcome,
            } => {
                let prep = match outcome {
                    Ok(p) => p,
                    Err(detail) => {
                        let detail_doc =
                            archsig_ir::finding_detail::undetermined_detail_with_extras(
                                UndeterminedCode::UnsupportedCompletionClass,
                                detail,
                                &[
                                    ("invariant", WireJson::Str(inv.qname.clone())),
                                    ("target_kind", WireJson::Str("invariant".to_owned())),
                                ],
                            );
                        acc.push_non_contingent(
                            inv,
                            UndeterminedCode::UnsupportedCompletionClass,
                            detail_doc,
                            snap_id,
                            subj_bind.as_ref(),
                            ctx,
                        );
                        continue;
                    }
                };
                match prep {
                    PartialSubjectPrep::VacuousTrue => {
                        acc.not_applicable_tuples += 1;
                    }
                    PartialSubjectPrep::AlreadyTrue => {}
                    PartialSubjectPrep::AlreadyFalse { detail } => {
                        acc.push_refuted_ground(inv, detail, snap_id, subj_bind.as_ref(), ctx);
                    }
                    PartialSubjectPrep::MissingInWhen { missing_slots } => {
                        acc.has_contingent = true;
                        acc.missing_all.extend(missing_slots);
                    }
                    PartialSubjectPrep::Interrupted { signal, detail } => {
                        return finalize_interrupted(
                            ctx,
                            "verify",
                            canonical_args,
                            signal,
                            detail,
                            vec![BackendKind::Partial],
                            WireJson::obj([("snapshot", WireJson::Str(snap_id.to_owned()))]),
                        );
                    }
                    PartialSubjectPrep::Undetermined(u) => {
                        acc.missing_all.extend(u.missing_slots.iter().cloned());
                        if u.code == UndeterminedCode::UnobservedDependency
                            && !u.missing_slots.is_empty()
                            && u.limit_info.is_none()
                        {
                            acc.has_contingent = true;
                        } else {
                            let fid = format!("f_partial_undet_{}", acc.undet_findings.len() + 1);
                            let mut locs =
                                collect_subject_locations(ctx.ir, snap_id, inv, subj_bind.as_ref());
                            if locs.is_empty() {
                                locs = collect_snapshot_locations(ctx.ir, &acc.missing_all);
                            }
                            let mut finding = if u.code == UndeterminedCode::ResourceLimitExceeded
                                && let Some(info) = &u.limit_info
                            {
                                crate::shigure_bridge::make_resource_limit_finding(
                                    fid,
                                    u.detail.clone(),
                                    u.detail.clone(),
                                    info,
                                )
                            } else if u.code == UndeterminedCode::GuardedOperationRequiresModelCheck
                            {
                                let ops = if u.guarded_operations.is_empty() {
                                    crate::shigure_bridge::collect_ir_guarded_operations(ctx.ir)
                                } else {
                                    u.guarded_operations
                                };
                                crate::shigure_bridge::make_guarded_undetermined_finding(
                                    fid,
                                    u.detail.clone(),
                                    u.detail.clone(),
                                    ops,
                                    Some(snap_id),
                                )
                            } else {
                                let mslots = build_missing_slot_entries(ctx.ir, &u.missing_slots);
                                crate::shigure_bridge::make_undetermined_finding(
                                    fid,
                                    u.code,
                                    u.detail.clone(),
                                    u.detail.clone(),
                                    &mslots,
                                )
                            };
                            finding.locations = locs;
                            acc.applicability_all = false;
                            acc.has_non_contingent = true;
                            acc.undet_findings.push(finding);
                            acc.next_actions.extend(
                                crate::shigure_bridge::actions_for_undetermined(
                                    u.code,
                                    u.limit_info.as_ref(),
                                    &u.detail,
                                ),
                            );
                        }
                    }
                    PartialSubjectPrep::Compiled(_) => {
                        let sh_res = solved_map.remove(&idx).unwrap_or_else(|| {
                            Err(EvalError::Ir("missing solved partial task".to_owned()))
                        });
                        let sh_out = match sh_res {
                            Ok(o) => o,
                            Err(e) => {
                                return crate::shigure_bridge::handle_eval_error(
                                    ctx,
                                    crate::shigure_bridge::EvalErrorHandleArgs {
                                        command: "verify",
                                        canonical_args,
                                        cache_key,
                                        snap_id: Some(snap_id),
                                        backends_used: vec![BackendKind::Partial],
                                        inputs_doc: if include_optional {
                                            WireJson::obj([
                                                ("snapshot", WireJson::Str(snap_id.to_owned())),
                                                ("include_optional", WireJson::Bool(true)),
                                            ])
                                        } else {
                                            WireJson::obj([(
                                                "snapshot",
                                                WireJson::Str(snap_id.to_owned()),
                                            )])
                                        },
                                    },
                                    e,
                                );
                            }
                        };

                        task_counter += 1;
                        let t_checks = shigure_checks_to_ir(&sh_out.applicability);
                        if !t_checks.iter().all(|c| c.passed) {
                            acc.applicability_all = false;
                        }
                        acc.checks.extend(t_checks);

                        let mut kleene_ok = false;
                        let mut mus_ok = false;
                        let mut truly_universal = false;
                        if let Some(p) = &sh_out.partial() {
                            kleene_ok = p.kleene_soundness_verified;
                            mus_ok = p.mus_verified;
                            truly_universal = !p.law_evaluations.is_empty()
                                && p.law_evaluations.iter().all(|l| l.supervaluation == "true");
                            acc.partial_certs.push(p.to_json());
                        }

                        match &sh_out.verdict {
                            ShVerdict::Refuted => {
                                acc.refuted_kleene_ok &= kleene_ok;
                                acc.refuted_mus_ok &= mus_ok;
                                let mus_str = sh_out
                                    .partial()
                                    .as_ref()
                                    .filter(|p| !p.minimal_inconsistent_subsets.is_empty())
                                    .map(|p| format!("MUS: {:?}", p.minimal_inconsistent_subsets))
                                    .unwrap_or_default();
                                let detail = if mus_str.is_empty() {
                                    format!(
                                        "invariant `{}` refuted across all admissible completions",
                                        inv.qname
                                    )
                                } else {
                                    format!(
                                        "invariant `{}` inconsistent under partial observation ({mus_str})",
                                        inv.qname
                                    )
                                };
                                let locs = collect_subject_locations(
                                    ctx.ir,
                                    snap_id,
                                    inv,
                                    subj_bind.as_ref(),
                                );
                                acc.refuted_findings.push((
                                    inv.qname.clone(),
                                    Finding {
                                        id: format!("f_partial_refuted_{task_counter}"),
                                        kind: FindingKind::Violation,
                                        severity: Severity::Blocking,
                                        code: FindingCode::Domain(
                                            archsig_ir::DomainFindingCode::PartialRefuted,
                                        ),
                                        title: format!(
                                            "`{}` が全補完または整合条件下で反証されました",
                                            inv.qname
                                        ),
                                        detail: archsig_ir::finding_detail::partial_refuted_detail(
                                            &inv.qname, detail,
                                        ),
                                        locations: locs,
                                    },
                                ));
                            }
                            ShVerdict::Established => {
                                if truly_universal {
                                    acc.established_kleene_ok &= kleene_ok;
                                    acc.established_count += 1;
                                } else {
                                    acc.has_contingent = true;
                                }
                            }
                            ShVerdict::Undetermined(reason) => {
                                let raw_slots =
                                    crate::shigure_bridge::silence_reason_unobserved_slots(reason);
                                let keys = crate::shigure_bridge::raw_slots_to_keys(
                                    Some(snap_id),
                                    raw_slots,
                                );
                                let mslots = crate::shigure_bridge::slot_keys_to_missing_slots(
                                    ctx.ir, snap_id, &keys,
                                );
                                acc.missing_all.extend(keys);
                                let (code, detail, acts) = map_silence_reason(reason);
                                acc.applicability_all = false;
                                acc.has_non_contingent = true;
                                acc.next_actions.extend(acts);
                                let mut locs = collect_subject_locations(
                                    ctx.ir,
                                    snap_id,
                                    inv,
                                    subj_bind.as_ref(),
                                );
                                if locs.is_empty() {
                                    locs = collect_snapshot_locations(ctx.ir, &acc.missing_all);
                                }
                                let mut finding = if code
                                    == UndeterminedCode::GuardedOperationRequiresModelCheck
                                {
                                    let g_ops =
                                        crate::shigure_bridge::silence_reason_guarded_operations(
                                            reason,
                                        );
                                    let ops = if g_ops.is_empty() {
                                        crate::shigure_bridge::collect_ir_guarded_operations(ctx.ir)
                                    } else {
                                        g_ops.to_vec()
                                    };
                                    crate::shigure_bridge::make_guarded_undetermined_finding(
                                        format!("f_partial_undet_{task_counter}"),
                                        detail.clone(),
                                        detail,
                                        ops,
                                        Some(snap_id),
                                    )
                                } else {
                                    Finding {
                                        id: format!("f_partial_undet_{task_counter}"),
                                        kind: FindingKind::UndeterminedReason,
                                        severity: Severity::Blocking,
                                        code: FindingCode::Undetermined(code),
                                        title: detail,
                                        detail:
                                            crate::shigure_bridge::silence_reason_to_finding_detail(
                                                reason, &mslots,
                                            ),
                                        locations: locs.clone(),
                                    }
                                };
                                finding.locations = locs;
                                acc.undet_findings.push(finding);
                            }
                        }
                    }
                }
            }
        }
    }

    finalize_partial_result(
        ctx,
        snap_id,
        canonical_args,
        cache_key,
        acc,
        &all_target_invs,
        unpreserved_open_refutation,
        extra_certificates,
        optional_warnings,
        include_optional,
    )
}

struct PartialAgg {
    missing_all: BTreeSet<SlotKey>,
    refuted_findings: Vec<(String, Finding)>,
    undet_findings: Vec<Finding>,
    next_actions: Vec<NextAction>,
    checks: Vec<ApplicabilityCheck>,
    partial_certs: Vec<WireJson>,
    applicability_all: bool,
    has_contingent: bool,
    has_non_contingent: bool,
    refuted_kleene_ok: bool,
    refuted_mus_ok: bool,
    established_kleene_ok: bool,
    established_count: usize,
    not_applicable_tuples: usize,
}

impl PartialAgg {
    fn new(missing_all: BTreeSet<SlotKey>, not_applicable_tuples: usize) -> Self {
        Self {
            missing_all,
            refuted_findings: Vec::new(),
            undet_findings: Vec::new(),
            next_actions: Vec::new(),
            checks: Vec::new(),
            partial_certs: Vec::new(),
            applicability_all: true,
            has_contingent: false,
            has_non_contingent: false,
            refuted_kleene_ok: true,
            refuted_mus_ok: true,
            established_kleene_ok: true,
            established_count: 0,
            not_applicable_tuples,
        }
    }

    fn push_non_contingent(
        &mut self,
        inv: &IrInvariant,
        code: UndeterminedCode,
        detail: WireJson,
        snap_id: &str,
        subj_bind: Option<&(String, String)>,
        ctx: &CompileCtx<'_>,
    ) {
        let idx = self.undet_findings.len() + 1;
        self.applicability_all = false;
        self.has_non_contingent = true;
        let mut locs = collect_subject_locations(ctx.ir, snap_id, inv, subj_bind);
        if locs.is_empty() {
            locs = collect_snapshot_locations(ctx.ir, &self.missing_all);
        }
        self.undet_findings.push(Finding {
            id: format!("f_partial_unsup_{idx}"),
            kind: FindingKind::UndeterminedReason,
            severity: Severity::Blocking,
            code: FindingCode::Undetermined(code),
            title: format!("`{}` の部分補完は未決定です", inv.qname),
            detail,
            locations: locs,
        });
    }

    fn push_refuted_ground(
        &mut self,
        inv: &IrInvariant,
        detail: String,
        snap_id: &str,
        subj_bind: Option<&(String, String)>,
        ctx: &CompileCtx<'_>,
    ) {
        let idx = self.refuted_findings.len() + 1;
        let locs = collect_subject_locations(ctx.ir, snap_id, inv, subj_bind);
        self.refuted_findings.push((
            inv.qname.clone(),
            Finding {
                id: format!("f_partial_ground_refuted_{idx}"),
                kind: FindingKind::Violation,
                severity: Severity::Blocking,
                code: FindingCode::Domain(archsig_ir::DomainFindingCode::InvariantViolated),
                title: detail.clone(),
                detail: archsig_ir::finding_detail::invariant_violated_detail(
                    &inv.qname,
                    &BTreeMap::new(),
                    detail,
                ),
                locations: locs,
            },
        ));
    }
}

#[allow(clippy::too_many_arguments)]
fn finalize_partial_result(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    canonical_args: &str,
    cache_key: Option<&CommandCacheKey>,
    mut acc: PartialAgg,
    all_target_invs: &[&IrInvariant],
    unpreserved_open_refutation: Option<crate::verify::open_domain::OpenDomainReport>,
    extra_certificates: BTreeMap<String, WireJson>,
    optional_warnings: &[Finding],
    include_optional: bool,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let partial_inputs_doc = || -> WireJson { build_partial_inputs_doc(snap_id, include_optional) };
    let mut missing_slot_entries: Vec<MissingSlot> =
        build_missing_slot_entries(ctx.ir, &acc.missing_all);
    missing_slot_entries.sort_by(|a, b| a.subject.cmp(&b.subject).then(a.field.cmp(&b.field)));

    let mut certs = extra_certificates;
    if acc.not_applicable_tuples > 0 {
        certs.insert(
            "ground_eval".to_owned(),
            WireJson::obj([(
                "not_applicable_tuples",
                WireJson::Nat(acc.not_applicable_tuples as u64),
            )]),
        );
    }
    if acc.partial_certs.len() == 1 {
        certs.insert("partial".to_owned(), acc.partial_certs.remove(0));
    } else if !acc.partial_certs.is_empty() {
        certs.insert(
            "partial".to_owned(),
            WireJson::obj([("tasks", WireJson::Arr(acc.partial_certs))]),
        );
    }

    if !acc.refuted_findings.is_empty() {
        let (refuted_findings, ref_report) =
            match crate::verify::open_domain::filter_open_domain_preserved_refutations(
                ctx,
                snap_id,
                acc.refuted_findings,
            )? {
                crate::verify::open_domain::OpenDomainRefutationFilter::Interrupted(
                    sig,
                    detail,
                ) => {
                    return finalize_interrupted(
                        ctx,
                        "verify",
                        canonical_args,
                        sig,
                        detail,
                        vec![BackendKind::Partial],
                        partial_inputs_doc(),
                    );
                }
                crate::verify::open_domain::OpenDomainRefutationFilter::AllUnpreserved {
                    report,
                } => {
                    let merged = match unpreserved_open_refutation {
                        Some(prev) => report.merge_uncovered(prev),
                        None => report,
                    };
                    if !missing_slot_entries.is_empty() && !acc.next_actions.iter().any(|a| {
                        matches!(
                            a,
                            NextAction::RunCommand { command, .. } if command.contains("plan-obs")
                        )
                    }) {
                        acc.next_actions.push(NextAction::RunCommand {
                            command: "archsig plan-obs --from <handle>".to_owned(),
                            reason: "plan minimal observations to resolve missing dependencies"
                                .to_owned(),
                        });
                    }
                    acc.undet_findings.extend(optional_warnings.iter().cloned());
                    return crate::verify::open_domain::finalize_open_domain_undetermined_with_extra(
                        ctx,
                        crate::verify::open_domain::OpenDomainUndetArgs {
                            snap_id,
                            canonical_args,
                            cache_key,
                            open_report: merged,
                            certificates: certs,
                            extra_checks: acc.checks,
                            backends_used: vec![BackendKind::Partial],
                            missing_slots: missing_slot_entries,
                            extra_findings: acc.undet_findings,
                            extra_next_actions: acc.next_actions,
                            include_optional,
                        },
                    );
                }
                crate::verify::open_domain::OpenDomainRefutationFilter::Preserved {
                    findings,
                    report,
                } => (findings, report),
            };
        let mut refuted_findings = refuted_findings;
        let summary = refuted_findings[0].title.clone();
        refuted_findings.extend(optional_warnings.iter().cloned());
        let reeval_ok = acc.refuted_kleene_ok && acc.refuted_mus_ok;
        if ref_report.has_any_forall {
            certs.insert(
                "open_domain".to_owned(),
                ref_report.to_certificate_wire_json(true),
            );
            acc.applicability_all &= ref_report.checks.iter().all(|c| c.passed);
            acc.checks.extend(ref_report.checks);
        }
        set_verify_outcomes_verdict(&mut certs, Verdict::Refuted);
        return finalize_compute_outcome(
            ctx,
            cache_key,
            ComputeOutcomeArgs {
                command: "verify",
                canonical_args,
                verdict: Verdict::Refuted,
                interrupt_kind: None,
                summary,
                findings: refuted_findings,
                candidates: Vec::new(),
                missing_slots: missing_slot_entries,
                next_actions: Vec::new(),
                scope_kind: ProofScopeKind::PartialEvaluation,
                backends_used: vec![BackendKind::Partial],
                applicability_satisfied: acc.applicability_all,
                bounded: false,
                vacuously_true_empty_fiber: false,
                reevaluation_verified: reeval_ok,
                caveat: "established as refuted by partial supervaluation / MUS".to_owned(),
                applicability_checks: acc.checks,
                certificates: certs,
                reevaluation_doc: WireJson::obj([
                    (
                        "kleene_soundness_verified",
                        WireJson::Bool(acc.refuted_kleene_ok),
                    ),
                    ("mus_verified", WireJson::Bool(acc.refuted_mus_ok)),
                ]),
                inputs_doc: partial_inputs_doc(),
            },
        );
    }

    if acc.has_contingent
        || acc.has_non_contingent
        || !acc.undet_findings.is_empty()
        || unpreserved_open_refutation.is_some()
        || (acc.established_count == 0 && !missing_slot_entries.is_empty())
    {
        if acc.has_contingent
            || (acc.undet_findings.is_empty()
                && unpreserved_open_refutation.is_none()
                && !missing_slot_entries.is_empty())
        {
            let msg = format!("unobserved slot(s) prevent definitive verification on `{snap_id}`");
            let slot_names = crate::shigure_bridge::missing_slot_labels(&missing_slot_entries);
            let locs = missing_slot_entries
                .iter()
                .flat_map(|m| m.suggested_locations.clone())
                .collect();
            acc.undet_findings.push(Finding {
                id: "f_unobserved".to_owned(),
                kind: FindingKind::UndeterminedReason,
                severity: Severity::Blocking,
                code: FindingCode::Undetermined(UndeterminedCode::UnobservedDependency),
                title: msg.clone(),
                detail: archsig_ir::finding_detail::unobserved_dependency_detail(
                    msg,
                    slot_names,
                    &[],
                ),
                locations: locs,
            });
        }
        if !missing_slot_entries.is_empty()
            && !acc.next_actions.iter().any(|a| {
                matches!(
                    a,
                    NextAction::RunCommand { command, .. } if command.contains("plan-obs")
                )
            })
        {
            acc.next_actions.push(NextAction::RunCommand {
                command: "archsig plan-obs --from <handle>".to_owned(),
                reason: "plan minimal observations to resolve missing dependencies".to_owned(),
            });
        }
        let open_report = crate::verify::open_domain::evaluate_open_domain_coverage(
            ctx,
            snap_id,
            all_target_invs,
        )?;
        if let Some((sig, detail)) = open_report.interrupted {
            return finalize_interrupted(
                ctx,
                "verify",
                canonical_args,
                sig,
                detail,
                vec![BackendKind::Partial],
                WireJson::obj([("snapshot", WireJson::Str(snap_id.to_owned()))]),
            );
        }
        let pos_uncovered = open_report.has_type_wide_forall && !open_report.all_covered;
        if let Some((code, limit_info, detail)) = open_report.undetermined.clone() {
            let f = if code == UndeterminedCode::ResourceLimitExceeded
                && let Some(info) = &limit_info
            {
                crate::shigure_silence::make_resource_limit_finding(
                    "f_open_domain_undet",
                    detail.clone(),
                    detail.clone(),
                    info,
                )
            } else {
                crate::shigure_silence::make_undetermined_finding(
                    "f_open_domain_undet",
                    code,
                    detail.clone(),
                    detail.clone(),
                    &missing_slot_entries,
                )
            };
            acc.undet_findings.push(f);
            acc.next_actions
                .extend(actions_for_undetermined(code, limit_info.as_ref(), &detail));
            acc.applicability_all = false;
            acc.checks.extend(open_report.checks);
        } else if let Some(unpres) = unpreserved_open_refutation {
            let combined = if pos_uncovered {
                unpres.merge_uncovered(open_report)
            } else {
                unpres
            };
            acc.undet_findings.insert(
                0,
                combined.build_uncovered_finding(ctx, snap_id, &missing_slot_entries),
            );
            acc.next_actions
                .extend(combined.build_next_actions(snap_id));
            certs.insert(
                "open_domain".to_owned(),
                combined.to_certificate_wire_json(false),
            );
            acc.applicability_all &= combined.checks.iter().all(|c| c.passed);
            acc.checks.extend(combined.checks);
        } else if pos_uncovered {
            acc.undet_findings.push(open_report.build_uncovered_finding(
                ctx,
                snap_id,
                &missing_slot_entries,
            ));
            acc.next_actions
                .extend(open_report.build_next_actions(snap_id));
            certs.insert(
                "open_domain".to_owned(),
                open_report.to_certificate_wire_json(false),
            );
            acc.applicability_all &= open_report.checks.iter().all(|c| c.passed);
            acc.checks.extend(open_report.checks);
        } else if open_report.has_any_forall {
            certs.insert(
                "open_domain".to_owned(),
                open_report.to_certificate_wire_json(false),
            );
            acc.checks.extend(open_report.checks);
        }
        let summary = acc
            .undet_findings
            .first()
            .map(|f| f.title.clone())
            .unwrap_or_else(|| format!("partial evaluation undetermined on `{snap_id}`"));
        acc.undet_findings.extend(optional_warnings.iter().cloned());
        set_verify_outcomes_verdict(&mut certs, Verdict::Undetermined);
        return finalize_compute_outcome(
            ctx,
            cache_key,
            ComputeOutcomeArgs {
                command: "verify",
                canonical_args,
                verdict: Verdict::Undetermined,
                interrupt_kind: None,
                summary,
                findings: acc.undet_findings,
                candidates: Vec::new(),
                missing_slots: missing_slot_entries,
                next_actions: acc.next_actions,
                scope_kind: ProofScopeKind::PartialEvaluation,
                backends_used: vec![BackendKind::Partial],
                applicability_satisfied: acc.applicability_all,
                bounded: false,
                vacuously_true_empty_fiber: false,
                reevaluation_verified: false,
                caveat: "unobserved dependencies or partial applicability limits remain".to_owned(),
                applicability_checks: acc.checks,
                certificates: certs,
                reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(false))]),
                inputs_doc: partial_inputs_doc(),
            },
        );
    }

    let open_report =
        crate::verify::open_domain::evaluate_open_domain_coverage(ctx, snap_id, all_target_invs)?;
    if let Some((sig, detail)) = open_report.interrupted {
        return finalize_interrupted(
            ctx,
            "verify",
            canonical_args,
            sig,
            detail,
            vec![BackendKind::Partial],
            partial_inputs_doc(),
        );
    }
    if open_report.undetermined.is_some()
        || (open_report.has_type_wide_forall && !open_report.all_covered)
    {
        set_verify_outcomes_verdict(&mut certs, Verdict::Undetermined);
        return crate::verify::open_domain::finalize_open_domain_undetermined_with_extra(
            ctx,
            crate::verify::open_domain::OpenDomainUndetArgs {
                snap_id,
                canonical_args,
                cache_key,
                open_report,
                certificates: certs,
                extra_checks: acc.checks,
                backends_used: vec![BackendKind::Partial],
                missing_slots: missing_slot_entries,
                extra_findings: optional_warnings.to_vec(),
                extra_next_actions: Vec::new(),
                include_optional,
            },
        );
    }
    if open_report.has_any_forall {
        certs.insert(
            "open_domain".to_owned(),
            open_report.to_certificate_wire_json(false),
        );
        acc.applicability_all &= open_report.checks.iter().all(|c| c.passed);
        acc.checks.extend(open_report.checks);
    }

    let opt_suffix = if optional_warnings.is_empty() {
        String::new()
    } else {
        format!(
            " (with {} optional advisory warning(s))",
            optional_warnings.len()
        )
    };
    let summary = if acc.not_applicable_tuples > 0 {
        format!(
            "all invariants hold across all valid completions of `{snap_id}` ({} not_applicable){opt_suffix}",
            acc.not_applicable_tuples
        )
    } else {
        format!("all invariants hold across all valid completions of `{snap_id}`{opt_suffix}")
    };
    set_verify_outcomes_verdict(&mut certs, Verdict::Established);
    finalize_compute_outcome(
        ctx,
        cache_key,
        ComputeOutcomeArgs {
            command: "verify",
            canonical_args,
            verdict: Verdict::Established,
            interrupt_kind: None,
            summary,
            findings: optional_warnings.to_vec(),
            candidates: Vec::new(),
            missing_slots: missing_slot_entries,
            next_actions: Vec::new(),
            scope_kind: ProofScopeKind::PartialEvaluation,
            backends_used: vec![BackendKind::Partial],
            applicability_satisfied: acc.applicability_all,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: acc.established_kleene_ok,
            caveat: "supervaluation true across all target invariants and subjects".to_owned(),
            applicability_checks: acc.checks,
            certificates: certs,
            reevaluation_doc: WireJson::obj([
                ("supervaluation_universal", WireJson::Bool(true)),
                (
                    "kleene_soundness_verified",
                    WireJson::Bool(acc.established_kleene_ok),
                ),
            ]),
            inputs_doc: partial_inputs_doc(),
        },
    )
}

fn set_verify_outcomes_verdict(certs: &mut BTreeMap<String, WireJson>, verdict: Verdict) {
    if let Some(WireJson::Obj(vo)) = certs.get_mut("verify_outcomes") {
        vo.insert(
            "overall_verdict".to_owned(),
            WireJson::Str(verdict.as_str().to_owned()),
        );
    }
}
