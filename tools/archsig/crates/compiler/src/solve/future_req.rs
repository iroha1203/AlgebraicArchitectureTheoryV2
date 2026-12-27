//! 経路 7: `solve --future-req <inv>` → `multi_lift` (`future_req`: 1 次持ち上げ障害・Fitting チャート・表示比較)。

use crate::poly_lower::{PolyLowerError, detect_coeff_domain};
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, actions_for_undetermined, eval_err_to_ir,
    finalize_compute_outcome, finalize_interrupted, handle_eval_err_or_undet,
    make_guarded_undetermined_finding, make_resource_limit_finding, map_silence_reason,
    raw_slots_to_keys, run_shigure_guarded, run_shigure_validated, shigure_checks_to_ir,
    silence_reason_guarded_operations, silence_reason_limit_info, silence_reason_unobserved_slots,
    slot_keys_to_missing_slots,
};
use crate::solve::SolveRequest;
use crate::solve::future_req_lower::{FreqErrKind, FutureReqSpecArgs, build_future_req_spec};
use archsig_eval::{SlotKey, resolve_invariant};
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    BackendKind, CandidateEntry, EvidenceDoc, Finding, FindingCode, FindingKind, HumanGate,
    InvariantRole, IrChange, IrChangeClause, IrError, IrInvariant, IrResult, NextAction,
    ProofScopeKind, ResourceLimitInfo, ResponseEnvelope, Severity, TypedExpr, UndeterminedCode,
    UnifiedIr, Verdict, WireJson,
};
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::ir::multi_lift::{MultiLiftNamedVecSpec, validate_multi_lift_task};
use archsig_shigure::ir::result::Verdict as ShVerdict;
use archsig_shigure::ir::term::{CoeffDomain, ScalarLit};
use archsig_shigure::solve_multi_lift_task;
use num_bigint::BigInt;
use std::collections::{BTreeMap, BTreeSet};

pub fn run_solve_future_req(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    ch: &IrChange,
    canon: &str,
    cache_key: Option<&CommandCacheKey>,
    req: &SolveRequest,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let crate::solve::SolveMode::FutureReq {
        target: target_inv_name,
        extra_targets,
        req_dirs: raw_req_dirs,
        compare_laws,
        rational_relax,
    } = &req.mode
    else {
        return Err(IrError::usage(
            "invalid_mode",
            "expected `--future-req` solve mode",
        ));
    };
    let resolve_freq_target = |raw_name: &str| -> IrResult<&IrInvariant> {
        let resolved_name = if let Some(lm) = &req.law_module
            && !raw_name.contains('.')
            && ctx
                .ir
                .constraint_system
                .invariants
                .contains_key(&format!("{lm}.{raw_name}"))
        {
            format!("{lm}.{raw_name}")
        } else {
            raw_name.to_owned()
        };
        let inv = resolve_invariant(ctx.ir, &resolved_name).map_err(eval_err_to_ir)?;
        // 明示的なモジュール修飾（`OtherMod.req`）があればクロスモジュール参照を許可する。
        if !raw_name.contains('.')
            && let Some(lm) = &req.law_module
            && inv.module != *lm
        {
            return Err(IrError::usage(
                "target_law_module_mismatch",
                format!(
                    "`--future-req {}` belongs to law module `{}`, not `--law-module {lm}`",
                    inv.qname, inv.module
                ),
            ));
        }
        Ok(inv)
    };
    let freq_inv = resolve_freq_target(target_inv_name)?;
    let mut extra_freq_invs: Vec<&IrInvariant> = Vec::with_capacity(extra_targets.len());
    for et in extra_targets {
        extra_freq_invs.push(resolve_freq_target(et)?);
    }

    let mut all_freq_names = vec![freq_inv.qname.clone()];
    for ei in &extra_freq_invs {
        all_freq_names.push(ei.qname.clone());
    }
    let inputs_doc = WireJson::obj([
        ("change", WireJson::Str(ch.qname.clone())),
        ("snapshot", WireJson::Str(snap_id.to_owned())),
        ("future_req", WireJson::Str(freq_inv.qname.clone())),
        (
            "future_reqs",
            WireJson::Arr(all_freq_names.into_iter().map(WireJson::Str).collect()),
        ),
        ("rational_relax", WireJson::Bool(*rational_relax)),
    ]);

    let mut req_vars: Vec<String> = Vec::new();
    let mut req_var_seen: BTreeSet<String> = BTreeSet::new();
    for inv in std::iter::once(freq_inv).chain(extra_freq_invs.iter().copied()) {
        for (n, _) in &inv.scalar_params {
            if req_var_seen.insert(n.clone()) {
                req_vars.push(n.clone());
            }
        }
    }
    if req_vars.is_empty() {
        return finalize_freq_undet(FreqUndetArgs {
            ctx,
            snap_id,
            canon,
            cache_key,
            inv_qname: &freq_inv.qname,
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            limit_info: None,
            detail: format!(
                "invariant `{}` has no future requirement scalar parameter(s)",
                freq_inv.qname
            ),
            missing_slots: BTreeSet::new(),
            guarded_operations: Vec::new(),
            acts: Vec::new(),
            inputs_doc,
        });
    }

    let req_set: BTreeSet<&str> = req_vars.iter().map(String::as_str).collect();
    for k in raw_req_dirs.keys() {
        if !req_set.contains(k.as_str()) {
            return Err(IrError::usage(
                "unknown_req_dir_var",
                format!(
                    "`--req-dir` references unknown scalar parameter `{k}` (expected one of: {})",
                    req_vars.join(", ")
                ),
            ));
        }
    }

    let internal_vars: Vec<String> = ch
        .params
        .iter()
        .filter(|(_, ty)| matches!(ty, ResolvedType::Z | ResolvedType::Q | ResolvedType::Fp(_)))
        .map(|(n, _)| n.clone())
        .collect();
    if internal_vars.is_empty() {
        return finalize_freq_undet(FreqUndetArgs {
            ctx,
            snap_id,
            canon,
            cache_key,
            inv_qname: &freq_inv.qname,
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            limit_info: None,
            detail: format!(
                "change `{}` has no scalar internal adjustment variables for `--future-req`",
                ch.qname
            ),
            missing_slots: BTreeSet::new(),
            guarded_operations: Vec::new(),
            acts: Vec::new(),
            inputs_doc,
        });
    }

    if !ch.invertible_exprs.is_empty() {
        return finalize_freq_undet(FreqUndetArgs {
            ctx,
            snap_id,
            canon,
            cache_key,
            inv_qname: &freq_inv.qname,
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            limit_info: None,
            detail: format!(
                "change `{}` has `invertible` open conditions not supported by `--future-req`",
                ch.qname
            ),
            missing_slots: BTreeSet::new(),
            guarded_operations: Vec::new(),
            acts: Vec::new(),
            inputs_doc,
        });
    }

    let req_set_owned: BTreeSet<String> = req_vars.iter().cloned().collect();
    for iv in &internal_vars {
        if req_set_owned.contains(iv) {
            return Err(IrError::usage(
                "parameter_name_collision",
                format!("internal variable `{iv}` collides with requirement parameter name"),
            ));
        }
    }

    // 対象モジュール群（ch モジュール + future_req モジュール + --compare-law モジュール）から係数環を判定
    let comp_invs = collect_compare_invs(ctx, compare_laws)?;
    let comp_mods: BTreeSet<&str> = compare_laws.iter().map(String::as_str).collect();
    let mut base_invs: Vec<&IrInvariant> = if req.targets.is_empty() {
        ctx.ir
            .constraint_system
            .invariants
            .values()
            .filter(|i| {
                i.role == InvariantRole::Required
                    && i.scalar_params.is_empty()
                    && !comp_mods.contains(i.module.as_str())
                    && req.law_module.as_deref().is_none_or(|lm| i.module == lm)
            })
            .collect()
    } else {
        let mut out = Vec::new();
        for t in &req.targets {
            let inv = resolve_invariant(ctx.ir, t).map_err(eval_err_to_ir)?;
            if !out.iter().any(|b: &&IrInvariant| b.qname == inv.qname) {
                out.push(inv);
            }
        }
        out
    };
    for decl in &ch.fixed_decls {
        if let Ok(inv) = resolve_invariant(ctx.ir, decl)
            && !base_invs.iter().any(|b| b.qname == inv.qname)
        {
            base_invs.push(inv);
        }
    }

    let domain = match detect_future_req_domain(ctx.ir, ch, freq_inv, &base_invs, &comp_invs) {
        Ok(d) => d,
        Err(PolyLowerError::UnsupportedCoeffDomain(msg)) => {
            return finalize_freq_undet(FreqUndetArgs {
                ctx,
                snap_id,
                canon,
                cache_key,
                inv_qname: &freq_inv.qname,
                code: UndeterminedCode::UnsupportedCoeffRing,
                limit_info: None,
                detail: msg,
                missing_slots: BTreeSet::new(),
                guarded_operations: Vec::new(),
                acts: Vec::new(),
                inputs_doc,
            });
        }
        Err(e) => {
            return finalize_freq_undet(FreqUndetArgs {
                ctx,
                snap_id,
                canon,
                cache_key,
                inv_qname: &freq_inv.qname,
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                limit_info: None,
                detail: e.message(),
                missing_slots: BTreeSet::new(),
                guarded_operations: Vec::new(),
                acts: Vec::new(),
                inputs_doc,
            });
        }
    };

    // 非体係数（Z 等）は `--rational-relax` 明示指定時のみ Q 接空間緩和を許可し、それ以外は `unsupported_coeff_ring`
    let relaxed_z_to_q = matches!(domain, CoeffDomain::Z) && *rational_relax;
    let domain = if relaxed_z_to_q {
        CoeffDomain::Q
    } else if !matches!(domain, CoeffDomain::Q | CoeffDomain::Fp(_)) {
        return finalize_freq_undet(FreqUndetArgs {
            ctx,
            snap_id,
            canon,
            cache_key,
            inv_qname: &freq_inv.qname,
            code: UndeterminedCode::UnsupportedCoeffRing,
            limit_info: None,
            detail: format!(
                "`--future-req` requires a field coefficient domain (`Q` or `Fp(p)`), found `{domain}` (pass `--rational-relax` for Q tangent relaxation over `Z`)"
            ),
            missing_slots: BTreeSet::new(),
            guarded_operations: Vec::new(),
            acts: Vec::new(),
            inputs_doc,
        });
    } else {
        domain
    };

    let mut combined_base_invs = base_invs.clone();
    for ei in &extra_freq_invs {
        if !combined_base_invs.iter().any(|b| b.qname == ei.qname) {
            combined_base_invs.push(*ei);
        }
    }

    let req_dirs = parse_req_directions(&req_vars, raw_req_dirs, &domain)?;

    let spec = match build_future_req_spec(FutureReqSpecArgs {
        ctx,
        snap_id,
        ch,
        freq_inv,
        base_invs: &combined_base_invs,
        comp_invs: &comp_invs,
        req_vars: &req_vars,
        internal_vars: &internal_vars,
        requirements: req_dirs,
        domain: &domain,
        req,
    }) {
        Ok(s) => s,
        Err(FreqErrKind::Error(e)) => return Err(e),
        Err(FreqErrKind::Interrupted(signal, detail)) => {
            return finalize_interrupted(
                ctx,
                "solve",
                canon,
                signal,
                detail,
                vec![BackendKind::MultiLift],
                inputs_doc,
            );
        }
        Err(FreqErrKind::Undetermined {
            code,
            limit_info,
            detail,
            missing_slots,
        }) => {
            let acts = if code == UndeterminedCode::UnobservedDependency {
                vec![NextAction::RunCommand {
                    command: format!("archsig plan-obs --snapshot {snap_id}"),
                    reason: "unobserved slots block future-req lift analysis".to_owned(),
                }]
            } else {
                actions_for_undetermined(code, limit_info.as_ref(), &detail)
            };
            return finalize_freq_undet(FreqUndetArgs {
                ctx,
                snap_id,
                canon,
                cache_key,
                inv_qname: &freq_inv.qname,
                code,
                limit_info,
                detail,
                missing_slots,
                guarded_operations: Vec::new(),
                acts,
                inputs_doc,
            });
        }
    };

    let sh_out = match run_shigure_validated(ctx.ir, ctx.control, "multi_lift_validation", || {
        validate_multi_lift_task(spec)
    })
    .and_then(|checked| {
        run_shigure_guarded(ctx.ir, ctx.control, || solve_multi_lift_task(&checked))
    }) {
        Ok(o) => o,
        Err(e) => {
            return handle_eval_err_or_undet(
                ctx,
                "solve",
                canon,
                vec![BackendKind::MultiLift],
                inputs_doc,
                e,
            );
        }
    };

    let checks = shigure_checks_to_ir(&sh_out.applicability);
    let mut certs = BTreeMap::new();
    let mut findings = Vec::new();
    let mut candidates = Vec::new();

    if let Some(ml) = &sh_out.multi_lift()
        && let Some(fr) = &ml.future_req
    {
        let wire = fr.to_json();
        certs.insert("future_req".to_owned(), wire);
        if let Some(reuse_w) = crate::solve::reuse::build_future_req_reusable_structure(
            crate::solve::reuse::FutureReqReuseBuildArgs {
                ctx,
                snap_id,
                ch,
                freq_inv,
                base_invs: &base_invs,
                comp_invs: &comp_invs,
                req_vars: &req_vars,
                internal_vars: &internal_vars,
                domain: &domain,
                is_linear: fr.is_linear,
                req,
            },
        ) {
            certs.insert("reusable_future_req".to_owned(), reuse_w);
        }
        for (ci, c) in fr.candidates.iter().enumerate() {
            let all_lift = c.requirement_lifts.iter().all(|r| r.liftable);
            let lost_count: usize = c
                .theory_comparisons
                .iter()
                .map(|tc| tc.lost_tangent_directions.len())
                .sum();
            let cand_wire = WireJson::obj([
                ("id", WireJson::Str(c.id.clone())),
                ("base_point_valid", WireJson::Bool(c.base_point_valid)),
                ("rank_jz", WireJson::Nat(c.rank_jz as u64)),
                ("torsor_dim", WireJson::Nat(c.torsor_dim as u64)),
                ("coker_jz_dim", WireJson::Nat(c.coker_jz_dim as u64)),
                ("smooth_chart_exists", WireJson::Bool(c.smooth_chart_exists)),
                (
                    "nonzero_minors",
                    WireJson::Nat(c.nonzero_minors.len() as u64),
                ),
            ]);
            candidates.push(CandidateEntry {
                index: ci,
                kind: "future_req_candidate".to_owned(),
                label: format!(
                    "{} (coker_dim={}, smooth={}, liftable={}, lost_dirs={lost_count})",
                    c.id, c.coker_jz_dim, c.smooth_chart_exists, all_lift
                ),
                cost: None,
                payload: cand_wire.clone(),
            });
            if !all_lift || !c.base_point_valid {
                findings.push(Finding {
                    id: format!("f_freq_obs_{ci}"),
                    kind: FindingKind::Obstruction,
                    severity: Severity::Blocking,
                    code: FindingCode::Domain(
                        archsig_ir::DomainFindingCode::FutureReqLiftObstructed,
                    ),
                    title: format!(
                        "将来要求 1 次持ち上げ障害（candidate={}, coker(J_z) 次元={}, smooth_chart={}）",
                        c.id, c.coker_jz_dim, c.smooth_chart_exists
                    ),
                    detail: cand_wire,
                    locations: Vec::new(),
                });
            }
            for tc in &c.theory_comparisons {
                if !tc.lost_tangent_directions.is_empty() {
                    findings.push(Finding {
                        id: format!("f_freq_tc_{ci}_{}", tc.name),
                        kind: FindingKind::Obstruction,
                        severity: Severity::Warning,
                        code: FindingCode::Domain(
                            archsig_ir::DomainFindingCode::FutureReqLostTangentDirections,
                        ),
                        title: format!(
                            "理論比較 `{}` により {} 本の接方向が失われます",
                            tc.name,
                            tc.lost_tangent_directions.len()
                        ),
                        detail: WireJson::obj([
                            ("name", WireJson::Str(tc.name.clone())),
                            ("old_tangent_dim", WireJson::Nat(tc.old_tangent_dim as u64)),
                            ("new_tangent_dim", WireJson::Nat(tc.new_tangent_dim as u64)),
                            (
                                "lost_tangent_count",
                                WireJson::Nat(tc.lost_tangent_directions.len() as u64),
                            ),
                        ]),
                        locations: Vec::new(),
                    });
                }
            }
        }
    }

    let mut checks = checks;
    if relaxed_z_to_q {
        checks.push(archsig_ir::ApplicabilityCheck {
            name: "rational_relaxation_z_to_q".to_owned(),
            passed: true,
            detail: "explicit `--rational-relax` relaxed integer `Z` tangent space to `Q`"
                .to_owned(),
        });
    }
    let relax_suffix = if relaxed_z_to_q {
        " (explicit Z -> Q rational relaxation via --rational-relax)"
    } else {
        ""
    };

    match &sh_out.verdict {
        ShVerdict::Established => finalize_compute_outcome(
            ctx,
            cache_key,
            ComputeOutcomeArgs {
                command: "solve",
                canonical_args: canon,
                verdict: Verdict::Established,
                interrupt_kind: None,
                summary: format!(
                    "{}: first-order lift and smooth Fitting chart verified for future requirement `{}`",
                    ch.qname, freq_inv.qname
                ),
                findings,
                candidates,
                missing_slots: Vec::new(),
                next_actions: Vec::new(),
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                backends_used: vec![BackendKind::MultiLift],
                applicability_satisfied: true,
                bounded: false,
                vacuously_true_empty_fiber: false,
                reevaluation_verified: true,
                caveat: format!(
                    "tangent lift obstruction [J_t tau] in coker(J_z) & Fitting minor chart verified{relax_suffix}"
                ),
                applicability_checks: checks,
                certificates: certs,
                reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
                inputs_doc,
            },
        ),
        ShVerdict::Refuted => finalize_compute_outcome(
            ctx,
            cache_key,
            ComputeOutcomeArgs {
                command: "solve",
                canonical_args: canon,
                verdict: Verdict::Refuted,
                interrupt_kind: None,
                summary: format!(
                    "{}: future requirement `{}` cannot be lifted along requested tangent direction",
                    ch.qname, freq_inv.qname
                ),
                findings,
                candidates,
                missing_slots: Vec::new(),
                next_actions: vec![NextAction::AskHuman {
                    gate: HumanGate::ReviewConstraintsOrScope,
                    options: vec![
                        "expose_more_internal_vars".to_owned(),
                        "relax_future_req".to_owned(),
                    ],
                    reason: "nonzero cokernel obstruction [J_t tau] blocks smooth lift".to_owned(),
                }],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                backends_used: vec![BackendKind::MultiLift],
                applicability_satisfied: true,
                bounded: false,
                vacuously_true_empty_fiber: false,
                reevaluation_verified: true,
                caveat: format!(
                    "exact cokernel witness verified via RREF & dual-number lift{relax_suffix}"
                ),
                applicability_checks: checks,
                certificates: certs,
                reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
                inputs_doc,
            },
        ),
        ShVerdict::Undetermined(reason) => {
            let limit_info = silence_reason_limit_info(reason);
            let (code, detail, acts) = map_silence_reason(reason);
            let missing_slots =
                raw_slots_to_keys(Some(snap_id), silence_reason_unobserved_slots(reason));
            let guarded_operations = silence_reason_guarded_operations(reason).to_vec();
            finalize_freq_undet(FreqUndetArgs {
                ctx,
                snap_id,
                canon,
                cache_key,
                inv_qname: &freq_inv.qname,
                code,
                limit_info,
                detail,
                missing_slots,
                guarded_operations,
                acts,
                inputs_doc,
            })
        }
    }
}

struct FreqUndetArgs<'a> {
    ctx: &'a CompileCtx<'a>,
    snap_id: &'a str,
    canon: &'a str,
    cache_key: Option<&'a CommandCacheKey>,
    inv_qname: &'a str,
    code: UndeterminedCode,
    limit_info: Option<ResourceLimitInfo>,
    detail: String,
    missing_slots: BTreeSet<SlotKey>,
    guarded_operations: Vec<String>,
    acts: Vec<NextAction>,
    inputs_doc: WireJson,
}

fn finalize_freq_undet(args: FreqUndetArgs<'_>) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let FreqUndetArgs {
        ctx,
        snap_id,
        canon,
        cache_key,
        inv_qname,
        code,
        limit_info,
        detail,
        missing_slots,
        guarded_operations,
        acts,
        inputs_doc,
    } = args;
    let mslots = slot_keys_to_missing_slots(ctx.ir, snap_id, &missing_slots);
    let finding = if code == UndeterminedCode::ResourceLimitExceeded
        && let Some(info) = &limit_info
    {
        make_resource_limit_finding("f_freq_undet", detail.clone(), detail.clone(), info)
    } else if code == UndeterminedCode::GuardedOperationRequiresModelCheck {
        make_guarded_undetermined_finding(
            "f_freq_undet",
            detail.clone(),
            detail.clone(),
            guarded_operations,
            Some(snap_id),
        )
    } else {
        let mut extras = vec![("future_req", WireJson::Str(inv_qname.to_owned()))];
        if code == UndeterminedCode::UnobservedDependency || !mslots.is_empty() {
            extras.push((
                "missing_slots",
                WireJson::Arr(
                    crate::shigure_bridge::missing_slot_labels(&mslots)
                        .into_iter()
                        .map(WireJson::Str)
                        .collect(),
                ),
            ));
        }
        Finding {
            id: "f_freq_undet".to_owned(),
            kind: FindingKind::UndeterminedReason,
            severity: Severity::Blocking,
            code: FindingCode::Undetermined(code),
            title: detail.clone(),
            detail: archsig_ir::finding_detail::undetermined_detail_with_extras(
                code,
                detail.clone(),
                &extras,
            ),
            locations: Vec::new(),
        }
    };
    finalize_compute_outcome(
        ctx,
        cache_key,
        ComputeOutcomeArgs {
            command: "solve",
            canonical_args: canon,
            verdict: Verdict::Undetermined,
            interrupt_kind: None,
            summary: detail,
            findings: vec![finding],
            candidates: Vec::new(),
            missing_slots: mslots,
            next_actions: acts,
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used: vec![BackendKind::MultiLift],
            applicability_satisfied: false,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: false,
            caveat: "future requirement lift analysis could not proceed".to_owned(),
            applicability_checks: Vec::new(),
            certificates: BTreeMap::new(),
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(false))]),
            inputs_doc,
        },
    )
}

pub(crate) fn detect_future_req_domain(
    ir: &UnifiedIr,
    ch: &IrChange,
    freq_inv: &IrInvariant,
    base_invs: &[&IrInvariant],
    comp_invs: &[(String, Vec<&IrInvariant>)],
) -> Result<CoeffDomain, PolyLowerError> {
    let mut dom_exprs: Vec<&TypedExpr> = vec![&freq_inv.body];
    let mut dom_params = freq_inv.entity_params.clone();
    dom_params.extend(freq_inv.scalar_params.iter().cloned());
    dom_params.extend(ch.params.iter().cloned());
    for cl in &ch.clauses {
        match cl {
            IrChangeClause::Allow { value, .. } | IrChangeClause::Goal(value) => {
                dom_exprs.push(value);
            }
            _ => {}
        }
    }
    for inv in base_invs {
        dom_exprs.push(&inv.body);
        dom_params.extend(inv.entity_params.iter().cloned());
    }
    for (_, cinvs) in comp_invs {
        for inv in cinvs {
            dom_exprs.push(&inv.body);
            dom_params.extend(inv.entity_params.iter().cloned());
            dom_params.extend(inv.scalar_params.iter().cloned());
        }
    }
    detect_coeff_domain(&dom_exprs, &dom_params, ir)
}

pub(crate) fn collect_compare_invs<'a>(
    ctx: &'a CompileCtx<'_>,
    compare_laws: &[String],
) -> IrResult<Vec<(String, Vec<&'a IrInvariant>)>> {
    let mut out = Vec::with_capacity(compare_laws.len());
    for mod_name in compare_laws {
        let mut found: Vec<&IrInvariant> = ctx
            .ir
            .constraint_system
            .invariants
            .values()
            .filter(|i| i.module == *mod_name && i.role == InvariantRole::Required)
            .collect();
        if found.is_empty() {
            let has_module = ctx
                .ir
                .constraint_system
                .invariants
                .values()
                .any(|i| i.module == *mod_name)
                || ctx
                    .ir
                    .visibility_cover
                    .views
                    .values()
                    .any(|v| v.module == *mod_name)
                || ctx
                    .ir
                    .change_model
                    .changes
                    .values()
                    .any(|c| c.module == *mod_name);
            if !has_module {
                return Err(IrError::usage(
                    "unknown_compare_law",
                    format!("unknown law module `{mod_name}` in `--compare-law`"),
                ));
            }
        }
        found.sort_by(|a, b| a.qname.cmp(&b.qname));
        out.push((mod_name.clone(), found));
    }
    Ok(out)
}

fn parse_req_directions(
    req_vars: &[String],
    req_dirs: &BTreeMap<String, String>,
    domain: &CoeffDomain,
) -> IrResult<Vec<MultiLiftNamedVecSpec>> {
    let zero = match domain {
        CoeffDomain::Fp(p) => ScalarLit::fp(BigInt::from(0), p.clone())
            .ok_or_else(|| IrError::usage("invalid_modulus", "invalid prime modulus"))?,
        _ => ScalarLit::rat(BigInt::from(0), BigInt::from(1))
            .ok_or_else(|| IrError::usage("invalid_rat", "bad 0/1"))?,
    };
    let one = match domain {
        CoeffDomain::Fp(p) => ScalarLit::fp(BigInt::from(1), p.clone())
            .ok_or_else(|| IrError::usage("invalid_modulus", "invalid prime modulus"))?,
        _ => ScalarLit::rat(BigInt::from(1), BigInt::from(1))
            .ok_or_else(|| IrError::usage("invalid_rat", "bad 1/1"))?,
    };

    if req_dirs.is_empty() {
        return Ok(req_vars
            .iter()
            .map(|rv| {
                let mut vals = BTreeMap::new();
                for v in req_vars {
                    vals.insert(v.clone(), if v == rv { one.clone() } else { zero.clone() });
                }
                MultiLiftNamedVecSpec {
                    id: format!("dir_{rv}"),
                    values: vals,
                }
            })
            .collect());
    }

    let mut vals = BTreeMap::new();
    for rv in req_vars {
        if let Some(raw) = req_dirs.get(rv) {
            vals.insert(rv.clone(), parse_field_scalar_str(raw, domain)?);
        } else {
            vals.insert(rv.clone(), zero.clone());
        }
    }
    Ok(vec![MultiLiftNamedVecSpec {
        id: "dir_custom".to_owned(),
        values: vals,
    }])
}

fn parse_field_scalar_str(raw: &str, domain: &CoeffDomain) -> IrResult<ScalarLit> {
    let s = raw.trim();
    match domain {
        CoeffDomain::Q => {
            if let Some((a, b)) = s.split_once('/') {
                let num: BigInt = a.trim().parse().map_err(|_| {
                    IrError::usage("invalid_req_dir_value", format!("invalid Q scalar `{raw}`"))
                })?;
                let den: BigInt = b.trim().parse().map_err(|_| {
                    IrError::usage("invalid_req_dir_value", format!("invalid Q scalar `{raw}`"))
                })?;
                ScalarLit::rat(num, den).ok_or_else(|| {
                    IrError::usage(
                        "invalid_req_dir_value",
                        format!("zero denominator in `{raw}`"),
                    )
                })
            } else {
                let n: BigInt = s.parse().map_err(|_| {
                    IrError::usage("invalid_req_dir_value", format!("invalid Q scalar `{raw}`"))
                })?;
                ScalarLit::rat(n, BigInt::from(1)).ok_or_else(|| {
                    IrError::usage("invalid_req_dir_value", format!("invalid Q scalar `{raw}`"))
                })
            }
        }
        CoeffDomain::Fp(p) => {
            let n: BigInt = s.parse().map_err(|_| {
                IrError::usage(
                    "invalid_req_dir_value",
                    format!("invalid Fp scalar `{raw}`"),
                )
            })?;
            ScalarLit::fp(n, p.clone()).ok_or_else(|| {
                IrError::usage(
                    "invalid_req_dir_value",
                    format!("invalid Fp scalar `{raw}`"),
                )
            })
        }
        CoeffDomain::Z => Err(IrError::usage(
            "invalid_domain",
            "expected field scalar for `--req-dir`",
        )),
    }
}
