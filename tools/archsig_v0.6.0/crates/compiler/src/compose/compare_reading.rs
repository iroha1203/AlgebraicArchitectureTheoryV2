//! `compose --compare-reading`（モード 6: `--coarse`/`--fine`/`--correspondence`/`--coeff-target` による
//! `diagnostics` + `atlas` + `integer_obstruction` 零性反映・調和下界）。

use crate::compose::compare_reading_nerve::{
    LawComparisonOutcome, ReadingGraphs, build_complex_spec, build_module_nerve,
    build_nerve_graph_edges, build_reading_graphs_and_maps, check_law_compatibility_and_readouts,
    const_expr, is_graph_connected, try_lit_to_i64,
};
use crate::compose::{
    ComposeRequest, ComposeUndetArgs, cancelled_signal_from_condition,
    collect_module_required_invs, extend_inv_params, finalize_compose_undet, parse_coeff_target,
    resolve_correspondence_ir,
};
use crate::poly_lower::detect_coeff_domain;
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, build_shigure_provenance, eval_err_to_ir,
    finalize_compute_outcome, finalize_interrupted, handle_eval_err_or_undet,
    make_undetermined_finding, map_silence_reason, run_shigure_guarded, run_shigure_validated,
    shigure_checks_to_ir, slot_keys_to_missing_slots,
};
use archsig_eval::verify_eval::resolve_target_snapshot;
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    BackendKind, CandidateEntry, EvidenceDoc, Finding, FindingCode, FindingKind, IrError, IrResult,
    IrSnapshot, ProofScopeKind, ResponseEnvelope, Severity, UndeterminedCode, Verdict, WireJson,
};
use archsig_shigure::ir::atlas::{AtlasRefinementSpec, AtlasTaskSpec, validate_atlas_task};
use archsig_shigure::ir::diagnostics::{
    CoeffChangeComparisonSpec, CollisionComparisonSpec, DiagnosticsReadoutSpec,
    DiagnosticsTaskSpec, ExplicitZComplexSpec, StaticLawReadoutSpec, validate_diagnostics_task,
};
use archsig_shigure::ir::int_obs::{
    IntObsComplexSpec, IntObsPeriodBoundSpec, IntObsRepairCheckSpec, IntObsTaskSpec,
    IntObsZeroReflectionSpec, validate_int_obs_task,
};
use archsig_shigure::ir::provenance::MathClause;
use archsig_shigure::ir::result::{SolverOutcome, Verdict as ShVerdict};
use archsig_shigure::ir::term::{CoeffDomain, ScalarLit};
use archsig_shigure::{solve_atlas_task, solve_diagnostics_task, solve_integer_obstruction_task};
use std::collections::BTreeMap;

pub fn run_compare_reading(
    ctx: &CompileCtx<'_>,
    canon: &str,
    cache_key: Option<&CommandCacheKey>,
    req: &ComposeRequest,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let ComposeRequest::CompareReading {
        coarse,
        fine,
        correspondences,
        snapshots,
        coeff_target,
    } = req
    else {
        return Err(IrError::usage(
            "invalid_mode",
            "expected CompareReading compose mode",
        ));
    };
    let inputs_doc = WireJson::obj([
        ("mode", WireJson::Str("compare_reading".to_owned())),
        (
            "coarse",
            coarse
                .as_ref()
                .map_or(WireJson::Null, |s| WireJson::Str(s.clone())),
        ),
        (
            "fine",
            fine.as_ref()
                .map_or(WireJson::Null, |s| WireJson::Str(s.clone())),
        ),
        (
            "correspondences",
            WireJson::Arr(correspondences.iter().cloned().map(WireJson::Str).collect()),
        ),
        (
            "coeff_target",
            coeff_target
                .as_ref()
                .map_or(WireJson::Null, |s| WireJson::Str(s.clone())),
        ),
    ]);

    let coarse_mod = coarse.as_deref().ok_or_else(|| {
        IrError::usage(
            "missing_flag",
            "`compose --compare-reading` requires `--coarse <LawModule>`",
        )
    })?;
    let fine_mod = fine.as_deref().ok_or_else(|| {
        IrError::usage(
            "missing_flag",
            "`compose --compare-reading` requires `--fine <LawModule>`",
        )
    })?;

    let snap_opt: Option<&IrSnapshot> = if snapshots.len() > 1 {
        return Err(IrError::usage(
            "invalid_flag",
            "`compose --compare-reading` accepts at most one `--snapshot`",
        ));
    } else if snapshots.len() == 1 {
        let sid = resolve_target_snapshot(ctx.ir, Some(&snapshots[0])).map_err(eval_err_to_ir)?;
        ctx.ir.object_model.snapshots.get(&sid)
    } else if ctx.ir.object_model.snapshots.len() == 1 {
        ctx.ir.object_model.snapshots.values().next()
    } else {
        None
    };

    let coarse_invs = collect_module_required_invs(ctx.ir, coarse_mod);
    let fine_invs = collect_module_required_invs(ctx.ir, fine_mod);
    if coarse_invs.is_empty() && fine_invs.is_empty() {
        if let Some(res) =
            crate::compose::modular_domain::try_run_standalone_compare_reading_diagnostics(
                ctx,
                &crate::compose::modular_domain::StandaloneCompareDiagArgs {
                    canon,
                    cache_key,
                    coarse_mod,
                    fine_mod,
                    coeff_target: coeff_target.as_deref(),
                    snap_opt,
                    inputs_doc: &inputs_doc,
                },
            )?
        {
            return Ok(res);
        }
        return finalize_compose_undet(
            ctx,
            ComposeUndetArgs {
                canon,
                cache_key,
                backends: vec![BackendKind::Diagnostics],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                detail: format!(
                    "no required invariants found in coarse `{coarse_mod}` or fine `{fine_mod}`"
                ),
                locations: Vec::new(),
                next_actions: Vec::new(),
                inputs_doc,
            },
        );
    }

    let mut corrs = Vec::with_capacity(correspondences.len());
    for c in correspondences {
        corrs.push(resolve_correspondence_ir(ctx.ir, c)?);
    }

    let all_exprs: Vec<_> = fine_invs
        .iter()
        .chain(coarse_invs.iter())
        .map(|i| &i.body)
        .collect();
    let mut dom_params = Vec::new();
    extend_inv_params(&fine_invs, &mut dom_params);
    extend_inv_params(&coarse_invs, &mut dom_params);
    let base_domain = match detect_coeff_domain(&all_exprs, &dom_params, ctx.ir) {
        Ok(d) => d,
        Err(e) => {
            return finalize_compose_undet(
                ctx,
                ComposeUndetArgs {
                    canon,
                    cache_key,
                    backends: vec![BackendKind::Diagnostics],
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    code: UndeterminedCode::UnsupportedCoeffRing,
                    detail: e.message(),
                    locations: Vec::new(),
                    next_actions: Vec::new(),
                    inputs_doc,
                },
            );
        }
    };
    let target_domain = parse_coeff_target(coeff_target.as_deref(), CoeffDomain::Q)?;

    let coarse_nerve = build_module_nerve(ctx.ir, coarse_mod, &coarse_invs, "coarse", ctx.control)?;
    let fine_nerve = build_module_nerve(ctx.ir, fine_mod, &fine_invs, "fine", ctx.control)?;

    let ReadingGraphs {
        fine_verts,
        fine_edges,
        coarse_verts,
        coarse_sources,
        reading_pairs,
        chart_map,
        nerve_edge_map,
        nerve_face_map,
    } = match build_reading_graphs_and_maps(&fine_nerve, &coarse_nerve, &corrs) {
        Ok(g) => g,
        Err(detail) => {
            return finalize_compose_undet(
                ctx,
                ComposeUndetArgs {
                    canon,
                    cache_key,
                    backends: vec![BackendKind::Diagnostics],
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    detail,
                    locations: Vec::new(),
                    next_actions: Vec::new(),
                    inputs_doc,
                },
            );
        }
    };

    if fine_verts.len() >= 2 && !is_graph_connected(&fine_verts, &fine_edges) {
        return finalize_compose_undet(
            ctx,
            ComposeUndetArgs {
                canon,
                cache_key,
                backends: vec![BackendKind::Atlas],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                code: UndeterminedCode::DisconnectedGraphOutOfScope,
                detail: format!(
                    "fine reading graph in `{fine_mod}` is disconnected (|V|={}, |E|={})",
                    fine_verts.len(),
                    fine_edges.len()
                ),
                locations: Vec::new(),
                next_actions: Vec::new(),
                inputs_doc,
            },
        );
    }

    let prov = build_shigure_provenance(ctx.ir, vec![MathClause::G142A1]);
    if prov.origins.is_empty() {
        return finalize_compose_undet(
            ctx,
            ComposeUndetArgs {
                canon,
                cache_key,
                backends: vec![BackendKind::Diagnostics],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                detail: "compare-reading requires provenance origin on inputs".to_owned(),
                locations: Vec::new(),
                next_actions: Vec::new(),
                inputs_doc,
            },
        );
    }

    let law_cmp = check_law_compatibility_and_readouts(
        ctx.ir,
        &coarse_invs,
        &fine_invs,
        &reading_pairs,
        &base_domain,
        snap_opt,
        ctx.control,
    );
    let (law_names, static_laws) = match law_cmp {
        LawComparisonOutcome::Unsupported(detail) => {
            return finalize_compose_undet(
                ctx,
                ComposeUndetArgs {
                    canon,
                    cache_key,
                    backends: vec![BackendKind::Diagnostics],
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    detail,
                    locations: Vec::new(),
                    next_actions: Vec::new(),
                    inputs_doc,
                },
            );
        }
        LawComparisonOutcome::Interrupted(sig, detail) => {
            return finalize_interrupted(
                ctx,
                "compose",
                canon,
                sig,
                detail,
                vec![BackendKind::Diagnostics],
                inputs_doc,
            );
        }
        LawComparisonOutcome::Undet {
            code,
            limit_info,
            detail,
            slots,
        } => {
            let sid_default = snap_opt.map_or("", |s| s.id.as_str());
            let missing_slots = if code == UndeterminedCode::UnobservedDependency {
                slot_keys_to_missing_slots(ctx.ir, sid_default, &slots)
            } else {
                Vec::new()
            };
            let finding = if code == UndeterminedCode::ResourceLimitExceeded
                && let Some(info) = limit_info.as_ref()
            {
                crate::shigure_bridge::make_resource_limit_finding(
                    "f_cmp_undet",
                    detail.clone(),
                    detail.clone(),
                    info,
                )
            } else {
                make_undetermined_finding(
                    "f_cmp_undet",
                    code,
                    detail.clone(),
                    detail.clone(),
                    &missing_slots,
                )
            };
            let next_actions =
                crate::shigure_bridge::actions_for_undetermined(code, limit_info.as_ref(), &detail);
            return finalize_compute_outcome(
                ctx,
                cache_key,
                ComputeOutcomeArgs {
                    command: "compose",
                    canonical_args: canon,
                    verdict: Verdict::Undetermined,
                    interrupt_kind: None,
                    summary: detail.clone(),
                    findings: vec![finding],
                    candidates: Vec::new(),
                    missing_slots,
                    next_actions,
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    backends_used: vec![BackendKind::Diagnostics],
                    applicability_satisfied: false,
                    bounded: true,
                    vacuously_true_empty_fiber: false,
                    reevaluation_verified: false,
                    caveat: detail,
                    applicability_checks: Vec::new(),
                    certificates: BTreeMap::new(),
                    reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(false))]),
                    inputs_doc,
                },
            );
        }
        LawComparisonOutcome::Incompatible { detail, witness } => {
            let wit_map: archsig_ir::WireJsonObject = witness
                .into_iter()
                .map(|(k, v)| (k, WireJson::Str(v)))
                .collect();
            let detail_wire =
                archsig_ir::finding_detail::compare_reading_law_incompatibility_detail(
                    detail.clone(),
                    wit_map,
                );
            let mut certs = BTreeMap::new();
            certs.insert("empty_witness".to_owned(), detail_wire.clone());
            return finalize_compute_outcome(
                ctx,
                cache_key,
                ComputeOutcomeArgs {
                    command: "compose",
                    canonical_args: canon,
                    verdict: Verdict::Refuted,
                    interrupt_kind: None,
                    summary: format!(
                        "compare-reading `{coarse_mod}` vs `{fine_mod}` refuted: {detail}"
                    ),
                    findings: vec![Finding {
                        id: "f_cmp_law_incompat".to_owned(),
                        kind: FindingKind::Obstruction,
                        severity: Severity::Blocking,
                        code: FindingCode::Domain(
                            archsig_ir::DomainFindingCode::CompareReadingLawIncompatibility,
                        ),
                        title: detail.clone(),
                        detail: detail_wire,
                        locations: Vec::new(),
                    }],
                    candidates: Vec::new(),
                    missing_slots: Vec::new(),
                    next_actions: Vec::new(),
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    backends_used: vec![BackendKind::Diagnostics],
                    applicability_satisfied: true,
                    bounded: true,
                    vacuously_true_empty_fiber: false,
                    reevaluation_verified: true,
                    caveat: "coarse and fine required laws are algebraically incompatible"
                        .to_owned(),
                    applicability_checks: Vec::new(),
                    certificates: certs,
                    reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
                    inputs_doc,
                },
            );
        }
        LawComparisonOutcome::Compatible {
            law_names,
            per_law_values,
        } => {
            let specs = per_law_values
                .into_iter()
                .map(|(law_name, values)| StaticLawReadoutSpec { law_name, values })
                .collect();
            (law_names, specs)
        }
    };

    let max_dim = ctx.ir.limits.max_int_obs_dim;
    for (label, nerve) in [("coarse_nerve", &coarse_nerve), ("fine_nerve", &fine_nerve)] {
        for (deg, d) in [
            (0usize, nerve.charts.len()),
            (1, nerve.edges.len()),
            (2, nerve.faces.len()),
        ] {
            if d > max_dim {
                let info =
                    archsig_ir::ResourceLimitInfo::new("max_int_obs_dim", max_dim as u64, d as u64);
                let detail = format!("{label} dim[{deg}]={d} exceeds max_int_obs_dim ({max_dim})");
                let finding = crate::shigure_bridge::make_resource_limit_finding(
                    "f_cmp_limit",
                    detail.clone(),
                    detail.clone(),
                    &info,
                );
                let next_actions = crate::shigure_bridge::actions_for_undetermined(
                    UndeterminedCode::ResourceLimitExceeded,
                    Some(&info),
                    &detail,
                );
                return finalize_compute_outcome(
                    ctx,
                    cache_key,
                    ComputeOutcomeArgs {
                        command: "compose",
                        canonical_args: canon,
                        verdict: Verdict::Undetermined,
                        interrupt_kind: None,
                        summary: detail.clone(),
                        findings: vec![finding],
                        candidates: Vec::new(),
                        missing_slots: Vec::new(),
                        next_actions,
                        scope_kind: ProofScopeKind::ExactAlgebraicModel,
                        backends_used: vec![BackendKind::Diagnostics],
                        applicability_satisfied: false,
                        bounded: true,
                        vacuously_true_empty_fiber: false,
                        reevaluation_verified: false,
                        caveat: detail,
                        applicability_checks: Vec::new(),
                        certificates: BTreeMap::new(),
                        reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(false))]),
                        inputs_doc,
                    },
                );
            }
        }
    }

    let fine_complex = build_complex_spec("C_fine", &fine_nerve);
    let coarse_complex = build_complex_spec("C_coarse", &coarse_nerve);
    let mut backends_used = vec![BackendKind::Diagnostics];

    let diag_out = match run_compare_diagnostics(
        ctx,
        canon,
        cache_key,
        &CompareDiagnosticsArgs {
            coarse_mod,
            fine_mod,
            compare_codomain_regeneration: coeff_target.is_some(),
            base_domain: &base_domain,
            target_domain: &target_domain,
            fine_nerve: &fine_nerve,
            coarse_sources: &coarse_sources,
            reading_pairs: &reading_pairs,
            law_names: &law_names,
            static_laws,
            fine_complex: &fine_complex,
            prov: &prov,
            backends_used: &backends_used,
            inputs_doc: &inputs_doc,
        },
    ) {
        Ok(o) => o,
        Err(res) => return *res,
    };

    if matches!(
        diag_out.verdict,
        archsig_shigure::ir::Verdict::Undetermined(
            archsig_shigure::ir::SilenceReason::ResourceLimitExceeded { .. }
        )
    ) {
        return aggregate_compare_reading_outcomes(
            ctx,
            canon,
            cache_key,
            CompareAggregateArgs {
                coarse_mod,
                fine_mod,
                target_domain: &target_domain,
                snap_opt,
                diag_out: &diag_out,
                atlas_out: None,
                io_o: &diag_out,
                backends_used,
                inputs_doc,
            },
        );
    }

    let atlas_out = match run_compare_atlas(
        ctx,
        canon,
        cache_key,
        &mut CompareAtlasArgs {
            coarse_mod,
            fine_mod,
            base_domain: &base_domain,
            target_domain: &target_domain,
            coarse_nerve: &coarse_nerve,
            fine_nerve: &fine_nerve,
            fine_verts: &fine_verts,
            fine_edges: &fine_edges,
            coarse_verts: &coarse_verts,
            reading_pairs: &reading_pairs,
            chart_map: &chart_map,
            nerve_edge_map: &nerve_edge_map,
            nerve_face_map,
            prov: &prov,
            backends_used: &mut backends_used,
            inputs_doc: &inputs_doc,
        },
    ) {
        Ok(o) => o,
        Err(res) => return *res,
    };

    backends_used.push(BackendKind::IntegerObstruction);
    let io_o = match run_compare_int_obs(
        ctx,
        canon,
        cache_key,
        &CompareIntObsArgs {
            coarse_mod,
            fine_mod,
            base_domain: &base_domain,
            coarse_nerve: &coarse_nerve,
            fine_nerve: &fine_nerve,
            reading_pairs: &reading_pairs,
            chart_map: &chart_map,
            nerve_edge_map: &nerve_edge_map,
            fine_complex: &fine_complex,
            coarse_complex: &coarse_complex,
            prov: &prov,
            backends_used: &backends_used,
            inputs_doc: &inputs_doc,
        },
    ) {
        Ok(o) => o,
        Err(res) => return *res,
    };

    aggregate_compare_reading_outcomes(
        ctx,
        canon,
        cache_key,
        CompareAggregateArgs {
            coarse_mod,
            fine_mod,
            target_domain: &target_domain,
            snap_opt,
            diag_out: &diag_out,
            atlas_out: atlas_out.as_ref(),
            io_o: &io_o,
            backends_used,
            inputs_doc,
        },
    )
}

struct CompareDiagnosticsArgs<'a> {
    coarse_mod: &'a str,
    fine_mod: &'a str,
    compare_codomain_regeneration: bool,
    base_domain: &'a CoeffDomain,
    target_domain: &'a CoeffDomain,
    fine_nerve: &'a archsig_shigure::ir::diagnostics::SupportedNerveSpec,
    coarse_sources: &'a [String],
    reading_pairs: &'a [(String, String)],
    law_names: &'a [String],
    static_laws: Vec<StaticLawReadoutSpec>,
    fine_complex: &'a IntObsComplexSpec,
    prov: &'a archsig_shigure::ir::provenance::Provenance,
    backends_used: &'a [BackendKind],
    inputs_doc: &'a WireJson,
}

type CompareResult<T> = Result<T, Box<IrResult<(ResponseEnvelope, EvidenceDoc)>>>;

fn run_compare_diagnostics(
    ctx: &CompileCtx<'_>,
    canon: &str,
    cache_key: Option<&CommandCacheKey>,
    args: &CompareDiagnosticsArgs<'_>,
) -> CompareResult<SolverOutcome> {
    let all_sources: Vec<String> = args.reading_pairs.iter().map(|(s, _)| s.clone()).collect();
    let explicit_z_complex = if matches!(args.base_domain, CoeffDomain::Z) {
        let dim1 = *args.fine_complex.dims.get(1).unwrap_or(&0);
        let d0 = args
            .fine_complex
            .diffs
            .get(&0)
            .map(|rows| {
                rows.iter()
                    .map(|r| {
                        r.iter()
                            .map(|s| {
                                try_lit_to_i64(s).ok_or_else(|| {
                                    format!(
                                        "non-integer or i64-overflowing entry `{s}` in fine complex d0 over Z"
                                    )
                                })
                            })
                            .collect::<Result<Vec<i64>, String>>()
                    })
                    .collect::<Result<Vec<Vec<i64>>, String>>()
            })
            .transpose()
            .map_err(|detail| {
                Box::new(finalize_compose_undet(
                    ctx,
                    ComposeUndetArgs {
                        canon,
                        cache_key,
                        backends: args.backends_used.to_vec(),
                        scope_kind: ProofScopeKind::ExactAlgebraicModel,
                        code: UndeterminedCode::ApplicabilityConditionNotMet,
                        detail,
                        locations: Vec::new(),
                        next_actions: Vec::new(),
                        inputs_doc: args.inputs_doc.clone(),
                    },
                ))
            })?
            .unwrap_or_default();
        Some(ExplicitZComplexSpec {
            dim0: args.fine_complex.dims[0],
            dim1,
            d0,
            designated_cocycle: (dim1 > 0).then(|| vec![0; dim1]),
        })
    } else {
        None
    };

    let collisions = if all_sources.len() >= 2 && args.coarse_sources.len() < all_sources.len() {
        let fine_part: Vec<Vec<String>> = all_sources.iter().map(|s| vec![s.clone()]).collect();
        let mut bucket_map: BTreeMap<&str, Vec<String>> = BTreeMap::new();
        for (src, tgt) in args.reading_pairs {
            bucket_map
                .entry(tgt.as_str())
                .or_default()
                .push(src.clone());
        }
        let coarse_part: Vec<Vec<String>> = bucket_map.into_values().collect();
        vec![CollisionComparisonSpec {
            label: "coarse_vs_fine_collision".to_owned(),
            law_name: args.law_names[0].clone(),
            fine_partition: fine_part,
            coarse_partition: coarse_part,
            alternative_merge_paths: Vec::new(),
        }]
    } else {
        Vec::new()
    };

    let diag_spec = DiagnosticsTaskSpec {
        name: format!("diag:{}_vs_{}", args.coarse_mod, args.fine_mod),
        diagnostic_coeff: args.base_domain.clone(),
        nerve: args.fine_nerve.clone(),
        readout: DiagnosticsReadoutSpec::Static {
            sources: all_sources,
            targets: args.coarse_sources.to_vec(),
            reading: args.reading_pairs.to_vec(),
            laws: args.static_laws.clone(),
        },
        coeff_change: Some(CoeffChangeComparisonSpec {
            target_domain: args.target_domain.clone(),
            compare_codomain_regeneration: args.compare_codomain_regeneration,
            explicit_z_complex,
        }),
        collisions,
        r_point_probe: None,
        dimension_realization: None,
        max_partitions: Some(ctx.ir.limits.max_diagnostic_partitions),
        provenance: args.prov.clone(),
    };
    run_shigure_validated(ctx.ir, ctx.control, "diagnostics_validation", || {
        validate_diagnostics_task(diag_spec)
    })
    .and_then(|c| run_shigure_guarded(ctx.ir, ctx.control, || solve_diagnostics_task(&c)))
    .map_err(|e| {
        Box::new(handle_eval_err_or_undet(
            ctx,
            "compose",
            canon,
            args.backends_used.to_vec(),
            args.inputs_doc.clone(),
            e,
        ))
    })
}

struct CompareAtlasArgs<'a> {
    coarse_mod: &'a str,
    fine_mod: &'a str,
    base_domain: &'a CoeffDomain,
    target_domain: &'a CoeffDomain,
    coarse_nerve: &'a archsig_shigure::ir::diagnostics::SupportedNerveSpec,
    fine_nerve: &'a archsig_shigure::ir::diagnostics::SupportedNerveSpec,
    fine_verts: &'a [String],
    fine_edges: &'a [archsig_shigure::ir::atlas::GraphEdgeSpec],
    coarse_verts: &'a [String],
    reading_pairs: &'a [(String, String)],
    chart_map: &'a BTreeMap<String, String>,
    nerve_edge_map: &'a [(String, Option<String>)],
    nerve_face_map: Vec<(String, Option<String>)>,
    prov: &'a archsig_shigure::ir::provenance::Provenance,
    backends_used: &'a mut Vec<BackendKind>,
    inputs_doc: &'a WireJson,
}

fn run_compare_atlas(
    ctx: &CompileCtx<'_>,
    canon: &str,
    cache_key: Option<&CommandCacheKey>,
    args: &mut CompareAtlasArgs<'_>,
) -> CompareResult<Option<SolverOutcome>> {
    if args.fine_edges.is_empty() {
        return Ok(None);
    }
    args.backends_used.push(BackendKind::Atlas);
    let coarse_edges = build_nerve_graph_edges(args.coarse_nerve);
    let all_sources: Vec<String> = args.reading_pairs.iter().map(|(s, _)| s.clone()).collect();
    let use_coarse_graph = !coarse_edges.is_empty();
    let (base_verts, base_edges) = if use_coarse_graph {
        (args.coarse_verts.to_vec(), coarse_edges)
    } else {
        (args.fine_verts.to_vec(), args.fine_edges.to_vec())
    };
    let vmap_vec: Vec<(String, String)> = args
        .fine_verts
        .iter()
        .map(|v| {
            let tgt = if use_coarse_graph {
                args.chart_map[v].clone()
            } else {
                v.clone()
            };
            (v.clone(), tgt)
        })
        .collect();
    let nerve_edge_lookup: BTreeMap<&str, Option<&str>> = args
        .nerve_edge_map
        .iter()
        .map(|(k, v)| (k.as_str(), v.as_deref()))
        .collect();
    let edge_map_vec: Vec<(String, Option<String>)> = args
        .fine_edges
        .iter()
        .map(|e| {
            let mapped = if use_coarse_graph {
                nerve_edge_lookup
                    .get(e.name.as_str())
                    .copied()
                    .flatten()
                    .map(ToOwned::to_owned)
            } else {
                Some(e.name.clone())
            };
            (e.name.clone(), mapped)
        })
        .collect();
    let nerve_chart_map: Vec<(String, String)> = args
        .chart_map
        .iter()
        .map(|(fc, cc)| (fc.clone(), cc.clone()))
        .collect();

    let can_build_refinement = use_coarse_graph && all_sources.len() == args.reading_pairs.len();
    let zero_const = const_expr(args.base_domain, 0).map_err(|detail| {
        Box::new(finalize_compose_undet(
            ctx,
            ComposeUndetArgs {
                canon,
                cache_key,
                backends: args.backends_used.to_vec(),
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                code: UndeterminedCode::UnsupportedCoeffRing,
                detail,
                locations: Vec::new(),
                next_actions: Vec::new(),
                inputs_doc: args.inputs_doc.clone(),
            },
        ))
    })?;
    let atlas_spec = AtlasTaskSpec {
        name: format!("atlas:{}_vs_{}", args.coarse_mod, args.fine_mod),
        coeff_domain: args.base_domain.clone(),
        vertices: base_verts.clone(),
        edges: base_edges.clone(),
        mu: zero_const.clone(),
        base_lambdas: base_verts
            .iter()
            .map(|v| (v.clone(), zero_const.clone()))
            .collect(),
        allowed_vertices: base_verts,
        allowed_edges: base_edges.iter().map(|e| e.name.clone()).collect(),
        compare_to_q: matches!(args.target_domain, CoeffDomain::Q)
            && matches!(args.base_domain, CoeffDomain::Z),
        refinement: can_build_refinement.then(|| AtlasRefinementSpec {
            fine_vertices: args.fine_verts.to_vec(),
            fine_edges: args.fine_edges.to_vec(),
            vertex_map: vmap_vec,
            edge_map: edge_map_vec,
            common_sources: all_sources.clone(),
            coarse_reading: args.reading_pairs.to_vec(),
            fine_reading: all_sources.iter().map(|s| (s.clone(), s.clone())).collect(),
            coarse_nerve: args.coarse_nerve.clone(),
            fine_nerve: args.fine_nerve.clone(),
            nerve_chart_map,
            nerve_edge_map: args.nerve_edge_map.to_vec(),
            nerve_face_map: std::mem::take(&mut args.nerve_face_map),
            eval_condition: None,
            forgetful_reading: None,
        }),
        extended_language_check: None,
        provenance: args.prov.clone(),
    };
    match run_shigure_validated(ctx.ir, ctx.control, "atlas_validation", || {
        validate_atlas_task(atlas_spec)
    }) {
        Ok(checked_atlas) => {
            run_shigure_guarded(ctx.ir, ctx.control, || solve_atlas_task(&checked_atlas))
                .map(Some)
                .map_err(|e| {
                    Box::new(handle_eval_err_or_undet(
                        ctx,
                        "compose",
                        canon,
                        args.backends_used.clone(),
                        args.inputs_doc.clone(),
                        e,
                    ))
                })
        }
        Err(archsig_eval::EvalError::Invalid(detail)) => Err(Box::new(finalize_compose_undet(
            ctx,
            ComposeUndetArgs {
                canon,
                cache_key,
                backends: args.backends_used.clone(),
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                detail: format!("atlas validation failed: {detail}"),
                locations: Vec::new(),
                next_actions: Vec::new(),
                inputs_doc: args.inputs_doc.clone(),
            },
        ))),
        Err(e) => Err(Box::new(handle_eval_err_or_undet(
            ctx,
            "compose",
            canon,
            args.backends_used.clone(),
            args.inputs_doc.clone(),
            e,
        ))),
    }
}

struct CompareIntObsArgs<'a> {
    coarse_mod: &'a str,
    fine_mod: &'a str,
    base_domain: &'a CoeffDomain,
    coarse_nerve: &'a archsig_shigure::ir::diagnostics::SupportedNerveSpec,
    fine_nerve: &'a archsig_shigure::ir::diagnostics::SupportedNerveSpec,
    reading_pairs: &'a [(String, String)],
    chart_map: &'a BTreeMap<String, String>,
    nerve_edge_map: &'a [(String, Option<String>)],
    fine_complex: &'a IntObsComplexSpec,
    coarse_complex: &'a IntObsComplexSpec,
    prov: &'a archsig_shigure::ir::provenance::Provenance,
    backends_used: &'a [BackendKind],
    inputs_doc: &'a WireJson,
}

fn run_compare_int_obs(
    ctx: &CompileCtx<'_>,
    canon: &str,
    cache_key: Option<&CommandCacheKey>,
    args: &CompareIntObsArgs<'_>,
) -> CompareResult<SolverOutcome> {
    let dim0_f = args.fine_complex.dims[0];
    let dim0_c = args.coarse_complex.dims[0];
    let coarse_chart_idx: BTreeMap<&str, usize> = args
        .coarse_nerve
        .charts
        .iter()
        .enumerate()
        .map(|(i, c)| (c.name.as_str(), i))
        .collect();
    let mut refl_mat0 = vec![vec![ScalarLit::int(0); dim0_f]; dim0_c];
    for (f_idx, fc) in args.fine_nerve.charts.iter().enumerate() {
        if let Some(cc) = args.chart_map.get(&fc.name)
            && let Some(&c_idx) = coarse_chart_idx.get(cc.as_str())
        {
            refl_mat0[c_idx][f_idx] = ScalarLit::int(1);
        }
    }
    let cocycle_deg = if args.fine_complex.diffs.contains_key(&0) {
        vec![ScalarLit::int(0); *args.fine_complex.dims.get(1).unwrap_or(&dim0_f)]
    } else {
        vec![ScalarLit::int(0); dim0_f]
    };
    let (target_complex_zr, zero_reflection) =
        if args.fine_complex.dims.len() == 1 && args.coarse_complex.dims.len() == 1 {
            (
                Some(args.coarse_complex.clone()),
                Some(IntObsZeroReflectionSpec {
                    degree: 0,
                    maps: BTreeMap::from([(0usize, refl_mat0)]),
                }),
            )
        } else if args.fine_complex.dims.len() == 2 && args.coarse_complex.dims.len() == 2 {
            let dim1_f = args.fine_complex.dims[1];
            let dim1_c = args.coarse_complex.dims[1];
            let coarse_edge_idx: BTreeMap<&str, (usize, &str, &str)> = args
                .coarse_nerve
                .edges
                .iter()
                .enumerate()
                .map(|(i, ce)| (ce.name.as_str(), (i, ce.left.as_str(), ce.right.as_str())))
                .collect();
            let edge_map_lkp: BTreeMap<&str, Option<&str>> = args
                .nerve_edge_map
                .iter()
                .map(|(k, v)| (k.as_str(), v.as_deref()))
                .collect();
            let mut refl_mat1 = vec![vec![ScalarLit::int(0); dim1_f]; dim1_c];
            for (f_idx, fe) in args.fine_nerve.edges.iter().enumerate() {
                if let Some(Some(ce_name)) = edge_map_lkp.get(fe.name.as_str()).copied()
                    && let Some(&(c_idx, cl, cr)) = coarse_edge_idx.get(ce_name)
                {
                    let ml = args.chart_map.get(&fe.left).map(String::as_str);
                    let mr = args.chart_map.get(&fe.right).map(String::as_str);
                    if ml == Some(cl) && mr == Some(cr) {
                        refl_mat1[c_idx][f_idx] = ScalarLit::int(1);
                    } else if ml == Some(cr) && mr == Some(cl) {
                        refl_mat1[c_idx][f_idx] = ScalarLit::int(-1);
                    }
                }
            }
            let d_fine = args.fine_complex.diffs.get(&0);
            let d_coarse = args.coarse_complex.diffs.get(&0);
            let commutes = match (d_fine, d_coarse) {
                (Some(df), Some(dc)) => run_shigure_guarded(ctx.ir, ctx.control, || {
                    chain_map_commutes_0(&refl_mat0, &refl_mat1, df, dc, args.base_domain)
                })
                .map_err(|e| {
                    Box::new(handle_eval_err_or_undet(
                        ctx,
                        "compose",
                        canon,
                        args.backends_used.to_vec(),
                        args.inputs_doc.clone(),
                        e,
                    ))
                })?,
                _ => false,
            };
            let zr = commutes.then(|| IntObsZeroReflectionSpec {
                degree: 1,
                maps: BTreeMap::from([(0usize, refl_mat0), (1usize, refl_mat1)]),
            });
            (zr.as_ref().map(|_| args.coarse_complex.clone()), zr)
        } else if args.fine_complex.dims.len() == 2 && args.coarse_complex.dims.len() == 1 {
            let padded_coarse = IntObsComplexSpec {
                name: args.coarse_complex.name.clone(),
                dims: vec![dim0_c, 0],
                diffs: BTreeMap::from([(0usize, Vec::new())]),
            };
            let zr = Some(IntObsZeroReflectionSpec {
                degree: 1,
                maps: BTreeMap::from([(0usize, refl_mat0), (1usize, Vec::new())]),
            });
            (Some(padded_coarse), zr)
        } else {
            let _ = args.reading_pairs;
            (None, None)
        };
    let mut int_obs_spec = IntObsTaskSpec {
        name: format!("int_obs:{}_vs_{}", args.coarse_mod, args.fine_mod),
        coeff_domain: CoeffDomain::Z,
        unobserved_slots: Vec::new(),
        complex: args.fine_complex.clone(),
        target_complex: target_complex_zr,
        repair_check: Some(IntObsRepairCheckSpec {
            degree: 0,
            cocycle: vec![ScalarLit::int(0); dim0_f],
        }),
        zero_reflection,
        period_bound: None,
    };
    if let Some(rows0) = args.fine_complex.diffs.get(&0)
        && !rows0.is_empty()
    {
        int_obs_spec.repair_check = Some(IntObsRepairCheckSpec {
            degree: 1,
            cocycle: cocycle_deg.clone(),
        });
        int_obs_spec.period_bound = Some(IntObsPeriodBoundSpec {
            degree: 1,
            cocycle: Some(cocycle_deg),
            cycle_basis: None,
        });
    }
    match run_shigure_validated(ctx.ir, ctx.control, "int_obs_validation", || {
        validate_int_obs_task(int_obs_spec, args.prov.clone())
    }) {
        Ok(checked_io) => run_shigure_guarded(ctx.ir, ctx.control, || {
            solve_integer_obstruction_task(&checked_io)
        })
        .map_err(|e| {
            Box::new(handle_eval_err_or_undet(
                ctx,
                "compose",
                canon,
                args.backends_used.to_vec(),
                args.inputs_doc.clone(),
                e,
            ))
        }),
        Err(archsig_eval::EvalError::Invalid(detail)) => Err(Box::new(finalize_compose_undet(
            ctx,
            ComposeUndetArgs {
                canon,
                cache_key,
                backends: args.backends_used.to_vec(),
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                detail: format!("integer_obstruction validation failed: {detail}"),
                locations: Vec::new(),
                next_actions: Vec::new(),
                inputs_doc: args.inputs_doc.clone(),
            },
        ))),
        Err(e) => Err(Box::new(handle_eval_err_or_undet(
            ctx,
            "compose",
            canon,
            args.backends_used.to_vec(),
            args.inputs_doc.clone(),
            e,
        ))),
    }
}

struct CompareAggregateArgs<'a> {
    coarse_mod: &'a str,
    fine_mod: &'a str,
    target_domain: &'a CoeffDomain,
    snap_opt: Option<&'a IrSnapshot>,
    diag_out: &'a SolverOutcome,
    atlas_out: Option<&'a SolverOutcome>,
    io_o: &'a SolverOutcome,
    backends_used: Vec<BackendKind>,
    inputs_doc: WireJson,
}

fn aggregate_compare_reading_outcomes(
    ctx: &CompileCtx<'_>,
    canon: &str,
    cache_key: Option<&CommandCacheKey>,
    mut args: CompareAggregateArgs<'_>,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let mut all_outcomes = vec![("diagnostics", args.diag_out)];
    if let Some(ao) = args.atlas_out {
        all_outcomes.push(("atlas", ao));
    }
    all_outcomes.push(("integer_obstruction", args.io_o));

    for (_tag, o) in &all_outcomes {
        if let ShVerdict::Undetermined(
            archsig_shigure::ir::result::SilenceReason::ApplicabilityConditionNotMet {
                condition,
                detail,
            },
        ) = &o.verdict
            && let Some(sig) = cancelled_signal_from_condition(condition)
        {
            return finalize_interrupted(
                ctx,
                "compose",
                canon,
                sig,
                detail.clone(),
                args.backends_used,
                args.inputs_doc,
            );
        }
    }
    for (tag, o) in &all_outcomes {
        if let ShVerdict::Undetermined(reason) = &o.verdict {
            let (code, detail, acts) = map_silence_reason(reason);
            let limit_info = crate::shigure_silence::silence_reason_limit_info(reason);
            return crate::compose::finalize_compose_undet_with_limit(
                ctx,
                ComposeUndetArgs {
                    canon,
                    cache_key,
                    backends: args.backends_used,
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    code,
                    detail: format!("{tag}: {detail}"),
                    locations: Vec::new(),
                    next_actions: acts,
                    inputs_doc: args.inputs_doc,
                },
                limit_info,
            );
        }
    }

    let any_refuted = all_outcomes
        .iter()
        .any(|(_, o)| matches!(o.verdict, ShVerdict::Refuted));
    let mut verdict = if any_refuted {
        Verdict::Refuted
    } else {
        Verdict::Established
    };

    let mut certs = BTreeMap::new();
    let mut findings = Vec::new();
    let mut checks = Vec::new();
    for (tag, o) in &all_outcomes {
        certs.insert((*tag).to_owned(), o.to_json());
        checks.extend(shigure_checks_to_ir(&o.applicability));
        if matches!(o.verdict, ShVerdict::Refuted) {
            if let Some(ew) = &o.empty_witness {
                certs.insert("empty_witness".to_owned(), ew.to_json());
            }
            let code = match *tag {
                "diagnostics" => archsig_ir::DomainFindingCode::CompareReadingDiagnosticsRefuted,
                "atlas" => archsig_ir::DomainFindingCode::CompareReadingAtlasRefuted,
                "integer_obstruction" => {
                    archsig_ir::DomainFindingCode::CompareReadingIntegerObstructionRefuted
                }
                other => {
                    return Err(IrError::invalid_envelope(format!(
                        "unexpected compare-reading outcome tag `{other}`"
                    )));
                }
            };
            findings.push(Finding {
                id: format!("f_cmp_{tag}"),
                kind: FindingKind::Obstruction,
                severity: Severity::Blocking,
                code: FindingCode::Domain(code),
                title: format!(
                    "compare-reading {tag} refuted (verified={})",
                    o.empty_witness.as_ref().is_some_and(|ew| ew.verified)
                ),
                detail: o.to_json(),
                locations: Vec::new(),
            });
        }
    }

    match crate::compose::modular_domain::append_compare_reading_domain_and_spectral(
        ctx,
        &crate::compose::modular_domain::CompareReadingAuxTarget {
            coarse_mod: args.coarse_mod,
            fine_mod: args.fine_mod,
            target_domain: args.target_domain,
            snap_opt: args.snap_opt,
        },
        &mut args.backends_used,
        &mut certs,
        &mut findings,
    )? {
        crate::compose::modular_domain::CompareAuxStatus::Clean => {}
        crate::compose::modular_domain::CompareAuxStatus::Refuted => {
            verdict = Verdict::Refuted;
        }
        crate::compose::modular_domain::CompareAuxStatus::Undetermined(payload) => {
            let mslots = crate::shigure_bridge::slot_keys_to_missing_slots(
                ctx.ir,
                args.snap_opt.map_or("", |s| s.id.as_str()),
                &payload.missing_slots,
            );
            return crate::compose::finalize_compose_undet_structured(
                ctx,
                ComposeUndetArgs {
                    canon,
                    cache_key,
                    backends: args.backends_used,
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    code: payload.code,
                    detail: payload.detail,
                    locations: Vec::new(),
                    next_actions: Vec::new(),
                    inputs_doc: args.inputs_doc,
                },
                payload.limit_info,
                mslots,
                payload.guarded_operations,
            );
        }
        crate::compose::modular_domain::CompareAuxStatus::Interrupted(sig, detail) => {
            return finalize_interrupted(
                ctx,
                "compose",
                canon,
                sig,
                detail,
                args.backends_used,
                args.inputs_doc,
            );
        }
    }

    let cands = if verdict == Verdict::Established {
        vec![CandidateEntry {
            index: 0,
            kind: "compare_reading_summary".to_owned(),
            label: format!(
                "compare-reading `{}` vs `{}` over {}",
                args.coarse_mod, args.fine_mod, args.target_domain
            ),
            cost: None,
            payload: WireJson::obj([
                (
                    "diagnostics",
                    certs.get("diagnostics").cloned().unwrap_or(WireJson::Null),
                ),
                (
                    "atlas",
                    certs.get("atlas").cloned().unwrap_or(WireJson::Null),
                ),
                (
                    "integer_obstruction",
                    certs
                        .get("integer_obstruction")
                        .cloned()
                        .unwrap_or(WireJson::Null),
                ),
            ]),
        }]
    } else {
        Vec::new()
    };

    finalize_compute_outcome(
        ctx,
        cache_key,
        ComputeOutcomeArgs {
            command: "compose",
            canonical_args: canon,
            verdict,
            interrupt_kind: None,
            summary: format!(
                "compare-reading `{}` vs `{}`: {}",
                args.coarse_mod,
                args.fine_mod,
                verdict.as_str()
            ),
            findings,
            candidates: cands,
            missing_slots: Vec::new(),
            next_actions: Vec::new(),
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used: args.backends_used,
            applicability_satisfied: true,
            bounded: true,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: verdict == Verdict::Established,
            caveat: "diagnostics cohomology, atlas refinement, and zero reflection evaluated"
                .to_owned(),
            applicability_checks: checks,
            certificates: certs,
            reevaluation_doc: WireJson::obj([(
                "checked",
                WireJson::Bool(verdict == Verdict::Established),
            )]),
            inputs_doc: args.inputs_doc,
        },
    )
}

fn chain_map_commutes_0_in_ring<C: archsig_shigure::algebra::scalar::RingCoeff>(
    f0: &[Vec<ScalarLit>],
    f1: &[Vec<ScalarLit>],
    d_fine: &[Vec<ScalarLit>],
    d_coarse: &[Vec<ScalarLit>],
    domain: &CoeffDomain,
    zero: &C,
) -> Option<bool> {
    let dim1_c = f1.len();
    let dim0_f = f0.first().map_or(0, Vec::len);
    let dim1_f = d_fine.len();
    let dim0_c = f0.len();
    if d_coarse.len() != dim1_c {
        return Some(false);
    }
    let cell = |mat: &[Vec<ScalarLit>], r: usize, c: usize| -> Option<C> {
        match mat.get(r).and_then(|row| row.get(c)) {
            Some(lit) => C::from_scalar_lit_in_domain(lit, domain).ok(),
            None => Some(zero.zero_like()),
        }
    };
    for r in 0..dim1_c {
        for c in 0..dim0_f {
            let mut lhs = zero.zero_like();
            for k in 0..dim1_f {
                let a = cell(f1, r, k)?;
                let b = cell(d_fine, k, c)?;
                lhs = lhs.add_ref(&a.mul_ref(&b));
            }
            let mut rhs = zero.zero_like();
            for k in 0..dim0_c {
                let a = cell(d_coarse, r, k)?;
                let b = cell(f0, k, c)?;
                rhs = rhs.add_ref(&a.mul_ref(&b));
            }
            if lhs != rhs {
                return Some(false);
            }
        }
    }
    Some(true)
}

fn chain_map_commutes_0(
    f0: &[Vec<ScalarLit>],
    f1: &[Vec<ScalarLit>],
    d_fine: &[Vec<ScalarLit>],
    d_coarse: &[Vec<ScalarLit>],
    domain: &CoeffDomain,
) -> bool {
    use archsig_shigure::algebra::scalar::{FpElem, Rat};
    use num_bigint::BigInt;
    match domain {
        CoeffDomain::Z => {
            chain_map_commutes_0_in_ring(f0, f1, d_fine, d_coarse, domain, &BigInt::from(0))
        }
        CoeffDomain::Q => chain_map_commutes_0_in_ring(
            f0,
            f1,
            d_fine,
            d_coarse,
            domain,
            &Rat::from_int(BigInt::from(0)),
        ),
        CoeffDomain::Fp(p) => FpElem::try_zero(p.clone())
            .ok()
            .and_then(|zero| chain_map_commutes_0_in_ring(f0, f1, d_fine, d_coarse, domain, &zero)),
    }
    .unwrap_or(false)
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_bigint::{BigInt, BigUint};

    fn rat(n: i64, d: i64) -> ScalarLit {
        ScalarLit::Q {
            num: BigInt::from(n),
            den: BigInt::from(d),
        }
    }

    fn fp(v: i64, p: u32) -> ScalarLit {
        ScalarLit::fp(BigInt::from(v), BigUint::from(p)).expect("valid prime")
    }

    #[test]
    fn chain_map_commutes_0_exact_q_and_fp_arithmetic() {
        // f1 * d_fine == d_coarse * f0 over Q with non-unit denominators:
        // f0 = [[1]], f1 = [[2]], d_fine = [[1/2]], d_coarse = [[1]] -> 2*(1/2) == 1*1
        let f0 = vec![vec![ScalarLit::int(1)]];
        let f1 = vec![vec![ScalarLit::int(2)]];
        let df_q = vec![vec![rat(1, 2)]];
        let dc_q = vec![vec![ScalarLit::int(1)]];
        assert!(chain_map_commutes_0(
            &f0,
            &f1,
            &df_q,
            &dc_q,
            &CoeffDomain::Q
        ));

        // Distinguishes 1/2 from 1/3 (unlike integer num-only coercion)
        let df_q_diff = vec![vec![rat(1, 3)]];
        assert!(!chain_map_commutes_0(
            &f0,
            &f1,
            &df_q_diff,
            &dc_q,
            &CoeffDomain::Q
        ));

        // Over Fp(5): f1=[[2]], d_fine=[[3]] => 2*3 = 6 ≡ 1 (mod 5) == d_coarse*f0
        let fp5 = CoeffDomain::Fp(BigUint::from(5u32));
        let df_fp = vec![vec![fp(3, 5)]];
        let dc_fp = vec![vec![fp(1, 5)]];
        assert!(chain_map_commutes_0(&f0, &f1, &df_fp, &dc_fp, &fp5));
    }
}
