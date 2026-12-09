//! `compose --compare-reading`（モード 6: `--coarse`/`--fine`/`--correspondence`/`--coeff-target` による
//! `diagnostics` + `atlas` + `integer_obstruction` 零性反映・調和下界）。

use crate::compose::compare_reading_nerve::{
    LawComparisonOutcome, ReadingGraphs, build_complex_spec, build_module_nerve,
    build_nerve_graph_edges, build_reading_graphs_and_maps, check_law_compatibility_and_readouts,
    const_expr, is_graph_connected, lit_to_i64,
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
    BackendKind, CandidateEntry, EvidenceDoc, Finding, FindingKind, IrError, IrResult, IrSnapshot,
    ProofScopeKind, ResponseEnvelope, Severity, UndeterminedCode, Verdict, WireJson,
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
    let inputs_doc = WireJson::obj([
        ("mode", WireJson::Str("compare_reading".to_owned())),
        (
            "coarse",
            req.coarse
                .as_ref()
                .map_or(WireJson::Null, |s| WireJson::Str(s.clone())),
        ),
        (
            "fine",
            req.fine
                .as_ref()
                .map_or(WireJson::Null, |s| WireJson::Str(s.clone())),
        ),
        (
            "correspondences",
            WireJson::Arr(
                req.correspondences
                    .iter()
                    .cloned()
                    .map(WireJson::Str)
                    .collect(),
            ),
        ),
        (
            "coeff_target",
            req.coeff_target
                .as_ref()
                .map_or(WireJson::Null, |s| WireJson::Str(s.clone())),
        ),
    ]);

    let coarse_mod = req.coarse.as_deref().ok_or_else(|| {
        IrError::usage(
            "missing_flag",
            "`compose --compare-reading` requires `--coarse <LawModule>`",
        )
    })?;
    let fine_mod = req.fine.as_deref().ok_or_else(|| {
        IrError::usage(
            "missing_flag",
            "`compose --compare-reading` requires `--fine <LawModule>`",
        )
    })?;

    let snap_opt: Option<&IrSnapshot> = if req.snapshots.len() > 1 {
        return Err(IrError::usage(
            "invalid_flag",
            "`compose --compare-reading` accepts at most one `--snapshot`",
        ));
    } else if req.snapshots.len() == 1 {
        let sid =
            resolve_target_snapshot(ctx.ir, Some(&req.snapshots[0])).map_err(eval_err_to_ir)?;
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
                canon,
                cache_key,
                coarse_mod,
                fine_mod,
                req.coeff_target.as_deref(),
                snap_opt,
                &inputs_doc,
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

    let mut corrs = Vec::with_capacity(req.correspondences.len());
    for c in &req.correspondences {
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
    let base_domain = match detect_coeff_domain(&all_exprs, &dom_params, ctx.ir, fine_mod) {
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
    let target_domain = parse_coeff_target(req.coeff_target.as_deref(), CoeffDomain::Q)?;

    let coarse_nerve = build_module_nerve(ctx.ir, coarse_mod, &coarse_invs, "coarse");
    let fine_nerve = build_module_nerve(ctx.ir, fine_mod, &fine_invs, "fine");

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
            detail,
            slots,
        } => {
            let sid_default = snap_opt.map_or("", |s| s.id.as_str());
            let missing_slots = if code == UndeterminedCode::UnobservedDependency {
                slot_keys_to_missing_slots(ctx.ir, sid_default, &slots)
            } else {
                Vec::new()
            };
            return finalize_compute_outcome(
                ctx,
                cache_key,
                ComputeOutcomeArgs {
                    command: "compose",
                    canonical_args: canon,
                    verdict: Verdict::Undetermined,
                    interrupt_kind: None,
                    summary: detail.clone(),
                    findings: vec![make_undetermined_finding(
                        "f_cmp_undet",
                        code,
                        detail.clone(),
                        detail.clone(),
                        &missing_slots,
                    )],
                    candidates: Vec::new(),
                    missing_slots,
                    next_actions: Vec::new(),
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
                        code: archsig_ir::DomainFindingCode::CompareReadingLawIncompatibility
                            .as_str()
                            .to_owned(),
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

    let all_sources: Vec<String> = reading_pairs.iter().map(|(s, _)| s.clone()).collect();
    let target_buckets: Vec<String> = coarse_sources.clone();
    let fine_complex = build_complex_spec("C_fine", &fine_nerve);
    let coarse_complex = build_complex_spec("C_coarse", &coarse_nerve);

    let mut backends_used = vec![BackendKind::Diagnostics];
    let explicit_z_complex = matches!(base_domain, CoeffDomain::Z).then(|| {
        let dim1 = *fine_complex.dims.get(1).unwrap_or(&0);
        ExplicitZComplexSpec {
            dim0: fine_complex.dims[0],
            dim1,
            d0: fine_complex
                .diffs
                .get(&0)
                .map(|rows| {
                    rows.iter()
                        .map(|r| r.iter().map(lit_to_i64).collect())
                        .collect()
                })
                .unwrap_or_default(),
            designated_cocycle: (dim1 > 0).then(|| vec![0; dim1]),
        }
    });

    let collisions = if all_sources.len() >= 2 && target_buckets.len() < all_sources.len() {
        let fine_part: Vec<Vec<String>> = all_sources.iter().map(|s| vec![s.clone()]).collect();
        let mut bucket_map: BTreeMap<&str, Vec<String>> = BTreeMap::new();
        for (src, tgt) in &reading_pairs {
            bucket_map
                .entry(tgt.as_str())
                .or_default()
                .push(src.clone());
        }
        let coarse_part: Vec<Vec<String>> = bucket_map.into_values().collect();
        vec![CollisionComparisonSpec {
            label: "coarse_vs_fine_collision".to_owned(),
            law_name: law_names[0].clone(),
            fine_partition: fine_part,
            coarse_partition: coarse_part,
            alternative_merge_paths: Vec::new(),
        }]
    } else {
        Vec::new()
    };

    let diag_spec = DiagnosticsTaskSpec {
        name: format!("diag:{coarse_mod}_vs_{fine_mod}"),
        diagnostic_coeff: base_domain.clone(),
        nerve: fine_nerve.clone(),
        readout: DiagnosticsReadoutSpec::Static {
            sources: all_sources.clone(),
            targets: target_buckets.clone(),
            reading: reading_pairs.clone(),
            laws: static_laws,
        },
        coeff_change: Some(CoeffChangeComparisonSpec {
            target_domain: target_domain.clone(),
            compare_codomain_regeneration: req.coeff_target.is_some(),
            explicit_z_complex,
        }),
        collisions,
        r_point_probe: None,
        dimension_realization: None,
        max_partitions: Some(ctx.ir.limits.max_diagnostic_partitions),
        provenance: prov.clone(),
    };
    let diag_out =
        match run_shigure_validated(ctx.ir, ctx.control, "diagnostics_validation", || {
            validate_diagnostics_task(diag_spec)
        })
        .and_then(|c| run_shigure_guarded(ctx.ir, ctx.control, || solve_diagnostics_task(&c)))
        {
            Ok(o) => o,
            Err(e) => {
                return handle_eval_err_or_undet(
                    ctx,
                    "compose",
                    canon,
                    backends_used,
                    inputs_doc,
                    e,
                );
            }
        };

    // 2. AtlasTaskSpec（細かい読みグラフ・連結性・細分化射; 辺があるときのみ実行）
    let mut atlas_out: Option<SolverOutcome> = None;
    let coarse_edges = build_nerve_graph_edges(&coarse_nerve);
    if !fine_edges.is_empty() {
        backends_used.push(BackendKind::Atlas);
        let use_coarse_graph = !coarse_edges.is_empty();
        let (base_verts, base_edges) = if use_coarse_graph {
            (coarse_verts.clone(), coarse_edges)
        } else {
            (fine_verts.clone(), fine_edges.clone())
        };
        let vmap_vec: Vec<(String, String)> = fine_verts
            .iter()
            .map(|v| {
                let tgt = if use_coarse_graph {
                    chart_map[v].clone()
                } else {
                    v.clone()
                };
                (v.clone(), tgt)
            })
            .collect();
        let nerve_edge_lookup: BTreeMap<&str, Option<&str>> = nerve_edge_map
            .iter()
            .map(|(k, v)| (k.as_str(), v.as_deref()))
            .collect();
        let edge_map_vec: Vec<(String, Option<String>)> = fine_edges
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
        let nerve_chart_map: Vec<(String, String)> = chart_map
            .iter()
            .map(|(fc, cc)| (fc.clone(), cc.clone()))
            .collect();

        let can_build_refinement = use_coarse_graph && all_sources.len() == reading_pairs.len();
        let atlas_spec = AtlasTaskSpec {
            name: format!("atlas:{coarse_mod}_vs_{fine_mod}"),
            coeff_domain: base_domain.clone(),
            vertices: base_verts.clone(),
            edges: base_edges.clone(),
            mu: const_expr(&base_domain, 0),
            base_lambdas: base_verts
                .iter()
                .map(|v| (v.clone(), const_expr(&base_domain, 0)))
                .collect(),
            allowed_vertices: base_verts,
            allowed_edges: base_edges.iter().map(|e| e.name.clone()).collect(),
            compare_to_q: matches!(target_domain, CoeffDomain::Q)
                && matches!(base_domain, CoeffDomain::Z),
            refinement: can_build_refinement.then(|| AtlasRefinementSpec {
                fine_vertices: fine_verts.clone(),
                fine_edges: fine_edges.clone(),
                vertex_map: vmap_vec,
                edge_map: edge_map_vec,
                common_sources: all_sources.clone(),
                coarse_reading: reading_pairs.clone(),
                fine_reading: all_sources.iter().map(|s| (s.clone(), s.clone())).collect(),
                coarse_nerve: coarse_nerve.clone(),
                fine_nerve: fine_nerve.clone(),
                nerve_chart_map,
                nerve_edge_map: nerve_edge_map.clone(),
                nerve_face_map,
                eval_condition: None,
                forgetful_reading: None,
            }),
            extended_language_check: None,
            provenance: prov.clone(),
        };
        let ao = match run_shigure_validated(ctx.ir, ctx.control, "atlas_validation", || {
            validate_atlas_task(atlas_spec)
        }) {
            Ok(checked_atlas) => {
                match run_shigure_guarded(ctx.ir, ctx.control, || solve_atlas_task(&checked_atlas))
                {
                    Ok(o) => o,
                    Err(e) => {
                        return handle_eval_err_or_undet(
                            ctx,
                            "compose",
                            canon,
                            backends_used,
                            inputs_doc,
                            e,
                        );
                    }
                }
            }
            Err(archsig_eval::EvalError::Invalid(detail)) => {
                return finalize_compose_undet(
                    ctx,
                    ComposeUndetArgs {
                        canon,
                        cache_key,
                        backends: backends_used,
                        scope_kind: ProofScopeKind::ExactAlgebraicModel,
                        code: UndeterminedCode::ApplicabilityConditionNotMet,
                        detail: format!("atlas validation failed: {detail}"),
                        locations: Vec::new(),
                        next_actions: Vec::new(),
                        inputs_doc,
                    },
                );
            }
            Err(e) => {
                return handle_eval_err_or_undet(
                    ctx,
                    "compose",
                    canon,
                    backends_used,
                    inputs_doc,
                    e,
                );
            }
        };
        atlas_out = Some(ao);
    }

    // 3. IntObsTaskSpec（零性反映 + Hodge–Laplacian 調和下界）
    backends_used.push(BackendKind::IntegerObstruction);
    let dim0_f = fine_complex.dims[0];
    let dim0_c = coarse_complex.dims[0];
    let coarse_chart_idx: BTreeMap<&str, usize> = coarse_nerve
        .charts
        .iter()
        .enumerate()
        .map(|(i, c)| (c.name.as_str(), i))
        .collect();
    let mut refl_mat0 = vec![vec![ScalarLit::int(0); dim0_f]; dim0_c];
    for (f_idx, fc) in fine_nerve.charts.iter().enumerate() {
        if let Some(cc) = chart_map.get(&fc.name)
            && let Some(&c_idx) = coarse_chart_idx.get(cc.as_str())
        {
            refl_mat0[c_idx][f_idx] = ScalarLit::int(1);
        }
    }
    let cocycle_deg = if fine_complex.diffs.contains_key(&0) {
        vec![ScalarLit::int(0); *fine_complex.dims.get(1).unwrap_or(&dim0_f)]
    } else {
        vec![ScalarLit::int(0); dim0_f]
    };
    let (target_complex_zr, zero_reflection) =
        if fine_complex.dims.len() == 1 && coarse_complex.dims.len() == 1 {
            (
                Some(coarse_complex.clone()),
                Some(IntObsZeroReflectionSpec {
                    degree: 0,
                    maps: BTreeMap::from([(0usize, refl_mat0)]),
                }),
            )
        } else if fine_complex.dims.len() == 2 && coarse_complex.dims.len() == 2 {
            let dim1_f = fine_complex.dims[1];
            let dim1_c = coarse_complex.dims[1];
            let coarse_edge_idx: BTreeMap<&str, (usize, &str, &str)> = coarse_nerve
                .edges
                .iter()
                .enumerate()
                .map(|(i, ce)| (ce.name.as_str(), (i, ce.left.as_str(), ce.right.as_str())))
                .collect();
            let edge_map_lkp: BTreeMap<&str, Option<&str>> = nerve_edge_map
                .iter()
                .map(|(k, v)| (k.as_str(), v.as_deref()))
                .collect();
            let mut refl_mat1 = vec![vec![ScalarLit::int(0); dim1_f]; dim1_c];
            for (f_idx, fe) in fine_nerve.edges.iter().enumerate() {
                if let Some(Some(ce_name)) = edge_map_lkp.get(fe.name.as_str()).copied()
                    && let Some(&(c_idx, cl, cr)) = coarse_edge_idx.get(ce_name)
                {
                    let ml = chart_map.get(&fe.left).map(String::as_str);
                    let mr = chart_map.get(&fe.right).map(String::as_str);
                    if ml == Some(cl) && mr == Some(cr) {
                        refl_mat1[c_idx][f_idx] = ScalarLit::int(1);
                    } else if ml == Some(cr) && mr == Some(cl) {
                        refl_mat1[c_idx][f_idx] = ScalarLit::int(-1);
                    }
                }
            }
            let d_fine = fine_complex.diffs.get(&0);
            let d_coarse = coarse_complex.diffs.get(&0);
            let commutes = match (d_fine, d_coarse) {
                (Some(df), Some(dc)) => chain_map_commutes_0(&refl_mat0, &refl_mat1, df, dc),
                _ => false,
            };
            let zr = commutes.then(|| IntObsZeroReflectionSpec {
                degree: 1,
                maps: BTreeMap::from([(0usize, refl_mat0), (1usize, refl_mat1)]),
            });
            (zr.as_ref().map(|_| coarse_complex.clone()), zr)
        } else if fine_complex.dims.len() == 2 && coarse_complex.dims.len() == 1 {
            let padded_coarse = IntObsComplexSpec {
                name: coarse_complex.name.clone(),
                dims: vec![dim0_c, 0],
                diffs: BTreeMap::from([(0usize, Vec::new())]),
            };
            let zr = Some(IntObsZeroReflectionSpec {
                degree: 1,
                maps: BTreeMap::from([(0usize, refl_mat0), (1usize, Vec::new())]),
            });
            (Some(padded_coarse), zr)
        } else {
            (None, None)
        };
    let mut int_obs_spec = IntObsTaskSpec {
        name: format!("int_obs:{coarse_mod}_vs_{fine_mod}"),
        coeff_domain: CoeffDomain::Z,
        unobserved_slots: Vec::new(),
        complex: fine_complex.clone(),
        target_complex: target_complex_zr,
        repair_check: Some(IntObsRepairCheckSpec {
            degree: 0,
            cocycle: vec![ScalarLit::int(0); dim0_f],
        }),
        zero_reflection,
        period_bound: None,
    };
    if let Some(rows0) = fine_complex.diffs.get(&0)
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
    let io_o = match run_shigure_validated(ctx.ir, ctx.control, "int_obs_validation", || {
        validate_int_obs_task(int_obs_spec, prov)
    }) {
        Ok(checked_io) => match run_shigure_guarded(ctx.ir, ctx.control, || {
            solve_integer_obstruction_task(&checked_io)
        }) {
            Ok(o) => o,
            Err(e) => {
                return handle_eval_err_or_undet(
                    ctx,
                    "compose",
                    canon,
                    backends_used,
                    inputs_doc,
                    e,
                );
            }
        },
        Err(archsig_eval::EvalError::Invalid(detail)) => {
            return finalize_compose_undet(
                ctx,
                ComposeUndetArgs {
                    canon,
                    cache_key,
                    backends: backends_used,
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    detail: format!("integer_obstruction validation failed: {detail}"),
                    locations: Vec::new(),
                    next_actions: Vec::new(),
                    inputs_doc,
                },
            );
        }
        Err(e) => {
            return handle_eval_err_or_undet(ctx, "compose", canon, backends_used, inputs_doc, e);
        }
    };

    let mut all_outcomes = vec![("diagnostics", &diag_out)];
    if let Some(ref ao) = atlas_out {
        all_outcomes.push(("atlas", ao));
    }
    all_outcomes.push(("integer_obstruction", &io_o));

    for (tag, o) in &all_outcomes {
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
                backends_used,
                inputs_doc,
            );
        }
        if let ShVerdict::Undetermined(reason) = &o.verdict {
            let (code, detail, acts) = map_silence_reason(reason);
            return finalize_compose_undet(
                ctx,
                ComposeUndetArgs {
                    canon,
                    cache_key,
                    backends: backends_used,
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    code,
                    detail: format!("{tag}: {detail}"),
                    locations: Vec::new(),
                    next_actions: acts,
                    inputs_doc,
                },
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
                code: code.as_str().to_owned(),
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
        coarse_mod,
        fine_mod,
        &target_domain,
        snap_opt,
        &mut backends_used,
        &mut certs,
        &mut findings,
    )? {
        crate::compose::modular_domain::CompareAuxStatus::Clean => {}
        crate::compose::modular_domain::CompareAuxStatus::Refuted => {
            verdict = Verdict::Refuted;
        }
        crate::compose::modular_domain::CompareAuxStatus::Undetermined(code, detail) => {
            return finalize_compose_undet(
                ctx,
                ComposeUndetArgs {
                    canon,
                    cache_key,
                    backends: backends_used,
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    code,
                    detail,
                    locations: Vec::new(),
                    next_actions: Vec::new(),
                    inputs_doc,
                },
            );
        }
        crate::compose::modular_domain::CompareAuxStatus::Interrupted(sig, detail) => {
            return finalize_interrupted(
                ctx,
                "compose",
                canon,
                sig,
                detail,
                backends_used,
                inputs_doc,
            );
        }
    }

    let cands = if verdict == Verdict::Established {
        vec![CandidateEntry {
            index: 0,
            kind: "compare_reading_summary".to_owned(),
            label: format!("compare-reading `{coarse_mod}` vs `{fine_mod}` over {target_domain}"),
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
                "compare-reading `{coarse_mod}` vs `{fine_mod}`: {}",
                verdict.as_str()
            ),
            findings,
            candidates: cands,
            missing_slots: Vec::new(),
            next_actions: Vec::new(),
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used,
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
            inputs_doc,
        },
    )
}

fn chain_map_commutes_0(
    f0: &[Vec<ScalarLit>],
    f1: &[Vec<ScalarLit>],
    d_fine: &[Vec<ScalarLit>],
    d_coarse: &[Vec<ScalarLit>],
) -> bool {
    let dim1_c = f1.len();
    let dim0_f = f0.first().map_or(0, Vec::len);
    let dim1_f = d_fine.len();
    let dim0_c = f0.len();
    if d_coarse.len() != dim1_c {
        return false;
    }
    for r in 0..dim1_c {
        for c in 0..dim0_f {
            let mut lhs: i128 = 0;
            for k in 0..dim1_f {
                let a = f1.get(r).and_then(|row| row.get(k)).map_or(0, lit_to_i64) as i128;
                let b = d_fine
                    .get(k)
                    .and_then(|row| row.get(c))
                    .map_or(0, lit_to_i64) as i128;
                lhs += a * b;
            }
            let mut rhs: i128 = 0;
            for k in 0..dim0_c {
                let a = d_coarse
                    .get(r)
                    .and_then(|row| row.get(k))
                    .map_or(0, lit_to_i64) as i128;
                let b = f0.get(k).and_then(|row| row.get(c)).map_or(0, lit_to_i64) as i128;
                rhs += a * b;
            }
            if lhs != rhs {
                return false;
            }
        }
    }
    true
}
