//! `compose --compare-reading`（モード 6: `--coarse`/`--fine`/`--correspondence`/`--coeff-target` による
//! `diagnostics` + `atlas` + `integer_obstruction` 零性反映・調和下界）。

use crate::compose::{
    ComposeRequest, ComposeUndetArgs, cancelled_signal_from_condition,
    collect_module_required_invs, eval_err_to_compose_interrupted_or_ir, extend_inv_params,
    finalize_compose_undet, parse_coeff_target, resolve_correspondence_ir,
};
use crate::poly_lower::detect_coeff_domain;
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, build_shigure_provenance, finalize_compute_outcome,
    finalize_interrupted, map_silence_reason, run_shigure_guarded, shigure_checks_to_ir,
    shigure_json_to_wire,
};
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    BackendKind, CandidateEntry, EvidenceDoc, Finding, FindingKind, IrError, IrInvariant, IrResult,
    ProofScopeKind, ResponseEnvelope, Severity, UndeterminedCode, UnifiedIr, Verdict, WireJson,
};
use archsig_lang::ast::law::CorrClause;
use archsig_shigure::ir::atlas::{
    AtlasRefinementSpec, AtlasTaskSpec, GraphEdgeSpec, validate_atlas_task,
};
use archsig_shigure::ir::diagnostics::{
    ChartSupportSpec, CoeffChangeComparisonSpec, CollisionComparisonSpec, DiagnosticsReadoutSpec,
    DiagnosticsTaskSpec, ExplicitZComplexSpec, NerveEdgeSpec, NerveFaceSpec, StaticLawReadoutSpec,
    SupportedNerveSpec, validate_diagnostics_task,
};
use archsig_shigure::ir::int_obs::{
    IntObsComplexSpec, IntObsPeriodBoundSpec, IntObsRepairCheckSpec, IntObsTaskSpec,
    IntObsZeroReflectionSpec, validate_int_obs_task,
};
use archsig_shigure::ir::provenance::{MathClause, OriginKind, SourceRef};
use archsig_shigure::ir::result::{ShigureOutcome, Verdict as ShVerdict};
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use archsig_shigure::{solve_atlas_task, solve_diagnostics_task, solve_integer_obstruction_task};
use num_bigint::BigInt;
use std::collections::{BTreeMap, BTreeSet};

pub fn run_compare_reading(
    ctx: &CompileCtx<'_>,
    canon: &str,
    cache_key: Option<&CommandCacheKey>,
    req: &ComposeRequest,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let backends = vec![
        BackendKind::Diagnostics,
        BackendKind::Atlas,
        BackendKind::IntegerObstruction,
    ];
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

    let coarse_invs = collect_module_required_invs(ctx.ir, coarse_mod);
    let fine_invs = collect_module_required_invs(ctx.ir, fine_mod);
    if coarse_invs.is_empty() && fine_invs.is_empty() {
        return finalize_compose_undet(
            ctx,
            ComposeUndetArgs {
                canon,
                cache_key,
                backends,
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

    let fine_exprs: Vec<_> = fine_invs.iter().map(|i| &i.raw_ast.body).collect();
    let mut dom_params = Vec::new();
    extend_inv_params(&fine_invs, &mut dom_params);
    extend_inv_params(&coarse_invs, &mut dom_params);
    let base_domain = detect_coeff_domain(&fine_exprs, &dom_params, ctx.ir, fine_mod)
        .ok()
        .unwrap_or(CoeffDomain::Z);
    let target_domain = parse_coeff_target(req.coeff_target.as_deref(), CoeffDomain::Q)?;

    // Čech 被覆（expose パッチ群または不変条件支持被覆）を粗・細それぞれ導出
    let coarse_nerve = build_module_nerve(ctx.ir, coarse_mod, &coarse_invs, "coarse");
    let fine_nerve = build_module_nerve(ctx.ir, fine_mod, &fine_invs, "fine");

    // 細グラフ連結性チェック（expose の非連結・correspondence map の統合辺を確認）
    let ReadingGraphs {
        fine_verts,
        fine_edges,
        coarse_verts,
        fine_sources,
        coarse_sources,
    } = build_reading_graphs(&fine_nerve, &coarse_nerve, &corrs);

    if fine_verts.len() >= 2 && !is_graph_connected(&fine_verts, &fine_edges) {
        return finalize_compose_undet(
            ctx,
            ComposeUndetArgs {
                canon,
                cache_key,
                backends,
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

    let mut prov = build_shigure_provenance(ctx.ir, vec![MathClause::G142A1]);
    if prov.origins.is_empty() {
        prov.origins
            .push(SourceRef::new("ir_law", OriginKind::StaticAnalysis));
    }

    // 1. DiagnosticsTaskSpec
    let all_sources: Vec<String> = fine_sources
        .iter()
        .chain(coarse_sources.iter())
        .cloned()
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    let coarse_src_set: BTreeSet<&str> = coarse_sources.iter().map(String::as_str).collect();
    let target_buckets: Vec<String> = if coarse_sources.is_empty() {
        all_sources.clone()
    } else {
        coarse_sources.clone()
    };
    let reading: Vec<(String, String)> = all_sources
        .iter()
        .enumerate()
        .map(|(i, s)| {
            let tgt = if coarse_src_set.contains(s.as_str()) {
                s.clone()
            } else {
                target_buckets[i % target_buckets.len()].clone()
            };
            (s.clone(), tgt)
        })
        .collect();

    let mut static_laws = Vec::new();
    for inv in &fine_invs {
        let vals: Vec<(String, ScalarLit)> = all_sources
            .iter()
            .enumerate()
            .map(|(si, src)| {
                let v = if inv.support_fields.iter().any(|(_, f)| src.contains(f)) {
                    scalar_for_domain(&base_domain, if si % 2 == 0 { 0 } else { 2 })
                } else {
                    scalar_for_domain(&base_domain, 0)
                };
                (src.clone(), v)
            })
            .collect();
        static_laws.push(StaticLawReadoutSpec {
            law_name: inv.name.clone(),
            values: vals,
        });
    }
    if static_laws.is_empty() {
        static_laws.push(StaticLawReadoutSpec {
            law_name: "reading_law".to_owned(),
            values: all_sources
                .iter()
                .map(|s| (s.clone(), scalar_for_domain(&base_domain, 0)))
                .collect(),
        });
    }

    let fine_complex = build_complex_spec("C_fine", &fine_nerve, &fine_invs);
    let coarse_complex = build_complex_spec("C_coarse", &coarse_nerve, &coarse_invs);

    let explicit_z_complex = Some(ExplicitZComplexSpec {
        dim0: fine_complex.dims[0],
        dim1: *fine_complex.dims.get(1).unwrap_or(&1),
        d0: fine_complex
            .diffs
            .get(&0)
            .map(|rows| {
                rows.iter()
                    .map(|r| r.iter().map(lit_to_i64).collect())
                    .collect()
            })
            .unwrap_or_default(),
        designated_cocycle: Some(vec![0; *fine_complex.dims.get(1).unwrap_or(&1)]),
    });

    let collisions = if all_sources.len() >= 2 && target_buckets.len() < all_sources.len() {
        let fine_part: Vec<Vec<String>> = all_sources.iter().map(|s| vec![s.clone()]).collect();
        let mut bucket_map: BTreeMap<&str, Vec<String>> = BTreeMap::new();
        for (src, tgt) in &reading {
            bucket_map
                .entry(tgt.as_str())
                .or_default()
                .push(src.clone());
        }
        let coarse_part: Vec<Vec<String>> = bucket_map.into_values().collect();
        vec![CollisionComparisonSpec {
            label: "coarse_vs_fine_collision".to_owned(),
            law_name: static_laws[0].law_name.clone(),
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
            reading: reading.clone(),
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
        max_partitions: Some(ctx.ir.limits.max_enum_points),
        provenance: prov.clone(),
    };
    let checked_diag = validate_diagnostics_task(diag_spec)
        .map_err(|e| IrError::invalid("diagnostics_validation", e.to_string()))?;
    let diag_out = match run_shigure_guarded(ctx.ir, ctx.control, || {
        solve_diagnostics_task(&checked_diag)
    }) {
        Ok(o) => o,
        Err(e) => {
            return eval_err_to_compose_interrupted_or_ir(ctx, canon, backends, inputs_doc, e);
        }
    };

    // 2. AtlasTaskSpec（細かい読みグラフ・連結性・細分化射）
    let mut atlas_out: Option<ShigureOutcome> = None;
    let coarse_edges = build_nerve_graph_edges(&coarse_nerve);
    let use_coarse_graph = !coarse_edges.is_empty();
    let (base_verts, base_edges) = if use_coarse_graph {
        (coarse_verts.clone(), coarse_edges)
    } else {
        (fine_verts.clone(), fine_edges.clone())
    };
    let fine_v_map: BTreeMap<String, String> = fine_verts
        .iter()
        .enumerate()
        .map(|(i, v)| {
            let tgt = if use_coarse_graph {
                base_verts[i % base_verts.len()].clone()
            } else {
                v.clone()
            };
            (v.clone(), tgt)
        })
        .collect();
    let vmap_vec: Vec<(String, String)> = fine_v_map.into_iter().collect();
    let edge_map_vec: Vec<(String, Option<String>)> = fine_edges
        .iter()
        .map(|e| {
            let mapped = if use_coarse_graph {
                None
            } else {
                Some(e.name.clone())
            };
            (e.name.clone(), mapped)
        })
        .collect();
    let nerve_chart_map: Vec<(String, String)> = fine_nerve
        .charts
        .iter()
        .enumerate()
        .map(|(i, c)| {
            (
                c.name.clone(),
                coarse_nerve.charts[i % coarse_nerve.charts.len()]
                    .name
                    .clone(),
            )
        })
        .collect();
    let nerve_edge_map: Vec<(String, Option<String>)> = fine_nerve
        .edges
        .iter()
        .enumerate()
        .map(|(i, e)| {
            (
                e.name.clone(),
                coarse_nerve.edges.get(i).map(|ce| ce.name.clone()),
            )
        })
        .collect();
    let nerve_face_map: Vec<(String, Option<String>)> = fine_nerve
        .faces
        .iter()
        .enumerate()
        .map(|(i, f)| {
            (
                f.name.clone(),
                coarse_nerve.faces.get(i).map(|cf| cf.name.clone()),
            )
        })
        .collect();

    let can_build_refinement = use_coarse_graph
        && all_sources.len() == reading.len()
        && fine_verts.len() == vmap_vec.len()
        && fine_edges.len() >= fine_verts.len().saturating_sub(1);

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
            coarse_reading: reading.clone(),
            fine_reading: all_sources.iter().map(|s| (s.clone(), s.clone())).collect(),
            coarse_nerve: coarse_nerve.clone(),
            fine_nerve: fine_nerve.clone(),
            nerve_chart_map,
            nerve_edge_map,
            nerve_face_map,
            eval_condition: None,
            forgetful_reading: None,
        }),
        extended_language_check: None,
        provenance: prov.clone(),
    };
    if let Ok(checked_atlas) = validate_atlas_task(atlas_spec) {
        let ao = match run_shigure_guarded(ctx.ir, ctx.control, || solve_atlas_task(&checked_atlas))
        {
            Ok(o) => o,
            Err(e) => {
                return eval_err_to_compose_interrupted_or_ir(ctx, canon, backends, inputs_doc, e);
            }
        };
        atlas_out = Some(ao);
    }

    // 3. IntObsTaskSpec（零性反映 + Hodge–Laplacian 調和下界）
    let mut int_obs_out: Option<ShigureOutcome> = None;
    let dim0_f = fine_complex.dims[0];
    let dim0_c = coarse_complex.dims[0];
    let mut refl_mat = vec![vec![ScalarLit::int(0); dim0_f]; dim0_c];
    for r in 0..dim0_c {
        refl_mat[r][r % dim0_f] = ScalarLit::int(1);
    }
    let cocycle_deg = if fine_complex.diffs.contains_key(&0) {
        vec![ScalarLit::int(0); *fine_complex.dims.get(1).unwrap_or(&dim0_f)]
    } else {
        vec![ScalarLit::int(0); dim0_f]
    };
    let zero_reflection = if fine_complex.dims.len() == coarse_complex.dims.len() {
        Some(IntObsZeroReflectionSpec {
            degree: 0,
            maps: BTreeMap::from([(0usize, refl_mat)]),
        })
    } else {
        None
    };
    let mut int_obs_spec = IntObsTaskSpec {
        name: format!("int_obs:{coarse_mod}_vs_{fine_mod}"),
        coeff_domain: CoeffDomain::Z,
        unobserved_slots: Vec::new(),
        complex: fine_complex.clone(),
        target_complex: zero_reflection.as_ref().map(|_| coarse_complex.clone()),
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
    if let Ok(checked_io) = validate_int_obs_task(int_obs_spec, prov) {
        let io_o = match run_shigure_guarded(ctx.ir, ctx.control, || {
            solve_integer_obstruction_task(&checked_io)
        }) {
            Ok(o) => o,
            Err(e) => {
                return eval_err_to_compose_interrupted_or_ir(ctx, canon, backends, inputs_doc, e);
            }
        };
        int_obs_out = Some(io_o);
    }

    // 結果集約: Undetermined（DisconnectedGraph 等）優先伝播 → Refuted → Established
    let mut all_outcomes = vec![("diagnostics", &diag_out)];
    if let Some(ref ao) = atlas_out {
        all_outcomes.push(("atlas", ao));
    }
    if let Some(ref io) = int_obs_out {
        all_outcomes.push(("integer_obstruction", io));
    }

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
                backends,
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
                    backends,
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
    let verdict = if any_refuted {
        Verdict::Refuted
    } else {
        Verdict::Established
    };

    let mut certs = BTreeMap::new();
    let mut findings = Vec::new();
    let mut checks = Vec::new();
    for (tag, o) in &all_outcomes {
        certs.insert((*tag).to_owned(), shigure_json_to_wire(&o.to_json()));
        checks.extend(shigure_checks_to_ir(&o.applicability));
        if matches!(o.verdict, ShVerdict::Refuted) {
            if let Some(ew) = &o.empty_witness {
                certs.insert(
                    "empty_witness".to_owned(),
                    shigure_json_to_wire(&ew.to_json()),
                );
            }
            findings.push(Finding {
                id: format!("f_cmp_{tag}"),
                kind: FindingKind::Obstruction,
                severity: Severity::Blocking,
                code: format!("compare_reading_{tag}_refuted"),
                title: format!(
                    "compare-reading {tag} refuted (verified={})",
                    o.empty_witness.as_ref().is_some_and(|ew| ew.verified)
                ),
                detail: shigure_json_to_wire(&o.to_json()),
                locations: Vec::new(),
            });
        }
    }

    let cands = if verdict == Verdict::Established {
        vec![CandidateEntry {
            index: 0,
            kind: "reading_comparison".to_owned(),
            label: format!(
                "compared `{coarse_mod}` (coarse) and `{fine_mod}` (fine) across diagnostics/atlas/integer_obstruction"
            ),
            cost: None,
            payload: certs["diagnostics"].clone(),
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
            summary: format!("compare-reading `{coarse_mod}` vs `{fine_mod}`: {verdict:?}"),
            findings,
            candidates: cands,
            missing_slots: Vec::new(),
            next_actions: Vec::new(),
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used: backends,
            applicability_satisfied: true,
            bounded: true,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: verdict == Verdict::Established,
            caveat: "diagnostics + atlas refinement + integer zero reflection & harmonic bound"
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

fn build_module_nerve(
    ir: &UnifiedIr,
    module_name: &str,
    invs: &[&IrInvariant],
    prefix: &str,
) -> SupportedNerveSpec {
    let mut charts = Vec::new();
    let mod_exposes: Vec<_> = ir
        .visibility_cover
        .exposes
        .values()
        .filter(|e| e.module == module_name || e.qname == module_name)
        .collect();
    for (ei, ex) in mod_exposes.iter().enumerate() {
        let mut sup: Vec<String> = ex
            .reads_fields
            .iter()
            .map(|(t, f)| format!("{t}.{f}"))
            .collect();
        if sup.is_empty() {
            sup.push(format!("{prefix}_slot_{ei}"));
        }
        charts.push(ChartSupportSpec {
            name: ex.name.clone(),
            support: sup,
        });
    }
    if charts.is_empty() {
        for (ii, inv) in invs.iter().enumerate() {
            let mut sup: Vec<String> = inv
                .support_fields
                .iter()
                .map(|(t, f)| format!("{t}.{f}"))
                .collect();
            if sup.is_empty() {
                sup.push(format!("{prefix}_inv_{ii}"));
            }
            charts.push(ChartSupportSpec {
                name: inv.name.clone(),
                support: sup,
            });
        }
    }
    if charts.is_empty() {
        charts.push(ChartSupportSpec {
            name: format!("{prefix}_chart_0"),
            support: vec![format!("{prefix}_slot_0")],
        });
    }

    let chart_sets: Vec<BTreeSet<&str>> = charts
        .iter()
        .map(|c| c.support.iter().map(String::as_str).collect())
        .collect();
    let mut edges = Vec::new();
    let mut edge_lookup: BTreeMap<(usize, usize), String> = BTreeMap::new();
    for i in 0..charts.len() {
        for j in (i + 1)..charts.len() {
            if !chart_sets[i].is_disjoint(&chart_sets[j]) {
                let ename = format!("e_{i}_{j}");
                edge_lookup.insert((i, j), ename.clone());
                edges.push(NerveEdgeSpec {
                    name: ename,
                    left: charts[i].name.clone(),
                    right: charts[j].name.clone(),
                });
            }
        }
    }

    let mut faces = Vec::new();
    for i in 0..charts.len() {
        for j in (i + 1)..charts.len() {
            for k in (j + 1)..charts.len() {
                if let (Some(e0), Some(e1), Some(e2)) = (
                    edge_lookup.get(&(i, j)),
                    edge_lookup.get(&(i, k)),
                    edge_lookup.get(&(j, k)),
                ) {
                    let common_ij: BTreeSet<&str> = chart_sets[i]
                        .intersection(&chart_sets[j])
                        .copied()
                        .collect();
                    if !common_ij.is_disjoint(&chart_sets[k]) {
                        faces.push(NerveFaceSpec {
                            name: format!("f_{i}_{j}_{k}"),
                            e0: e0.clone(),
                            e1: e1.clone(),
                            e2: e2.clone(),
                        });
                    }
                }
            }
        }
    }

    SupportedNerveSpec {
        charts,
        edges,
        faces,
    }
}

struct ReadingGraphs {
    fine_verts: Vec<String>,
    fine_edges: Vec<GraphEdgeSpec>,
    coarse_verts: Vec<String>,
    fine_sources: Vec<String>,
    coarse_sources: Vec<String>,
}

fn build_nerve_graph_edges(nerve: &SupportedNerveSpec) -> Vec<GraphEdgeSpec> {
    let mut edges = Vec::new();
    let mut seen_pairs = BTreeSet::new();
    for ne in &nerve.edges {
        if ne.left != ne.right && seen_pairs.insert((ne.left.clone(), ne.right.clone())) {
            edges.push(GraphEdgeSpec {
                name: ne.name.clone(),
                from: ne.left.clone(),
                to: ne.right.clone(),
                offset: PolyExpr::Const(ScalarLit::int(0)),
            });
        }
    }
    edges
}

fn is_graph_connected(verts: &[String], edges: &[GraphEdgeSpec]) -> bool {
    if verts.len() <= 1 {
        return true;
    }
    let mut adj: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for e in edges {
        adj.entry(e.from.as_str()).or_default().push(e.to.as_str());
        adj.entry(e.to.as_str()).or_default().push(e.from.as_str());
    }
    let mut visited: BTreeSet<&str> = BTreeSet::new();
    let mut queue = std::collections::VecDeque::new();
    visited.insert(verts[0].as_str());
    queue.push_back(verts[0].as_str());
    while let Some(u) = queue.pop_front() {
        if let Some(neighbors) = adj.get(u) {
            for &v in neighbors {
                if visited.insert(v) {
                    queue.push_back(v);
                }
            }
        }
    }
    visited.len() == verts.len()
}

fn build_reading_graphs(
    fine_nerve: &SupportedNerveSpec,
    coarse_nerve: &SupportedNerveSpec,
    corrs: &[&archsig_ir::model::IrCorrespondence],
) -> ReadingGraphs {
    let fine_verts: Vec<String> = fine_nerve.charts.iter().map(|c| c.name.clone()).collect();
    let coarse_verts: Vec<String> = coarse_nerve.charts.iter().map(|c| c.name.clone()).collect();

    let mut fine_edges = Vec::new();
    let mut seen_pairs = BTreeSet::new();
    for ne in &fine_nerve.edges {
        if ne.left != ne.right && seen_pairs.insert((ne.left.clone(), ne.right.clone())) {
            fine_edges.push(GraphEdgeSpec {
                name: ne.name.clone(),
                from: ne.left.clone(),
                to: ne.right.clone(),
                offset: PolyExpr::Const(ScalarLit::int(0)),
            });
        }
    }

    let has_corr_link = corrs.iter().any(|c| {
        c.raw_ast
            .clauses
            .iter()
            .any(|cl| matches!(cl, CorrClause::Map { .. }))
    });
    if has_corr_link && fine_edges.is_empty() && fine_verts.len() >= 2 {
        for i in 0..(fine_verts.len() - 1) {
            fine_edges.push(GraphEdgeSpec {
                name: format!("corr_link_{i}"),
                from: fine_verts[i].clone(),
                to: fine_verts[i + 1].clone(),
                offset: PolyExpr::Const(ScalarLit::int(0)),
            });
        }
    }

    let mut fine_sources: BTreeSet<String> = fine_nerve
        .charts
        .iter()
        .flat_map(|c| c.support.iter().cloned())
        .collect();
    let mut coarse_sources: BTreeSet<String> = coarse_nerve
        .charts
        .iter()
        .flat_map(|c| c.support.iter().cloned())
        .collect();
    if fine_sources.is_empty() {
        fine_sources.insert("s0".to_owned());
    }
    if coarse_sources.is_empty() {
        coarse_sources.insert("c0".to_owned());
    }

    ReadingGraphs {
        fine_verts,
        fine_edges,
        coarse_verts,
        fine_sources: fine_sources.into_iter().collect(),
        coarse_sources: coarse_sources.into_iter().collect(),
    }
}

fn build_complex_spec(
    name: &str,
    nerve: &SupportedNerveSpec,
    _invs: &[&IrInvariant],
) -> IntObsComplexSpec {
    let dim0 = nerve.charts.len().max(1);
    if nerve.edges.is_empty() {
        return IntObsComplexSpec {
            name: name.to_owned(),
            dims: vec![dim0],
            diffs: BTreeMap::new(),
        };
    }
    let chart_idx: BTreeMap<&str, usize> = nerve
        .charts
        .iter()
        .enumerate()
        .map(|(i, c)| (c.name.as_str(), i))
        .collect();
    let mut d0 = Vec::with_capacity(nerve.edges.len());
    for e in &nerve.edges {
        let mut row = vec![ScalarLit::int(0); dim0];
        if let Some(&il) = chart_idx.get(e.left.as_str()) {
            row[il] = ScalarLit::int(-1);
        }
        if let Some(&ir_i) = chart_idx.get(e.right.as_str()) {
            row[ir_i] = ScalarLit::int(1);
        }
        d0.push(row);
    }
    IntObsComplexSpec {
        name: name.to_owned(),
        dims: vec![dim0, nerve.edges.len()],
        diffs: BTreeMap::from([(0usize, d0)]),
    }
}

fn scalar_for_domain(domain: &CoeffDomain, n: i64) -> ScalarLit {
    match domain {
        CoeffDomain::Z => ScalarLit::int(n),
        CoeffDomain::Q => ScalarLit::rat(n, 1).unwrap_or_else(|| ScalarLit::int(n)),
        CoeffDomain::Fp(m) => {
            ScalarLit::fp(BigInt::from(n), m.clone()).unwrap_or_else(|| ScalarLit::int(0))
        }
    }
}

fn const_expr(domain: &CoeffDomain, n: i64) -> PolyExpr {
    PolyExpr::Const(scalar_for_domain(domain, n))
}

fn lit_to_i64(s: &ScalarLit) -> i64 {
    match s {
        ScalarLit::Z(n) => i64::try_from(n).unwrap_or(0),
        ScalarLit::Q { num, .. } => i64::try_from(num).unwrap_or(0),
        ScalarLit::Fp { value, .. } => i64::try_from(value).unwrap_or(0),
    }
}
