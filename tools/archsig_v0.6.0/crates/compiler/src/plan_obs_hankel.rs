//! Stage B-4 `plan-obs --from-trace`: ブラックボックス線形最小実現・Hankel 復元・同型比較。

use crate::plan_obs::PlanObsRequest;
use crate::poly_lower::{int_to_scalar, provenance_to_source_ref};
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, UndeterminedOutcomeArgs, eval_err_to_ir,
    finalize_compute_outcome, finalize_interrupted, finalize_undetermined_outcome,
    map_shigure_verdict, map_silence_reason, parse_scalar_lit_str, run_shigure_guarded,
    shigure_checks_to_ir, shigure_json_to_wire,
};
use archsig_ir::model::IrTrace;
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    BackendKind, CandidateEntry, EvidenceDoc, Finding, FindingKind, HumanGate, IrError, IrResult,
    NextAction, ProofScopeKind, ResponseEnvelope, Severity, Verdict, WireJson,
};
use archsig_lang::ast::archmap::{ValueExpr, ValueExprKind};
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::ir::hankel::{
    HankelCompareSpec, HankelOpSpec, HankelRealizationBodySpec, HankelSortSpec,
    HankelTableEntrySpec, HankelTaskSpec, validate_hankel_task,
};
use archsig_shigure::ir::provenance::{MathClause, Provenance};
use archsig_shigure::ir::result_ch23::HankelSynthesisDetail;
use archsig_shigure::ir::term::{CoeffDomain, ScalarLit};
use archsig_shigure::solve_hankel_realization_task;
use num_bigint::BigInt;
use num_traits::Zero;
use std::collections::{BTreeMap, BTreeSet};

pub(crate) fn run_plan_obs_hankel(
    ctx: &CompileCtx<'_>,
    req: &PlanObsRequest,
    cache_key: &CommandCacheKey,
    canonical_args: &str,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let trace_id = req.trace.as_deref().ok_or_else(|| {
        IrError::usage(
            "missing_trace",
            "`plan-obs --from-trace` requires a trace ID",
        )
    })?;
    let trace = ctx
        .ir
        .operation_system
        .traces
        .get(trace_id)
        .ok_or_else(|| IrError::usage("unknown_trace", format!("trace `{trace_id}` not found")))?;

    let inputs_doc = WireJson::obj([
        ("trace", WireJson::Str(trace_id.to_owned())),
        ("check_minimality", WireJson::Bool(req.check_minimality)),
        (
            "compare",
            req.compare
                .as_ref()
                .map_or(WireJson::Null, |c| WireJson::Str(c.clone())),
        ),
    ]);

    let coeff_domain = infer_trace_coeff_domain(&trace.observing, trace);
    let mut prov = Provenance::new(
        ctx.ir
            .object_model
            .origins
            .values()
            .map(provenance_to_source_ref)
            .collect(),
        vec![MathClause::AatCh23Thm23Dot10, MathClause::AatCh23Lem23Dot8],
    );
    if prov.origins.is_empty() {
        prov.origins
            .push(provenance_to_source_ref(&trace.provenance));
    }

    let built = match build_hankel_from_trace(trace, &coeff_domain, req) {
        Ok(b) => b,
        Err(detail) => {
            return finalize_undetermined_outcome(
                ctx,
                Some(cache_key),
                UndeterminedOutcomeArgs {
                    command: "plan-obs",
                    canonical_args,
                    code: archsig_ir::UndeterminedCode::ApplicabilityConditionNotMet,
                    detail,
                    backends_used: vec![BackendKind::HankelRealization],
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    vacuously_true_empty_fiber: false,
                    missing_slots: Vec::new(),
                    next_actions: Vec::new(),
                    inputs_doc,
                },
            );
        }
    };

    if !built.table_conflicts.is_empty() {
        let findings: Vec<Finding> = built
            .table_conflicts
            .iter()
            .enumerate()
            .map(|(i, msg)| Finding {
                id: format!("plan-obs.hankel.conflict.{i}"),
                kind: FindingKind::Counterexample,
                severity: Severity::Blocking,
                code: "inconsistent_trace_entries".to_owned(),
                title: msg.clone(),
                detail: WireJson::obj([("detail", WireJson::Str(msg.clone()))]),
                locations: Vec::new(),
            })
            .collect();
        return finalize_compute_outcome(
            ctx,
            Some(cache_key),
            ComputeOutcomeArgs {
                command: "plan-obs",
                canonical_args,
                verdict: Verdict::Refuted,
                interrupt_kind: None,
                summary: format!(
                    "plan-obs --from-trace {trace_id}: conflicting trace outputs for identical op path"
                ),
                findings,
                candidates: Vec::new(),
                missing_slots: Vec::new(),
                next_actions: vec![NextAction::AskHuman {
                    gate: HumanGate::ReviewConstraintsOrScope,
                    options: vec!["add_state_sort".to_owned(), "clean_trace".to_owned()],
                    reason: "identical step path produced incompatible outputs".to_owned(),
                }],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                backends_used: vec![BackendKind::HankelRealization],
                applicability_satisfied: true,
                bounded: true,
                vacuously_true_empty_fiber: false,
                reevaluation_verified: true,
                caveat: "conflicting trace table entries refute deterministic linear realization"
                    .to_owned(),
                applicability_checks: Vec::new(),
                certificates: BTreeMap::new(),
                reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
                inputs_doc,
            },
        );
    }

    let checked = match validate_hankel_task(built.spec.clone(), prov.clone()) {
        Ok(c) => c,
        Err(e) => {
            return finalize_undetermined_outcome(
                ctx,
                Some(cache_key),
                UndeterminedOutcomeArgs {
                    command: "plan-obs",
                    canonical_args,
                    code: archsig_ir::UndeterminedCode::ApplicabilityConditionNotMet,
                    detail: format!("hankel validation failed: {e:?}"),
                    backends_used: vec![BackendKind::HankelRealization],
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    vacuously_true_empty_fiber: false,
                    missing_slots: Vec::new(),
                    next_actions: Vec::new(),
                    inputs_doc,
                },
            );
        }
    };

    let synth_out = match run_shigure_guarded(ctx.ir, ctx.control, || {
        solve_hankel_realization_task(&checked)
    }) {
        Ok(o) => o,
        Err(archsig_eval::EvalError::Interrupted { signal, detail }) => {
            return finalize_interrupted(
                ctx,
                "plan-obs",
                canonical_args,
                signal,
                detail,
                vec![BackendKind::HankelRealization],
                inputs_doc,
            );
        }
        Err(e) => return Err(eval_err_to_ir(e)),
    };

    if let archsig_shigure::ir::result::Verdict::Undetermined(reason) = &synth_out.verdict {
        let (code, detail, acts) = map_silence_reason(reason);
        return finalize_undetermined_outcome(
            ctx,
            Some(cache_key),
            UndeterminedOutcomeArgs {
                command: "plan-obs",
                canonical_args,
                code,
                detail,
                backends_used: vec![BackendKind::HankelRealization],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                vacuously_true_empty_fiber: false,
                missing_slots: Vec::new(),
                next_actions: acts,
                inputs_doc,
            },
        );
    }

    let mut final_outcome = synth_out.clone();
    if (req.check_minimality || req.compare.is_some())
        && let Some(detail) = synth_out.hankel_realization.as_ref()
        && let Some(synth) = detail.synthesis.as_ref()
        && let Some(left_body) = synthesis_to_body_spec(synth, &coeff_domain)
    {
        let compare_body = if let Some(cmp_id) = &req.compare {
            match synthesize_compare_target(ctx, cmp_id, &coeff_domain, req, &prov) {
                Ok(right_body) => Some(HankelCompareSpec {
                    left: left_body.clone(),
                    right: right_body,
                }),
                Err(err_msg) => {
                    return finalize_undetermined_outcome(
                        ctx,
                        Some(cache_key),
                        UndeterminedOutcomeArgs {
                            command: "plan-obs",
                            canonical_args,
                            code: archsig_ir::UndeterminedCode::ApplicabilityConditionNotMet,
                            detail: err_msg,
                            backends_used: vec![BackendKind::HankelRealization],
                            scope_kind: ProofScopeKind::ExactAlgebraicModel,
                            vacuously_true_empty_fiber: false,
                            missing_slots: Vec::new(),
                            next_actions: Vec::new(),
                            inputs_doc,
                        },
                    );
                }
            }
        } else {
            None
        };

        let verify_spec = HankelTaskSpec {
            name: format!("{}_verify", built.spec.name),
            coeff_domain: built.spec.coeff_domain.clone(),
            unobserved_slots: Vec::new(),
            nonlinear_out_of_scope: false,
            sorts: built.spec.sorts.clone(),
            ops: built.spec.ops.clone(),
            laws: built.spec.laws.clone(),
            hankel_table: None,
            minimality_check: req.check_minimality.then_some(left_body),
            compare_realizations: compare_body,
        };
        if let Ok(checked_v) = validate_hankel_task(verify_spec, prov) {
            match run_shigure_guarded(ctx.ir, ctx.control, || {
                solve_hankel_realization_task(&checked_v)
            }) {
                Ok(vo) => {
                    if let Some(mut merged_detail) = vo.hankel_realization.clone() {
                        merged_detail.synthesis = Some(synth.clone());
                        final_outcome.hankel_realization = Some(merged_detail);
                    }
                    final_outcome.verdict = vo.verdict;
                    final_outcome.applicability.extend(vo.applicability);
                }
                Err(archsig_eval::EvalError::Interrupted { signal, detail }) => {
                    return finalize_interrupted(
                        ctx,
                        "plan-obs",
                        canonical_args,
                        signal,
                        detail,
                        vec![BackendKind::HankelRealization],
                        inputs_doc,
                    );
                }
                Err(e) => return Err(eval_err_to_ir(e)),
            }
        }
    }

    if let archsig_shigure::ir::result::Verdict::Undetermined(reason) = &final_outcome.verdict {
        let (code, detail, acts) = map_silence_reason(reason);
        return finalize_undetermined_outcome(
            ctx,
            Some(cache_key),
            UndeterminedOutcomeArgs {
                command: "plan-obs",
                canonical_args,
                code,
                detail,
                backends_used: vec![BackendKind::HankelRealization],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                vacuously_true_empty_fiber: false,
                missing_slots: Vec::new(),
                next_actions: acts,
                inputs_doc,
            },
        );
    }

    let verdict = map_shigure_verdict(&final_outcome.verdict);
    let mut findings = Vec::new();
    let mut candidates = Vec::new();
    let mut certificates = BTreeMap::new();
    let mut reeval_ok = true;

    if let Some(hd) = &final_outcome.hankel_realization {
        certificates.insert(
            "hankel_realization".to_owned(),
            shigure_json_to_wire(&hd.to_json()),
        );
        if let Some(synth) = &hd.synthesis {
            reeval_ok = synth.reevaluation.matched;
            for sort_r in &synth.reconstructed_sorts {
                candidates.push(CandidateEntry {
                    index: candidates.len(),
                    kind: "hankel_sort_realization".to_owned(),
                    label: format!("{} (rank {})", sort_r.sort, sort_r.hankel_rank),
                    cost: None,
                    payload: shigure_json_to_wire(&sort_r.to_json()),
                });
            }
            for op_r in &synth.reconstructed_ops {
                findings.push(Finding {
                    id: format!("plan-obs.hankel.op.{}", op_r.op),
                    kind: FindingKind::Realization,
                    severity: Severity::Info,
                    code: "reconstructed_linear_operator".to_owned(),
                    title: format!(
                        "reconstructed operator `{}` ({} -> {})",
                        op_r.op, op_r.src, op_r.dst
                    ),
                    detail: shigure_json_to_wire(&op_r.to_json()),
                    locations: Vec::new(),
                });
            }
        }
        if let Some(cmp) = &hd.comparison
            && let Some(sep) = &cmp.shortest_separating_word
        {
            findings.push(Finding {
                id: "plan-obs.hankel.separating_word".to_owned(),
                kind: FindingKind::Counterexample,
                severity: Severity::Blocking,
                code: "non_isomorphic_realizations".to_owned(),
                title: format!("shortest separating word: [{}]", sep.path.join(", ")),
                detail: shigure_json_to_wire(&sep.to_json()),
                locations: Vec::new(),
            });
        }
    }

    let next_actions = if verdict == Verdict::Refuted {
        vec![NextAction::AskHuman {
            gate: HumanGate::ReviewConstraintsOrScope,
            options: vec![
                "increase_max_state_dim".to_owned(),
                "inspect_separating_word".to_owned(),
            ],
            reason: "trace behavior could not be minimally/isomorphically realized under bound"
                .to_owned(),
        }]
    } else {
        Vec::new()
    };

    finalize_compute_outcome(
        ctx,
        Some(cache_key),
        ComputeOutcomeArgs {
            command: "plan-obs",
            canonical_args,
            verdict,
            interrupt_kind: None,
            summary: format!(
                "plan-obs --from-trace {trace_id}: {} (reconstructed: {})",
                verdict.as_str(),
                candidates.len()
            ),
            findings,
            candidates,
            missing_slots: Vec::new(),
            next_actions,
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used: vec![BackendKind::HankelRealization],
            applicability_satisfied: true,
            bounded: true,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: reeval_ok,
            caveat: "bounded black-box Hankel linear realization up to word length 2N-1".to_owned(),
            applicability_checks: shigure_checks_to_ir(&final_outcome.applicability),
            certificates,
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(reeval_ok))]),
            inputs_doc,
        },
    )
}

struct BuiltHankel {
    spec: HankelTaskSpec,
    table_conflicts: Vec<String>,
}

fn infer_trace_coeff_domain(observing: &ResolvedType, trace: &IrTrace) -> CoeffDomain {
    match observing {
        ResolvedType::Q => CoeffDomain::Q,
        ResolvedType::Fp(p) => CoeffDomain::Fp(p.clone()),
        ResolvedType::Z => CoeffDomain::Z,
        _ => {
            for e in &trace.entries {
                match &e.output.kind {
                    ValueExprKind::Rat { .. } => return CoeffDomain::Q,
                    ValueExprKind::Fp(fp) => return CoeffDomain::Fp(fp.modulus.clone()),
                    _ => {}
                }
            }
            CoeffDomain::Z
        }
    }
}

fn build_hankel_from_trace(
    trace: &IrTrace,
    domain: &CoeffDomain,
    req: &PlanObsRequest,
) -> Result<BuiltHankel, String> {
    if trace.entries.is_empty() {
        return Err(format!("trace `{}` has zero entries", trace.id));
    }
    let sort_name = trace
        .on_types
        .first()
        .cloned()
        .unwrap_or_else(|| "State".to_owned());
    let state_dim = req
        .max_state_dims
        .get(&sort_name)
        .copied()
        .or(req.default_max_state_dim)
        .unwrap_or(1)
        .max(1);
    let max_len = state_dim.saturating_mul(2).saturating_sub(1);

    let mut op_names = BTreeSet::new();
    let mut output_dim = 1usize;
    let mut parsed_entries = Vec::new();
    for entry in &trace.entries {
        for st in &entry.steps {
            op_names.insert(st.op.clone());
        }
        let vec_out = value_expr_to_scalar_vec(&entry.output, domain).ok_or_else(|| {
            format!(
                "trace `{}` output could not be lowered to scalars",
                trace.id
            )
        })?;
        output_dim = output_dim.max(vec_out.len());
        // `validate_path` iterates `path.iter().rev()`, so execution step sequence `steps` is reversed.
        let path: Vec<String> = entry.steps.iter().rev().map(|s| s.op.clone()).collect();
        parsed_entries.push((path, vec_out));
    }

    let sorts = vec![HankelSortSpec {
        name: sort_name.clone(),
        state_dim,
        input_dim: 1,
        output_dim,
    }];
    let ops: Vec<HankelOpSpec> = op_names
        .into_iter()
        .map(|name| HankelOpSpec {
            name,
            src: sort_name.clone(),
            dst: sort_name.clone(),
        })
        .collect();

    let zero = int_to_scalar(&BigInt::zero(), domain).map_err(|e| e.message())?;
    let mut by_path: BTreeMap<Vec<String>, Vec<Vec<ScalarLit>>> = BTreeMap::new();
    let mut table_conflicts = Vec::new();

    for (path, mut vals) in parsed_entries {
        if path.len() > max_len {
            continue;
        }
        while vals.len() < output_dim {
            vals.push(zero.clone());
        }
        let mat: Vec<Vec<ScalarLit>> = vals.into_iter().map(|v| vec![v]).collect();
        if let Some(prev) = by_path.get(&path) {
            if prev != &mat {
                table_conflicts.push(format!(
                    "path [{}] mapped to conflicting outputs",
                    path.join(", ")
                ));
            }
        } else {
            by_path.insert(path, mat);
        }
    }

    let table: Vec<HankelTableEntrySpec> = by_path
        .into_iter()
        .map(|(path, matrix)| HankelTableEntrySpec {
            path,
            src: sort_name.clone(),
            dst: sort_name.clone(),
            matrix,
        })
        .collect();

    Ok(BuiltHankel {
        spec: HankelTaskSpec {
            name: format!("hankel_{}", trace.id),
            coeff_domain: domain.clone(),
            unobserved_slots: Vec::new(),
            nonlinear_out_of_scope: false,
            sorts,
            ops,
            laws: Vec::new(),
            hankel_table: Some(table),
            minimality_check: None,
            compare_realizations: None,
        },
        table_conflicts,
    })
}

fn value_expr_to_scalar_vec(ve: &ValueExpr, domain: &CoeffDomain) -> Option<Vec<ScalarLit>> {
    match &ve.kind {
        ValueExprKind::Int(n) => int_to_scalar(n, domain).ok().map(|s| vec![s]),
        ValueExprKind::Bool(b) => int_to_scalar(&i64::from(*b).into(), domain)
            .ok()
            .map(|s| vec![s]),
        ValueExprKind::Rat { num, den } => match domain {
            CoeffDomain::Q => ScalarLit::rat(num.clone(), den.clone()).map(|s| vec![s]),
            CoeffDomain::Z if *den == BigInt::from(1) => Some(vec![ScalarLit::int(num.clone())]),
            _ => None,
        },
        ValueExprKind::Fp(fp) => match domain {
            CoeffDomain::Fp(m) if *m == fp.modulus => {
                ScalarLit::fp(fp.value.clone(), m.clone()).map(|s| vec![s])
            }
            _ => None,
        },
        ValueExprKind::Tuple(items) | ValueExprKind::List(items) => {
            let mut out = Vec::with_capacity(items.len());
            for it in items {
                out.extend(value_expr_to_scalar_vec(it, domain)?);
            }
            Some(out)
        }
        ValueExprKind::Annotated { expr, .. } => value_expr_to_scalar_vec(expr, domain),
        _ => None,
    }
}

fn synthesis_to_body_spec(
    synth: &HankelSynthesisDetail,
    domain: &CoeffDomain,
) -> Option<HankelRealizationBodySpec> {
    let mut inputs = BTreeMap::new();
    let mut outputs = BTreeMap::new();
    let mut op_matrices = BTreeMap::new();

    for sr in &synth.reconstructed_sorts {
        inputs.insert(sr.sort.clone(), parse_matrix(&sr.input_matrix, domain)?);
        outputs.insert(sr.sort.clone(), parse_matrix(&sr.output_matrix, domain)?);
    }
    for op in &synth.reconstructed_ops {
        op_matrices.insert(op.op.clone(), parse_matrix(&op.matrix, domain)?);
    }
    Some(HankelRealizationBodySpec {
        inputs,
        outputs,
        op_matrices,
    })
}

fn parse_matrix(raw: &[Vec<String>], domain: &CoeffDomain) -> Option<Vec<Vec<ScalarLit>>> {
    raw.iter()
        .map(|row| {
            row.iter()
                .map(|cell| parse_scalar_lit_str(cell, domain))
                .collect::<Option<Vec<_>>>()
        })
        .collect()
}

fn synthesize_compare_target(
    ctx: &CompileCtx<'_>,
    cmp_id: &str,
    domain: &CoeffDomain,
    req: &PlanObsRequest,
    prov: &Provenance,
) -> Result<HankelRealizationBodySpec, String> {
    if let Some(cmp_trace) = ctx.ir.operation_system.traces.get(cmp_id) {
        let built = build_hankel_from_trace(cmp_trace, domain, req)?;
        if !built.table_conflicts.is_empty() {
            return Err(format!(
                "comparison trace `{cmp_id}` has conflicting entries"
            ));
        }
        let checked = validate_hankel_task(built.spec, prov.clone())
            .map_err(|e| format!("comparison trace `{cmp_id}` validation failed: {e:?}"))?;
        let out = run_shigure_guarded(ctx.ir, ctx.control, || {
            solve_hankel_realization_task(&checked)
        })
        .map_err(|e| format!("comparison trace `{cmp_id}` aborted: {e:?}"))?;
        let synth = out
            .hankel_realization
            .and_then(|h| h.synthesis)
            .ok_or_else(|| format!("comparison trace `{cmp_id}` did not yield a realization"))?;
        return synthesis_to_body_spec(&synth, domain)
            .ok_or_else(|| format!("failed to parse realization matrices for `{cmp_id}`"));
    }

    let mod_ops: Vec<_> = ctx
        .ir
        .operation_system
        .operations
        .values()
        .filter(|op| op.module == cmp_id)
        .collect();
    if mod_ops.is_empty() {
        return Err(format!(
            "`--compare {cmp_id}` matches neither a trace ID nor a Law module"
        ));
    }
    Err(format!(
        "comparing against Law module `{cmp_id}` requires trace-aligned matrix presentation"
    ))
}
