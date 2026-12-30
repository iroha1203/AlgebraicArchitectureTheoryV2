//! E3 #1: `verify --on <minimal-realization-handle> --all-words` の実行経路。
//!
//! 永続化された最小実現 $(x_0, \{A_o\}, C)$ を線形 `SafeSchemeTaskSpec` へ直接写像し、
//! 対象エンティティの `invariant required` に対して全語安全性と定理 24.3 所属恒等式証明を算出する。

use crate::plan_obs::hankel_handle::{parse_coeff_domain_str, select_realization_sort};
use crate::poly_lower::{PolyLowerEnv, formula_to_poly_equations, int_to_scalar};
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, UndeterminedOutcomeArgs, build_shigure_provenance,
    finalize_compute_outcome, finalize_undetermined_outcome, handle_eval_err_or_undet,
    map_silence_reason, parse_scalar_lit_str, run_shigure_guarded, run_shigure_validated,
    shigure_checks_to_ir,
};
use crate::verify::{VerifyMode, VerifyRequest};
use archsig_ir::minimal_realization::{
    PersistedMinimalRealization, PersistedRealizationOp, PersistedRealizationSort,
};
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    BackendKind, EvidenceDoc, Finding, FindingCode, FindingKind, IrError, IrResult, ProofScopeKind,
    ResponseEnvelope, Severity, UndeterminedCode, Verdict, WireJson,
};
use archsig_shigure::ir::provenance::MathClause;
use archsig_shigure::ir::result::Verdict as ShVerdict;
use archsig_shigure::ir::result::safe_scheme::SafeSchemeOutcomeDetail;
use archsig_shigure::ir::safe_scheme::{
    SafeSchemeDualStateSpec, SafeSchemeInitialStateSpec, SafeSchemeLawSpec, SafeSchemeOpSpec,
    SafeSchemeTaskSpec, validate_safe_scheme_task,
};
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use archsig_shigure::solve_safe_scheme_task;
use num_bigint::{BigInt, BigUint};
use std::collections::{BTreeMap, BTreeSet};

fn is_zero_scalar_lit(lit: &ScalarLit) -> bool {
    match lit {
        ScalarLit::Z(n) => n == &BigInt::from(0),
        ScalarLit::Q { num, .. } => num == &BigInt::from(0),
        ScalarLit::Fp { value, .. } => value == &BigUint::from(0u32),
    }
}

fn realization_undet(
    ctx: &CompileCtx<'_>,
    cache_key: Option<&CommandCacheKey>,
    canonical_args: &str,
    code: UndeterminedCode,
    detail: String,
    next_actions: Vec<archsig_ir::NextAction>,
    inputs_doc: WireJson,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    finalize_undetermined_outcome(
        ctx,
        cache_key,
        UndeterminedOutcomeArgs {
            command: "verify",
            canonical_args,
            code,
            detail,
            backends_used: vec![BackendKind::SafeScheme, BackendKind::HankelRealization],
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            vacuously_true_empty_fiber: false,
            missing_slots: Vec::new(),
            next_actions,
            inputs_doc,
            limit_info: None,
        },
    )
}

fn build_realization_safe_scheme_ops(
    mr: &PersistedMinimalRealization,
    sort_rec: &PersistedRealizationSort,
    vars: &[String],
    domain: &CoeffDomain,
    req_ops: &[String],
    handle_id: &str,
) -> IrResult<Vec<SafeSchemeOpSpec>> {
    let mut sh_ops = Vec::new();
    let end_ops: Vec<&PersistedRealizationOp> = mr
        .ops
        .iter()
        .filter(|op| op.src == sort_rec.sort && op.dst == sort_rec.sort)
        .collect();
    for want in req_ops {
        let matched = end_ops
            .iter()
            .any(|op| op.op == *want || op.op.rsplit('.').next() == Some(want.as_str()));
        if !matched {
            return Err(IrError::usage(
                "invalid_operation",
                format!(
                    "`--op {want}` does not match any endomorphism operation on sort `{}` in minimal realization `{handle_id}`",
                    sort_rec.sort
                ),
            ));
        }
    }
    let op_filter: BTreeSet<&str> = req_ops.iter().map(String::as_str).collect();
    let zero_lit = int_to_scalar(&0.into(), domain)
        .map_err(|e| IrError::invalid("invalid_coeff_domain", e.message()))?;
    for op in &end_ops {
        let short_op = op.op.rsplit('.').next().unwrap_or(&op.op);
        if !op_filter.is_empty()
            && !op_filter.contains(op.op.as_str())
            && !op_filter.contains(short_op)
        {
            continue;
        }
        let mut updates = BTreeMap::new();
        for (row_idx, target_var) in vars.iter().enumerate() {
            let mut sum_expr: Option<PolyExpr> = None;
            for (col_idx, src_var) in vars.iter().enumerate() {
                let lit = parse_scalar_lit_str(&op.matrix[row_idx][col_idx], domain).ok_or_else(
                    || {
                        IrError::invalid(
                            "invalid_handle",
                            format!(
                                "invalid op `{}` matrix scalar `{}`",
                                op.op, op.matrix[row_idx][col_idx]
                            ),
                        )
                    },
                )?;
                if is_zero_scalar_lit(&lit) {
                    continue;
                }
                let term = PolyExpr::constant(lit) * PolyExpr::state(src_var);
                sum_expr = Some(match sum_expr {
                    None => term,
                    Some(acc) => acc + term,
                });
            }
            updates.insert(
                target_var.clone(),
                sum_expr.unwrap_or_else(|| PolyExpr::constant(zero_lit.clone())),
            );
        }
        sh_ops.push(SafeSchemeOpSpec {
            name: op.op.clone(),
            guard: None,
            updates,
        });
    }
    if sh_ops.is_empty() {
        return Err(IrError::usage(
            "unknown_target",
            format!(
                "minimal realization `{handle_id}` has no matching endomorphism operations on sort `{}`",
                sort_rec.sort
            ),
        ));
    }
    Ok(sh_ops)
}

fn lower_realization_invariants(
    ctx: &CompileCtx<'_>,
    sort_rec: &PersistedRealizationSort,
    vars: &[String],
    domain: &CoeffDomain,
    req: &VerifyRequest,
) -> IrResult<Result<Vec<SafeSchemeLawSpec>, String>> {
    let entity_qname = ctx.ir.resolve_entity_qname(&sort_rec.sort);
    let mut sh_laws = Vec::new();
    if let Some(eq) = &entity_qname {
        let target_invs = crate::verify::safe_scheme::collect_target_entity_invariants_pub(
            ctx.ir,
            eq,
            &req.targets,
            req.law_module.as_deref(),
        )?;
        for inv in &target_invs {
            if inv.when_expr.is_some() {
                return Ok(Err(format!(
                    "invariant `{}` has a `when` guard outside unguarded global algebraic equality class",
                    inv.qname
                )));
            }
            let pname = &inv.entity_params[0].0;
            let p_env = PolyLowerEnv {
                ir: ctx.ir,
                snapshot_id: None,
                domain: domain.clone(),
                var_polys: BTreeMap::new(),
                entity_params: BTreeSet::from([pname.clone()]),
                field_vars: vars
                    .iter()
                    .map(|v| ((pname.clone(), v.clone()), PolyExpr::state(v)))
                    .collect(),
                post_field_vars: BTreeMap::new(),
                arg_vars: BTreeMap::new(),
            };
            let eqs = match formula_to_poly_equations(&inv.body, &p_env) {
                Ok(eqs) => eqs,
                Err(e) => {
                    return Ok(Err(format!(
                        "invariant `{}` cannot be lowered onto minimal realization coordinates [{}]: {}",
                        inv.qname,
                        vars.join(", "),
                        e.message()
                    )));
                }
            };
            for (idx, poly) in eqs.into_iter().enumerate() {
                sh_laws.push(SafeSchemeLawSpec {
                    name: if idx == 0 {
                        inv.qname.clone()
                    } else {
                        format!("{}#{idx}", inv.qname)
                    },
                    poly,
                });
            }
        }
    }
    if sh_laws.is_empty() {
        return Ok(Err(format!(
            "no `invariant required` declarations found for minimal realization sort `{}`",
            sort_rec.sort
        )));
    }
    Ok(Ok(sh_laws))
}

fn build_realization_initial_and_dual_states(
    mr: &PersistedMinimalRealization,
    sort_rec: &PersistedRealizationSort,
    vars: &[String],
    domain: &CoeffDomain,
    dual_probe: bool,
) -> IrResult<(BTreeMap<String, ScalarLit>, Vec<SafeSchemeDualStateSpec>)> {
    let mut init_vals = BTreeMap::new();
    for (row_idx, vname) in vars.iter().enumerate() {
        let lit =
            parse_scalar_lit_str(&sort_rec.input_matrix[row_idx][0], domain).ok_or_else(|| {
                IrError::invalid(
                    "invalid_handle",
                    format!(
                        "invalid realization initial state scalar `{}`",
                        sort_rec.input_matrix[row_idx][0]
                    ),
                )
            })?;
        init_vals.insert(vname.clone(), lit);
    }
    let mut dual_states = Vec::new();
    if dual_probe {
        let one = int_to_scalar(&1.into(), domain)
            .map_err(|e| IrError::invalid("invalid_coeff_domain", e.message()))?;
        let zero = int_to_scalar(&0.into(), domain)
            .map_err(|e| IrError::invalid("invalid_coeff_domain", e.message()))?;
        for dir_var in vars {
            let mut dvals = BTreeMap::new();
            for (k, base_v) in &init_vals {
                let eps = if k == dir_var {
                    one.clone()
                } else {
                    zero.clone()
                };
                dvals.insert(k.clone(), (base_v.clone(), eps));
            }
            dual_states.push(SafeSchemeDualStateSpec {
                id: format!("{}__dual_{dir_var}", mr.trace_id),
                control_location: None,
                values: dvals,
            });
        }
    }
    Ok((init_vals, dual_states))
}

fn collect_realization_safe_scheme_findings(ss: &SafeSchemeOutcomeDetail) -> Vec<Finding> {
    let mut findings = Vec::new();
    for st in &ss.initial_state_results {
        if let Some(word) = &st.counterexample_word {
            findings.push(Finding {
                id: format!("f_word_{}", st.id),
                kind: FindingKind::Counterexample,
                severity: Severity::Blocking,
                code: FindingCode::Domain(
                    archsig_ir::DomainFindingCode::SafeSchemeCounterexampleWord,
                ),
                title: format!(
                    "最小実現 `{}` で最短反例語 [{}] を検出",
                    st.id,
                    word.join(" -> ")
                ),
                detail: WireJson::obj([
                    ("subject", WireJson::Str(st.id.clone())),
                    (
                        "word",
                        WireJson::Arr(word.iter().cloned().map(WireJson::Str).collect()),
                    ),
                    (
                        "violating_law",
                        st.violating_law
                            .as_ref()
                            .map_or(WireJson::Null, |l| WireJson::Str(l.clone())),
                    ),
                ]),
                locations: Vec::new(),
            });
        }
    }
    for dst in &ss.dual_state_results {
        if dst.safe_for_all_words && dst.counterexample_word.is_none() {
            continue;
        }
        let orig_sid = dst.id.split("__dual_").next().unwrap_or(&dst.id);
        let word = dst.counterexample_word.clone().unwrap_or_default();
        findings.push(Finding {
            id: format!("f_dual_word_{}", dst.id),
            kind: FindingKind::Counterexample,
            severity: Severity::Blocking,
            code: FindingCode::Domain(
                archsig_ir::DomainFindingCode::SafeSchemeDualCounterexampleWord,
            ),
            title: format!(
                "双対数接プローブ `{}` で一次非還元性／反例語 [{}] を検出",
                dst.id,
                word.join(" -> ")
            ),
            detail: WireJson::obj([
                ("probe_id", WireJson::Str(dst.id.clone())),
                ("subject", WireJson::Str(orig_sid.to_owned())),
                (
                    "word",
                    WireJson::Arr(word.into_iter().map(WireJson::Str).collect()),
                ),
                (
                    "violating_law",
                    dst.violating_law
                        .as_ref()
                        .map_or(WireJson::Null, |l| WireJson::Str(l.clone())),
                ),
            ]),
            locations: Vec::new(),
        });
    }
    findings
}

/// E3 #1: `verify --on <minimal-realization-handle> --all-words` の実行経路。
pub(crate) fn run_verify_safe_scheme_on_realization(
    ctx: &CompileCtx<'_>,
    mr: &PersistedMinimalRealization,
    handle_id: &str,
    canonical_args: &str,
    cache_key: Option<&CommandCacheKey>,
    req: &VerifyRequest,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let VerifyMode::SafeScheme {
        entity,
        param_vals,
        dual_probe,
    } = &req.mode
    else {
        return Err(IrError::usage(
            "invalid_mode",
            "expected safe-scheme verify mode",
        ));
    };
    if !param_vals.is_empty() {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--param-val` is not supported on minimal-realization handles whose linear operators are already concrete matrices",
        ));
    }

    let domain = parse_coeff_domain_str(&mr.coeff_domain)?;
    let sort_rec = select_realization_sort(mr, entity.as_deref())?;
    let vars = sort_rec.state_var_names.clone();
    if vars.is_empty() || sort_rec.input_matrix.iter().any(Vec::is_empty) {
        return realization_undet(
            ctx,
            cache_key,
            canonical_args,
            UndeterminedCode::ApplicabilityConditionNotMet,
            format!(
                "minimal realization sort `{}` has empty state space or input matrix",
                sort_rec.sort
            ),
            Vec::new(),
            WireJson::obj([
                ("on_handle", WireJson::Str(handle_id.to_owned())),
                ("trace_id", WireJson::Str(mr.trace_id.clone())),
                ("sort", WireJson::Str(sort_rec.sort.clone())),
            ]),
        );
    }

    let sh_ops =
        build_realization_safe_scheme_ops(mr, sort_rec, &vars, &domain, &req.ops, handle_id)?;

    if let Some(lm) = req.law_module.as_deref() {
        crate::shigure_bridge::validate_law_module_exists(ctx.ir, lm)?;
    }

    let inputs_doc = WireJson::obj([
        ("on_handle", WireJson::Str(handle_id.to_owned())),
        ("trace_id", WireJson::Str(mr.trace_id.clone())),
        ("sort", WireJson::Str(sort_rec.sort.clone())),
        ("coeff_domain", WireJson::Str(mr.coeff_domain.clone())),
    ]);
    let sh_laws = match lower_realization_invariants(ctx, sort_rec, &vars, &domain, req)? {
        Ok(laws) => laws,
        Err(detail) => {
            return realization_undet(
                ctx,
                cache_key,
                canonical_args,
                UndeterminedCode::ApplicabilityConditionNotMet,
                detail,
                Vec::new(),
                inputs_doc,
            );
        }
    };

    let (init_vals, dual_states) =
        build_realization_initial_and_dual_states(mr, sort_rec, &vars, &domain, *dual_probe)?;

    let spec = SafeSchemeTaskSpec {
        name: format!("{}::realization_safe_scheme", sort_rec.sort),
        coeff_domain: domain,
        provenance: build_shigure_provenance(
            ctx.ir,
            vec![MathClause::AatCh23Thm23Dot10, MathClause::AatCh24Set24Dot1],
        ),
        vars,
        laws: sh_laws,
        operations: sh_ops,
        control_locations: Vec::new(),
        control_transitions: Vec::new(),
        initial_states: vec![SafeSchemeInitialStateSpec {
            id: format!("realization:{}", mr.trace_id),
            control_location: None,
            values: init_vals,
        }],
        dual_states,
        unobserved_slots: Vec::new(),
    };

    let sh_out = match run_shigure_validated(ctx.ir, ctx.control, "safe_scheme_validation", || {
        validate_safe_scheme_task(spec)
    })
    .and_then(|checked| {
        run_shigure_guarded(ctx.ir, ctx.control, || solve_safe_scheme_task(&checked))
    }) {
        Ok(o) => o,
        Err(e) => {
            return handle_eval_err_or_undet(
                ctx,
                "verify",
                canonical_args,
                vec![BackendKind::SafeScheme, BackendKind::HankelRealization],
                inputs_doc,
                e,
            );
        }
    };

    let checks = shigure_checks_to_ir(&sh_out.applicability);
    let mut certs = BTreeMap::new();
    certs.insert(
        "minimal_realization_source".to_owned(),
        WireJson::obj([
            ("handle", WireJson::Str(handle_id.to_owned())),
            ("trace_id", WireJson::Str(mr.trace_id.clone())),
            ("sort", WireJson::Str(sort_rec.sort.clone())),
            ("state_dim", WireJson::Nat(sort_rec.state_dim as u64)),
        ]),
    );
    let mut findings = Vec::new();
    let mut m0 = 0usize;
    let mut reeval_ok = true;
    let mut reeval_doc = WireJson::obj([("checked", WireJson::Bool(true))]);
    let mut all_closure_verified = true;

    if let Some(ss) = sh_out.safe_scheme() {
        m0 = ss.stabilizing_word_length;
        reeval_ok = ss.reevaluation.matched;
        reeval_doc = ss.reevaluation.to_json();
        certs.insert("safe_scheme".to_owned(), ss.to_json());
        let (mem_cert, mem_ok) =
            crate::verify::safe_scheme::build_uniform_membership_certificate(ss);
        all_closure_verified = mem_ok;
        certs.insert("uniform_word_length_membership".to_owned(), mem_cert);
        findings = collect_realization_safe_scheme_findings(ss);
    }

    if !all_closure_verified
        || (!reeval_ok && matches!(sh_out.verdict, ShVerdict::Established | ShVerdict::Refuted))
    {
        let detail = if !all_closure_verified {
            "Theorem 24.3 uniform word-length membership identity failed independent polynomial re-expansion".to_owned()
        } else {
            "safe-scheme independent reevaluation did not confirm the solver verdict".to_owned()
        };
        return realization_undet(
            ctx,
            cache_key,
            canonical_args,
            UndeterminedCode::ApplicabilityConditionNotMet,
            detail,
            Vec::new(),
            inputs_doc,
        );
    }

    let (verdict, summary) = match &sh_out.verdict {
        ShVerdict::Established => (
            Verdict::Established,
            format!(
                "minimal realization `{}` ({}) safe for all operation words (stabilizing m0={m0}, Theorem 24.3 membership verified)",
                handle_id, sort_rec.sort
            ),
        ),
        ShVerdict::Refuted => (
            Verdict::Refuted,
            format!(
                "minimal realization `{}` ({}) has counterexample word(s) (m0={m0}, {} finding(s))",
                handle_id,
                sort_rec.sort,
                findings.len()
            ),
        ),
        ShVerdict::Undetermined(reason) => {
            let (code, detail, acts) = map_silence_reason(reason);
            return realization_undet(
                ctx,
                cache_key,
                canonical_args,
                code,
                detail,
                acts,
                inputs_doc,
            );
        }
    };

    finalize_compute_outcome(
        ctx,
        cache_key,
        ComputeOutcomeArgs {
            command: "verify",
            canonical_args,
            verdict,
            interrupt_kind: None,
            summary,
            findings,
            candidates: Vec::new(),
            missing_slots: Vec::new(),
            next_actions: Vec::new(),
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used: vec![BackendKind::SafeScheme, BackendKind::HankelRealization],
            applicability_satisfied: true,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: reeval_ok,
            caveat: "all-words safety evaluated directly on verified Hankel minimal realization (Theorem 23.10 + Theorem 24.3)".to_owned(),
            applicability_checks: checks,
            certificates: certs,
            reevaluation_doc: reeval_doc,
            inputs_doc,
        },
    )
}
