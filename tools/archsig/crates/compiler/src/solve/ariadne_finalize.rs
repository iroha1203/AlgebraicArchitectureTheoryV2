//! アリアドネ局所消去の解復元・独立再評価・診断/複数解出力仕上げヘルパ。

use crate::shigure_bridge::{
    ComputeOutcomeArgs, eval_err_to_ir, finalize_compute_outcome, finalize_interrupted,
};
use crate::solve::algebraic_finalize::{
    DomainDispatchCtx, EstablishedArgs, EvalUndetArgs, RefutedDiagArgs, SilenceArgs,
    finalize_candidates_established, finalize_eval_undetermined, finalize_refuted_with_diagnosis,
    finalize_silence, handle_alg_error,
};
use crate::solve::ariadne_cache::{AriadneCacheError, AriadneCoeff};
use crate::solve::ariadne_solve::{EdgeVarShift, EliminationStrategy, PreparedAriadne};
use crate::solve::restore::restore_and_reeval_candidate;
use archsig_eval::EvalError;
use archsig_ir::{
    ApplicabilityCheck, BackendKind, EvidenceDoc, HumanGate, IrResult, NextAction, ProofScopeKind,
    ResponseEnvelope, UndeterminedCode, Verdict, WireJson,
};
use archsig_shigure::algebra::ariadne::{
    AriadneDualClassification, AriadneTreeResult, compute_dual_minimal_scopes,
    recover_global_kernel_basis, recover_global_solution, verify_ariadne_global_solution,
};
use archsig_shigure::algebra::artin::{AffineSolutionField, solve_affine_field};
use archsig_shigure::algebra::poly::{AlgebraError, Poly};
use archsig_shigure::algebra::scalar::{Rat, RingCoeff};
use archsig_shigure::ir::provenance::MathClause;
use archsig_shigure::ir::term::ScalarLit;
use std::collections::BTreeMap;

pub(super) fn run_ariadne_alg<T, F>(
    dctx: &DomainDispatchCtx<'_>,
    f: F,
) -> IrResult<Result<T, (ResponseEnvelope, EvidenceDoc)>>
where
    F: FnOnce() -> Result<T, AlgebraError>,
{
    run_ariadne_cached(dctx, || f().map_err(AriadneCacheError::Alg))
}

pub(super) fn run_ariadne_cached<T, F>(
    dctx: &DomainDispatchCtx<'_>,
    f: F,
) -> IrResult<Result<T, (ResponseEnvelope, EvidenceDoc)>>
where
    F: FnOnce() -> Result<T, AriadneCacheError>,
{
    match crate::shigure_bridge::run_shigure_guarded(dctx.ctx.ir, dctx.ctx.control, f) {
        Ok(Ok(val)) => Ok(Ok(val)),
        Ok(Err(AriadneCacheError::Ir(ir_err))) => Err(ir_err),
        Ok(Err(AriadneCacheError::Alg(AlgebraError::Cancelled { signal, detail })))
        | Err(EvalError::Interrupted { signal, detail }) => finalize_interrupted(
            dctx.ctx,
            "solve",
            dctx.canon,
            signal,
            detail,
            vec![BackendKind::ShigureSolve],
            dctx.inputs_doc.clone(),
        )
        .map(Err),
        Ok(Err(AriadneCacheError::Alg(err))) => {
            handle_alg_error(dctx, BackendKind::ShigureSolve, err).map(Err)
        }
        Err(eval_err) => {
            handle_diag_eval_error(dctx, vec![BackendKind::ShigureSolve], eval_err).map(Err)
        }
    }
}

/// `solve --diagnose` 時の 3 種構造診断（`tower_lim1` / `derived_tor1` / `linear_syzygy`）を順に付与する共通ヘルパ。
pub(crate) fn append_solve_structural_diagnostics(
    ctx: &crate::shigure_bridge::CompileCtx<'_>,
    prob: &crate::solve::lower::LoweredSolveProblem,
    is_refuted: bool,
    backends: &mut Vec<BackendKind>,
    findings: &mut Vec<archsig_ir::Finding>,
    certs: &mut BTreeMap<String, WireJson>,
) -> Result<(), EvalError> {
    crate::solve::tower_diag::append_tower_lim1_diagnostics(
        ctx, prob, is_refuted, backends, findings, certs,
    )?;
    crate::solve::tor1_diag::append_derived_tor1_diagnostics(ctx, prob, backends, findings, certs)?;
    crate::solve::syzygy_diag::append_linear_syzygy_diagnostics(
        ctx, prob, backends, findings, certs,
    )?;
    Ok(())
}

pub(super) struct AriadneFinalizeCtx<'a, C: AriadneCoeff> {
    pub dctx: &'a DomainDispatchCtx<'a>,
    pub prep: &'a PreparedAriadne<C>,
    pub tree_res: &'a AriadneTreeResult<C>,
    pub strategy: EliminationStrategy,
    pub orig_eqs: &'a [Poly<C>],
    pub zero: &'a C,
    pub limits: &'a archsig_shigure::limits::ShigureLimits,
    pub eqs_q_diag: &'a [Poly<Rat>],
}

pub(super) fn finish_dual_scope_classification<C: AriadneCoeff>(
    fctx: &AriadneFinalizeCtx<'_, C>,
    from_optimize_scope: bool,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let AriadneFinalizeCtx {
        dctx,
        prep,
        tree_res,
        strategy,
        orig_eqs,
        zero,
        limits,
        eqs_q_diag,
    } = *fctx;
    let total_vars = prep.var_names.len();
    let cls = match run_ariadne_alg(dctx, || {
        compute_dual_minimal_scopes(
            &prep.patches,
            tree_res,
            &prep.candidate_vars,
            total_vars,
            zero,
            limits,
        )
    })? {
        Ok(c) => c,
        Err(env_ev) => return Ok(env_ev),
    };

    let mut backends = vec![BackendKind::ShigureSolve, BackendKind::Preservation];
    if from_optimize_scope {
        backends.push(BackendKind::RepairObs);
    }

    if cls.globally_infeasible || cls.minimal_scopes.is_empty() {
        let mut cert_json = ariadne_cert_json(prep, tree_res, strategy, Some(&cls));
        if let WireJson::Obj(ref mut a_obj) = cert_json
            && let Some(reuse_w) = crate::solve::reuse::build_ariadne_reusable_structure(
                crate::solve::reuse::AriadneReuseBuildArgs {
                    ctx: dctx.ctx,
                    prob: dctx.prob,
                    prep,
                    req: dctx.req,
                    var_order: dctx.var_order,
                    zero,
                    minimal_scope_witnesses: &[],
                },
            )
        {
            a_obj.insert("reusable_scope_structure".to_owned(), reuse_w);
        }
        let mut certs = BTreeMap::new();
        certs.insert("ariadne".to_owned(), cert_json);
        if let Err(e) = crate::solve::part7_groupoid::insert_reidentification_groupoid_cert(
            &mut certs,
            dctx.ctx,
            dctx.prob,
            dctx.var_order,
            orig_eqs,
            zero,
            false,
        ) {
            return handle_diag_eval_error(dctx, backends, e);
        }

        let mut ew_fields = vec![
            ("kind", WireJson::Str("ariadne_dual_infeasible".to_owned())),
            ("cokernel_dim", WireJson::Nat(cls.cokernel_dim as u64)),
            ("verified", WireJson::Bool(cls.verified)),
        ];
        if let Some(cert) = &tree_res.root_inconsistency_cert {
            ew_fields.push((
                "certificate",
                WireJson::Arr(
                    cert.iter()
                        .map(|c| WireJson::Str(c.to_scalar_lit().to_string()))
                        .collect(),
                ),
            ));
        }
        certs.insert("empty_witness".to_owned(), WireJson::obj(ew_fields));
        return finalize_refuted_with_diagnosis(
            dctx,
            RefutedDiagArgs {
                backends,
                eqs_q: eqs_q_diag,
                z_affine: None,
                has_open_conditions: false,
                has_ineq: false,
                certs,
                findings: Vec::new(),
                summary: format!(
                    "{}: Ariadne dual classification found no feasible scope (coker dim={})",
                    dctx.prob.change_qname, cls.cokernel_dim
                ),
            },
        );
    }

    let mut cands = Vec::with_capacity(cls.minimal_scopes.len());
    let mut minimal_scope_witnesses = Vec::with_capacity(cls.minimal_scopes.len());
    for (idx, sc) in cls.minimal_scopes.iter().enumerate() {
        let unshifted = unshift_solution(&sc.global_solution, &prep.shifts);
        let pmap: BTreeMap<String, ScalarLit> = prep
            .var_names
            .iter()
            .zip(&unshifted)
            .map(|(n, v)| (n.clone(), v.to_scalar_lit()))
            .collect();
        let restored = match restore_and_reeval_candidate(dctx.ctx, dctx.prob, idx, &pmap) {
            Ok(c) => c,
            Err(e) => return handle_diag_eval_error(dctx, backends, e),
        };
        if !restored.reeval_ok {
            return finalize_silence(SilenceArgs {
                ctx: dctx.ctx,
                change_qname: &dctx.prob.change_qname,
                canon: dctx.canon,
                cache_key: dctx.cache_key,
                backends,
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                limit_info: None,
                detail: format!(
                    "Ariadne recovered solution failed reevaluation: {}",
                    restored.detail_msg
                ),
                acts: Vec::new(),
                inputs_doc: dctx.inputs_doc.clone(),
            });
        }
        let scope_edges_vec: Vec<String> = sc
            .scope_edges
            .iter()
            .map(|&ei| prep.candidate_labels[ei].clone())
            .collect();
        let scope_edges_wire: Vec<WireJson> =
            scope_edges_vec.iter().cloned().map(WireJson::Str).collect();
        let scope_id = if scope_edges_vec.is_empty() {
            "scope_empty".to_owned()
        } else {
            format!("ariadne_min_{idx}:{}", scope_edges_vec.join("+"))
        };

        let mut scoped_entry = restored.entry.clone();
        if let WireJson::Obj(ref mut obj) = scoped_entry.payload {
            obj.insert("scope_id".to_owned(), WireJson::Str(scope_id.clone()));
            obj.insert("edges".to_owned(), WireJson::Arr(scope_edges_wire.clone()));
            obj.insert(
                "scope_cost".to_owned(),
                WireJson::Str(scoped_entry.cost.clone().unwrap_or_else(|| "0".to_owned())),
            );
        }
        scoped_entry.label = format!(
            "{} (cost={})",
            scope_id,
            scoped_entry.cost.as_deref().unwrap_or("0")
        );

        minimal_scope_witnesses.push(WireJson::obj([
            ("edges", WireJson::Arr(scope_edges_wire)),
            ("scope_id", WireJson::Str(scope_id)),
            ("label", WireJson::Str(scoped_entry.label.clone())),
            (
                "cost",
                scoped_entry
                    .cost
                    .as_ref()
                    .map_or(WireJson::Null, |c| WireJson::Str(c.clone())),
            ),
            ("payload", scoped_entry.payload.clone()),
        ]));

        if from_optimize_scope {
            cands.push(scoped_entry);
        } else if idx < dctx.max_cands {
            cands.push(restored.entry);
        }
    }

    let mut cert_json = ariadne_cert_json(prep, tree_res, strategy, Some(&cls));
    if let WireJson::Obj(ref mut a_obj) = cert_json
        && let Some(reuse_w) = crate::solve::reuse::build_ariadne_reusable_structure(
            crate::solve::reuse::AriadneReuseBuildArgs {
                ctx: dctx.ctx,
                prob: dctx.prob,
                prep,
                req: dctx.req,
                var_order: dctx.var_order,
                zero,
                minimal_scope_witnesses: &minimal_scope_witnesses,
            },
        )
    {
        a_obj.insert("reusable_scope_structure".to_owned(), reuse_w);
    }
    let mut certs = BTreeMap::new();
    certs.insert("ariadne".to_owned(), cert_json);
    if let Err(e) = crate::solve::part7_groupoid::insert_reidentification_groupoid_cert(
        &mut certs,
        dctx.ctx,
        dctx.prob,
        dctx.var_order,
        orig_eqs,
        zero,
        true,
    ) {
        return handle_diag_eval_error(dctx, backends, e);
    }

    let next_actions = if cands.len() > 1 {
        vec![NextAction::AskHuman {
            gate: HumanGate::ChooseAmongSolutions,
            options: (0..cands.len()).map(|i| format!("#{i}")).collect(),
            reason: "multiple inclusion-minimal repairable scopes exist; choose one to apply"
                .to_owned(),
        }]
    } else {
        Vec::new()
    };

    let mut findings = Vec::new();
    if dctx.req.is_diagnose()
        && let Err(eval_err) = append_solve_structural_diagnostics(
            dctx.ctx,
            dctx.prob,
            false,
            &mut backends,
            &mut findings,
            &mut certs,
        )
    {
        return handle_diag_eval_error(dctx, backends, eval_err);
    }

    finalize_compute_outcome(
        dctx.ctx,
        dctx.cache_key,
        ComputeOutcomeArgs {
            command: "solve",
            canonical_args: dctx.canon,
            verdict: Verdict::Established,
            interrupt_kind: None,
            summary: format!(
                "{}: Ariadne found {} inclusion-minimal repairable scope(s) across {} patches",
                dctx.prob.change_qname,
                cls.minimal_scopes.len(),
                prep.patches.len()
            ),
            findings,
            candidates: cands,
            missing_slots: Vec::new(),
            next_actions,
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used: backends,
            applicability_satisfied: true,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: true,
            caveat: "Ariadne local elimination + dual minimal hitting-set scopes with independent reevaluation".to_owned(),
            applicability_checks: vec![ApplicabilityCheck {
                name: "ariadne_local_elim_and_dual".to_owned(),
                passed: cls.verified,
                detail: format!(
                    "{} patches, tree depth {}, {} minimal scope(s)",
                    prep.patches.len(),
                    tree_res.tree_depth,
                    cls.minimal_scopes.len()
                ),
            }],
            certificates: certs,
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
            inputs_doc: dctx.inputs_doc.clone(),
        },
    )
}

pub(super) fn finish_plain_ariadne_solve<C: AriadneCoeff>(
    fctx: &AriadneFinalizeCtx<'_, C>,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let AriadneFinalizeCtx {
        dctx,
        prep,
        tree_res,
        strategy,
        orig_eqs,
        zero,
        eqs_q_diag,
        ..
    } = *fctx;
    let mut certs = BTreeMap::new();
    certs.insert(
        "ariadne".to_owned(),
        ariadne_cert_json(prep, tree_res, strategy, None),
    );
    if let Err(e) = crate::solve::part7_groupoid::insert_reidentification_groupoid_cert(
        &mut certs,
        dctx.ctx,
        dctx.prob,
        dctx.var_order,
        orig_eqs,
        zero,
        !tree_res.root_inconsistent,
    ) {
        return handle_diag_eval_error(dctx, vec![BackendKind::ShigureSolve], e);
    }
    if tree_res.root_inconsistent {
        certs.insert(
            "empty_witness".to_owned(),
            WireJson::obj([
                (
                    "kind",
                    WireJson::Str("ariadne_root_inconsistent".to_owned()),
                ),
                (
                    "certificate",
                    WireJson::Arr(
                        tree_res
                            .root_inconsistency_cert
                            .as_deref()
                            .unwrap_or(&[])
                            .iter()
                            .map(|c| WireJson::Str(c.to_scalar_lit().to_string()))
                            .collect(),
                    ),
                ),
                ("verified", WireJson::Bool(true)),
            ]),
        );
        return finalize_refuted_with_diagnosis(
            dctx,
            RefutedDiagArgs {
                backends: vec![BackendKind::ShigureSolve, BackendKind::Preservation],
                eqs_q: eqs_q_diag,
                z_affine: None,
                has_open_conditions: false,
                has_ineq: false,
                certs,
                findings: Vec::new(),
                summary: format!(
                    "{}: Ariadne tree synthesis proved global system inconsistent",
                    dctx.prob.change_qname
                ),
            },
        );
    }

    let r_n = tree_res.root_vars.len();
    let r_mat: Vec<Vec<C>> = tree_res
        .root_equations
        .iter()
        .map(|(r, _)| r.clone())
        .collect();
    let r_rhs: Vec<C> = tree_res
        .root_equations
        .iter()
        .map(|(_, b)| b.clone())
        .collect();
    let root_sol = match run_ariadne_alg(dctx, || solve_affine_field(&r_mat, &r_rhs, r_n, zero))? {
        Ok(sol) => sol,
        Err(early) => return Ok(early),
    };

    match root_sol {
        AffineSolutionField::Inconsistent {
            certificate,
            verified,
        } => {
            certs.insert(
                "empty_witness".to_owned(),
                WireJson::obj([
                    (
                        "kind",
                        WireJson::Str("ariadne_affine_row_certificate".to_owned()),
                    ),
                    (
                        "certificate",
                        WireJson::Arr(
                            certificate
                                .iter()
                                .map(|c| WireJson::Str(c.to_scalar_lit().to_string()))
                                .collect(),
                        ),
                    ),
                    ("verified", WireJson::Bool(verified)),
                ]),
            );
            finalize_refuted_with_diagnosis(
                dctx,
                RefutedDiagArgs {
                    backends: vec![BackendKind::ShigureSolve, BackendKind::Preservation],
                    eqs_q: eqs_q_diag,
                    z_affine: None,
                    has_open_conditions: false,
                    has_ineq: false,
                    certs,
                    findings: Vec::new(),
                    summary: format!(
                        "{}: Ariadne root system has no solution",
                        dctx.prob.change_qname
                    ),
                },
            )
        }
        AffineSolutionField::Consistent {
            particular,
            kernel_basis,
            ..
        } => {
            let total = prep.var_names.len();
            let (g_part, g_ker, verified) = match run_ariadne_alg(dctx, || {
                let g_part = recover_global_solution(tree_res, total, &particular, zero)?;
                let g_ker = recover_global_kernel_basis(tree_res, total, &kernel_basis, zero)?;
                let verified = verify_ariadne_global_solution(&prep.patches, &g_part, zero);
                Ok((g_part, g_ker, verified))
            })? {
                Ok(res) => res,
                Err(early) => return Ok(early),
            };
            if !verified {
                return finalize_silence(SilenceArgs {
                    ctx: dctx.ctx,
                    change_qname: &dctx.prob.change_qname,
                    canon: dctx.canon,
                    cache_key: dctx.cache_key,
                    backends: vec![BackendKind::ShigureSolve],
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    limit_info: None,
                    detail: "Ariadne global recovery failed equation recheck".to_owned(),
                    acts: Vec::new(),
                    inputs_doc: dctx.inputs_doc.clone(),
                });
            }
            let param_sets = sample_ariadne_solutions(prep, &g_part, &g_ker, zero, dctx.max_cands);
            finalize_candidates_established(
                dctx,
                EstablishedArgs {
                    backends: vec![BackendKind::ShigureSolve, BackendKind::Preservation],
                    param_sets,
                    has_freedom: !g_ker.is_empty(),
                    certs,
                    findings: Vec::new(),
                    summary: format!(
                        "{}: Ariadne local elimination solved {} patches cleanly (kernel_dim={})",
                        dctx.prob.change_qname,
                        prep.patches.len(),
                        g_ker.len()
                    ),
                },
            )
        }
    }
}

pub(crate) fn handle_diag_eval_error(
    dctx: &DomainDispatchCtx<'_>,
    backends: Vec<BackendKind>,
    eval_err: EvalError,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    match eval_err {
        EvalError::Interrupted { signal, detail } => finalize_interrupted(
            dctx.ctx,
            "solve",
            dctx.canon,
            signal,
            detail,
            backends,
            dctx.inputs_doc.clone(),
        ),
        EvalError::Undetermined {
            code,
            limit_info,
            detail,
            missing_slots,
            guarded_operations,
        } => finalize_eval_undetermined(
            dctx,
            backends,
            EvalUndetArgs {
                code,
                limit_info,
                detail,
                missing_slots: &missing_slots,
                guarded_operations,
            },
        ),
        other => Err(eval_err_to_ir(other)),
    }
}

fn sample_ariadne_solutions<C: AriadneCoeff>(
    prep: &PreparedAriadne<C>,
    g_part: &[C],
    g_ker: &[Vec<C>],
    zero: &C,
    max_cands: usize,
) -> Vec<BTreeMap<String, ScalarLit>> {
    let to_map = |pt: &[C]| -> BTreeMap<String, ScalarLit> {
        prep.var_names
            .iter()
            .zip(pt)
            .map(|(n, v)| (n.clone(), v.to_scalar_lit()))
            .collect()
    };
    let mut out = vec![to_map(g_part)];
    if max_cands <= 1 || g_ker.is_empty() {
        return out;
    }
    let one = zero.one_like();
    let two = one.add_ref(&one);
    let shifts = [one.clone(), one.neg_ref(), two.clone(), two.neg_ref()];
    'outer: for kv in g_ker {
        for mult in &shifts {
            if out.len() >= max_cands {
                break 'outer;
            }
            if mult.coeff_is_zero() {
                continue;
            }
            let pt: Vec<C> = g_part
                .iter()
                .zip(kv)
                .map(|(p, k)| p.add_ref(&mult.mul_ref(k)))
                .collect();
            if verify_ariadne_global_solution(&prep.patches, &pt, zero) {
                let m = to_map(&pt);
                if !out.contains(&m) {
                    out.push(m);
                }
            }
        }
    }
    out
}

fn unshift_solution<C: RingCoeff>(sol: &[C], shifts: &[EdgeVarShift<C>]) -> Vec<C> {
    let mut out = sol.to_vec();
    for s in shifts {
        out[s.var_idx] = s.alpha.mul_ref(&sol[s.var_idx]).add_ref(&s.beta);
    }
    out
}

pub(super) fn ariadne_cert_json<C: AriadneCoeff>(
    prep: &PreparedAriadne<C>,
    tree_res: &AriadneTreeResult<C>,
    strategy: EliminationStrategy,
    cls: Option<&AriadneDualClassification<C>>,
) -> WireJson {
    let eliminated_total: usize = tree_res
        .leaf_summaries
        .iter()
        .map(|s| s.internal_vars.len())
        .sum::<usize>()
        + tree_res
            .merge_summaries
            .iter()
            .map(|s| s.internal_vars.len())
            .sum::<usize>();
    let strategy_tag = match strategy {
        EliminationStrategy::LocalTree => "local_tree",
        EliminationStrategy::GlobalDirect => "global_direct",
    };
    let mut fields = vec![
        (
            "clauses",
            WireJson::Arr(vec![
                WireJson::Str(MathClause::AatCh11Thm11Dot6.stable_id().to_owned()),
                WireJson::Str(MathClause::AatCh11Thm11Dot7.stable_id().to_owned()),
                WireJson::Str(MathClause::AatCh11Thm11Dot8.stable_id().to_owned()),
            ]),
        ),
        ("patch_count", WireJson::Nat(prep.patches.len() as u64)),
        ("tree_depth", WireJson::Nat(tree_res.tree_depth as u64)),
        (
            "eliminated_internal_vars",
            WireJson::Nat(eliminated_total as u64),
        ),
        ("root_vars", WireJson::Nat(tree_res.root_vars.len() as u64)),
        (
            "algorithm",
            WireJson::Str("ariadne_local_elimination".to_owned()),
        ),
        (
            "elimination_strategy",
            WireJson::Str(strategy_tag.to_owned()),
        ),
    ];
    if let Some(c) = cls {
        fields.push(("globally_infeasible", WireJson::Bool(c.globally_infeasible)));
        fields.push(("cokernel_dim", WireJson::Nat(c.cokernel_dim as u64)));
        let scs = c
            .minimal_scopes
            .iter()
            .map(|sc| {
                WireJson::Arr(
                    sc.scope_edges
                        .iter()
                        .map(|&ei| WireJson::Str(prep.candidate_labels[ei].clone()))
                        .collect(),
                )
            })
            .collect();
        fields.push(("minimal_scopes", WireJson::Arr(scs)));
        let obs = c
            .obstruction_hyperedges
            .iter()
            .map(|ob| {
                WireJson::obj([
                    (
                        "support_edges",
                        WireJson::Arr(
                            ob.support_edges
                                .iter()
                                .map(|&ei| WireJson::Str(prep.candidate_labels[ei].clone()))
                                .collect(),
                        ),
                    ),
                    ("verified", WireJson::Bool(ob.verified)),
                ])
            })
            .collect();
        fields.push(("obstruction_hyperedges", WireJson::Arr(obs)));
        fields.push(("verified", WireJson::Bool(c.verified)));
    }
    WireJson::obj(fields)
}
