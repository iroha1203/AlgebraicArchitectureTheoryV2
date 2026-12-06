//! Stage B-4 `diff` 代数改訂核: 無効化錐・評価単調性・SNF 分解再利用判定（SHIGURE `revision` バックエンド）。

use crate::diff::DiffRequest;
use crate::poly_lower::{
    PolyLowerEnv, formula_to_poly_equations, int_to_scalar, poly_to_affine_row,
    provenance_to_source_ref, scalar_from_typed_ir_value,
};
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, UndeterminedOutcomeArgs, eval_err_to_ir,
    finalize_compute_outcome, finalize_interrupted, finalize_undetermined_outcome,
    map_shigure_verdict, map_silence_reason, run_shigure_guarded, shigure_checks_to_ir,
    shigure_json_to_wire,
};
use crate::triage::resolve_named_decl;
use archsig_eval::InvariantEvalOutcome;
use archsig_eval::overlay::SnapshotOverlay;
use archsig_ir::model::{FieldState, IrSnapshot, IrValue};
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    BackendKind, CandidateEntry, EvidenceDoc, Finding, HumanGate, IrInvariant, IrResult,
    NextAction, ProofScopeKind, ResponseEnvelope, UnifiedIr, Verdict, WireJson,
};
use archsig_lang::ast::law::InvariantRole;
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::ir::provenance::{MathClause, Provenance};
use archsig_shigure::ir::revision::{
    CheckedRevisionTask, RevisionConstraintSpec, RevisionCoordSpec, RevisionKind,
    RevisionPredicate, RevisionSideSpec, RevisionTaskSpec, SnfRevisionSpec,
};
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use archsig_shigure::solve_revision_task;
use num_bigint::{BigInt, BigUint};
use num_traits::Zero;
use std::collections::{BTreeMap, BTreeSet};

pub(crate) struct DiffEvalSummary<'a> {
    pub base_id: &'a str,
    pub target_label: &'a str,
    pub changed_slots: &'a [(String, String, Option<String>, Option<String>)],
    pub base_evals: &'a [InvariantEvalOutcome],
    pub after_evals: &'a [InvariantEvalOutcome],
    pub pre_findings: Vec<Finding>,
    pub pre_next_actions: Vec<NextAction>,
}

pub(crate) struct DiffRevisionArgs<'a> {
    pub base_snap: &'a IrSnapshot,
    pub after_snap_opt: Option<&'a IrSnapshot>,
    pub after_overlay_opt: Option<&'a SnapshotOverlay>,
    pub summary_in: DiffEvalSummary<'a>,
    pub cache_key: &'a CommandCacheKey,
    pub canonical_args: &'a str,
    pub inputs_doc: WireJson,
}

pub(crate) fn run_diff_revision(
    ctx: &CompileCtx<'_>,
    req: &DiffRequest,
    args: DiffRevisionArgs<'_>,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let base_snap = args.base_snap;
    let after_snap_opt = args.after_snap_opt;
    let after_overlay_opt = args.after_overlay_opt;
    let summary_in = args.summary_in;
    let cache_key = args.cache_key;
    let canonical_args = args.canonical_args;
    let inputs_doc = args.inputs_doc;
    let coeff_domain = infer_diff_coeff_domain(base_snap, after_snap_opt);
    let mut coord_domains: BTreeMap<String, BTreeSet<ScalarLit>> = BTreeMap::new();
    let mut before_assign = BTreeMap::new();
    let mut after_assign = BTreeMap::new();
    let mut missing_before = BTreeSet::new();

    for (subj_id, subj) in &base_snap.subjects {
        for (fname, fs) in &subj.fields {
            let coord = format!("{subj_id}.{fname}");
            let ty = match fs {
                FieldState::Known { ty, .. } | FieldState::Missing { ty } => ty,
            };
            if !is_scalar_ty(ty) {
                continue;
            }
            coord_domains.entry(coord.clone()).or_default();
            if let FieldState::Known { value, .. } = fs
                && let Some(lit) = scalar_from_value_or_bool(value, ty, &coeff_domain)
            {
                coord_domains
                    .entry(coord.clone())
                    .or_default()
                    .insert(lit.clone());
                before_assign.insert(coord.clone(), lit);
            } else {
                missing_before.insert(coord);
            }
        }
    }

    for (subj_id, subj) in &base_snap.subjects {
        for (fname, fs) in &subj.fields {
            let coord = format!("{subj_id}.{fname}");
            let ty = match fs {
                FieldState::Known { ty, .. } | FieldState::Missing { ty } => ty,
            };
            if !is_scalar_ty(ty) {
                continue;
            }
            let after_val_opt: Option<&IrValue> = if let Some(ov) = after_overlay_opt {
                ov.get_field(ctx.ir, summary_in.base_id, subj_id, fname)
            } else if let Some(after_s) = after_snap_opt {
                match after_s
                    .subjects
                    .get(subj_id)
                    .and_then(|s| s.fields.get(fname))
                {
                    Some(FieldState::Known { value, .. }) => Some(value),
                    _ => None,
                }
            } else {
                None
            };
            if let Some(av) = after_val_opt
                && let Some(lit) = scalar_from_value_or_bool(av, ty, &coeff_domain)
            {
                coord_domains
                    .entry(coord.clone())
                    .or_default()
                    .insert(lit.clone());
                after_assign.insert(coord, lit);
            }
        }
    }

    if let Some(after_s) = after_snap_opt {
        for (subj_id, subj) in &after_s.subjects {
            for (fname, fs) in &subj.fields {
                let coord = format!("{subj_id}.{fname}");
                let ty = match fs {
                    FieldState::Known { ty, .. } | FieldState::Missing { ty } => ty,
                };
                if !is_scalar_ty(ty) {
                    continue;
                }
                coord_domains.entry(coord.clone()).or_default();
                if let FieldState::Known { value, .. } = fs
                    && let Some(lit) = scalar_from_value_or_bool(value, ty, &coeff_domain)
                {
                    coord_domains
                        .entry(coord.clone())
                        .or_default()
                        .insert(lit.clone());
                    after_assign.entry(coord).or_insert(lit);
                }
            }
        }
    }

    let is_extension = before_assign.keys().all(|k| after_assign.contains_key(k))
        && before_assign
            .iter()
            .all(|(k, v)| after_assign.get(k) == Some(v))
        && after_assign.len() > before_assign.len();
    let rev_kind = if is_extension {
        RevisionKind::Extension
    } else {
        RevisionKind::Span
    };

    let explicit_delta_coords: Vec<String> = summary_in
        .changed_slots
        .iter()
        .filter_map(|(s, f, _, _)| {
            let c = format!("{s}.{f}");
            coord_domains.contains_key(&c).then_some(c)
        })
        .collect();

    if coord_domains.is_empty() {
        return finalize_non_scalar_diff(ctx, &summary_in, cache_key, canonical_args, inputs_doc);
    }

    for dom in coord_domains.values_mut() {
        if dom.is_empty() {
            if let Ok(z) = int_to_scalar(&BigInt::zero(), &coeff_domain) {
                dom.insert(z);
            }
            if let Ok(o) = int_to_scalar(&BigInt::from(1), &coeff_domain) {
                dom.insert(o);
            }
        }
    }

    let invs = collect_diff_invariants(ctx.ir, req)?;
    let var_names: Vec<String> = coord_domains.keys().cloned().collect();
    let snf_input = SnfBuildInput {
        ir: ctx.ir,
        base_id: summary_in.base_id,
        base_snap,
        invs: &invs,
        domain: &coeff_domain,
        var_names: &var_names,
        before_assign: &before_assign,
        after_assign: &after_assign,
        force_snf_reuse: req.force_snf_reuse,
    };
    let (shared_constraints, snf_spec) = build_revision_constraints_and_snf(&snf_input);

    let coords: Vec<RevisionCoordSpec> = coord_domains
        .into_iter()
        .map(|(id, vals)| RevisionCoordSpec {
            id,
            domain_values: vals.into_iter().collect(),
        })
        .collect();

    let mut prov = Provenance::new(
        ctx.ir
            .object_model
            .origins
            .values()
            .map(provenance_to_source_ref)
            .collect(),
        vec![MathClause::AatCh19Thm19Dot7, MathClause::AatCh19Prop19Dot2],
    );
    if prov.origins.is_empty() {
        prov.origins
            .push(provenance_to_source_ref(&base_snap.provenance));
    }

    let task = RevisionTaskSpec {
        name: format!("diff_{}_{}", summary_in.base_id, summary_in.target_label),
        kind: rev_kind,
        coeff_domain,
        coords,
        shared_constraints,
        before: RevisionSideSpec {
            assignments: before_assign,
            extra_constraints: Vec::new(),
        },
        after: RevisionSideSpec {
            assignments: after_assign,
            extra_constraints: Vec::new(),
        },
        explicit_delta_coords,
        probes: Vec::new(),
        snf_spec,
        max_completions: ctx.ir.limits.max_enum_points,
        provenance: prov,
        undeclared_unobserved_slots: Vec::new(),
    };

    let checked = match CheckedRevisionTask::validate(task) {
        Ok(c) => c,
        Err(e) => {
            return finalize_undetermined_outcome(
                ctx,
                Some(cache_key),
                UndeterminedOutcomeArgs {
                    command: "diff",
                    canonical_args,
                    code: archsig_ir::UndeterminedCode::ApplicabilityConditionNotMet,
                    detail: format!("revision task validation failed: {e:?}"),
                    backends_used: vec![BackendKind::Revision],
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    vacuously_true_empty_fiber: false,
                    missing_slots: Vec::new(),
                    next_actions: Vec::new(),
                    inputs_doc,
                },
            );
        }
    };

    let rev_out = match run_shigure_guarded(ctx.ir, ctx.control, || solve_revision_task(&checked)) {
        Ok(o) => o,
        Err(archsig_eval::EvalError::Interrupted { signal, detail }) => {
            return finalize_interrupted(
                ctx,
                "diff",
                canonical_args,
                signal,
                detail,
                vec![BackendKind::Revision],
                inputs_doc,
            );
        }
        Err(e) => return Err(eval_err_to_ir(e)),
    };

    if let archsig_shigure::ir::result::Verdict::Undetermined(reason) = &rev_out.verdict {
        let (code, detail, acts) = map_silence_reason(reason);
        return finalize_undetermined_outcome(
            ctx,
            Some(cache_key),
            UndeterminedOutcomeArgs {
                command: "diff",
                canonical_args,
                code,
                detail,
                backends_used: vec![BackendKind::Revision],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                vacuously_true_empty_fiber: false,
                missing_slots: Vec::new(),
                next_actions: acts,
                inputs_doc,
            },
        );
    }

    let findings = summary_in.pre_findings;
    let mut next_actions = summary_in.pre_next_actions;
    let mut candidates = Vec::new();
    let mut certificates = BTreeMap::new();
    let mut reeval_ok = true;

    if let Some(rd) = &rev_out.revision {
        certificates.insert("revision".to_owned(), shigure_json_to_wire(&rd.to_json()));
        if let Some(snf) = &rd.snf_reuse {
            reeval_ok = snf.reeval.matched;
            candidates.push(CandidateEntry {
                index: 0,
                kind: "snf_reuse_summary".to_owned(),
                label: format!("rank {}, reused_snf={}", snf.rank, snf.reused_snf),
                cost: None,
                payload: shigure_json_to_wire(&rd.to_json()),
            });
        }
        if !rd.invalidation_cone.is_empty() {
            candidates.push(CandidateEntry {
                index: candidates.len(),
                kind: "revision_invalidation_cone".to_owned(),
                label: format!("cone coords ({})", rd.invalidation_cone.len()),
                cost: None,
                payload: WireJson::Arr(
                    rd.invalidation_cone
                        .iter()
                        .cloned()
                        .map(WireJson::Str)
                        .collect(),
                ),
            });
        }
    }

    let has_regression = findings
        .iter()
        .any(|f| f.kind == archsig_ir::FindingKind::Regression);
    let verdict = if has_regression {
        Verdict::Refuted
    } else {
        map_shigure_verdict(&rev_out.verdict)
    };
    if verdict == Verdict::Refuted && next_actions.is_empty() {
        next_actions.push(NextAction::AskHuman {
            gate: HumanGate::ReviewConstraintsOrScope,
            options: vec!["fix_regression".to_owned(), "re_solve".to_owned()],
            reason: "snapshot revision introduced constraint failure or regression".to_owned(),
        });
    }

    finalize_compute_outcome(
        ctx,
        Some(cache_key),
        ComputeOutcomeArgs {
            command: "diff",
            canonical_args,
            verdict,
            interrupt_kind: None,
            summary: format!(
                "diff {} -> {}: {} (changed slots: {}, findings: {})",
                summary_in.base_id,
                summary_in.target_label,
                verdict.as_str(),
                summary_in.changed_slots.len(),
                findings.len()
            ),
            findings,
            candidates,
            missing_slots: Vec::new(),
            next_actions,
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used: vec![BackendKind::Revision],
            applicability_satisfied: true,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: reeval_ok,
            caveat: "snapshot diff, invariant regression check, and SNF revision analysis"
                .to_owned(),
            applicability_checks: shigure_checks_to_ir(&rev_out.applicability),
            certificates,
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(reeval_ok))]),
            inputs_doc,
        },
    )
}

fn finalize_non_scalar_diff(
    ctx: &CompileCtx<'_>,
    summary_in: &DiffEvalSummary<'_>,
    cache_key: &CommandCacheKey,
    canonical_args: &str,
    inputs_doc: WireJson,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let has_regression = summary_in
        .pre_findings
        .iter()
        .any(|f| f.kind == archsig_ir::FindingKind::Regression);
    let verdict = if has_regression {
        Verdict::Refuted
    } else {
        Verdict::Established
    };
    let mut certificates = BTreeMap::new();
    certificates.insert(
        "diff_summary".to_owned(),
        WireJson::obj([
            (
                "changed_slots",
                WireJson::Nat(summary_in.changed_slots.len() as u64),
            ),
            (
                "base_invariants",
                WireJson::Nat(summary_in.base_evals.len() as u64),
            ),
            (
                "after_invariants",
                WireJson::Nat(summary_in.after_evals.len() as u64),
            ),
        ]),
    );
    finalize_compute_outcome(
        ctx,
        Some(cache_key),
        ComputeOutcomeArgs {
            command: "diff",
            canonical_args,
            verdict,
            interrupt_kind: None,
            summary: format!(
                "diff {} -> {}: {} (changed slots: {})",
                summary_in.base_id,
                summary_in.target_label,
                verdict.as_str(),
                summary_in.changed_slots.len()
            ),
            findings: summary_in.pre_findings.clone(),
            candidates: Vec::new(),
            missing_slots: Vec::new(),
            next_actions: summary_in.pre_next_actions.clone(),
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used: vec![BackendKind::Revision],
            applicability_satisfied: true,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: true,
            caveat: "non-scalar snapshot diff evaluated directly without SNF matrix".to_owned(),
            applicability_checks: Vec::new(),
            certificates,
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
            inputs_doc,
        },
    )
}

fn is_scalar_ty(ty: &ResolvedType) -> bool {
    matches!(
        ty,
        ResolvedType::Z | ResolvedType::Q | ResolvedType::Fp(_) | ResolvedType::Bool
    )
}

fn scalar_from_value_or_bool(
    val: &IrValue,
    ty: &ResolvedType,
    domain: &CoeffDomain,
) -> Option<ScalarLit> {
    if matches!(ty, ResolvedType::Bool)
        && let IrValue::Bool(b) = val
    {
        return int_to_scalar(&i64::from(*b).into(), domain).ok();
    }
    scalar_from_typed_ir_value(val, ty, domain)
}

fn infer_diff_coeff_domain(base: &IrSnapshot, after_opt: Option<&IrSnapshot>) -> CoeffDomain {
    let mut fps = BTreeSet::new();
    let mut has_q = false;
    for s in std::iter::once(base).chain(after_opt) {
        for subj in s.subjects.values() {
            for fs in subj.fields.values() {
                let ty = match fs {
                    FieldState::Known { ty, .. } | FieldState::Missing { ty } => ty,
                };
                match ty {
                    ResolvedType::Q => has_q = true,
                    ResolvedType::Fp(p) => {
                        fps.insert(p.clone());
                    }
                    _ => {}
                }
            }
        }
    }
    if has_q {
        CoeffDomain::Q
    } else if fps.len() == 1 {
        CoeffDomain::Fp(fps.into_iter().next().unwrap_or_else(|| BigUint::from(2u8)))
    } else {
        CoeffDomain::Z
    }
}

fn collect_diff_invariants<'a>(
    ir: &'a UnifiedIr,
    req: &DiffRequest,
) -> IrResult<Vec<&'a IrInvariant>> {
    if !req.targets.is_empty() {
        let mut out = Vec::with_capacity(req.targets.len());
        for t in &req.targets {
            let (_, inv) = resolve_named_decl(&ir.constraint_system.invariants, t, "target")?;
            out.push(inv);
        }
        return Ok(out);
    }
    Ok(ir
        .constraint_system
        .invariants
        .values()
        .filter(|inv| inv.role == InvariantRole::Required && inv.scalar_params.is_empty())
        .collect())
}

struct SnfBuildInput<'a> {
    ir: &'a UnifiedIr,
    base_id: &'a str,
    base_snap: &'a IrSnapshot,
    invs: &'a [&'a IrInvariant],
    domain: &'a CoeffDomain,
    var_names: &'a [String],
    before_assign: &'a BTreeMap<String, ScalarLit>,
    after_assign: &'a BTreeMap<String, ScalarLit>,
    force_snf_reuse: bool,
}

fn build_revision_constraints_and_snf(
    inp: &SnfBuildInput<'_>,
) -> (Vec<RevisionConstraintSpec>, Option<SnfRevisionSpec>) {
    let mut constraints = Vec::new();
    let mut base_rows: Vec<(Vec<ScalarLit>, ScalarLit)> = Vec::new();

    for inv in inp.invs {
        if inv.raw_ast.when_expr.is_some()
            || !inv.scalar_params.is_empty()
            || inv.entity_params.len() != 1
        {
            continue;
        }
        let (pname, _) = &inv.entity_params[0];
        let Some(subj) = inp.base_snap.subjects.values().find(|s| {
            inv.support_fields
                .iter()
                .any(|(ent, _)| ent == &s.type_qname || s.type_qname.ends_with(&format!(".{ent}")))
        }) else {
            continue;
        };
        let mut field_vars = BTreeMap::new();
        for fname in subj.fields.keys() {
            let coord = format!("{}.{fname}", subj.id);
            if inp.var_names.contains(&coord) {
                field_vars.insert((pname.clone(), fname.clone()), PolyExpr::StateVar(coord));
            }
        }
        let mut entity_params = BTreeSet::new();
        entity_params.insert(pname.clone());
        let env = PolyLowerEnv {
            ir: inp.ir,
            snapshot_id: Some(inp.base_id),
            module_name: &inv.module,
            domain: inp.domain.clone(),
            var_polys: BTreeMap::new(),
            entity_params,
            field_vars,
            post_field_vars: BTreeMap::new(),
            arg_vars: BTreeMap::new(),
        };
        if let Ok(polys) = formula_to_poly_equations(&inv.raw_ast.body, &env) {
            for (idx, poly) in polys.iter().enumerate() {
                if let Ok((coeffs, rhs)) = poly_to_affine_row(poly, inp.var_names, inp.domain) {
                    if is_scalar_zero(&rhs) {
                        let terms: Vec<(ScalarLit, String)> = coeffs
                            .iter()
                            .zip(inp.var_names)
                            .filter(|(c, _)| !is_scalar_zero(c))
                            .map(|(c, v)| (c.clone(), v.clone()))
                            .collect();
                        let support: Vec<String> = terms.iter().map(|(_, v)| v.clone()).collect();
                        if !terms.is_empty() {
                            constraints.push(RevisionConstraintSpec {
                                id: format!("rev_lin:{}:{idx}", inv.qname),
                                support,
                                predicate: RevisionPredicate::LinearZero { terms },
                            });
                        }
                    }
                    base_rows.push((coeffs, rhs));
                }
            }
        }
    }

    let snf_spec = if matches!(inp.domain, CoeffDomain::Z | CoeffDomain::Q)
        && !inp.var_names.is_empty()
        && (!base_rows.is_empty() || !inp.before_assign.is_empty())
    {
        let zero = int_to_scalar(&BigInt::zero(), inp.domain).unwrap_or_else(|_| ScalarLit::int(0));
        let one = int_to_scalar(&BigInt::from(1), inp.domain).unwrap_or_else(|_| ScalarLit::int(1));
        let num_cols = inp.var_names.len();
        let build_side = |assigns: &BTreeMap<String, ScalarLit>| {
            let mut mat = Vec::new();
            let mut rhs = Vec::new();
            for (row, r) in &base_rows {
                mat.push(row.clone());
                rhs.push(r.clone());
            }
            for (col_idx, name) in inp.var_names.iter().enumerate() {
                if let Some(val) = assigns.get(name) {
                    let mut unit_row = vec![zero.clone(); num_cols];
                    unit_row[col_idx] = one.clone();
                    mat.push(unit_row);
                    rhs.push(val.clone());
                }
            }
            (mat, rhs)
        };
        let (m_before, rhs_before) = build_side(inp.before_assign);
        let (m_after, rhs_after) = build_side(inp.after_assign);
        if !m_before.is_empty() && !m_after.is_empty() {
            let op_unchanged = m_before == m_after;
            Some(SnfRevisionSpec {
                coeff_domain: inp.domain.clone(),
                m_before,
                m_after,
                num_cols,
                rhs_before,
                rhs_after,
                op_in_common_p0: op_unchanged,
                op_uniquely_determined: true,
                force_reuse_existing_snf: inp.force_snf_reuse,
                origin_label_only: false,
            })
        } else {
            None
        }
    } else {
        None
    };

    (constraints, snf_spec)
}

fn is_scalar_zero(lit: &ScalarLit) -> bool {
    match lit {
        ScalarLit::Z(n) => n.is_zero(),
        ScalarLit::Q { num, .. } => num.is_zero(),
        ScalarLit::Fp { value, .. } => value.is_zero(),
    }
}
