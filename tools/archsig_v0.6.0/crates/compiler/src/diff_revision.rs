//! Stage B-4 `diff` 代数改訂核: 無効化錐・評価単調性・SNF 分解再利用判定（Finding 6・7 対応）。

use crate::diff::DiffRequest;
use crate::poly_lower::{
    PolyLowerEnv, formula_to_poly_equations, int_to_scalar, poly_to_affine_row,
    provenance_to_source_ref, scalar_from_typed_ir_value,
};
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, UndeterminedOutcomeArgs, build_limit_actions_from_code,
    eval_err_to_ir, finalize_compute_outcome, finalize_interrupted, finalize_undetermined_outcome,
    map_shigure_verdict, map_silence_reason, run_shigure_guarded, shigure_checks_to_ir,
    shigure_json_to_wire, slot_keys_to_missing_slots,
};
use crate::triage::{resolve_named_decl, scalar_to_ir_value};
use archsig_eval::overlay::SnapshotOverlay;
use archsig_eval::{
    InvariantEvalOutcome, InvariantStatus, SlotKey, VerifyEvalOptions, evaluate_invariants,
};
use archsig_ir::model::{FieldState, IrSnapshot, IrValue};
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    BackendKind, CandidateEntry, EvidenceDoc, Finding, HumanGate, IrInvariant, IrResult,
    NextAction, ProofScopeKind, ResponseEnvelope, UndeterminedCode, UnifiedIr, Verdict, WireJson,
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
use num_bigint::BigInt;
use num_traits::Zero;
use std::collections::{BTreeMap, BTreeSet};

pub(crate) struct DiffEvalSummary<'a> {
    pub base_id: &'a str,
    pub after_eval_snap: &'a str,
    pub target_label: &'a str,
    pub changed_slots: &'a [(String, String, Option<String>, Option<String>)],
    pub base_evals: &'a [InvariantEvalOutcome],
    pub after_evals: &'a [InvariantEvalOutcome],
    pub pre_findings: Vec<Finding>,
    pub pre_next_actions: Vec<NextAction>,
    pub after_has_refuted: bool,
    pub after_undetermined: Option<(UndeterminedCode, BTreeSet<SlotKey>, String)>,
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

    let coeff_domain = match infer_diff_coeff_domain(base_snap, after_snap_opt, after_overlay_opt) {
        Ok(d) => d,
        Err(detail) => {
            return finalize_undetermined_outcome(
                ctx,
                Some(cache_key),
                UndeterminedOutcomeArgs {
                    command: "diff",
                    canonical_args,
                    code: UndeterminedCode::UnsupportedCoeffRing,
                    detail,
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

    let mut coord_domains: BTreeMap<String, BTreeSet<ScalarLit>> = BTreeMap::new();
    let mut field_types: BTreeMap<String, ResolvedType> = BTreeMap::new();
    let mut before_assign = BTreeMap::new();
    let mut after_assign = BTreeMap::new();

    for (subj_id, subj) in &base_snap.subjects {
        for (fname, fs) in &subj.fields {
            let coord = format!("{subj_id}.{fname}");
            let ty = match fs {
                FieldState::Known { ty, .. } | FieldState::Missing { ty } => ty.clone(),
            };
            if !is_scalar_ty(&ty) {
                continue;
            }
            field_types.insert(coord.clone(), ty.clone());
            coord_domains.entry(coord.clone()).or_default();
            if let FieldState::Known { value, .. } = fs
                && let Some(lit) = scalar_from_value_or_bool(value, &ty, &coeff_domain)
            {
                coord_domains
                    .entry(coord.clone())
                    .or_default()
                    .insert(lit.clone());
                before_assign.insert(coord, lit);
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

    if let Some(ov) = after_overlay_opt {
        for ((subj_id, fname), val) in &ov.overrides {
            let coord = format!("{subj_id}.{fname}");
            let ty = field_types
                .get(&coord)
                .cloned()
                .unwrap_or_else(|| infer_val_type(val));
            if !is_scalar_ty(&ty) {
                continue;
            }
            field_types.insert(coord.clone(), ty.clone());
            coord_domains.entry(coord.clone()).or_default();
            if let Some(lit) = scalar_from_value_or_bool(val, &ty, &coeff_domain) {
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
                    FieldState::Known { ty, .. } | FieldState::Missing { ty } => ty.clone(),
                };
                if !is_scalar_ty(&ty) {
                    continue;
                }
                field_types.insert(coord.clone(), ty.clone());
                coord_domains.entry(coord.clone()).or_default();
                if let FieldState::Known { value, .. } = fs
                    && let Some(lit) = scalar_from_value_or_bool(value, &ty, &coeff_domain)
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

    if !summary_in.after_has_refuted
        && let Some((code, ms, detail)) = &summary_in.after_undetermined
    {
        let slots = slot_keys_to_missing_slots(ctx.ir, summary_in.after_eval_snap, ms);
        let acts = if *code == UndeterminedCode::ResourceLimitExceeded {
            build_limit_actions_from_code(ctx.ir, *code, detail)
        } else {
            Vec::new()
        };
        return finalize_undetermined_outcome(
            ctx,
            Some(cache_key),
            UndeterminedOutcomeArgs {
                command: "diff",
                canonical_args,
                code: *code,
                detail: detail.clone(),
                backends_used: vec![BackendKind::Revision],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                vacuously_true_empty_fiber: false,
                missing_slots: slots,
                next_actions: acts,
                inputs_doc,
            },
        );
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
        after_eval_snap: summary_in.after_eval_snap,
        base_snap,
        after_snap_opt,
        invs: &invs,
        domain: &coeff_domain,
        var_names: &var_names,
        coord_domains: &coord_domains,
        field_types: &field_types,
        force_snf_reuse: req.force_snf_reuse,
        control: ctx.control,
    };
    let built_snf = match build_revision_constraints_and_snf(&snf_input) {
        Ok(v) => v,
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

    if let Some((code, detail)) = built_snf.stop {
        let acts = if code == UndeterminedCode::ResourceLimitExceeded {
            build_limit_actions_from_code(ctx.ir, code, &detail)
        } else {
            Vec::new()
        };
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
        shared_constraints: built_snf.constraints,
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
        snf_spec: built_snf.snf_spec,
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
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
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

    let has_regression = findings.iter().any(|f| {
        f.kind == archsig_ir::FindingKind::Regression
            || f.kind == archsig_ir::FindingKind::Violation
    });
    let verdict = if summary_in.after_has_refuted || has_regression {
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
    let has_regression = summary_in.pre_findings.iter().any(|f| {
        f.kind == archsig_ir::FindingKind::Regression
            || f.kind == archsig_ir::FindingKind::Violation
    });
    let verdict = if summary_in.after_has_refuted || has_regression {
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

fn infer_val_type(v: &IrValue) -> ResolvedType {
    match v {
        IrValue::Int(_) => ResolvedType::Z,
        IrValue::Rat(_) => ResolvedType::Q,
        IrValue::Fp { modulus, .. } => ResolvedType::Fp(modulus.clone()),
        IrValue::Bool(_) => ResolvedType::Bool,
        _ => ResolvedType::Unit,
    }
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

fn infer_diff_coeff_domain(
    base: &IrSnapshot,
    after_opt: Option<&IrSnapshot>,
    overlay_opt: Option<&SnapshotOverlay>,
) -> Result<CoeffDomain, String> {
    let mut fps = BTreeSet::new();
    let mut has_q = false;
    let mut has_z = false;
    for s in std::iter::once(base).chain(after_opt) {
        for subj in s.subjects.values() {
            for fs in subj.fields.values() {
                let ty = match fs {
                    FieldState::Known { ty, .. } | FieldState::Missing { ty } => ty,
                };
                match ty {
                    ResolvedType::Q => has_q = true,
                    ResolvedType::Z => has_z = true,
                    ResolvedType::Fp(p) => {
                        fps.insert(p.clone());
                    }
                    _ => {}
                }
            }
        }
    }
    if let Some(ov) = overlay_opt {
        for val in ov.overrides.values() {
            match val {
                IrValue::Rat(_) => has_q = true,
                IrValue::Int(_) => has_z = true,
                IrValue::Fp { modulus, .. } => {
                    fps.insert(modulus.clone());
                }
                _ => {}
            }
        }
    }
    if fps.len() > 1 || (!fps.is_empty() && (has_q || has_z)) {
        return Err("mixed finite-field and integer/rational types across snapshots".to_owned());
    }
    if has_q && has_z {
        return Err("mixed Z and Q scalar types across diff snapshots".to_owned());
    }
    if let Some(p) = fps.into_iter().next() {
        return Ok(CoeffDomain::Fp(p));
    }
    if has_q {
        return Ok(CoeffDomain::Q);
    }
    Ok(CoeffDomain::Z)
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
    after_eval_snap: &'a str,
    base_snap: &'a IrSnapshot,
    after_snap_opt: Option<&'a IrSnapshot>,
    invs: &'a [&'a IrInvariant],
    domain: &'a CoeffDomain,
    var_names: &'a [String],
    coord_domains: &'a BTreeMap<String, BTreeSet<ScalarLit>>,
    field_types: &'a BTreeMap<String, ResolvedType>,
    force_snf_reuse: bool,
    control: &'a archsig_common::control::Control,
}

struct BuiltSnf {
    constraints: Vec<RevisionConstraintSpec>,
    snf_spec: Option<SnfRevisionSpec>,
    stop: Option<(UndeterminedCode, String)>,
}

fn lower_linear_rows_for_snap(
    inp: &SnfBuildInput<'_>,
    snap: &IrSnapshot,
    snap_id: &str,
) -> Vec<(Vec<ScalarLit>, ScalarLit, String)> {
    let mut rows = Vec::new();
    for inv in inp.invs {
        if inv.raw_ast.when_expr.is_some()
            || !inv.scalar_params.is_empty()
            || inv.entity_params.len() != 1
        {
            continue;
        }
        let (pname, _) = &inv.entity_params[0];
        for subj in snap.subjects.values() {
            let matches_ent = inv.support_fields.iter().any(|(ent, _)| {
                ent == &subj.type_qname || subj.type_qname.ends_with(&format!(".{ent}"))
            });
            if !matches_ent {
                continue;
            }
            let mut field_vars = BTreeMap::new();
            for fname in subj.fields.keys() {
                let coord = format!("{}.{fname}", subj.id);
                if inp.var_names.contains(&coord) {
                    field_vars.insert((pname.clone(), fname.clone()), PolyExpr::StateVar(coord));
                }
            }
            let mut ep = BTreeSet::new();
            ep.insert(pname.clone());
            let env = PolyLowerEnv {
                ir: inp.ir,
                snapshot_id: Some(snap_id),
                module_name: &inv.module,
                domain: inp.domain.clone(),
                var_polys: BTreeMap::new(),
                entity_params: ep,
                field_vars,
                post_field_vars: BTreeMap::new(),
                arg_vars: BTreeMap::new(),
            };
            if let Ok(polys) = formula_to_poly_equations(&inv.raw_ast.body, &env) {
                for (idx, poly) in polys.iter().enumerate() {
                    if let Ok((coeffs, rhs)) = poly_to_affine_row(poly, inp.var_names, inp.domain) {
                        rows.push((coeffs, rhs, format!("{}:{}:{idx}", inv.qname, subj.id)));
                    }
                }
            }
        }
    }
    rows
}

fn build_revision_constraints_and_snf(
    inp: &SnfBuildInput<'_>,
) -> archsig_eval::EvalResult<BuiltSnf> {
    let mut constraints = Vec::new();
    let before_rows = lower_linear_rows_for_snap(inp, inp.base_snap, inp.base_id);
    let after_rows = if let Some(after_s) = inp.after_snap_opt {
        lower_linear_rows_for_snap(inp, after_s, inp.after_eval_snap)
    } else {
        before_rows.clone()
    };

    for (coeffs, rhs, id_tag) in &before_rows {
        if is_scalar_zero(rhs) {
            let terms: Vec<(ScalarLit, String)> = coeffs
                .iter()
                .zip(inp.var_names)
                .filter(|(c, _)| !is_scalar_zero(c))
                .map(|(c, v)| (c.clone(), v.clone()))
                .collect();
            let support: Vec<String> = terms.iter().map(|(_, v)| v.clone()).collect();
            if !terms.is_empty() {
                constraints.push(RevisionConstraintSpec {
                    id: format!("rev_lin:{id_tag}"),
                    support,
                    predicate: RevisionPredicate::LinearZero { terms },
                });
            }
        }
    }

    // 非斉次・when付き・不等式制約も AllowedTuples として共有制約へ低下
    for inv in inp.invs {
        if !inv.scalar_params.is_empty() {
            continue;
        }
        let already_linear = before_rows
            .iter()
            .any(|(_, r, tag)| is_scalar_zero(r) && tag.starts_with(&format!("{}:", inv.qname)));
        if already_linear {
            continue;
        }
        let mut rel_coords = Vec::new();
        for (subj_id, subj) in &inp.base_snap.subjects {
            for fname in subj.fields.keys() {
                let coord = format!("{subj_id}.{fname}");
                let matched = inv.support_fields.iter().any(|(ent, fld)| {
                    fld == fname
                        && (ent == &subj.type_qname
                            || subj.type_qname.ends_with(&format!(".{ent}")))
                });
                if matched && inp.coord_domains.contains_key(&coord) {
                    rel_coords.push((coord, subj_id.clone(), fname.clone()));
                }
            }
        }
        if rel_coords.is_empty() {
            continue;
        }
        let sup_names: Vec<String> = rel_coords.iter().map(|(c, _, _)| c.clone()).collect();
        let mut prod = 1usize;
        for name in &sup_names {
            let sz = inp.coord_domains.get(name).map_or(0, BTreeSet::len);
            prod = prod.saturating_mul(sz.max(1));
            if prod > inp.ir.limits.max_enum_points {
                return Ok(BuiltSnf {
                    constraints,
                    snf_spec: None,
                    stop: Some((
                        UndeterminedCode::ResourceLimitExceeded,
                        format!(
                            "diff finite constraint enumeration exceeds max_enum_points ({})",
                            inp.ir.limits.max_enum_points
                        ),
                    )),
                });
            }
        }
        let mut tuples: Vec<Vec<ScalarLit>> = vec![Vec::new()];
        for name in &sup_names {
            let vals: Vec<ScalarLit> = inp
                .coord_domains
                .get(name)
                .map(|s| s.iter().cloned().collect())
                .unwrap_or_default();
            let mut next = Vec::with_capacity(tuples.len().saturating_mul(vals.len().max(1)));
            for base in &tuples {
                for v in &vals {
                    let mut row = base.clone();
                    row.push(v.clone());
                    next.push(row);
                }
            }
            tuples = next;
        }
        let mut valid_tuples = Vec::new();
        for tup in tuples {
            let mut overrides = BTreeMap::new();
            for ((_, subj_id, fname), lit) in rel_coords.iter().zip(&tup) {
                let coord = format!("{subj_id}.{fname}");
                let ty = inp
                    .field_types
                    .get(&coord)
                    .cloned()
                    .unwrap_or(ResolvedType::Z);
                overrides.insert(
                    (subj_id.clone(), fname.clone()),
                    scalar_to_ir_value(lit, &ty),
                );
            }
            let opts = VerifyEvalOptions {
                snapshot: Some(inp.base_id.to_owned()),
                targets: vec![inv.qname.clone()],
                bindings: BTreeMap::new(),
                overlay: Some(SnapshotOverlay {
                    snapshot_id: Some(inp.base_id.to_owned()),
                    overrides,
                    ..Default::default()
                }),
            };
            let outcomes = evaluate_invariants(inp.ir, &opts, Some(inp.control))?;
            if outcomes
                .first()
                .is_some_and(|o| matches!(o.status, InvariantStatus::Established { .. }))
            {
                valid_tuples.push(tup);
            }
        }
        constraints.push(RevisionConstraintSpec {
            id: format!("rev_tup:{}", inv.qname),
            support: sup_names.clone(),
            predicate: RevisionPredicate::AllowedTuples {
                coords: sup_names,
                tuples: valid_tuples,
            },
        });
    }

    let snf_spec = if matches!(inp.domain, CoeffDomain::Z | CoeffDomain::Q)
        && !inp.var_names.is_empty()
        && !before_rows.is_empty()
        && !after_rows.is_empty()
    {
        let num_cols = inp.var_names.len();
        let m_before: Vec<Vec<ScalarLit>> = before_rows.iter().map(|(r, _, _)| r.clone()).collect();
        let rhs_before: Vec<ScalarLit> =
            before_rows.iter().map(|(_, rhs, _)| rhs.clone()).collect();
        let m_after: Vec<Vec<ScalarLit>> = after_rows.iter().map(|(r, _, _)| r.clone()).collect();
        let rhs_after: Vec<ScalarLit> = after_rows.iter().map(|(_, rhs, _)| rhs.clone()).collect();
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
    };

    Ok(BuiltSnf {
        constraints,
        snf_spec,
        stop: None,
    })
}

fn is_scalar_zero(lit: &ScalarLit) -> bool {
    match lit {
        ScalarLit::Z(n) => n.is_zero(),
        ScalarLit::Q { num, .. } => num.is_zero(),
        ScalarLit::Fp { value, .. } => value.is_zero(),
    }
}
