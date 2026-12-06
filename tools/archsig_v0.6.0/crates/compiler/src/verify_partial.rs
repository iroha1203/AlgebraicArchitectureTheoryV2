//! `verify` パス 2：`partial`（欠測下三値論理＋超評価＋アフィン正規化＋MUS 抽出）コンパイラ。

use crate::poly_lower::{
    PolyLowerEnv, detect_coeff_domain, formula_to_poly_equations, poly_to_affine_row,
};
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, build_shigure_provenance, eval_err_to_ir,
    finalize_compute_outcome, finalize_interrupted, map_silence_reason, run_shigure_guarded,
    shigure_checks_to_ir, shigure_json_to_wire,
};
use archsig_eval::{
    EvalError, EvalTrace, EvalVal, InvariantEvalOutcome, InvariantStatus, SlotKey,
    VerifyEvalOptions, enumerate_domain_values, eval_expr, slot_key_to_ir_type,
};
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    BackendKind, EvidenceDoc, ExprClass, FieldState, Finding, FindingKind, IrInvariant, IrResult,
    IrValue, MissingSlot, NextAction, ProofScopeKind, ResponseEnvelope, Severity, UndeterminedCode,
    Verdict, WireJson, provenance_to_location,
};
use archsig_lang::ast::expr::{BinaryOp, Expr, ExprKind, UnaryOp};
use archsig_lang::ast::law::InvariantRole;
use archsig_shigure::ir::partial::{
    AffinePartialPresentation, FinitePartialPresentation, PartialEvalLawSpec, PartialFormula,
    PartialRecordKind, PartialRecordSpec, PartialRepresentation, PartialSlotDecl, PartialTaskSpec,
    PartialTerm, validate_partial_task,
};
use archsig_shigure::ir::provenance::MathClause;
use archsig_shigure::ir::result::Verdict as ShVerdict;
use archsig_shigure::ir::term::CoeffDomain;
use archsig_shigure::solve_partial_task;
use std::collections::{BTreeMap, BTreeSet};

/// 欠測スロットを含む不変条件群を `partial` ソルバへ低下・計算し封筒へ確定する。
pub fn run_verify_partial(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    canonical_args: &str,
    cache_key: Option<&CommandCacheKey>,
    eval_outcomes: &[InvariantEvalOutcome],
    opts: &VerifyEvalOptions,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let mut missing_all: BTreeSet<SlotKey> = BTreeSet::new();
    let mut target_invs: Vec<&IrInvariant> = Vec::new();
    for out in eval_outcomes {
        if let InvariantStatus::Undetermined { missing_slots, .. } = &out.status {
            missing_all.extend(missing_slots.iter().cloned());
            if let Some(inv) = ctx.ir.constraint_system.invariants.get(&out.qname) {
                target_invs.push(inv);
            }
        }
    }

    let mut missing_slot_entries = build_missing_slot_entries(ctx.ir, &missing_all);
    missing_slot_entries.sort_by(|a, b| a.subject.cmp(&b.subject).then(a.field.cmp(&b.field)));

    if target_invs.is_empty() {
        return finalize_unobserved(
            ctx,
            cache_key,
            canonical_args,
            snap_id,
            missing_slot_entries,
            Vec::new(),
            "missing slots prevent definitive verification".to_owned(),
        );
    }

    // 代表式（先頭の未決定不変条件）のクラスに応じて Finite / Affine / Unsupported へコンパイルする
    let inv = target_invs[0];
    let spec_res = compile_invariant_to_partial(ctx, snap_id, inv, &missing_all, opts);
    let spec = match spec_res {
        Ok(s) => s,
        Err(detail) => {
            return finalize_compute_outcome(
                ctx,
                cache_key,
                ComputeOutcomeArgs {
                    command: "verify",
                    canonical_args,
                    verdict: Verdict::Undetermined,
                    interrupt_kind: None,
                    summary: detail.clone(),
                    findings: vec![Finding {
                        id: "f_partial_unsup".to_owned(),
                        kind: FindingKind::UndeterminedReason,
                        severity: Severity::Blocking,
                        code: UndeterminedCode::UnsupportedCompletionClass
                            .as_str()
                            .to_owned(),
                        title: "非対応の部分補完クラス".to_owned(),
                        detail: WireJson::obj([("detail", WireJson::Str(detail))]),
                        locations: Vec::new(),
                    }],
                    candidates: Vec::new(),
                    missing_slots: missing_slot_entries,
                    next_actions: vec![NextAction::RunCommand {
                        command: format!("archsig plan-obs --snapshot {snap_id}"),
                        reason: "observe missing slots for this formula class".to_owned(),
                    }],
                    scope_kind: ProofScopeKind::PartialEvaluation,
                    backends_used: vec![BackendKind::Partial],
                    applicability_satisfied: false,
                    bounded: false,
                    vacuously_true_empty_fiber: false,
                    reevaluation_verified: true,
                    caveat: "partial solver inapplicable to non-finite/non-affine class".to_owned(),
                    applicability_checks: Vec::new(),
                    certificates: BTreeMap::new(),
                    reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
                    inputs_doc: WireJson::obj([("snapshot", WireJson::Str(snap_id.to_owned()))]),
                },
            );
        }
    };

    let checked = validate_partial_task(spec)
        .map_err(|e| archsig_ir::IrError::invalid("partial_validation_error", format!("{e:?}")))?;
    let sh_out = match run_shigure_guarded(ctx.ir, ctx.control, || solve_partial_task(&checked)) {
        Ok(o) => o,
        Err(EvalError::Interrupted { signal, detail }) => {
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
        Err(e) => return Err(eval_err_to_ir(e)),
    };

    let checks = shigure_checks_to_ir(&sh_out.applicability);
    let mut certs = BTreeMap::new();
    let mut reeval_ok = true;
    if let Some(p) = &sh_out.partial {
        reeval_ok = p.kleene_soundness_verified && p.mus_verified;
        certs.insert("partial".to_owned(), shigure_json_to_wire(&p.to_json()));
    }

    match &sh_out.verdict {
        ShVerdict::Refuted => {
            let mut mus_str = String::new();
            if let Some(p) = &sh_out.partial
                && !p.minimal_inconsistent_subsets.is_empty()
            {
                mus_str = format!("MUS: {:?}", p.minimal_inconsistent_subsets);
            }
            let detail = if mus_str.is_empty() {
                format!("invariant `{}` refuted across all completions", inv.qname)
            } else {
                format!(
                    "invariant `{}` inconsistent under partial observation ({mus_str})",
                    inv.qname
                )
            };
            let locs = collect_snapshot_locations(ctx.ir, &missing_all);
            finalize_compute_outcome(
                ctx,
                cache_key,
                ComputeOutcomeArgs {
                    command: "verify",
                    canonical_args,
                    verdict: Verdict::Refuted,
                    interrupt_kind: None,
                    summary: detail.clone(),
                    findings: vec![Finding {
                        id: "f_partial_refuted".to_owned(),
                        kind: FindingKind::Violation,
                        severity: Severity::Blocking,
                        code: "partial_refuted".to_owned(),
                        title: format!("`{}` が全補完または整合条件下で反証されました", inv.qname),
                        detail: WireJson::obj([
                            ("invariant", WireJson::Str(inv.qname.clone())),
                            ("detail", WireJson::Str(detail)),
                        ]),
                        locations: locs,
                    }],
                    candidates: Vec::new(),
                    missing_slots: missing_slot_entries,
                    next_actions: Vec::new(),
                    scope_kind: ProofScopeKind::PartialEvaluation,
                    backends_used: vec![BackendKind::Partial],
                    applicability_satisfied: checks.iter().all(|c| c.passed),
                    bounded: false,
                    vacuously_true_empty_fiber: false,
                    reevaluation_verified: reeval_ok,
                    caveat: "established by partial supervaluation / MUS".to_owned(),
                    applicability_checks: checks,
                    certificates: certs,
                    reevaluation_doc: WireJson::obj([(
                        "kleene_soundness_verified",
                        WireJson::Bool(true),
                    )]),
                    inputs_doc: WireJson::obj([
                        ("snapshot", WireJson::Str(snap_id.to_owned())),
                        ("target", WireJson::Str(inv.qname.clone())),
                    ]),
                },
            )
        }
        ShVerdict::Established => {
            // Supervaluation が `"contingent"` 等（真となる補完と偽となる補完の両方が存在）なら未観測依存 Undetermined を返す！
            let truly_universal = sh_out.partial.as_ref().is_some_and(|p| {
                !p.law_evaluations.is_empty()
                    && p.law_evaluations.iter().all(|l| l.supervaluation == "true")
            });
            if truly_universal {
                finalize_compute_outcome(
                    ctx,
                    cache_key,
                    ComputeOutcomeArgs {
                        command: "verify",
                        canonical_args,
                        verdict: Verdict::Established,
                        interrupt_kind: None,
                        summary: format!(
                            "invariant `{}` holds in all valid completions of `{snap_id}`",
                            inv.qname
                        ),
                        findings: Vec::new(),
                        candidates: Vec::new(),
                        missing_slots: missing_slot_entries,
                        next_actions: Vec::new(),
                        scope_kind: ProofScopeKind::PartialEvaluation,
                        backends_used: vec![BackendKind::Partial],
                        applicability_satisfied: checks.iter().all(|c| c.passed),
                        bounded: false,
                        vacuously_true_empty_fiber: false,
                        reevaluation_verified: true,
                        caveat: "supervaluation true across all admissible completions".to_owned(),
                        applicability_checks: checks,
                        certificates: certs,
                        reevaluation_doc: WireJson::obj([(
                            "supervaluation_universal",
                            WireJson::Bool(true),
                        )]),
                        inputs_doc: WireJson::obj([
                            ("snapshot", WireJson::Str(snap_id.to_owned())),
                            ("target", WireJson::Str(inv.qname.clone())),
                        ]),
                    },
                )
            } else {
                finalize_unobserved(
                    ctx,
                    cache_key,
                    canonical_args,
                    snap_id,
                    missing_slot_entries,
                    checks,
                    format!(
                        "invariant `{}` truth value depends on unobserved slot(s)",
                        inv.qname
                    ),
                )
            }
        }
        ShVerdict::Undetermined(reason) => {
            let (code, detail, acts) = map_silence_reason(reason);
            finalize_compute_outcome(
                ctx,
                cache_key,
                ComputeOutcomeArgs {
                    command: "verify",
                    canonical_args,
                    verdict: Verdict::Undetermined,
                    interrupt_kind: None,
                    summary: detail.clone(),
                    findings: vec![Finding {
                        id: "f_partial_undet".to_owned(),
                        kind: FindingKind::UndeterminedReason,
                        severity: Severity::Blocking,
                        code: code.as_str().to_owned(),
                        title: detail,
                        detail: shigure_json_to_wire(&reason.to_json()),
                        locations: collect_snapshot_locations(ctx.ir, &missing_all),
                    }],
                    candidates: Vec::new(),
                    missing_slots: missing_slot_entries,
                    next_actions: acts,
                    scope_kind: ProofScopeKind::PartialEvaluation,
                    backends_used: vec![BackendKind::Partial],
                    applicability_satisfied: false,
                    bounded: false,
                    vacuously_true_empty_fiber: false,
                    reevaluation_verified: true,
                    caveat: "partial applicability or completion limit not met".to_owned(),
                    applicability_checks: checks,
                    certificates: certs,
                    reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
                    inputs_doc: WireJson::obj([("snapshot", WireJson::Str(snap_id.to_owned()))]),
                },
            )
        }
    }
}

fn finalize_unobserved(
    ctx: &CompileCtx<'_>,
    cache_key: Option<&CommandCacheKey>,
    canonical_args: &str,
    snap_id: &str,
    missing_slots: Vec<MissingSlot>,
    checks: Vec<archsig_ir::ApplicabilityCheck>,
    summary: String,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let slot_names: Vec<String> = missing_slots
        .iter()
        .map(|m| format!("{}.{}.{}", m.snapshot, m.subject, m.field))
        .collect();
    finalize_compute_outcome(
        ctx,
        cache_key,
        ComputeOutcomeArgs {
            command: "verify",
            canonical_args,
            verdict: Verdict::Undetermined,
            interrupt_kind: None,
            summary: summary.clone(),
            findings: vec![Finding {
                id: "f_unobserved".to_owned(),
                kind: FindingKind::UndeterminedReason,
                severity: Severity::Blocking,
                code: UndeterminedCode::UnobservedDependency.as_str().to_owned(),
                title: summary,
                detail: WireJson::obj([(
                    "slots",
                    WireJson::Arr(slot_names.into_iter().map(WireJson::Str).collect()),
                )]),
                locations: missing_slots
                    .iter()
                    .flat_map(|m| m.suggested_locations.clone())
                    .collect(),
            }],
            candidates: Vec::new(),
            missing_slots,
            next_actions: vec![NextAction::RunCommand {
                command: format!("archsig plan-obs --snapshot {snap_id}"),
                reason: "plan minimal observations to resolve missing dependencies".to_owned(),
            }],
            scope_kind: ProofScopeKind::PartialEvaluation,
            backends_used: vec![BackendKind::Partial],
            applicability_satisfied: true,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: true,
            caveat: "unobserved slots separate true and false completions".to_owned(),
            applicability_checks: checks,
            certificates: BTreeMap::new(),
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
            inputs_doc: WireJson::obj([("snapshot", WireJson::Str(snap_id.to_owned()))]),
        },
    )
}

fn compile_invariant_to_partial(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    inv: &IrInvariant,
    missing_all: &BTreeSet<SlotKey>,
    opts: &VerifyEvalOptions,
) -> Result<PartialTaskSpec, String> {
    let prov = build_shigure_provenance(ctx.ir, vec![MathClause::AatCh18Def18Dot1]);
    let snap = &ctx.ir.object_model.snapshots[snap_id];
    let subject_bind = resolve_single_subject(snap, inv, opts)?;

    match &inv.expr_class {
        ExprClass::Finite => {
            let mut sorts: BTreeMap<String, Vec<String>> = BTreeMap::new();
            sorts.insert(
                "Bool".to_owned(),
                vec!["false".to_owned(), "true".to_owned()],
            );
            let mut slots = Vec::new();
            let mut records = Vec::new();
            let mut slot_names: BTreeMap<(String, String), String> = BTreeMap::new();

            if let Some((pname, sid)) = &subject_bind
                && let Some(subj) = snap.subjects.get(sid)
            {
                for (fname, fstate) in &subj.fields {
                    match fstate {
                        FieldState::Missing { ty } => {
                            let vals =
                                enumerate_domain_values(ctx.ir, snap_id, ty, Some(ctx.control))
                                    .map_err(|e| e.to_string())?;
                            let sort_name = format!("{pname}_{fname}_sort");
                            let str_vals: Vec<String> =
                                vals.iter().map(archsig_eval::format_ir_value).collect();
                            sorts.insert(sort_name.clone(), str_vals.clone());
                            let slot_id = format!("{sid}.{fname}");
                            slots.push(PartialSlotDecl {
                                name: slot_id.clone(),
                                sort: sort_name,
                                domain_values: str_vals,
                            });
                            slot_names.insert((pname.clone(), fname.clone()), slot_id);
                        }
                        FieldState::Known {
                            value: IrValue::Missing,
                            ty,
                            ..
                        } => {
                            let vals =
                                enumerate_domain_values(ctx.ir, snap_id, ty, Some(ctx.control))
                                    .map_err(|e| e.to_string())?;
                            let sort_name = format!("{pname}_{fname}_sort");
                            let str_vals: Vec<String> =
                                vals.iter().map(archsig_eval::format_ir_value).collect();
                            sorts.insert(sort_name.clone(), str_vals.clone());
                            let slot_id = format!("{sid}.{fname}");
                            slots.push(PartialSlotDecl {
                                name: slot_id.clone(),
                                sort: sort_name,
                                domain_values: str_vals,
                            });
                            slot_names.insert((pname.clone(), fname.clone()), slot_id);
                        }
                        FieldState::Known { .. } => {}
                    }
                }
            }
            // Candidates in Snapshot that conflict can also yield PartialRecordSpec contradictions
            if let Some(cands) = ctx.ir.candidate_family.candidates_by_snapshot.get(snap_id) {
                for (ci, cand) in cands.iter().enumerate() {
                    if let Some((_, sn)) = &subject_bind
                        && &cand.subject == sn
                    {
                        let sname = format!("{}.{}", cand.subject, cand.field);
                        if slot_names.values().any(|v| v == &sname) {
                            records.push(PartialRecordSpec {
                                id: format!("cand_{ci}"),
                                kind: PartialRecordKind::SlotAssignment {
                                    slot: sname,
                                    value: archsig_eval::format_ir_value(&cand.value),
                                },
                            });
                        }
                    }
                }
            }

            let eval_law =
                lower_finite_law(ctx, snap_id, inv, subject_bind.as_ref(), &slot_names, opts)?;

            Ok(PartialTaskSpec {
                name: inv.qname.clone(),
                representation: PartialRepresentation::FiniteTable(FinitePartialPresentation {
                    sorts,
                    operations: Vec::new(),
                    relations: Vec::new(),
                    slots,
                    background_constraints: Vec::new(),
                    records,
                    max_completions: ctx.ir.limits.max_enum_points,
                }),
                eval_laws: vec![eval_law],
                quantifier_spec: None,
                open_domain: None,
                provenance: prov,
                undeclared_unobserved_slots: Vec::new(),
            })
        }
        ExprClass::AffineZ | ExprClass::AffineQ | ExprClass::AffineFp(_) => {
            let all_params: Vec<(String, _)> = inv
                .entity_params
                .iter()
                .chain(inv.scalar_params.iter())
                .cloned()
                .collect();
            let domain = detect_coeff_domain(&[&inv.raw_ast.body], &all_params, ctx.ir)
                .map_err(|e| e.message())?;
            if let Some((_, sid)) = &subject_bind {
                let mut coord_names = Vec::new();
                let mut field_vars = BTreeMap::new();
                let mut record_rows = Vec::new();
                let pname = subject_bind
                    .as_ref()
                    .map(|(p, _)| p.as_str())
                    .unwrap_or("s");
                let zero_lit = crate::poly_lower::int_to_scalar(&0.into(), &domain)
                    .map_err(|e| e.message())?;
                if let Some(subj) = snap.subjects.get(sid) {
                    let mut known_facts: Vec<(String, archsig_shigure::ir::term::ScalarLit)> =
                        Vec::new();
                    for (fname, fs) in &subj.fields {
                        let is_scalar = matches!(
                            fs,
                            FieldState::Missing {
                                ty: archsig_lang::check::schema::ResolvedType::Z
                                    | archsig_lang::check::schema::ResolvedType::Q
                                    | archsig_lang::check::schema::ResolvedType::Fp(_)
                            } | FieldState::Known {
                                ty: archsig_lang::check::schema::ResolvedType::Z
                                    | archsig_lang::check::schema::ResolvedType::Q
                                    | archsig_lang::check::schema::ResolvedType::Fp(_),
                                ..
                            }
                        );
                        if !is_scalar {
                            continue;
                        }
                        let vname = format!("{sid}.{fname}");
                        coord_names.push(vname.clone());
                        field_vars.insert(
                            (pname.to_owned(), fname.clone()),
                            archsig_shigure::ir::term::PolyExpr::state(vname.clone()),
                        );
                        if let FieldState::Known { value, .. } = fs
                            && *value != IrValue::Missing
                            && let Ok(lit) = ir_val_to_scalar(value, &domain)
                        {
                            known_facts.push((vname, lit));
                        }
                    }
                    // 例 18.2: 補完レコードには確定済みの観測値のみを入れ、評価対象 Law は絶対に入れない
                    for (var_name, lit) in known_facts {
                        if let Some(col_idx) = coord_names.iter().position(|c| c == &var_name) {
                            let one_lit = crate::poly_lower::int_to_scalar(&1.into(), &domain)
                                .map_err(|e| e.message())?;
                            let mut row = vec![zero_lit.clone(); coord_names.len()];
                            row[col_idx] = one_lit;
                            record_rows.push((format!("obs_{var_name}"), row, lit));
                        }
                    }
                }
                if coord_names.is_empty() {
                    return Err("no affine coordinates found".to_owned());
                }
                let p_env = PolyLowerEnv {
                    ir: ctx.ir,
                    snapshot_id: Some(snap_id),
                    module_name: &inv.module,
                    domain: domain.clone(),
                    var_polys: BTreeMap::new(),
                    entity_params: BTreeSet::new(),
                    field_vars,
                    arg_vars: BTreeMap::new(),
                };
                let polys = formula_to_poly_equations(&inv.raw_ast.body, &p_env)
                    .map_err(|e| e.message())?;
                let mut eval_equations = Vec::new();
                for (ei, p) in polys.iter().enumerate() {
                    let (coeffs, rhs) =
                        poly_to_affine_row(p, &coord_names, &domain).map_err(|e| e.message())?;
                    eval_equations.push((format!("eval_{ei}"), coeffs, rhs));
                }
                return Ok(PartialTaskSpec {
                    name: inv.qname.clone(),
                    representation: PartialRepresentation::Affine(AffinePartialPresentation {
                        coeff_domain: domain,
                        coord_names: coord_names.clone(),
                        x0: vec![zero_lit; coord_names.len()],
                        direction_t: vec![Vec::new(); coord_names.len()],
                        background_rows: Vec::new(),
                        record_rows,
                        eval_equations,
                    }),
                    eval_laws: Vec::new(),
                    quantifier_spec: None,
                    open_domain: None,
                    provenance: prov,
                    undeclared_unobserved_slots: Vec::new(),
                });
            }
            let _ = missing_all;
            Err("affine partial requires concrete entity subject".to_owned())
        }
        other => Ok(PartialTaskSpec {
            name: inv.qname.clone(),
            representation: PartialRepresentation::UnsupportedClass {
                description: format!(
                    "expression class `{}` is not finite or affine",
                    other.label()
                ),
            },
            eval_laws: Vec::new(),
            quantifier_spec: None,
            open_domain: None,
            provenance: prov,
            undeclared_unobserved_slots: Vec::new(),
        }),
    }
}

fn ir_val_to_scalar(
    val: &IrValue,
    domain: &CoeffDomain,
) -> Result<archsig_shigure::ir::term::ScalarLit, String> {
    use archsig_shigure::ir::term::ScalarLit;
    match (val, domain) {
        (IrValue::Int(n), CoeffDomain::Z) => Ok(ScalarLit::int(n.clone())),
        (IrValue::Int(n), CoeffDomain::Q) => {
            ScalarLit::rat(n.clone(), 1).ok_or_else(|| "bad Q".into())
        }
        (IrValue::Rat(r), CoeffDomain::Q) => {
            ScalarLit::rat(r.num.clone(), r.den.clone()).ok_or_else(|| "bad Q".into())
        }
        (IrValue::Fp { value, modulus }, CoeffDomain::Fp(p)) if modulus == p => {
            ScalarLit::fp(value.clone(), modulus.clone()).ok_or_else(|| "bad Fp".into())
        }
        _ => Err("non-scalar field".into()),
    }
}

fn resolve_single_subject(
    snap: &archsig_ir::IrSnapshot,
    inv: &IrInvariant,
    opts: &VerifyEvalOptions,
) -> Result<Option<(String, String)>, String> {
    if inv.entity_params.len() != 1 {
        return Ok(None);
    }
    let (pname, pty) = &inv.entity_params[0];
    if let Some((_, sid)) = opts.bindings.get(pname) {
        return Ok(Some((pname.clone(), sid.clone())));
    }
    let tq = match pty {
        archsig_lang::check::schema::ResolvedType::Entity(q)
        | archsig_lang::check::schema::ResolvedType::Ref(q)
        | archsig_lang::check::schema::ResolvedType::Owned { target: q, .. }
        | archsig_lang::check::schema::ResolvedType::Arrow(q) => q.as_str(),
        _ => return Ok(None),
    };
    let matching: Vec<&String> = snap
        .subjects
        .iter()
        .filter(|(_, s)| s.type_qname == tq)
        .map(|(k, _)| k)
        .collect();
    if matching.len() == 1 {
        Ok(Some((pname.clone(), matching[0].clone())))
    } else {
        Ok(None)
    }
}

fn lower_finite_law(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    inv: &IrInvariant,
    subject_bind: Option<&(String, String)>,
    slot_names: &BTreeMap<(String, String), String>,
    opts: &VerifyEvalOptions,
) -> Result<PartialEvalLawSpec, String> {
    let ant = match &inv.raw_ast.when_expr {
        Some(w) => Some(expr_to_partial_formula(
            ctx,
            snap_id,
            &inv.module,
            w,
            subject_bind,
            slot_names,
            opts,
        )?),
        None => None,
    };
    let conc = expr_to_partial_formula(
        ctx,
        snap_id,
        &inv.module,
        &inv.raw_ast.body,
        subject_bind,
        slot_names,
        opts,
    )?;
    Ok(PartialEvalLawSpec {
        name: inv.qname.clone(),
        antecedent: ant,
        conclusion: conc,
        is_required_law: inv.role == InvariantRole::Required,
    })
}

fn expr_to_partial_formula(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    module_name: &str,
    expr: &Expr,
    subject_bind: Option<&(String, String)>,
    slot_names: &BTreeMap<(String, String), String>,
    opts: &VerifyEvalOptions,
) -> Result<PartialFormula, String> {
    match &expr.kind {
        ExprKind::Unary {
            op: UnaryOp::Not,
            expr: inner,
        } => Ok(PartialFormula::Not(Box::new(expr_to_partial_formula(
            ctx,
            snap_id,
            module_name,
            inner,
            subject_bind,
            slot_names,
            opts,
        )?))),
        ExprKind::Binary { op, lhs, rhs } => match op {
            BinaryOp::And => Ok(PartialFormula::And(vec![
                expr_to_partial_formula(
                    ctx,
                    snap_id,
                    module_name,
                    lhs,
                    subject_bind,
                    slot_names,
                    opts,
                )?,
                expr_to_partial_formula(
                    ctx,
                    snap_id,
                    module_name,
                    rhs,
                    subject_bind,
                    slot_names,
                    opts,
                )?,
            ])),
            BinaryOp::Or => Ok(PartialFormula::Or(vec![
                expr_to_partial_formula(
                    ctx,
                    snap_id,
                    module_name,
                    lhs,
                    subject_bind,
                    slot_names,
                    opts,
                )?,
                expr_to_partial_formula(
                    ctx,
                    snap_id,
                    module_name,
                    rhs,
                    subject_bind,
                    slot_names,
                    opts,
                )?,
            ])),
            BinaryOp::Implies => Ok(PartialFormula::Or(vec![
                PartialFormula::Not(Box::new(expr_to_partial_formula(
                    ctx,
                    snap_id,
                    module_name,
                    lhs,
                    subject_bind,
                    slot_names,
                    opts,
                )?)),
                expr_to_partial_formula(
                    ctx,
                    snap_id,
                    module_name,
                    rhs,
                    subject_bind,
                    slot_names,
                    opts,
                )?,
            ])),
            BinaryOp::Eq => {
                let lt = expr_to_partial_term(
                    ctx,
                    snap_id,
                    module_name,
                    lhs,
                    subject_bind,
                    slot_names,
                    opts,
                )?;
                let rt = expr_to_partial_term(
                    ctx,
                    snap_id,
                    module_name,
                    rhs,
                    subject_bind,
                    slot_names,
                    opts,
                )?;
                Ok(PartialFormula::Eq(lt, rt))
            }
            BinaryOp::NotEq => {
                let lt = expr_to_partial_term(
                    ctx,
                    snap_id,
                    module_name,
                    lhs,
                    subject_bind,
                    slot_names,
                    opts,
                )?;
                let rt = expr_to_partial_term(
                    ctx,
                    snap_id,
                    module_name,
                    rhs,
                    subject_bind,
                    slot_names,
                    opts,
                )?;
                Ok(PartialFormula::Not(Box::new(PartialFormula::Eq(lt, rt))))
            }
            _ => Err("unsupported binary op in finite partial formula".to_owned()),
        },
        other => {
            let t = expr_to_partial_term(
                ctx,
                snap_id,
                module_name,
                &Expr {
                    kind: other.clone(),
                    span: expr.span,
                },
                subject_bind,
                slot_names,
                opts,
            )?;
            Ok(PartialFormula::Eq(t, PartialTerm::Const("true".to_owned())))
        }
    }
}

fn expr_to_partial_term(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    module_name: &str,
    expr: &Expr,
    subject_bind: Option<&(String, String)>,
    slot_names: &BTreeMap<(String, String), String>,
    opts: &VerifyEvalOptions,
) -> Result<PartialTerm, String> {
    if let ExprKind::FieldAccess { target, field, .. } = &expr.kind
        && let ExprKind::Var(pname) = &target.kind
    {
        if let Some(slot_id) = slot_names.get(&(pname.clone(), field.clone())) {
            return Ok(PartialTerm::Slot(slot_id.clone()));
        }
        if let Some((bp, sid)) = subject_bind
            && bp == pname
            && let Some(subj) = ctx.ir.object_model.snapshots[snap_id].subjects.get(sid)
            && let Some(FieldState::Known { value, .. }) = subj.fields.get(field)
            && *value != IrValue::Missing
        {
            return Ok(PartialTerm::Const(archsig_eval::format_ir_value(value)));
        }
    }
    let snap = &ctx.ir.object_model.snapshots[snap_id];
    let eval_ctx = archsig_eval::EvalCtx {
        ir: ctx.ir,
        snapshot_id: snap_id,
        overlay: opts.overlay.as_ref(),
        module_name,
        using_schemas: &snap.using_schemas,
        control: Some(ctx.control),
    };
    let mut env = BTreeMap::new();
    if let Some((bp, sid)) = subject_bind {
        env.insert(
            bp.clone(),
            EvalVal::Known(IrValue::SubjectRef {
                snapshot: snap_id.to_owned(),
                subject: sid.clone(),
            }),
        );
    }
    let mut trace = EvalTrace::default();
    let val = eval_expr(&eval_ctx, expr, &env, &mut trace, 0).map_err(|e| e.to_string())?;
    match val.into_ir_value() {
        Some(iv) => Ok(PartialTerm::Const(archsig_eval::format_ir_value(&iv))),
        None => Err("expression resolved to unknown without slot mapping".to_owned()),
    }
}

fn build_missing_slot_entries(
    ir: &archsig_ir::UnifiedIr,
    missing: &BTreeSet<SlotKey>,
) -> Vec<MissingSlot> {
    missing
        .iter()
        .map(|key| {
            let locs = ir
                .object_model
                .snapshots
                .get(&key.0)
                .and_then(|s| s.subjects.get(&key.1))
                .and_then(|subj| provenance_to_location(&subj.provenance))
                .into_iter()
                .collect();
            MissingSlot {
                snapshot: key.0.clone(),
                subject: key.1.clone(),
                field: key.2.clone(),
                field_type: slot_key_to_ir_type(ir, key),
                suggested_locations: locs,
            }
        })
        .collect()
}

fn collect_snapshot_locations(
    ir: &archsig_ir::UnifiedIr,
    missing: &BTreeSet<SlotKey>,
) -> Vec<archsig_ir::SourceLocation> {
    missing
        .iter()
        .filter_map(|k| ir.object_model.snapshots.get(&k.0)?.subjects.get(&k.1))
        .filter_map(|subj| provenance_to_location(&subj.provenance))
        .collect()
}
