//! `verify` パス 4：`open_repair`（`--closed-scope --expose P1,P2,... --change C`：2 セル複体・双対汎関数 $\lambda$）。

use crate::poly_lower::{
    PolyLowerEnv, collect_poly_state_vars, detect_coeff_domain, formula_to_poly_equations,
    poly_to_affine_row, scalar_from_typed_ir_value,
};
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, build_shigure_provenance, eval_err_to_ir,
    finalize_compute_outcome, finalize_interrupted, map_silence_reason, run_shigure_guarded,
    shigure_checks_to_ir, shigure_json_to_wire,
};
use crate::verify::VerifyRequest;
use archsig_common::control::Checkpoint;
use archsig_eval::{
    EvalCtx, EvalError, EvalTrace, EvalVal, SlotKey, eval_expr, slot_key_to_ir_type,
};
use archsig_ir::model::IrExpose;
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    ApplicabilityCheck, BackendKind, EvidenceDoc, ExprClass, FieldState, Finding, FindingKind,
    IrChange, IrError, IrInvariant, IrResult, IrValue, MissingSlot, NextAction, ProofScopeKind,
    ResponseEnvelope, Severity, UndeterminedCode, UnifiedIr, Verdict, WireJson,
    provenance_to_location,
};
use archsig_lang::ast::law::InvariantRole;
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::ir::open_repair::{
    ClosedImpossibilitySpec, OpenRepairEdgeRole, OpenRepairEdgeSpec, OpenRepairFaceSpec,
    OpenRepairTaskSpec, validate_open_repair_task,
};
use archsig_shigure::ir::provenance::MathClause;
use archsig_shigure::ir::result::Verdict as ShVerdict;
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use archsig_shigure::solve_open_repair_task;
use std::collections::{BTreeMap, BTreeSet};

enum ComplexBuildOutcome {
    Ready(ClosedImpossibilitySpec),
    Unobserved(BTreeSet<SlotKey>),
    Inapplicable(String),
    Interrupted(archsig_common::control::Signal, String),
}

pub fn run_verify_open_repair(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    canonical_args: &str,
    cache_key: Option<&CommandCacheKey>,
    req: &VerifyRequest,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    if req.exposes.is_empty() {
        return Err(IrError::usage(
            "missing_flag",
            "`--closed-scope` requires one or more `--expose <ExposeDecl>`",
        ));
    }
    let change_name = req.change.as_deref().ok_or_else(|| {
        IrError::usage(
            "missing_flag",
            "`--closed-scope` requires `--change <ChangeDecl>`",
        )
    })?;
    let ch = resolve_change(ctx.ir, change_name)?;

    // `exposed_fields` には確定公開の `reads_fields` のみを入れ、`optional_reads` は絶対に含めない。
    let mut exposes = Vec::with_capacity(req.exposes.len());
    let mut exposed_fields = BTreeSet::new();
    for en in &req.exposes {
        let ex = resolve_expose(ctx.ir, en)?;
        exposed_fields.extend(ex.reads_fields.iter().cloned());
        exposes.push(ex);
    }

    let invs = collect_target_invs(ctx.ir, &req.targets)?;

    // 非線形・線形不等式（RationalHalfspace）・未公開サポートフィールド（境界漏れ）は ApplicabilityConditionNotMet で拒否
    if let Some(reason) = check_open_repair_applicability(&invs, &exposed_fields) {
        return finalize_inapplicable(ctx, snap_id, canonical_args, cache_key, ch, reason);
    }

    let domain = match infer_open_repair_domain(&exposes, ch, &invs, ctx.ir) {
        Ok(d) => d,
        Err(reason) => {
            return finalize_inapplicable(ctx, snap_id, canonical_args, cache_key, ch, reason);
        }
    };

    let ci = match build_closed_complex(ctx, snap_id, ch, &invs, &domain)? {
        ComplexBuildOutcome::Ready(ci) => ci,
        ComplexBuildOutcome::Inapplicable(reason) => {
            return finalize_inapplicable(ctx, snap_id, canonical_args, cache_key, ch, reason);
        }
        ComplexBuildOutcome::Unobserved(missing_slots) => {
            return finalize_unobserved(
                ctx,
                snap_id,
                canonical_args,
                cache_key,
                ch,
                &missing_slots,
            );
        }
        ComplexBuildOutcome::Interrupted(signal, detail) => {
            return finalize_interrupted(
                ctx,
                "verify",
                canonical_args,
                signal,
                detail,
                vec![BackendKind::OpenRepair],
                WireJson::obj([("change", WireJson::Str(ch.qname.clone()))]),
            );
        }
    };

    let empty_faces = ci.faces.is_empty();
    let spec = OpenRepairTaskSpec {
        name: format!("closed_scope:{}", ch.qname),
        coeff_domain: domain,
        provenance: build_shigure_provenance(ctx.ir, vec![MathClause::AatCh11Thm11Dot24]),
        closed_impossibility: Some(ci),
        internal_replace: None,
        unobserved_slots: Vec::new(),
    };
    let checked = validate_open_repair_task(spec)
        .map_err(|e| IrError::invalid("open_repair_validation", format!("{e:?}")))?;
    let sh_out = match run_shigure_guarded(ctx.ir, ctx.control, || solve_open_repair_task(&checked))
    {
        Ok(o) => o,
        Err(EvalError::Interrupted { signal, detail }) => {
            return finalize_interrupted(
                ctx,
                "verify",
                canonical_args,
                signal,
                detail,
                vec![BackendKind::OpenRepair],
                WireJson::obj([("change", WireJson::Str(ch.qname.clone()))]),
            );
        }
        Err(e) => return Err(eval_err_to_ir(e)),
    };

    let checks = shigure_checks_to_ir(&sh_out.applicability);
    let mut certs = BTreeMap::new();
    let mut reeval_ok = true;
    let mut reeval_doc = WireJson::obj([("checked", WireJson::Bool(true))]);
    if let Some(or_detail) = &sh_out.open_repair {
        if let Some(ci_res) = &or_detail.closed_impossibility {
            reeval_ok = ci_res.reevaluation.matched;
            reeval_doc = shigure_json_to_wire(&ci_res.reevaluation.to_json());
        }
        certs.insert(
            "open_repair".to_owned(),
            shigure_json_to_wire(&or_detail.to_json()),
        );
    }

    match &sh_out.verdict {
        ShVerdict::Refuted => finalize_compute_outcome(
            ctx,
            cache_key,
            ComputeOutcomeArgs {
                command: "verify",
                canonical_args,
                verdict: Verdict::Refuted,
                interrupt_kind: None,
                summary: format!(
                    "closed-scope repair under `{}` and expose [{}] is provably impossible (dual functional exists)",
                    ch.qname,
                    req.exposes.join(", ")
                ),
                findings: vec![Finding {
                    id: "f_open_imposs".to_owned(),
                    kind: FindingKind::Obstruction,
                    severity: Severity::Blocking,
                    code: "closed_scope_repair_impossible".to_owned(),
                    title: "閉部分観測下の修復不能を双対汎関数で証明".to_owned(),
                    detail: certs
                        .get("open_repair")
                        .cloned()
                        .unwrap_or_else(|| WireJson::Obj(BTreeMap::new())),
                    locations: Vec::new(),
                }],
                candidates: Vec::new(),
                missing_slots: Vec::new(),
                next_actions: Vec::new(),
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                backends_used: vec![BackendKind::OpenRepair],
                applicability_satisfied: true,
                bounded: false,
                vacuously_true_empty_fiber: empty_faces,
                reevaluation_verified: reeval_ok,
                caveat: "dual functional lambda satisfies lambda d^1 = 0 and lambda(delta) != 0"
                    .to_owned(),
                applicability_checks: checks,
                certificates: certs,
                reevaluation_doc: reeval_doc,
                inputs_doc: WireJson::obj([("change", WireJson::Str(ch.qname.clone()))]),
            },
        ),
        ShVerdict::Established => finalize_compute_outcome(
            ctx,
            cache_key,
            ComputeOutcomeArgs {
                command: "verify",
                canonical_args,
                verdict: Verdict::Established,
                interrupt_kind: None,
                summary: format!(
                    "closed-scope repair admissible under `{}` and expose [{}]",
                    ch.qname,
                    req.exposes.join(", ")
                ),
                findings: Vec::new(),
                candidates: Vec::new(),
                missing_slots: Vec::new(),
                next_actions: Vec::new(),
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                backends_used: vec![BackendKind::OpenRepair],
                applicability_satisfied: true,
                bounded: false,
                vacuously_true_empty_fiber: empty_faces,
                reevaluation_verified: reeval_ok,
                caveat: "defect vanishes or coboundary repair exists inside allowed scope"
                    .to_owned(),
                applicability_checks: checks,
                certificates: certs,
                reevaluation_doc: reeval_doc,
                inputs_doc: WireJson::obj([("change", WireJson::Str(ch.qname.clone()))]),
            },
        ),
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
                        id: "f_open_undet".to_owned(),
                        kind: FindingKind::UndeterminedReason,
                        severity: Severity::Blocking,
                        code: code.as_str().to_owned(),
                        title: detail,
                        detail: shigure_json_to_wire(&reason.to_json()),
                        locations: Vec::new(),
                    }],
                    candidates: Vec::new(),
                    missing_slots: Vec::new(),
                    next_actions: acts,
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    backends_used: vec![BackendKind::OpenRepair],
                    applicability_satisfied: false,
                    bounded: false,
                    vacuously_true_empty_fiber: false,
                    reevaluation_verified: false,
                    caveat: "open_repair applicability condition failed".to_owned(),
                    applicability_checks: checks,
                    certificates: certs,
                    reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(false))]),
                    inputs_doc: WireJson::obj([("change", WireJson::Str(ch.qname.clone()))]),
                },
            )
        }
    }
}

fn check_open_repair_applicability(
    invs: &[&IrInvariant],
    exposed_fields: &BTreeSet<(String, String)>,
) -> Option<String> {
    for inv in invs {
        if matches!(
            inv.expr_class,
            ExprClass::Polynomial | ExprClass::General | ExprClass::RationalHalfspace
        ) {
            return Some(format!(
                "invariant `{}` has class `{}` (nonlinear, inequality, or general out of linear closed-scope equality complex)",
                inv.qname,
                inv.expr_class.label()
            ));
        }
        if inv.entity_params.len() > 1 || !inv.scalar_params.is_empty() {
            return Some(format!(
                "invariant `{}` has multiple entity or scalar parameters unsupported in closed-scope complex",
                inv.qname
            ));
        }
        for tf in &inv.support_fields {
            if !exposed_fields.contains(tf) {
                return Some(format!(
                    "support field `{}.{}` in `{}` leaks outside declared `expose.reads` closed cover",
                    tf.0, tf.1, inv.qname
                ));
            }
        }
    }
    None
}

fn finalize_inapplicable(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    canonical_args: &str,
    cache_key: Option<&CommandCacheKey>,
    ch: &IrChange,
    reason: String,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    finalize_compute_outcome(
        ctx,
        cache_key,
        ComputeOutcomeArgs {
            command: "verify",
            canonical_args,
            verdict: Verdict::Undetermined,
            interrupt_kind: None,
            summary: reason.clone(),
            findings: vec![Finding {
                id: "f_open_app".to_owned(),
                kind: FindingKind::UndeterminedReason,
                severity: Severity::Blocking,
                code: UndeterminedCode::ApplicabilityConditionNotMet
                    .as_str()
                    .to_owned(),
                title: reason.clone(),
                detail: WireJson::obj([("reason", WireJson::Str(reason))]),
                locations: Vec::new(),
            }],
            candidates: Vec::new(),
            missing_slots: Vec::new(),
            next_actions: Vec::new(),
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used: vec![BackendKind::OpenRepair],
            applicability_satisfied: false,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: false,
            caveat: "closed-scope 2-cell complex requires linear / affine closed cover equalities"
                .to_owned(),
            applicability_checks: vec![ApplicabilityCheck {
                name: "linear_closed_cover_boundary".to_owned(),
                passed: false,
                detail: "nonlinear, inequality, or external boundary leak".to_owned(),
            }],
            certificates: BTreeMap::new(),
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(false))]),
            inputs_doc: WireJson::obj([
                ("snapshot", WireJson::Str(snap_id.to_owned())),
                ("change", WireJson::Str(ch.qname.clone())),
            ]),
        },
    )
}

fn finalize_unobserved(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    canonical_args: &str,
    cache_key: Option<&CommandCacheKey>,
    ch: &IrChange,
    missing_slots: &BTreeSet<SlotKey>,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let entries: Vec<MissingSlot> = missing_slots
        .iter()
        .map(|k| MissingSlot {
            snapshot: k.0.clone(),
            subject: k.1.clone(),
            field: k.2.clone(),
            field_type: slot_key_to_ir_type(ctx.ir, k),
            suggested_locations: ctx
                .ir
                .object_model
                .snapshots
                .get(&k.0)
                .and_then(|s| s.subjects.get(&k.1))
                .and_then(|subj| provenance_to_location(&subj.provenance))
                .into_iter()
                .collect(),
        })
        .collect();
    let locs = entries
        .iter()
        .flat_map(|m| m.suggested_locations.clone())
        .collect();
    let slot_names: Vec<String> = entries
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
            summary: format!("unobserved slot(s) prevent defect computation on `{snap_id}`"),
            findings: vec![Finding {
                id: "f_open_unobserved".to_owned(),
                kind: FindingKind::UndeterminedReason,
                severity: Severity::Blocking,
                code: UndeterminedCode::UnobservedDependency.as_str().to_owned(),
                title: "閉部分観測下の欠陥評価に未観測スロットが存在します".to_owned(),
                detail: WireJson::obj([(
                    "slots",
                    WireJson::Arr(slot_names.into_iter().map(WireJson::Str).collect()),
                )]),
                locations: locs,
            }],
            candidates: Vec::new(),
            missing_slots: entries,
            next_actions: vec![NextAction::RunCommand {
                command: format!("archsig plan-obs --snapshot {snap_id}"),
                reason: "observe missing slots before closed-scope repair analysis".to_owned(),
            }],
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used: vec![BackendKind::OpenRepair],
            applicability_satisfied: true,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: false,
            caveat: "closed-scope complex defect requires observed values on active subjects"
                .to_owned(),
            applicability_checks: Vec::new(),
            certificates: BTreeMap::new(),
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(false))]),
            inputs_doc: WireJson::obj([
                ("snapshot", WireJson::Str(snap_id.to_owned())),
                ("change", WireJson::Str(ch.qname.clone())),
            ]),
        },
    )
}

fn build_closed_complex(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    ch: &IrChange,
    invs: &[&IrInvariant],
    domain: &CoeffDomain,
) -> IrResult<ComplexBuildOutcome> {
    let snap = &ctx.ir.object_model.snapshots[snap_id];
    let v_root = "__closed_root".to_owned();
    let v_ext = "__external_boundary".to_owned();
    let mut vertices = vec![v_root.clone(), v_ext.clone()];
    let fixed_vertices = vec![v_root.clone(), v_ext.clone()];
    let mut edges = vec![OpenRepairEdgeSpec {
        name: "e_ext".to_owned(),
        src: v_root.clone(),
        dst: v_ext.clone(),
        role: OpenRepairEdgeRole::Fixed,
        allowed_local: Some(false),
        allowed_ambient: Some(false),
        transport: None,
    }];
    let allow_fields: BTreeSet<(String, String)> =
        ch.allows.iter().map(|a| a.type_field.clone()).collect();
    let mut faces = Vec::new();
    let mut face_counter = 0usize;

    for inv in invs {
        let subjects: Vec<Option<(&str, &str, &archsig_ir::IrSubject)>> =
            if let Some((pn, pt)) = inv.entity_params.first() {
                let Some(tq) = type_qname(pt) else {
                    return Ok(ComplexBuildOutcome::Inapplicable(format!(
                        "invariant `{}` has non-entity parameter",
                        inv.qname
                    )));
                };
                snap.subjects
                    .iter()
                    .filter(|(_, s)| s.type_qname == tq)
                    .map(|(sid, s)| Some((pn.as_str(), sid.as_str(), s)))
                    .collect()
            } else {
                vec![None]
            };
        if subjects.len() > ctx.ir.limits.max_enum_points {
            return Ok(ComplexBuildOutcome::Inapplicable(format!(
                "subject count {} exceeds max_enum_points={}",
                subjects.len(),
                ctx.ir.limits.max_enum_points
            )));
        }

        // 式中の各等式ごとに実参照する `(TypeQname, field)` を抽出（無関係な allow を混ぜないため）
        let eq_field_deps = match symbolic_equation_field_deps(ctx, inv, domain) {
            Ok(deps) => deps,
            Err(reason) => return Ok(ComplexBuildOutcome::Inapplicable(reason)),
        };

        for subj_opt in subjects {
            if let Err(sig) = ctx.control.checkpoint(Checkpoint::FiniteIteration) {
                return Ok(ComplexBuildOutcome::Interrupted(
                    sig,
                    format!("open_repair interrupted at `{}`", inv.qname),
                ));
            }

            if let Some((pn, sid, _)) = subj_opt
                && let Some(w) = &inv.raw_ast.when_expr
            {
                let ectx = EvalCtx {
                    ir: ctx.ir,
                    snapshot_id: snap_id,
                    overlay: None,
                    post_overlay: None,
                    module_name: &inv.module,
                    using_schemas: &snap.using_schemas,
                    control: Some(ctx.control),
                };
                let mut env_eval = BTreeMap::new();
                env_eval.insert(
                    pn.to_owned(),
                    EvalVal::Known(IrValue::SubjectRef {
                        snapshot: snap_id.to_owned(),
                        subject: sid.to_owned(),
                    }),
                );
                let mut trace = EvalTrace::default();
                let when_res = match eval_expr(&ectx, w, &env_eval, &mut trace, 0) {
                    Ok(v) => v,
                    Err(EvalError::Interrupted { signal, detail }) => {
                        return Ok(ComplexBuildOutcome::Interrupted(signal, detail));
                    }
                    Err(e) => return Err(eval_err_to_ir(e)),
                };
                match when_res {
                    EvalVal::Known(IrValue::Bool(false)) => continue,
                    EvalVal::Unknown { missing_slots } => {
                        return Ok(ComplexBuildOutcome::Unobserved(missing_slots));
                    }
                    _ => {}
                }
            }

            let defects = match eval_all_equation_defects(ctx, snap_id, snap, inv, subj_opt, domain)
            {
                Ok(ds) => ds,
                Err(DefectErr::Unobserved(ms)) => return Ok(ComplexBuildOutcome::Unobserved(ms)),
                Err(DefectErr::Inapplicable(reason)) => {
                    return Ok(ComplexBuildOutcome::Inapplicable(reason));
                }
            };

            for (eq_idx, (defect, deps)) in
                defects.into_iter().zip(eq_field_deps.iter()).enumerate()
            {
                face_counter += 1;
                let mut lhs_path = Vec::new();
                if deps.is_empty() {
                    let ename = format!("e_c_{face_counter}");
                    edges.push(OpenRepairEdgeSpec {
                        name: ename.clone(),
                        src: v_root.clone(),
                        dst: v_ext.clone(),
                        role: OpenRepairEdgeRole::Fixed,
                        allowed_local: Some(false),
                        allowed_ambient: Some(false),
                        transport: None,
                    });
                    lhs_path.push(ename);
                } else {
                    let dep_vec: Vec<&(String, String)> = deps.iter().collect();
                    let mut cur_src = v_root.clone();
                    for (step_idx, tf) in dep_vec.iter().enumerate() {
                        let is_last = step_idx + 1 == dep_vec.len();
                        let dst = if is_last {
                            v_ext.clone()
                        } else {
                            let mid = format!("__v_{face_counter}_{step_idx}");
                            vertices.push(mid.clone());
                            mid
                        };
                        let allowed = allow_fields.contains(*tf) && !ch.fixed_fields.contains(*tf);
                        let role = if allowed {
                            OpenRepairEdgeRole::AlwaysAllowed
                        } else {
                            OpenRepairEdgeRole::Fixed
                        };
                        let ename = format!("e_f_{face_counter}_{step_idx}");
                        edges.push(OpenRepairEdgeSpec {
                            name: ename.clone(),
                            src: cur_src,
                            dst: dst.clone(),
                            role,
                            allowed_local: Some(allowed),
                            allowed_ambient: Some(allowed),
                            transport: None,
                        });
                        lhs_path.push(ename);
                        cur_src = dst;
                    }
                }

                let subj_label = subj_opt.map(|(_, sid, _)| sid).unwrap_or("ground");
                faces.push(OpenRepairFaceSpec {
                    name: format!("face_{face_counter}_{}_{}_{eq_idx}", inv.name, subj_label),
                    lhs_path,
                    rhs_path: vec!["e_ext".to_owned()],
                    fixed: false,
                    defect: vec![defect],
                });
            }
        }
    }

    Ok(ComplexBuildOutcome::Ready(ClosedImpossibilitySpec {
        kernel_dim: 1,
        vertices,
        fixed_vertices,
        permission_inclusion: true,
        edges,
        faces,
        ambient_extension: None,
    }))
}

fn symbolic_equation_field_deps(
    ctx: &CompileCtx<'_>,
    inv: &IrInvariant,
    domain: &CoeffDomain,
) -> Result<Vec<BTreeSet<(String, String)>>, String> {
    let mut field_vars = BTreeMap::new();
    let mut state_to_tf = BTreeMap::new();
    if let Some((pn, pt)) = inv.entity_params.first()
        && let Some(tq) = type_qname(pt)
        && let Some(ent) = ctx.ir.object_model.entities.get(tq)
    {
        for f in &ent.fields {
            let var_name = format!("{tq}::{}", f.name);
            state_to_tf.insert(var_name.clone(), (tq.to_owned(), f.name.clone()));
            field_vars.insert((pn.clone(), f.name.clone()), PolyExpr::state(var_name));
        }
    }
    let sym_env = PolyLowerEnv {
        ir: ctx.ir,
        snapshot_id: None,
        module_name: &inv.module,
        domain: domain.clone(),
        var_polys: BTreeMap::new(),
        entity_params: inv.entity_params.iter().map(|(n, _)| n.clone()).collect(),
        field_vars,
        arg_vars: BTreeMap::new(),
    };
    let polys = formula_to_poly_equations(&inv.raw_ast.body, &sym_env).map_err(|e| e.message())?;
    let mut out = Vec::with_capacity(polys.len());
    for p in &polys {
        let mut used = BTreeSet::new();
        collect_poly_state_vars(p, &mut used);
        let mut tfs = BTreeSet::new();
        for uv in used {
            if let Some(tf) = state_to_tf.get(&uv) {
                tfs.insert(tf.clone());
            }
        }
        out.push(tfs);
    }
    Ok(out)
}

enum DefectErr {
    Unobserved(BTreeSet<SlotKey>),
    Inapplicable(String),
}

fn eval_all_equation_defects(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    _snap: &archsig_ir::IrSnapshot,
    inv: &IrInvariant,
    subj_opt: Option<(&str, &str, &archsig_ir::IrSubject)>,
    domain: &CoeffDomain,
) -> Result<Vec<ScalarLit>, DefectErr> {
    let mut field_vars = BTreeMap::new();
    if let Some((pn, sid, subj)) = subj_opt {
        for (fname, fstate) in &subj.fields {
            match fstate {
                FieldState::Known { value, ty, .. } => {
                    if *value == IrValue::Missing {
                        field_vars.insert(
                            (pn.to_owned(), fname.clone()),
                            PolyExpr::unobserved(format!("{sid}.{fname}"), None),
                        );
                        continue;
                    }
                    if let Some(lit) = scalar_from_typed_ir_value(value, ty, domain) {
                        field_vars.insert((pn.to_owned(), fname.clone()), PolyExpr::constant(lit));
                    }
                }
                FieldState::Missing { .. } => {
                    field_vars.insert(
                        (pn.to_owned(), fname.clone()),
                        PolyExpr::unobserved(format!("{sid}.{fname}"), None),
                    );
                }
            }
        }
    }
    let p_env = PolyLowerEnv {
        ir: ctx.ir,
        snapshot_id: Some(snap_id),
        module_name: &inv.module,
        domain: domain.clone(),
        var_polys: BTreeMap::new(),
        entity_params: inv.entity_params.iter().map(|(n, _)| n.clone()).collect(),
        field_vars,
        arg_vars: BTreeMap::new(),
    };
    let eqs = formula_to_poly_equations(&inv.raw_ast.body, &p_env).map_err(|e| match e {
        crate::poly_lower::PolyLowerError::Unobserved(slots) => {
            let parsed: BTreeSet<SlotKey> = slots
                .into_iter()
                .filter_map(|s| {
                    let (sub, f) = s.split_once('.')?;
                    Some((snap_id.to_owned(), sub.to_owned(), f.to_owned()))
                })
                .collect();
            DefectErr::Unobserved(parsed)
        }
        other => DefectErr::Inapplicable(other.message()),
    })?;
    let mut out = Vec::with_capacity(eqs.len());
    for eq in &eqs {
        let (_empty_row, rhs) = poly_to_affine_row(eq, &[], domain)
            .map_err(|e| DefectErr::Inapplicable(e.message()))?;
        out.push(rhs);
    }
    Ok(out)
}

fn infer_open_repair_domain(
    exposes: &[&IrExpose],
    ch: &IrChange,
    invs: &[&IrInvariant],
    ir: &UnifiedIr,
) -> Result<CoeffDomain, String> {
    let mut exprs = Vec::new();
    let mut params = ch.params.clone();
    for ex in exposes {
        params.extend(ex.params.iter().cloned());
    }
    for inv in invs {
        params.extend(inv.entity_params.iter().cloned());
        params.extend(inv.scalar_params.iter().cloned());
        exprs.push(&inv.raw_ast.body);
    }
    detect_coeff_domain(&exprs, &params, ir, &ch.module).map_err(|e| e.message())
}

fn type_qname(ty: &ResolvedType) -> Option<&str> {
    match ty {
        ResolvedType::Entity(q)
        | ResolvedType::Ref(q)
        | ResolvedType::Owned { target: q, .. }
        | ResolvedType::Arrow(q) => Some(q.as_str()),
        _ => None,
    }
}

fn resolve_expose<'a>(ir: &'a UnifiedIr, name: &str) -> IrResult<&'a IrExpose> {
    if let Some(ex) = ir.visibility_cover.exposes.get(name) {
        return Ok(ex);
    }
    let matches: Vec<&IrExpose> = ir
        .visibility_cover
        .exposes
        .values()
        .filter(|e| e.name == name)
        .collect();
    match matches.len() {
        1 => Ok(matches[0]),
        0 => Err(IrError::usage(
            "unknown_target",
            format!("unknown expose `{name}`"),
        )),
        _ => Err(IrError::usage(
            "ambiguous_target",
            format!("ambiguous expose `{name}`"),
        )),
    }
}

fn resolve_change<'a>(ir: &'a UnifiedIr, name: &str) -> IrResult<&'a IrChange> {
    if let Some(ch) = ir.change_model.changes.get(name) {
        return Ok(ch);
    }
    let matches: Vec<&IrChange> = ir
        .change_model
        .changes
        .values()
        .filter(|c| c.name == name)
        .collect();
    match matches.len() {
        1 => Ok(matches[0]),
        0 => Err(IrError::usage(
            "unknown_target",
            format!("unknown change `{name}`"),
        )),
        _ => Err(IrError::usage(
            "ambiguous_target",
            format!("ambiguous change `{name}`"),
        )),
    }
}

fn collect_target_invs<'a>(
    ir: &'a UnifiedIr,
    targets: &[String],
) -> IrResult<Vec<&'a IrInvariant>> {
    let mut out = Vec::new();
    for inv in ir.constraint_system.invariants.values() {
        if targets.is_empty() {
            if inv.role == InvariantRole::Required {
                out.push(inv);
            }
        } else if targets.iter().any(|t| t == &inv.qname || t == &inv.name) {
            out.push(inv);
        }
    }
    if out.is_empty() {
        return Err(IrError::usage(
            "unknown_target",
            "no invariant found for `--closed-scope`",
        ));
    }
    Ok(out)
}
