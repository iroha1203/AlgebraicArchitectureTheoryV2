//! `verify` パス 4：`open_repair`（`--closed-scope --expose P1,P2,... --change C`：2 セル複体・双対汎関数 $\lambda$）。

use crate::poly_lower::{PolyLowerEnv, detect_coeff_domain, formula_to_poly_equations};
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, build_shigure_provenance, eval_err_to_ir,
    finalize_compute_outcome, finalize_interrupted, map_silence_reason, run_shigure_guarded,
    shigure_checks_to_ir, shigure_json_to_wire,
};
use crate::verify::VerifyRequest;
use archsig_eval::{EvalCtx, EvalError, EvalTrace, EvalVal, eval_expr};
use archsig_ir::model::IrExpose;
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    BackendKind, EvidenceDoc, ExprClass, FieldState, Finding, FindingKind, IrChange, IrError,
    IrInvariant, IrResult, IrValue, ProofScopeKind, ResponseEnvelope, Severity, UndeterminedCode,
    UnifiedIr, Verdict, WireJson,
};
use archsig_lang::ast::law::InvariantRole;
use archsig_shigure::ir::open_repair::{
    ClosedImpossibilitySpec, OpenRepairEdgeRole, OpenRepairEdgeSpec, OpenRepairFaceSpec,
    OpenRepairTaskSpec, validate_open_repair_task,
};
use archsig_shigure::ir::provenance::MathClause;
use archsig_shigure::ir::result::Verdict as ShVerdict;
use archsig_shigure::ir::term::{CoeffDomain, ScalarLit};
use archsig_shigure::solve_open_repair_task;
use num_bigint::BigInt;
use std::collections::{BTreeMap, BTreeSet};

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

    let mut exposes = Vec::with_capacity(req.exposes.len());
    let mut exposed_fields = BTreeSet::new();
    for en in &req.exposes {
        let ex = resolve_expose(ctx.ir, en)?;
        exposed_fields.extend(ex.reads_fields.iter().cloned());
        for opt in &ex.optional_reads {
            exposed_fields.extend(opt.fields.iter().cloned());
        }
        exposes.push(ex);
    }

    let invs = collect_target_invs(ctx.ir, &req.targets)?;
    let domain = infer_open_repair_domain(&exposes, ch, &invs, ctx.ir)?;

    // 非線形チェック（線形 / アフィン以外、または境界漏れは applicability_condition_not_met）
    let mut leak_or_nonlin_reason: Option<String> = None;
    for inv in &invs {
        if matches!(inv.expr_class, ExprClass::Polynomial | ExprClass::General) {
            leak_or_nonlin_reason = Some(format!(
                "invariant `{}` has class `{}` (nonlinear/general out of linear closed-scope complex)",
                inv.qname,
                inv.expr_class.label()
            ));
            break;
        }
        for tf in &inv.support_fields {
            if !exposed_fields.contains(tf) && ch.fixed_fields.contains(tf) {
                leak_or_nonlin_reason = Some(format!(
                    "fixed boundary field `{}.{}` in `{}` escapes declared closed cover",
                    tf.0, tf.1, inv.qname
                ));
                break;
            }
        }
    }
    if let Some(reason) = leak_or_nonlin_reason {
        return finalize_compute_outcome(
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
                reevaluation_verified: true,
                caveat: "closed-scope 2-cell complex requires linear / affine closed cover"
                    .to_owned(),
                applicability_checks: vec![archsig_ir::ApplicabilityCheck {
                    name: "linear_closed_cover_boundary".to_owned(),
                    passed: false,
                    detail: "nonlinear or boundary leak".to_owned(),
                }],
                certificates: BTreeMap::new(),
                reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
                inputs_doc: WireJson::obj([
                    ("snapshot", WireJson::Str(snap_id.to_owned())),
                    ("change", WireJson::Str(ch.qname.clone())),
                ]),
            },
        );
    }

    let ci = build_closed_complex(ctx, snap_id, &exposes, ch, &invs, &domain)?;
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
        if let Some(ci) = &or_detail.closed_impossibility {
            reeval_ok = ci.reevaluation.matched;
            reeval_doc = shigure_json_to_wire(&ci.reevaluation.to_json());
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
                vacuously_true_empty_fiber: false,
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
                vacuously_true_empty_fiber: false,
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
                    reevaluation_verified: true,
                    caveat: "open_repair applicability condition failed".to_owned(),
                    applicability_checks: checks,
                    certificates: certs,
                    reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
                    inputs_doc: WireJson::obj([("change", WireJson::Str(ch.qname.clone()))]),
                },
            )
        }
    }
}

fn build_closed_complex(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    exposes: &[&IrExpose],
    ch: &IrChange,
    invs: &[&IrInvariant],
    domain: &CoeffDomain,
) -> IrResult<ClosedImpossibilitySpec> {
    let mut vertices: Vec<String> = exposes.iter().map(|e| e.qname.clone()).collect();
    let ext_vertex = "__external_boundary".to_owned();
    vertices.push(ext_vertex.clone());

    let fixed_vertices = vec![ext_vertex.clone()];
    let mut edges = Vec::new();
    let allow_fields: BTreeSet<(String, String)> =
        ch.allows.iter().map(|a| a.type_field.clone()).collect();

    for (idx, ex) in exposes.iter().enumerate() {
        let next_v = if idx + 1 < exposes.len() {
            exposes[idx + 1].qname.clone()
        } else {
            ext_vertex.clone()
        };
        // 境界変数（exposed read フィールド）に対応する 1-セル辺を構成
        let has_allowed = ex
            .reads_fields
            .iter()
            .any(|tf| allow_fields.contains(tf) && !ch.fixed_fields.contains(tf));
        let role = if has_allowed {
            OpenRepairEdgeRole::AlwaysAllowed
        } else {
            OpenRepairEdgeRole::Fixed
        };
        edges.push(OpenRepairEdgeSpec {
            name: format!("e_{idx}"),
            src: ex.qname.clone(),
            dst: next_v,
            role,
            allowed_local: Some(has_allowed),
            allowed_ambient: Some(has_allowed),
            transport: None,
        });
    }

    // 外部境界への直結辺（同じ始点 exposes[0] -> ext_vertex を共有し 2-セル閉境界を構成）
    edges.push(OpenRepairEdgeSpec {
        name: "e_ext".to_owned(),
        src: exposes[0].qname.clone(),
        dst: ext_vertex,
        role: OpenRepairEdgeRole::Fixed,
        allowed_local: Some(false),
        allowed_ambient: Some(false),
        transport: None,
    });

    let snap = &ctx.ir.object_model.snapshots[snap_id];
    let mut faces = Vec::new();
    let chain_path: Vec<String> = (0..exposes.len()).map(|i| format!("e_{i}")).collect();
    let zero_lit = match domain {
        CoeffDomain::Z => ScalarLit::int(0),
        CoeffDomain::Q => ScalarLit::rat(0, 1).unwrap_or_else(|| ScalarLit::int(0)),
        CoeffDomain::Fp(p) => {
            ScalarLit::fp(BigInt::from(0), p.clone()).unwrap_or_else(|| ScalarLit::int(0))
        }
    };

    for (fi, inv) in invs.iter().enumerate() {
        let defect = eval_invariant_defect(ctx, snap_id, snap, inv, domain)?;
        faces.push(OpenRepairFaceSpec {
            name: format!("face_{fi}_{}", inv.name),
            lhs_path: if chain_path.is_empty() {
                vec!["e_ext".to_owned()]
            } else {
                chain_path.clone()
            },
            rhs_path: vec!["e_ext".to_owned()],
            fixed: false,
            defect: vec![if defect == zero_lit {
                zero_lit.clone()
            } else {
                defect
            }],
        });
    }

    Ok(ClosedImpossibilitySpec {
        kernel_dim: 1,
        vertices,
        fixed_vertices,
        permission_inclusion: true,
        edges,
        faces,
        ambient_extension: None,
    })
}

fn eval_invariant_defect(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    snap: &archsig_ir::IrSnapshot,
    inv: &IrInvariant,
    domain: &CoeffDomain,
) -> IrResult<ScalarLit> {
    let mut env_eval = BTreeMap::new();
    let mut field_vars = BTreeMap::new();
    for (pn, pt) in &inv.entity_params {
        if let Some((sid, subj)) = snap.subjects.iter().find(|(_, s)| match pt {
            archsig_lang::check::schema::ResolvedType::Entity(q)
            | archsig_lang::check::schema::ResolvedType::Ref(q)
            | archsig_lang::check::schema::ResolvedType::Owned { target: q, .. }
            | archsig_lang::check::schema::ResolvedType::Arrow(q) => &s.type_qname == q,
            _ => false,
        }) {
            env_eval.insert(
                pn.clone(),
                EvalVal::Known(IrValue::SubjectRef {
                    snapshot: snap_id.to_owned(),
                    subject: sid.clone(),
                }),
            );
            for (fname, fstate) in &subj.fields {
                if let FieldState::Known { value, .. } = fstate {
                    let poly = match value {
                        IrValue::Int(n) if matches!(domain, CoeffDomain::Z) => {
                            Some(archsig_shigure::ir::term::PolyExpr::int(n.clone()))
                        }
                        IrValue::Int(n) if matches!(domain, CoeffDomain::Q) => {
                            archsig_shigure::ir::term::PolyExpr::rat(n.clone(), 1)
                        }
                        IrValue::Rat(r) if matches!(domain, CoeffDomain::Q) => {
                            archsig_shigure::ir::term::PolyExpr::rat(r.num.clone(), r.den.clone())
                        }
                        IrValue::Fp { value: v, modulus }
                            if *domain == CoeffDomain::Fp(modulus.clone()) =>
                        {
                            ScalarLit::fp(v.clone(), modulus.clone())
                                .map(archsig_shigure::ir::term::PolyExpr::constant)
                        }
                        _ => None,
                    };
                    if let Some(p) = poly {
                        field_vars.insert((pn.clone(), fname.clone()), p);
                    }
                }
            }
        }
    }
    let ectx = EvalCtx {
        ir: ctx.ir,
        snapshot_id: snap_id,
        overlay: None,
        module_name: &inv.module,
        using_schemas: &snap.using_schemas,
        control: Some(ctx.control),
    };
    let mut trace = EvalTrace::default();
    if let Ok(EvalVal::Known(IrValue::Bool(holds))) =
        eval_expr(&ectx, &inv.raw_ast.body, &env_eval, &mut trace, 0)
        && holds
    {
        return Ok(match domain {
            CoeffDomain::Z => ScalarLit::int(0),
            CoeffDomain::Q => ScalarLit::rat(0, 1).unwrap_or_else(|| ScalarLit::int(0)),
            CoeffDomain::Fp(p) => {
                ScalarLit::fp(BigInt::from(0), p.clone()).unwrap_or_else(|| ScalarLit::int(0))
            }
        });
    }
    // 不成立時：最初の等式残差の評価値または非零欠陥 1 を返す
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
    if let Ok(eqs) = formula_to_poly_equations(&inv.raw_ast.body, &p_env)
        && let Some(first) = eqs.first()
        && let Ok(lit) = eval_const_poly(first, domain)
    {
        return Ok(lit);
    }
    Ok(match domain {
        CoeffDomain::Z => ScalarLit::int(1),
        CoeffDomain::Q => ScalarLit::rat(1, 1).unwrap_or_else(|| ScalarLit::int(1)),
        CoeffDomain::Fp(p) => {
            ScalarLit::fp(BigInt::from(1), p.clone()).unwrap_or_else(|| ScalarLit::int(1))
        }
    })
}

fn eval_const_poly(
    poly: &archsig_shigure::ir::term::PolyExpr,
    domain: &CoeffDomain,
) -> Result<ScalarLit, ()> {
    let (_empty_row, rhs) =
        crate::poly_lower::poly_to_affine_row(poly, &[], domain).map_err(|_| ())?;
    Ok(rhs)
}

fn infer_open_repair_domain(
    exposes: &[&IrExpose],
    ch: &IrChange,
    invs: &[&IrInvariant],
    ir: &UnifiedIr,
) -> IrResult<CoeffDomain> {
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
    detect_coeff_domain(&exprs, &params, ir)
        .map_err(|e| IrError::invalid("coeff_domain", e.message()))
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
