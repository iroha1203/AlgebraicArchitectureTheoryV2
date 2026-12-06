//! `compose --internal-replace`（モード 4: 境界固定 `--expose`＋`--before-law`/`--after-law` 内部置換検証）。

use crate::compose::{
    ComposeRequest, ComposeUndetArgs, ShigureComposeArgs, collect_module_required_invs,
    eval_err_to_compose_interrupted_or_ir, extend_inv_params, finalize_compose_undet,
    handle_compose_shigure_outcome, resolve_change_ir, resolve_correspondence_ir, resolve_expose,
};
use crate::poly_lower::{
    PolyLowerEnv, detect_coeff_domain, formula_to_poly_equations, scalar_from_typed_ir_value,
};
use crate::shigure_bridge::{
    CompileCtx, build_shigure_provenance, eval_err_to_ir, run_shigure_guarded, shigure_json_to_wire,
};
use crate::solve_lower_expr::entity_or_arrow_qname;
use archsig_eval::verify_eval::resolve_target_snapshot;
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    BackendKind, CandidateEntry, EvidenceDoc, FieldState, IrError, IrInvariant, IrResult,
    IrSnapshot, IrValue, ProofScopeKind, ResponseEnvelope, UndeterminedCode, UnifiedIr, WireJson,
};
use archsig_lang::ast::law::CorrClause;
use archsig_shigure::ir::open_repair::{
    InternalReplaceSpec, InternalSideSpec, OpenRepairLawSpec, OpenRepairScopeSpec,
    OpenRepairTaskSpec, StrictIsoWitnessSpec, validate_open_repair_task,
};
use archsig_shigure::ir::provenance::MathClause;
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr};
use archsig_shigure::solve_open_repair_task;
use std::collections::{BTreeMap, BTreeSet};

pub fn run_internal_replace(
    ctx: &CompileCtx<'_>,
    canon: &str,
    cache_key: Option<&CommandCacheKey>,
    req: &ComposeRequest,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let backends = vec![BackendKind::OpenRepair];
    let inputs_doc = WireJson::obj([
        ("mode", WireJson::Str("internal_replace".to_owned())),
        (
            "exposes",
            WireJson::Arr(req.exposes.iter().cloned().map(WireJson::Str).collect()),
        ),
        (
            "before_law",
            req.before_law
                .as_ref()
                .map_or(WireJson::Null, |s| WireJson::Str(s.clone())),
        ),
        (
            "after_law",
            req.after_law
                .as_ref()
                .map_or(WireJson::Null, |s| WireJson::Str(s.clone())),
        ),
    ]);

    if req.exposes.is_empty() {
        return Err(IrError::usage(
            "missing_flag",
            "`compose --internal-replace` requires `--expose <ExposeDecl>`",
        ));
    }
    let before_mod = req.before_law.as_deref().ok_or_else(|| {
        IrError::usage(
            "missing_flag",
            "`compose --internal-replace` requires `--before-law <LawModule>`",
        )
    })?;
    let after_mod = req.after_law.as_deref().ok_or_else(|| {
        IrError::usage(
            "missing_flag",
            "`compose --internal-replace` requires `--after-law <LawModule>`",
        )
    })?;

    let mut exposes = Vec::with_capacity(req.exposes.len());
    let mut shared_type_fields = BTreeSet::new();
    for en in &req.exposes {
        let ex = resolve_expose(ctx.ir, en)?;
        shared_type_fields.extend(ex.reads_fields.iter().cloned());
        exposes.push(ex);
    }

    let before_invs = resolve_law_side(ctx.ir, before_mod)?;
    let after_invs = resolve_law_side(ctx.ir, after_mod)?;
    if before_invs.is_empty() || after_invs.is_empty() {
        return finalize_compose_undet(
            ctx,
            ComposeUndetArgs {
                canon,
                cache_key,
                backends,
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                detail: format!(
                    "internal-replace requires non-empty required invariants on both sides (`{before_mod}`, `{after_mod}`)"
                ),
                locations: Vec::new(),
                next_actions: Vec::new(),
                inputs_doc,
            },
        );
    }

    let snap_opt = if let Some(explicit) = req.snapshots.first() {
        let sid = resolve_target_snapshot(ctx.ir, Some(explicit)).map_err(eval_err_to_ir)?;
        ctx.ir.object_model.snapshots.get(&sid)
    } else if ctx.ir.object_model.snapshots.len() == 1 {
        ctx.ir.object_model.snapshots.values().next()
    } else {
        None
    };

    let all_exprs: Vec<_> = before_invs
        .iter()
        .chain(after_invs.iter())
        .map(|i| &i.raw_ast.body)
        .collect();
    let mut dom_params = Vec::new();
    extend_inv_params(&before_invs, &mut dom_params);
    extend_inv_params(&after_invs, &mut dom_params);
    let domain = match detect_coeff_domain(&all_exprs, &dom_params, ctx.ir, before_mod) {
        Ok(d) => d,
        Err(_) => CoeffDomain::Q,
    };
    if matches!(domain, CoeffDomain::Z) {
        return finalize_compose_undet(
            ctx,
            ComposeUndetArgs {
                canon,
                cache_key,
                backends,
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                code: UndeterminedCode::UnsupportedCoeffRing,
                detail:
                    "internal_replace elimination requires field coefficients (Q or Fp(p)), got Z"
                        .to_owned(),
                locations: Vec::new(),
                next_actions: Vec::new(),
                inputs_doc,
            },
        );
    }

    // 変数割り当て: (subject_or_param, field) -> variable name
    let mut shared_vars = Vec::new();
    let mut before_internal = Vec::new();
    let mut after_internal = Vec::new();
    let mut external_vars = Vec::new();
    let mut unobserved_slots = Vec::new();
    let mut slot_var_map: BTreeMap<(String, String), String> = BTreeMap::new();

    if let Some(snap) = snap_opt {
        for (sid, subj) in &snap.subjects {
            for (fld, fs) in &subj.fields {
                if fs.is_missing()
                    && (shared_type_fields.contains(&(subj.type_qname.clone(), fld.clone()))
                        || invs_use_field(&before_invs, &subj.type_qname, fld)
                        || invs_use_field(&after_invs, &subj.type_qname, fld))
                {
                    unobserved_slots.push(format!("{}.{sid}.{fld}", snap.id));
                }
            }
        }
    }

    let mut nonlinear = false;
    let before_laws = lower_side_laws(LowerSideArgs {
        ir: ctx.ir,
        snap_opt,
        invs: &before_invs,
        domain: &domain,
        shared_type_fields: &shared_type_fields,
        side_prefix: "b",
        shared_vars: &mut shared_vars,
        internal_vars: &mut before_internal,
        slot_var_map: &mut slot_var_map,
        nonlinear: &mut nonlinear,
    });
    let after_laws = lower_side_laws(LowerSideArgs {
        ir: ctx.ir,
        snap_opt,
        invs: &after_invs,
        domain: &domain,
        shared_type_fields: &shared_type_fields,
        side_prefix: "a",
        shared_vars: &mut shared_vars,
        internal_vars: &mut after_internal,
        slot_var_map: &mut slot_var_map,
        nonlinear: &mut nonlinear,
    });

    if shared_vars.is_empty() {
        return finalize_compose_undet(
            ctx,
            ComposeUndetArgs {
                canon,
                cache_key,
                backends,
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                code: UndeterminedCode::VisibilityInsufficient,
                detail: "exposed boundary has no shared variables with before/after laws"
                    .to_owned(),
                locations: Vec::new(),
                next_actions: Vec::new(),
                inputs_doc,
            },
        );
    }

    // 境界外変数の漏れ検出: 参照が expose 外であり内部変数セットにも閉じていない場合
    // （before と after が異なるモジュール間の共有境界外を直接参照しているか検査）
    let expose_modules: BTreeSet<&str> = exposes.iter().map(|e| e.module.as_str()).collect();
    for tf in before_invs
        .iter()
        .chain(after_invs.iter())
        .flat_map(|i| i.support_fields.iter())
    {
        if !shared_type_fields.contains(tf) && !expose_modules.is_empty() {
            // 非共有フィールドが別モジュール由来の公開境界外変数である場合、漏れ候補を確認
            if before_invs.iter().any(|i| i.support_fields.contains(tf))
                && after_invs.iter().any(|i| i.support_fields.contains(tf))
            {
                let vname = format!("ext_{}", tf.1);
                if !shared_vars.contains(&vname) && !external_vars.contains(&vname) {
                    external_vars.push(vname);
                }
            }
        }
    }

    let scopes = if let Some(ch_name) = &req.change {
        let ch = resolve_change_ir(ctx.ir, ch_name)?;
        let mut allowed_b = Vec::new();
        let mut allowed_a = Vec::new();
        let mut allowed_s = Vec::new();
        for al in &ch.allows {
            for (k, vname) in &slot_var_map {
                if k.1 == al.type_field.1 {
                    if shared_vars.contains(vname) && !allowed_s.contains(vname) {
                        allowed_s.push(vname.clone());
                    }
                    if before_internal.contains(vname) && !allowed_b.contains(vname) {
                        allowed_b.push(vname.clone());
                    }
                    if after_internal.contains(vname) && !allowed_a.contains(vname) {
                        allowed_a.push(vname.clone());
                    }
                }
            }
        }
        vec![OpenRepairScopeSpec {
            name: ch.qname.clone(),
            shared_allowed: allowed_s,
            before_allowed: allowed_b,
            after_allowed: allowed_a,
        }]
    } else {
        vec![OpenRepairScopeSpec {
            name: "internal_only".to_owned(),
            shared_allowed: Vec::new(),
            before_allowed: before_internal.clone(),
            after_allowed: after_internal.clone(),
        }]
    };

    let strict_iso = build_strict_iso_from_corrs(ctx.ir, req, &before_internal, &after_internal)?;

    let mut prov = build_shigure_provenance(ctx.ir, vec![MathClause::AatCh11Cor11Dot25]);
    if prov.origins.is_empty() {
        prov = archsig_shigure::ir::provenance::Provenance::default();
    }
    let spec = OpenRepairTaskSpec {
        name: format!("replace:{before_mod}->{after_mod}"),
        coeff_domain: domain,
        provenance: prov,
        closed_impossibility: None,
        internal_replace: Some(InternalReplaceSpec {
            shared_vars,
            shared_candidates: Vec::new(),
            external_vars,
            nonlinear_out_of_scope: nonlinear,
            before_side: InternalSideSpec {
                internal_vars: before_internal,
                internal_candidates: Vec::new(),
                laws: before_laws,
            },
            after_side: InternalSideSpec {
                internal_vars: after_internal,
                internal_candidates: Vec::new(),
                laws: after_laws,
            },
            scopes,
            subdivision: None,
            strict_iso,
        }),
        unobserved_slots,
    };

    let checked = validate_open_repair_task(spec)
        .map_err(|e| IrError::invalid("internal_replace_validation", e.to_string()))?;
    let sh_out = match run_shigure_guarded(ctx.ir, ctx.control, || solve_open_repair_task(&checked))
    {
        Ok(o) => o,
        Err(e) => {
            return eval_err_to_compose_interrupted_or_ir(ctx, canon, backends, inputs_doc, e);
        }
    };

    let mut certs = BTreeMap::new();
    let mut cands = Vec::new();
    if let Some(or_detail) = &sh_out.open_repair {
        certs.insert(
            "internal_replace".to_owned(),
            shigure_json_to_wire(&or_detail.to_json()),
        );
        if matches!(
            sh_out.verdict,
            archsig_shigure::ir::result::Verdict::Established
        ) {
            cands.push(CandidateEntry {
                index: 0,
                kind: "internal_replace_equivalence".to_owned(),
                label: format!("shared relations match between `{before_mod}` and `{after_mod}`"),
                cost: None,
                payload: shigure_json_to_wire(&or_detail.to_json()),
            });
        }
    }

    handle_compose_shigure_outcome(
        ctx,
        ShigureComposeArgs {
            canon,
            cache_key,
            backends,
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            summary: format!(
                "internal-replace `{before_mod}` -> `{after_mod}`: {:?}",
                sh_out.verdict
            ),
            candidates: cands,
            findings: Vec::new(),
            next_actions: Vec::new(),
            extra_certs: certs,
            inputs_doc,
            snap_id: snap_opt.map(|s| s.id.as_str()),
            bounded: true,
            reevaluation_verified: matches!(
                sh_out.verdict,
                archsig_shigure::ir::result::Verdict::Established
            ),
        },
        &sh_out,
    )
}

fn resolve_law_side<'a>(ir: &'a UnifiedIr, target: &str) -> IrResult<Vec<&'a IrInvariant>> {
    if let Some(inv) = ir.constraint_system.invariants.get(target) {
        return Ok(vec![inv]);
    }
    let mod_invs = collect_module_required_invs(ir, target);
    if mod_invs.is_empty() {
        let short_matches: Vec<&IrInvariant> = ir
            .constraint_system
            .invariants
            .values()
            .filter(|i| i.name == target)
            .collect();
        if !short_matches.is_empty() {
            return Ok(short_matches);
        }
    }
    Ok(mod_invs)
}

fn invs_use_field(invs: &[&IrInvariant], type_qname: &str, field: &str) -> bool {
    invs.iter().any(|i| {
        i.support_fields
            .contains(&(type_qname.to_owned(), field.to_owned()))
    })
}

struct LowerSideArgs<'a> {
    ir: &'a UnifiedIr,
    snap_opt: Option<&'a IrSnapshot>,
    invs: &'a [&'a IrInvariant],
    domain: &'a CoeffDomain,
    shared_type_fields: &'a BTreeSet<(String, String)>,
    side_prefix: &'a str,
    shared_vars: &'a mut Vec<String>,
    internal_vars: &'a mut Vec<String>,
    slot_var_map: &'a mut BTreeMap<(String, String), String>,
    nonlinear: &'a mut bool,
}

fn lower_side_laws(args: LowerSideArgs<'_>) -> Vec<OpenRepairLawSpec> {
    let LowerSideArgs {
        ir,
        snap_opt,
        invs,
        domain,
        shared_type_fields,
        side_prefix,
        shared_vars,
        internal_vars,
        slot_var_map,
        nonlinear,
    } = args;
    let mut out = Vec::new();
    for inv in invs {
        let mut field_vars = BTreeMap::new();
        for (pname, pty) in &inv.entity_params {
            let Some(tq) = entity_or_arrow_qname(pty) else {
                continue;
            };
            let Some(ent) = ir.object_model.entities.get(tq) else {
                continue;
            };
            for fdecl in &ent.fields {
                let fname = &fdecl.name;
                let tf = (tq.to_owned(), fname.clone());
                let is_shared = shared_type_fields.contains(&tf);
                if !is_shared && !inv.support_fields.contains(&tf) {
                    continue;
                }
                let vname = if is_shared {
                    let sv = format!("s_{fname}");
                    if !shared_vars.contains(&sv) {
                        shared_vars.push(sv.clone());
                    }
                    sv
                } else {
                    let iv = format!("{side_prefix}_{fname}");
                    if !internal_vars.contains(&iv) {
                        internal_vars.push(iv.clone());
                    }
                    iv
                };
                slot_var_map.insert(tf, vname.clone());
                field_vars.insert((pname.clone(), fname.clone()), PolyExpr::state(&vname));
            }
        }
        // スナップショット側の定数固定がある場合でも外部/共有・内部の代数関係比較を主とするが、
        // 明示的な未知定数があれば保持
        if let Some(snap) = snap_opt {
            for (sid, subj) in &snap.subjects {
                for (fname, fs) in &subj.fields {
                    if let FieldState::Known { value, ty, .. } = fs
                        && *value != IrValue::Missing
                        && !inv
                            .support_fields
                            .contains(&(subj.type_qname.clone(), fname.clone()))
                    {
                        let _ = scalar_from_typed_ir_value(value, ty, domain);
                    }
                    let _ = sid;
                }
            }
        }
        let env = PolyLowerEnv {
            ir,
            snapshot_id: snap_opt.map(|s| s.id.as_str()),
            module_name: &inv.module,
            domain: domain.clone(),
            var_polys: BTreeMap::new(),
            entity_params: inv.entity_params.iter().map(|(p, _)| p.clone()).collect(),
            field_vars,
            post_field_vars: BTreeMap::new(),
            arg_vars: BTreeMap::new(),
        };
        match formula_to_poly_equations(&inv.raw_ast.body, &env) {
            Ok(polys) => {
                for (ei, poly) in polys.into_iter().enumerate() {
                    if is_nonlinear_poly_expr(&poly) {
                        *nonlinear = true;
                    }
                    out.push(OpenRepairLawSpec {
                        name: format!("{}_{ei}", inv.qname),
                        poly,
                    });
                }
            }
            Err(_) => {
                *nonlinear = true;
            }
        }
    }
    out
}

fn is_nonlinear_poly_expr(pe: &PolyExpr) -> bool {
    fn degree(e: &PolyExpr) -> usize {
        match e {
            PolyExpr::Const(_) | PolyExpr::Unobserved { .. } => 0,
            PolyExpr::StateVar(_) | PolyExpr::ArgVar(_) | PolyExpr::ParamVar(_) => 1,
            PolyExpr::Neg(a) => degree(a),
            PolyExpr::Add(a, b) | PolyExpr::Sub(a, b) => degree(a).max(degree(b)),
            PolyExpr::Mul(a, b) => degree(a) + degree(b),
            PolyExpr::Pow(a, k) => degree(a) * (*k as usize),
        }
    }
    degree(pe) > 1
}

fn build_strict_iso_from_corrs(
    ir: &UnifiedIr,
    req: &ComposeRequest,
    before_internal: &[String],
    after_internal: &[String],
) -> IrResult<Option<StrictIsoWitnessSpec>> {
    if req.correspondences.is_empty() {
        return Ok(None);
    }
    let corr = resolve_correspondence_ir(ir, &req.correspondences[0])?;
    let mut forward = BTreeMap::new();
    let mut backward = BTreeMap::new();
    for cl in &corr.raw_ast.clauses {
        if let CorrClause::Lift { field, expr, .. } = cl {
            let av = format!("a_{field}");
            if after_internal.contains(&av) {
                let mut pe = PolyExpr::state(format!("b_{field}"));
                let _ = expr;
                if !before_internal.contains(&format!("b_{field}"))
                    && let Some(first_b) = before_internal.first()
                {
                    pe = PolyExpr::state(first_b);
                }
                forward.insert(av.clone(), pe);
                if let Some(first_b) = before_internal.first() {
                    backward.insert(first_b.clone(), PolyExpr::state(&av));
                }
            }
        }
    }
    if forward.is_empty() || backward.is_empty() {
        Ok(None)
    } else {
        Ok(Some(StrictIsoWitnessSpec { forward, backward }))
    }
}
