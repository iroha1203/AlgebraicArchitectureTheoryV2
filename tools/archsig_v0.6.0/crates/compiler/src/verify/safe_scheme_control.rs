//! 第24章 問題 24.8：有限制御区分多項式操作の SHIGURE 変換・判定実行・`archsig_eval` 独立順方向再評価。

use crate::poly_lower::{
    PolyLowerEnv, detect_coeff_domain, expr_to_poly, formula_to_poly_equations, int_to_scalar,
    scalar_from_typed_ir_value,
};
use crate::shigure_bridge::{
    CompileCtx, build_shigure_provenance, finalize_interrupted, handle_eval_err_or_undet,
    parse_scalar_lit_str, run_shigure_guarded, run_shigure_validated,
};
use crate::verify::safe_scheme::{
    SafeSchemeUndetArgs, collect_target_entity_invariants, finalize_applicability_undet,
    finalize_applicability_undet_with_code, is_domain_scalar_ty,
};
use crate::verify::safe_scheme_control_replay::{
    ControlOutcomeArgs, ControlOutcomeHeader, TransitionMeta, build_control_outcome,
    finalize_limit_exceeded, finalize_prop24_7_guarded, scalar_lit_to_ir_value,
};
use crate::verify::safe_scheme_control_spec::{
    StratifyOutcome, canonicalize_control_value, format_control_location_id, op_entity_param,
    stratify_safe_scheme_system,
};
use crate::verify::safe_scheme_control_specialize::{
    specialize_expr_for_control, typed_expr_to_ir_value,
};
use crate::verify::{VerifyMode, VerifyRequest};
use archsig_eval::{EvalError, bounded_cartesian_product, enumerate_domain_values};
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    BackendKind, EvidenceDoc, FieldState, IrError, IrInvariant, IrOperation, IrResult, IrValue,
    MissingSlot, ResponseEnvelope, TypedExpr, TypedExprKind, UndeterminedCode, UnifiedIr, WireJson,
    provenance_to_location,
};
use archsig_shigure::ir::provenance::MathClause;
use archsig_shigure::ir::safe_scheme::{
    SafeSchemeControlLocationSpec, SafeSchemeControlTransitionSpec, SafeSchemeDualStateSpec,
    SafeSchemeInitialStateSpec, SafeSchemeLawSpec, SafeSchemeTaskSpec, validate_safe_scheme_task,
};
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr};
use archsig_shigure::solve_safe_scheme_task;
use std::collections::{BTreeMap, BTreeSet};

/// 有限制御区分多項式操作系または命題 24.7 数値ガード付き操作系を層別実行する。
/// 無ガード全域系である場合は `Ok(None)` を返し、既定パスへ委ねる。
pub(super) fn try_run_finite_control_safe_scheme(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    canonical_args: &str,
    cache_key: Option<&CommandCacheKey>,
    req: &VerifyRequest,
    entity_qname: &str,
    ops: &[&IrOperation],
) -> IrResult<Option<(ResponseEnvelope, EvidenceDoc)>> {
    let VerifyMode::SafeScheme {
        param_vals,
        dual_probe,
        ..
    } = &req.mode
    else {
        return Err(IrError::usage(
            "invalid_mode",
            "expected safe-scheme verify mode",
        ));
    };
    let target_invs = collect_target_entity_invariants(ctx.ir, entity_qname, &req.targets)?;

    let control_fields =
        match stratify_safe_scheme_system(ctx.ir, entity_qname, ops, &target_invs, param_vals) {
            StratifyOutcome::NotFiniteControl => return Ok(None),
            StratifyOutcome::Prop24_7Guarded {
                offending_ops,
                reason,
            } => {
                return finalize_prop24_7_guarded(
                    ctx,
                    ControlOutcomeHeader {
                        snap_id,
                        canonical_args,
                        cache_key,
                        entity_qname,
                        law_module: ops[0].module.as_str(),
                    },
                    offending_ops,
                    reason,
                )
                .map(Some);
            }
            StratifyOutcome::InvApplicabilityOutOfScope(reason) => {
                return finalize_applicability_undet(
                    ctx,
                    snap_id,
                    canonical_args,
                    cache_key,
                    entity_qname,
                    ops[0].module.as_str(),
                    reason,
                )
                .map(Some);
            }
            StratifyOutcome::FiniteControl { control_fields } => control_fields,
        };

    let domain = match infer_control_safe_scheme_domain(ops, &target_invs, ctx.ir) {
        Ok(d) => d,
        Err(detail) => {
            return finalize_applicability_undet_with_code(
                ctx,
                SafeSchemeUndetArgs {
                    snap_id,
                    canonical_args,
                    cache_key,
                    entity_qname,
                    law_module: ops[0].module.as_str(),
                    code: UndeterminedCode::UnsupportedCoeffRing,
                    reason: detail,
                },
            )
            .map(Some);
        }
    };

    let ent = &ctx.ir.object_model.entities[entity_qname];
    let vars: Vec<String> = ent
        .fields
        .iter()
        .filter(|f| is_domain_scalar_ty(&f.ty, &domain))
        .map(|f| f.name.clone())
        .collect();
    if vars.is_empty() {
        return finalize_applicability_undet(
            ctx,
            snap_id,
            canonical_args,
            cache_key,
            entity_qname,
            ops[0].module.as_str(),
            format!("entity `{entity_qname}` has no state fields matching domain {domain}"),
        )
        .map(Some);
    }

    let limit = ctx.ir.limits.max_enum_points.max(1);
    let enum_err_ctx = ControlEnumErrCtx {
        ctx,
        snap_id,
        canonical_args,
        cache_key,
        entity_qname,
        limit,
    };
    let loc_tuples = match control_fields
        .iter()
        .map(|(_, ty)| enumerate_domain_values(ctx.ir, snap_id, ty, Some(ctx.control)))
        .collect::<Result<Vec<_>, _>>()
        .and_then(|axes| {
            bounded_cartesian_product(&axes, limit, "control location", Some(ctx.control))
        }) {
        Ok(t) => t,
        Err(err) => {
            return map_control_enum_error(&enum_err_ctx, true, err).map(Some);
        }
    };

    let mut loc_map_to_id: BTreeMap<Vec<IrValue>, String> = BTreeMap::new();
    let mut loc_specs = Vec::with_capacity(loc_tuples.len());
    let mut loc_law_sources: BTreeMap<(String, String), &IrInvariant> = BTreeMap::new();

    for vals in &loc_tuples {
        let loc_id = format_control_location_id(&control_fields, vals);
        loc_map_to_id.insert(vals.clone(), loc_id.clone());
        let cf_map: BTreeMap<String, IrValue> = control_fields
            .iter()
            .map(|(n, _)| n.clone())
            .zip(vals.iter().cloned())
            .collect();
        let empty_locals = BTreeMap::new();
        let mut sh_laws = Vec::new();
        for inv in &target_invs {
            let ep = &inv.entity_params[0].0;
            if let Some(w) = &inv.when_expr {
                let sw = specialize_expr_for_control(w, ep, &cf_map, &empty_locals, ctx.ir);
                match sw.kind {
                    TypedExprKind::Bool(false) => continue,
                    TypedExprKind::Bool(true) => {}
                    _ => {
                        return finalize_applicability_undet(
                            ctx,
                            snap_id,
                            canonical_args,
                            cache_key,
                            entity_qname,
                            &inv.module,
                            format!(
                                "invariant `{}` `when` guard could not be resolved on control location `{loc_id}`",
                                inv.qname
                            ),
                        )
                        .map(Some);
                    }
                }
            }
            let sb = specialize_expr_for_control(&inv.body, ep, &cf_map, &empty_locals, ctx.ir);
            match sb.kind {
                TypedExprKind::Bool(true) => continue,
                TypedExprKind::Bool(false) => {
                    let one = int_to_scalar(&1.into(), &domain)
                        .map_err(|e| IrError::invalid("scalar_lit", e.message()))?;
                    let lname = format!("{}@false", inv.qname);
                    loc_law_sources.insert((loc_id.clone(), lname.clone()), *inv);
                    sh_laws.push(SafeSchemeLawSpec {
                        name: lname,
                        poly: PolyExpr::constant(one),
                    });
                    continue;
                }
                _ => {}
            }
            let p_env = PolyLowerEnv {
                ir: ctx.ir,
                snapshot_id: Some(snap_id),
                module_name: &inv.module,
                domain: domain.clone(),
                var_polys: BTreeMap::new(),
                entity_params: BTreeSet::from([ep.clone()]),
                field_vars: vars
                    .iter()
                    .map(|v| ((ep.clone(), v.clone()), PolyExpr::state(v)))
                    .collect(),
                post_field_vars: BTreeMap::new(),
                arg_vars: BTreeMap::new(),
            };
            let eqs = match formula_to_poly_equations(&sb, &p_env) {
                Ok(eqs) => eqs,
                Err(e) => {
                    if !matches!(
                        e,
                        crate::poly_lower::PolyLowerError::NonPolynomial(_)
                            | crate::poly_lower::PolyLowerError::EqualityExpected(_)
                            | crate::poly_lower::PolyLowerError::Nonlinear(_)
                    ) {
                        return crate::shigure_bridge::handle_eval_error(
                            ctx,
                            crate::shigure_bridge::EvalErrorHandleArgs {
                                command: "verify",
                                canonical_args,
                                cache_key,
                                snap_id: Some(snap_id),
                                backends_used: vec![BackendKind::SafeScheme],
                                inputs_doc: WireJson::obj([
                                    ("snapshot", WireJson::Str(snap_id.to_owned())),
                                    ("invariant", WireJson::Str(inv.qname.clone())),
                                ]),
                            },
                            crate::shigure_bridge::poly_lower_err_to_eval_err(
                                Some(snap_id),
                                e,
                                UndeterminedCode::ApplicabilityConditionNotMet,
                                &format!("invariant `{}` at `{loc_id}`", inv.qname),
                            ),
                        )
                        .map(Some);
                    }
                    return finalize_applicability_undet(
                        ctx,
                        snap_id,
                        canonical_args,
                        cache_key,
                        entity_qname,
                        &inv.module,
                        format!("invariant `{}` at `{loc_id}`: {}", inv.qname, e.message()),
                    )
                    .map(Some);
                }
            };
            for (idx, poly) in eqs.into_iter().enumerate() {
                let lname = if idx == 0 {
                    inv.qname.clone()
                } else {
                    format!("{}#{idx}", inv.qname)
                };
                loc_law_sources.insert((loc_id.clone(), lname.clone()), *inv);
                sh_laws.push(SafeSchemeLawSpec { name: lname, poly });
            }
        }
        loc_specs.push(SafeSchemeControlLocationSpec {
            id: loc_id,
            laws: sh_laws,
        });
    }

    let mut short_name_counts: BTreeMap<&str, usize> = BTreeMap::new();
    for op in ops {
        *short_name_counts.entry(op.name.as_str()).or_insert(0) += 1;
    }
    let mut trans_specs = Vec::new();
    let mut trans_meta: BTreeMap<String, TransitionMeta<'_>> = BTreeMap::new();
    for vals in &loc_tuples {
        let from_id = &loc_map_to_id[vals];
        let cf_map: BTreeMap<String, IrValue> = control_fields
            .iter()
            .map(|(n, _)| n.clone())
            .zip(vals.iter().cloned())
            .collect();

        for op in ops {
            let ep = op_entity_param(op, entity_qname)
                .ok_or_else(|| IrError::invalid("missing_entity_param", "missing entity param"))?;
            let finite_param_defs: Vec<(String, archsig_lang::check::schema::ResolvedType)> = op
                .params
                .iter()
                .filter(|(pn, ty)| {
                    pn != &ep
                        && crate::verify::safe_scheme_control_spec::is_finite_control_type(
                            ty, ctx.ir,
                        )
                })
                .cloned()
                .collect();
            let fin_arg_combos = match finite_param_defs
                .iter()
                .map(|(_, ty)| enumerate_domain_values(ctx.ir, snap_id, ty, Some(ctx.control)))
                .collect::<Result<Vec<_>, _>>()
                .and_then(|axes| {
                    bounded_cartesian_product(&axes, limit, "control location", Some(ctx.control))
                }) {
                Ok(c) => c,
                Err(err) => {
                    return map_control_enum_error(&enum_err_ctx, false, err).map(Some);
                }
            };

            let mut arg_vars_map = BTreeMap::new();
            let mut sym_arg_names = Vec::new();
            let mut fixed_scalar_ir = BTreeMap::new();
            for (pn, ty) in &op.params {
                if pn == &ep || finite_param_defs.iter().any(|(fnm, _)| fnm == pn) {
                    continue;
                }
                if let Some(raw_val) = lookup_param_val(op, pn, param_vals) {
                    let lit = parse_scalar_lit_str(raw_val, &domain).ok_or_else(|| {
                        IrError::usage(
                            "invalid_param_val",
                            format!(
                                "invalid `--param-val {pn}={raw_val}` for coeff domain {domain}"
                            ),
                        )
                    })?;
                    fixed_scalar_ir.insert(
                        pn.clone(),
                        scalar_lit_to_ir_value(&lit)
                            .map_err(|e| IrError::invalid("invalid_rat", e.to_string()))?,
                    );
                    arg_vars_map.insert(pn.clone(), PolyExpr::constant(lit));
                } else {
                    if !is_domain_scalar_ty(ty, &domain) {
                        return finalize_applicability_undet(
                            ctx,
                            snap_id,
                            canonical_args,
                            cache_key,
                            entity_qname,
                            &op.module,
                            format!(
                                "operation `{}` parameter `{pn}` has type outside coeff domain {domain}",
                                op.qname
                            ),
                        )
                        .map(Some);
                    }
                    sym_arg_names.push(pn.clone());
                    arg_vars_map.insert(pn.clone(), PolyExpr::arg(pn.clone()));
                }
            }

            for (fa_idx, fa_vals) in fin_arg_combos.iter().enumerate() {
                let finite_arg_map: BTreeMap<String, IrValue> = finite_param_defs
                    .iter()
                    .map(|(n, _)| n.clone())
                    .zip(fa_vals.iter().cloned())
                    .collect();

                if let Some(w) = &op.when_expr {
                    let sw = specialize_expr_for_control(w, &ep, &cf_map, &finite_arg_map, ctx.ir);
                    match sw.kind {
                        TypedExprKind::Bool(false) => continue,
                        TypedExprKind::Bool(true) => {}
                        _ => {
                            return finalize_prop24_7_guarded(
                                ctx,
                                ControlOutcomeHeader {
                                    snap_id,
                                    canonical_args,
                                    cache_key,
                                    entity_qname,
                                    law_module: &op.module,
                                },
                                vec![op.qname.clone()],
                                format!(
                                    "operation `{}` `when` guard could not be reduced on finite control location `{from_id}`",
                                    op.qname
                                ),
                            )
                            .map(Some);
                        }
                    }
                }

                let mut to_cf_map = cf_map.clone();
                let mut updates: BTreeMap<String, PolyExpr> = vars
                    .iter()
                    .map(|v| (v.clone(), PolyExpr::state(v)))
                    .collect();
                let p_env = PolyLowerEnv {
                    ir: ctx.ir,
                    snapshot_id: Some(snap_id),
                    module_name: &op.module,
                    domain: domain.clone(),
                    var_polys: BTreeMap::new(),
                    entity_params: BTreeSet::from([ep.clone()]),
                    field_vars: vars
                        .iter()
                        .map(|v| ((ep.clone(), v.clone()), PolyExpr::state(v)))
                        .collect(),
                    post_field_vars: BTreeMap::new(),
                    arg_vars: arg_vars_map.clone(),
                };

                for pa in &op.post_assigns {
                    if to_cf_map.contains_key(&pa.field) {
                        let specialized = specialize_expr_for_control(
                            &pa.value,
                            &ep,
                            &cf_map,
                            &finite_arg_map,
                            ctx.ir,
                        );
                        let Some(next_val) = typed_expr_to_ir_value(&specialized) else {
                            return finalize_applicability_undet(
                                ctx,
                                snap_id,
                                canonical_args,
                                cache_key,
                                entity_qname,
                                &op.module,
                                format!(
                                    "operation `{}` control update on `{}` did not reduce to concrete finite value",
                                    op.qname, pa.field
                                ),
                            )
                            .map(Some);
                        };
                        let cty = control_fields
                            .iter()
                            .find(|(n, _)| n == &pa.field)
                            .map(|(_, t)| t);
                        let canon_val = cty
                            .and_then(|t| canonicalize_control_value(ctx.ir, &next_val, t))
                            .unwrap_or(next_val);
                        to_cf_map.insert(pa.field.clone(), canon_val);
                    } else if vars.contains(&pa.field) {
                        let specialized = specialize_expr_for_control(
                            &pa.value,
                            &ep,
                            &cf_map,
                            &finite_arg_map,
                            ctx.ir,
                        );
                        let poly = match expr_to_poly(&specialized, &p_env, 0) {
                            Ok(p) => p,
                            Err(e) => {
                                if !matches!(
                                    e,
                                    crate::poly_lower::PolyLowerError::NonPolynomial(_)
                                        | crate::poly_lower::PolyLowerError::EqualityExpected(_)
                                        | crate::poly_lower::PolyLowerError::Nonlinear(_)
                                ) {
                                    return crate::shigure_bridge::handle_eval_error(
                                        ctx,
                                        crate::shigure_bridge::EvalErrorHandleArgs {
                                            command: "verify",
                                            canonical_args,
                                            cache_key,
                                            snap_id: Some(snap_id),
                                            backends_used: vec![BackendKind::SafeScheme],
                                            inputs_doc: WireJson::obj([
                                                ("snapshot", WireJson::Str(snap_id.to_owned())),
                                                ("operation", WireJson::Str(op.qname.clone())),
                                            ]),
                                        },
                                        crate::shigure_bridge::poly_lower_err_to_eval_err(
                                            Some(snap_id),
                                            e,
                                            UndeterminedCode::ApplicabilityConditionNotMet,
                                            &format!("operation `{}` at `{from_id}`", op.qname),
                                        ),
                                    )
                                    .map(Some);
                                }
                                return finalize_applicability_undet(
                                    ctx,
                                    snap_id,
                                    canonical_args,
                                    cache_key,
                                    entity_qname,
                                    &op.module,
                                    format!(
                                        "operation `{}` at `{from_id}`: {}",
                                        op.qname,
                                        e.message()
                                    ),
                                )
                                .map(Some);
                            }
                        };
                        updates.insert(pa.field.clone(), poly);
                    }
                }

                let to_vals: Vec<IrValue> = control_fields
                    .iter()
                    .map(|(n, _)| to_cf_map[n].clone())
                    .collect();
                let to_id = loc_map_to_id
                    .get(&to_vals)
                    .ok_or_else(|| {
                        IrError::invalid(
                            "unknown_control_location",
                            "post-state finite control tuple missing from domain product",
                        )
                    })?
                    .clone();
                let base_tr_name = if short_name_counts
                    .get(op.name.as_str())
                    .copied()
                    .unwrap_or(0)
                    > 1
                {
                    &op.qname
                } else {
                    &op.name
                };
                let tr_name = if finite_param_defs.is_empty() {
                    base_tr_name.clone()
                } else {
                    format!("{base_tr_name}#{fa_idx}")
                };
                trans_meta.insert(
                    tr_name.clone(),
                    TransitionMeta {
                        op,
                        entity_param: ep.clone(),
                        finite_args: finite_arg_map,
                        fixed_scalar_args: fixed_scalar_ir.clone(),
                    },
                );
                trans_specs.push(SafeSchemeControlTransitionSpec {
                    name: tr_name,
                    from_location: from_id.clone(),
                    to_location: to_id,
                    arg_vars: sym_arg_names.clone(),
                    updates,
                });
            }
        }
    }

    let snap = &ctx.ir.object_model.snapshots[snap_id];
    let mut initial_states = Vec::new();
    let mut dual_states = Vec::new();
    let mut unobserved_slots = Vec::new();
    let mut missing_entries = Vec::new();
    let mut subject_locs: BTreeMap<String, Vec<IrValue>> = BTreeMap::new();

    for (sid, subj) in &snap.subjects {
        if subj.type_qname != entity_qname {
            continue;
        }
        let mut missing_this = false;
        let mut cf_vals = Vec::with_capacity(control_fields.len());
        for (cname, cty) in &control_fields {
            match subj.fields.get(cname) {
                Some(FieldState::Known { value, .. }) => {
                    let canon =
                        canonicalize_control_value(ctx.ir, value, cty).ok_or_else(|| {
                            IrError::invalid(
                                "unknown_control_location",
                                format!("subject `{sid}` control state outside enumerated domain"),
                            )
                        })?;
                    cf_vals.push(canon);
                }
                _ => {
                    missing_this = true;
                    unobserved_slots.push(format!("{sid}.{cname}"));
                    missing_entries.push(MissingSlot {
                        snapshot: snap_id.to_owned(),
                        subject: sid.clone(),
                        field: cname.clone(),
                        field_type: archsig_lang::digest::format_resolved_type(cty),
                        suggested_locations: provenance_to_location(&subj.provenance)
                            .into_iter()
                            .collect(),
                    });
                }
            }
        }

        let mut values = BTreeMap::new();
        for v in &vars {
            match subj.fields.get(v) {
                Some(FieldState::Known { value, ty, .. }) => {
                    if let Some(lit) = scalar_from_typed_ir_value(value, ty, &domain) {
                        values.insert(v.clone(), lit);
                    }
                }
                _ => {
                    missing_this = true;
                    unobserved_slots.push(format!("{sid}.{v}"));
                    missing_entries.push(MissingSlot {
                        snapshot: snap_id.to_owned(),
                        subject: sid.clone(),
                        field: v.clone(),
                        field_type: format!("{domain}"),
                        suggested_locations: provenance_to_location(&subj.provenance)
                            .into_iter()
                            .collect(),
                    });
                }
            }
        }
        if !missing_this && values.len() == vars.len() {
            let init_loc_id = loc_map_to_id
                .get(&cf_vals)
                .ok_or_else(|| {
                    IrError::invalid(
                        "unknown_control_location",
                        format!("subject `{sid}` control state outside enumerated domain"),
                    )
                })?
                .clone();
            subject_locs.insert(sid.clone(), cf_vals);
            if *dual_probe {
                let one = int_to_scalar(&1.into(), &domain)
                    .map_err(|e| IrError::invalid("invalid_coeff_domain", e.message()))?;
                let zero = int_to_scalar(&0.into(), &domain)
                    .map_err(|e| IrError::invalid("invalid_coeff_domain", e.message()))?;
                for dir_var in &vars {
                    let mut dvals = BTreeMap::new();
                    for (k, base_v) in &values {
                        let eps = if k == dir_var {
                            one.clone()
                        } else {
                            zero.clone()
                        };
                        dvals.insert(k.clone(), (base_v.clone(), eps));
                    }
                    dual_states.push(SafeSchemeDualStateSpec {
                        id: format!("{sid}__dual_{dir_var}"),
                        control_location: Some(init_loc_id.clone()),
                        values: dvals,
                    });
                }
            }
            initial_states.push(SafeSchemeInitialStateSpec {
                id: sid.clone(),
                control_location: Some(init_loc_id),
                values,
            });
        }
    }

    let spec = SafeSchemeTaskSpec {
        name: format!("{entity_qname}::safe_scheme_control"),
        coeff_domain: domain.clone(),
        provenance: build_shigure_provenance(ctx.ir, vec![MathClause::AatCh24Prob24Dot8]),
        vars,
        laws: Vec::new(),
        operations: Vec::new(),
        control_locations: loc_specs,
        control_transitions: trans_specs,
        initial_states,
        dual_states,
        unobserved_slots,
    };

    let inputs_doc = WireJson::obj([
        ("snapshot", WireJson::Str(snap_id.to_owned())),
        ("entity", WireJson::Str(entity_qname.to_owned())),
    ]);
    let sh_out = match run_shigure_validated(
        ctx.ir,
        ctx.control,
        "safe_scheme_control_validation",
        || validate_safe_scheme_task(spec),
    )
    .and_then(|checked| {
        run_shigure_guarded(ctx.ir, ctx.control, || solve_safe_scheme_task(&checked))
    }) {
        Ok(o) => o,
        Err(e) => {
            return handle_eval_err_or_undet(
                ctx,
                "verify",
                canonical_args,
                vec![BackendKind::SafeScheme],
                inputs_doc,
                e,
            )
            .map(Some);
        }
    };

    build_control_outcome(
        ctx,
        ControlOutcomeArgs {
            header: ControlOutcomeHeader {
                snap_id,
                canonical_args,
                cache_key,
                entity_qname,
                law_module: ops[0].module.as_str(),
            },
            domain: &domain,
            sh_out: &sh_out,
            trans_meta: &trans_meta,
            loc_law_sources: &loc_law_sources,
            missing_entries,
        },
    )
    .map(Some)
}

fn lookup_param_val<'a>(
    op: &IrOperation,
    pn: &str,
    param_vals: &'a BTreeMap<String, String>,
) -> Option<&'a str> {
    let full = format!("{}.{pn}", op.name);
    let q = format!("{}.{pn}", op.qname);
    param_vals
        .get(&full)
        .or_else(|| param_vals.get(&q))
        .or_else(|| param_vals.get(pn))
        .map(String::as_str)
}

struct ControlEnumErrCtx<'a> {
    ctx: &'a CompileCtx<'a>,
    snap_id: &'a str,
    canonical_args: &'a str,
    cache_key: Option<&'a CommandCacheKey>,
    entity_qname: &'a str,
    limit: usize,
}

fn map_control_enum_error(
    ec: &ControlEnumErrCtx<'_>,
    include_entity_in_interrupt: bool,
    err: EvalError,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let inputs_doc = if include_entity_in_interrupt {
        WireJson::obj([
            ("snapshot", WireJson::Str(ec.snap_id.to_owned())),
            ("entity", WireJson::Str(ec.entity_qname.to_owned())),
        ])
    } else {
        WireJson::obj([("snapshot", WireJson::Str(ec.snap_id.to_owned()))])
    };
    match err {
        EvalError::Interrupted { signal, detail } => finalize_interrupted(
            ec.ctx,
            "verify",
            ec.canonical_args,
            signal,
            detail,
            vec![BackendKind::SafeScheme],
            inputs_doc,
        ),
        EvalError::Undetermined {
            code: UndeterminedCode::ResourceLimitExceeded,
            detail,
            limit_info,
            ..
        } => {
            let (limit_name, limit_val, observed_val) = match limit_info {
                Some(li) => {
                    let name: &'static str = match li.limit_name.as_str() {
                        "max_fp_points" => "max_fp_points",
                        _ => "max_enum_points",
                    };
                    (name, li.limit as usize, li.observed as usize)
                }
                None => ("max_enum_points", ec.limit, 0),
            };
            finalize_limit_exceeded(
                ec.ctx,
                ControlOutcomeHeader {
                    snap_id: ec.snap_id,
                    canonical_args: ec.canonical_args,
                    cache_key: ec.cache_key,
                    entity_qname: ec.entity_qname,
                    law_module: "",
                },
                limit_name,
                limit_val,
                observed_val,
                detail,
            )
        }
        other => handle_eval_err_or_undet(
            ec.ctx,
            "verify",
            ec.canonical_args,
            vec![BackendKind::SafeScheme],
            inputs_doc,
            other,
        ),
    }
}

fn infer_control_safe_scheme_domain(
    ops: &[&IrOperation],
    invs: &[&IrInvariant],
    ir: &UnifiedIr,
) -> Result<CoeffDomain, String> {
    let mut exprs: Vec<&TypedExpr> = Vec::new();
    let mut params = Vec::new();
    for op in ops {
        params.extend(op.params.iter().cloned());
        for pa in &op.post_assigns {
            exprs.push(&pa.value);
        }
    }
    for inv in invs {
        params.extend(inv.entity_params.iter().cloned());
        params.extend(inv.scalar_params.iter().cloned());
        exprs.push(&inv.body);
    }
    let mod_name = invs
        .first()
        .map(|i| i.module.as_str())
        .or_else(|| ops.first().map(|o| o.module.as_str()))
        .unwrap_or("");
    detect_coeff_domain(&exprs, &params, ir, mod_name).map_err(|e| e.message())
}
