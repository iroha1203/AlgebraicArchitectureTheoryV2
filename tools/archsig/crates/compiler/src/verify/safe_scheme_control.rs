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

type EarlyControlReturn = IrResult<Option<(ResponseEnvelope, EvidenceDoc)>>;
type ControlStageResult<T> = Result<T, Box<EarlyControlReturn>>;

#[inline]
fn ctrl_err<T>(e: EarlyControlReturn) -> ControlStageResult<T> {
    Err(Box::new(e))
}

struct FiniteControlCtx<'a> {
    compile: &'a CompileCtx<'a>,
    snap_id: &'a str,
    canonical_args: &'a str,
    cache_key: Option<&'a CommandCacheKey>,
    entity_qname: &'a str,
    domain: &'a CoeffDomain,
    control_fields: &'a [(String, archsig_lang::check::schema::ResolvedType)],
    vars: &'a [String],
    limit: usize,
}

impl FiniteControlCtx<'_> {
    fn applicability_undet(&self, law_module: &str, reason: String) -> EarlyControlReturn {
        finalize_applicability_undet(
            self.compile,
            self.snap_id,
            self.canonical_args,
            self.cache_key,
            self.entity_qname,
            law_module,
            reason,
        )
        .map(Some)
    }

    fn prop24_7_guarded(
        &self,
        law_module: &str,
        offending_ops: Vec<String>,
        reason: String,
    ) -> EarlyControlReturn {
        finalize_prop24_7_guarded(
            self.compile,
            ControlOutcomeHeader {
                snap_id: self.snap_id,
                canonical_args: self.canonical_args,
                cache_key: self.cache_key,
                entity_qname: self.entity_qname,
                law_module,
            },
            offending_ops,
            reason,
        )
        .map(Some)
    }

    fn map_poly_lower_err(
        &self,
        err: crate::poly_lower::PolyLowerError,
        item_kind: &str,
        item_name: &str,
        law_module: &str,
        context_label: &str,
    ) -> EarlyControlReturn {
        if !matches!(
            err,
            crate::poly_lower::PolyLowerError::NonPolynomial(_)
                | crate::poly_lower::PolyLowerError::EqualityExpected(_)
                | crate::poly_lower::PolyLowerError::Nonlinear(_)
        ) {
            return crate::shigure_bridge::handle_eval_error(
                self.compile,
                crate::shigure_bridge::EvalErrorHandleArgs {
                    command: "verify",
                    canonical_args: self.canonical_args,
                    cache_key: self.cache_key,
                    snap_id: Some(self.snap_id),
                    backends_used: vec![BackendKind::SafeScheme],
                    inputs_doc: WireJson::obj([
                        ("snapshot", WireJson::Str(self.snap_id.to_owned())),
                        (item_kind, WireJson::Str(item_name.to_owned())),
                    ]),
                },
                crate::shigure_bridge::poly_lower_err_to_eval_err(
                    Some(self.snap_id),
                    err,
                    UndeterminedCode::ApplicabilityConditionNotMet,
                    context_label,
                ),
            )
            .map(Some);
        }
        self.applicability_undet(law_module, format!("{context_label}: {}", err.message()))
    }
}

fn make_cf_map(
    control_fields: &[(String, archsig_lang::check::schema::ResolvedType)],
    vals: &[IrValue],
) -> BTreeMap<String, IrValue> {
    control_fields
        .iter()
        .map(|(n, _)| n.clone())
        .zip(vals.iter().cloned())
        .collect()
}

struct ControlLocationsOut<'a> {
    loc_map_to_id: BTreeMap<Vec<IrValue>, String>,
    loc_specs: Vec<SafeSchemeControlLocationSpec>,
    loc_law_sources: BTreeMap<(String, String), &'a IrInvariant>,
}

fn build_control_locations<'a>(
    fctx: &FiniteControlCtx<'_>,
    loc_tuples: &[Vec<IrValue>],
    target_invs: &[&'a IrInvariant],
) -> ControlStageResult<ControlLocationsOut<'a>> {
    let mut loc_map_to_id = BTreeMap::new();
    let mut loc_specs = Vec::with_capacity(loc_tuples.len());
    let mut loc_law_sources = BTreeMap::new();
    let empty_locals = BTreeMap::new();

    for vals in loc_tuples {
        let loc_id = format_control_location_id(fctx.control_fields, vals);
        loc_map_to_id.insert(vals.clone(), loc_id.clone());
        let cf_map = make_cf_map(fctx.control_fields, vals);
        let mut sh_laws = Vec::new();
        for inv in target_invs {
            let ep = &inv.entity_params[0].0;
            if let Some(w) = &inv.when_expr {
                let sw =
                    specialize_expr_for_control(w, ep, &cf_map, &empty_locals, fctx.compile.ir);
                match sw.kind {
                    TypedExprKind::Bool(false) => continue,
                    TypedExprKind::Bool(true) => {}
                    _ => {
                        return ctrl_err(fctx.applicability_undet(
                            &inv.module,
                            format!(
                                "invariant `{}` `when` guard could not be resolved on control location `{loc_id}`",
                                inv.qname
                            ),
                        ));
                    }
                }
            }
            let sb =
                specialize_expr_for_control(&inv.body, ep, &cf_map, &empty_locals, fctx.compile.ir);
            match sb.kind {
                TypedExprKind::Bool(true) => continue,
                TypedExprKind::Bool(false) => {
                    let one = match int_to_scalar(&1.into(), fctx.domain) {
                        Ok(o) => o,
                        Err(e) => {
                            return ctrl_err(Err(IrError::invalid("scalar_lit", e.message())));
                        }
                    };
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
                ir: fctx.compile.ir,
                snapshot_id: Some(fctx.snap_id),
                domain: fctx.domain.clone(),
                var_polys: BTreeMap::new(),
                entity_params: BTreeSet::from([ep.clone()]),
                field_vars: fctx
                    .vars
                    .iter()
                    .map(|v| ((ep.clone(), v.clone()), PolyExpr::state(v)))
                    .collect(),
                post_field_vars: BTreeMap::new(),
                arg_vars: BTreeMap::new(),
            };
            let eqs = match formula_to_poly_equations(&sb, &p_env) {
                Ok(eqs) => eqs,
                Err(e) => {
                    return ctrl_err(fctx.map_poly_lower_err(
                        e,
                        "invariant",
                        &inv.qname,
                        &inv.module,
                        &format!("invariant `{}` at `{loc_id}`", inv.qname),
                    ));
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

    Ok(ControlLocationsOut {
        loc_map_to_id,
        loc_specs,
        loc_law_sources,
    })
}

struct OpTransitionArgs<'a, 'b> {
    fctx: &'b FiniteControlCtx<'a>,
    enum_err_ctx: &'b ControlEnumErrCtx<'a>,
    param_vals: &'b BTreeMap<String, String>,
    loc_map_to_id: &'b BTreeMap<Vec<IrValue>, String>,
    short_name_counts: &'b BTreeMap<&'b str, usize>,
    from_id: &'b str,
    cf_map: &'b BTreeMap<String, IrValue>,
}

fn append_op_transitions<'a>(
    args: &OpTransitionArgs<'_, '_>,
    op: &'a IrOperation,
    trans_specs: &mut Vec<SafeSchemeControlTransitionSpec>,
    trans_meta: &mut BTreeMap<String, TransitionMeta<'a>>,
) -> ControlStageResult<()> {
    let fctx = args.fctx;
    let ep = match op_entity_param(op, fctx.entity_qname) {
        Some(ep) => ep,
        None => {
            return ctrl_err(Err(IrError::invalid(
                "missing_entity_param",
                "missing entity param",
            )));
        }
    };
    let finite_param_defs: Vec<(String, archsig_lang::check::schema::ResolvedType)> = op
        .params
        .iter()
        .filter(|(pn, ty)| {
            pn != &ep
                && crate::verify::safe_scheme_control_spec::is_finite_control_type(
                    ty,
                    fctx.compile.ir,
                )
        })
        .cloned()
        .collect();
    let fin_arg_combos = match finite_param_defs
        .iter()
        .map(|(_, ty)| {
            enumerate_domain_values(
                fctx.compile.ir,
                fctx.snap_id,
                ty,
                Some(fctx.compile.control),
            )
        })
        .collect::<Result<Vec<_>, _>>()
        .and_then(|axes| {
            bounded_cartesian_product(
                &axes,
                fctx.limit,
                "control location",
                Some(fctx.compile.control),
            )
        }) {
        Ok(c) => c,
        Err(err) => {
            return ctrl_err(map_control_enum_error(args.enum_err_ctx, false, err).map(Some));
        }
    };

    let mut arg_vars_map = BTreeMap::new();
    let mut sym_arg_names = Vec::new();
    let mut fixed_scalar_ir = BTreeMap::new();
    for (pn, ty) in &op.params {
        if pn == &ep || finite_param_defs.iter().any(|(fnm, _)| fnm == pn) {
            continue;
        }
        if let Some(raw_val) = lookup_param_val(op, pn, args.param_vals) {
            let lit = match parse_scalar_lit_str(raw_val, fctx.domain) {
                Some(l) => l,
                None => {
                    return ctrl_err(Err(IrError::usage(
                        "invalid_param_val",
                        format!(
                            "invalid `--param-val {pn}={raw_val}` for coeff domain {}",
                            fctx.domain
                        ),
                    )));
                }
            };
            let ir_val = match scalar_lit_to_ir_value(&lit) {
                Ok(v) => v,
                Err(e) => return ctrl_err(Err(IrError::invalid("invalid_rat", e.to_string()))),
            };
            fixed_scalar_ir.insert(pn.clone(), ir_val);
            arg_vars_map.insert(pn.clone(), PolyExpr::constant(lit));
        } else {
            if !is_domain_scalar_ty(ty, fctx.domain) {
                return ctrl_err(fctx.applicability_undet(
                    &op.module,
                    format!(
                        "operation `{}` parameter `{pn}` has type outside coeff domain {}",
                        op.qname, fctx.domain
                    ),
                ));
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
            let sw =
                specialize_expr_for_control(w, &ep, args.cf_map, &finite_arg_map, fctx.compile.ir);
            match sw.kind {
                TypedExprKind::Bool(false) => continue,
                TypedExprKind::Bool(true) => {}
                _ => {
                    return ctrl_err(fctx.prop24_7_guarded(
                        &op.module,
                        vec![op.qname.clone()],
                        format!(
                            "operation `{}` `when` guard could not be reduced on finite control location `{}`",
                            op.qname, args.from_id
                        ),
                    ));
                }
            }
        }

        let mut to_cf_map = args.cf_map.clone();
        let mut updates: BTreeMap<String, PolyExpr> = fctx
            .vars
            .iter()
            .map(|v| (v.clone(), PolyExpr::state(v)))
            .collect();
        let p_env = PolyLowerEnv {
            ir: fctx.compile.ir,
            snapshot_id: Some(fctx.snap_id),
            domain: fctx.domain.clone(),
            var_polys: BTreeMap::new(),
            entity_params: BTreeSet::from([ep.clone()]),
            field_vars: fctx
                .vars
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
                    args.cf_map,
                    &finite_arg_map,
                    fctx.compile.ir,
                );
                let Some(next_val) = typed_expr_to_ir_value(&specialized) else {
                    return ctrl_err(fctx.applicability_undet(
                        &op.module,
                        format!(
                            "operation `{}` control update on `{}` did not reduce to concrete finite value",
                            op.qname, pa.field
                        ),
                    ));
                };
                let cty = fctx
                    .control_fields
                    .iter()
                    .find(|(n, _)| n == &pa.field)
                    .map(|(_, t)| t);
                let canon_val = cty
                    .and_then(|t| canonicalize_control_value(fctx.compile.ir, &next_val, t))
                    .unwrap_or(next_val);
                to_cf_map.insert(pa.field.clone(), canon_val);
            } else if fctx.vars.contains(&pa.field) {
                let specialized = specialize_expr_for_control(
                    &pa.value,
                    &ep,
                    args.cf_map,
                    &finite_arg_map,
                    fctx.compile.ir,
                );
                let poly = match expr_to_poly(&specialized, &p_env, 0) {
                    Ok(p) => p,
                    Err(e) => {
                        return ctrl_err(fctx.map_poly_lower_err(
                            e,
                            "operation",
                            &op.qname,
                            &op.module,
                            &format!("operation `{}` at `{}`", op.qname, args.from_id),
                        ));
                    }
                };
                updates.insert(pa.field.clone(), poly);
            }
        }

        let to_vals: Vec<IrValue> = fctx
            .control_fields
            .iter()
            .map(|(n, _)| to_cf_map[n].clone())
            .collect();
        let to_id = match args.loc_map_to_id.get(&to_vals) {
            Some(id) => id.clone(),
            None => {
                return ctrl_err(Err(IrError::invalid(
                    "unknown_control_location",
                    "post-state finite control tuple missing from domain product",
                )));
            }
        };
        let base_tr_name = if args
            .short_name_counts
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
            from_location: args.from_id.to_owned(),
            to_location: to_id,
            arg_vars: sym_arg_names.clone(),
            updates,
        });
    }
    Ok(())
}

struct ControlInitialStatesOut {
    initial_states: Vec<SafeSchemeInitialStateSpec>,
    dual_states: Vec<SafeSchemeDualStateSpec>,
    unobserved_slots: Vec<String>,
    missing_entries: Vec<MissingSlot>,
}

fn collect_control_initial_states(
    fctx: &FiniteControlCtx<'_>,
    loc_map_to_id: &BTreeMap<Vec<IrValue>, String>,
    dual_probe: bool,
) -> IrResult<ControlInitialStatesOut> {
    let snap = &fctx.compile.ir.object_model.snapshots[fctx.snap_id];
    let mut initial_states = Vec::new();
    let mut dual_states = Vec::new();
    let mut unobserved_slots = Vec::new();
    let mut missing_entries = Vec::new();

    for (sid, subj) in &snap.subjects {
        if subj.type_qname != fctx.entity_qname {
            continue;
        }
        let mut missing_this = false;
        let mut cf_vals = Vec::with_capacity(fctx.control_fields.len());
        for (cname, cty) in fctx.control_fields {
            match subj.fields.get(cname) {
                Some(FieldState::Known { value, .. }) => {
                    let canon = canonicalize_control_value(fctx.compile.ir, value, cty)
                        .ok_or_else(|| {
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
                        snapshot: fctx.snap_id.to_owned(),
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
        for v in fctx.vars {
            match subj.fields.get(v) {
                Some(FieldState::Known { value, ty, .. }) => {
                    if let Some(lit) = scalar_from_typed_ir_value(value, ty, fctx.domain) {
                        values.insert(v.clone(), lit);
                    }
                }
                _ => {
                    missing_this = true;
                    unobserved_slots.push(format!("{sid}.{v}"));
                    missing_entries.push(MissingSlot {
                        snapshot: fctx.snap_id.to_owned(),
                        subject: sid.clone(),
                        field: v.clone(),
                        field_type: format!("{}", fctx.domain),
                        suggested_locations: provenance_to_location(&subj.provenance)
                            .into_iter()
                            .collect(),
                    });
                }
            }
        }
        if !missing_this && values.len() == fctx.vars.len() {
            let init_loc_id = loc_map_to_id
                .get(&cf_vals)
                .ok_or_else(|| {
                    IrError::invalid(
                        "unknown_control_location",
                        format!("subject `{sid}` control state outside enumerated domain"),
                    )
                })?
                .clone();
            if dual_probe {
                let one = int_to_scalar(&1.into(), fctx.domain)
                    .map_err(|e| IrError::invalid("invalid_coeff_domain", e.message()))?;
                let zero = int_to_scalar(&0.into(), fctx.domain)
                    .map_err(|e| IrError::invalid("invalid_coeff_domain", e.message()))?;
                for dir_var in fctx.vars {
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

    Ok(ControlInitialStatesOut {
        initial_states,
        dual_states,
        unobserved_slots,
        missing_entries,
    })
}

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
    let target_invs = match collect_target_entity_invariants(
        ctx.ir,
        entity_qname,
        &req.targets,
        req.law_module.as_deref(),
    ) {
        Ok(v) => v,
        Err(err) => {
            if super::safe_scheme::find_multi_entity_invariants_for_entity(
                ctx.ir,
                entity_qname,
                &req.targets,
                req.law_module.as_deref(),
            )
            .is_some()
            {
                return Ok(None);
            }
            return Err(err);
        }
    };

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
        Err(err) => return map_control_enum_error(&enum_err_ctx, true, err).map(Some),
    };

    let fctx = FiniteControlCtx {
        compile: ctx,
        snap_id,
        canonical_args,
        cache_key,
        entity_qname,
        domain: &domain,
        control_fields: &control_fields,
        vars: &vars,
        limit,
    };
    let loc_out = match build_control_locations(&fctx, &loc_tuples, &target_invs) {
        Ok(out) => out,
        Err(early) => return *early,
    };

    let mut short_name_counts: BTreeMap<&str, usize> = BTreeMap::new();
    for op in ops {
        *short_name_counts.entry(op.name.as_str()).or_insert(0) += 1;
    }
    let mut trans_specs = Vec::new();
    let mut trans_meta = BTreeMap::new();
    for vals in &loc_tuples {
        let from_id = &loc_out.loc_map_to_id[vals];
        let cf_map = make_cf_map(&control_fields, vals);
        let op_args = OpTransitionArgs {
            fctx: &fctx,
            enum_err_ctx: &enum_err_ctx,
            param_vals,
            loc_map_to_id: &loc_out.loc_map_to_id,
            short_name_counts: &short_name_counts,
            from_id,
            cf_map: &cf_map,
        };
        for op in ops {
            if let Err(early) =
                append_op_transitions(&op_args, op, &mut trans_specs, &mut trans_meta)
            {
                return *early;
            }
        }
    }

    let init_out = collect_control_initial_states(&fctx, &loc_out.loc_map_to_id, *dual_probe)?;
    let spec = SafeSchemeTaskSpec {
        name: format!("{entity_qname}::safe_scheme_control"),
        coeff_domain: domain.clone(),
        provenance: build_shigure_provenance(ctx.ir, vec![MathClause::AatCh24Prob24Dot8]),
        vars,
        laws: Vec::new(),
        operations: Vec::new(),
        control_locations: loc_out.loc_specs,
        control_transitions: trans_specs,
        initial_states: init_out.initial_states,
        dual_states: init_out.dual_states,
        unobserved_slots: init_out.unobserved_slots,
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
            loc_law_sources: &loc_out.loc_law_sources,
            missing_entries: init_out.missing_entries,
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
    detect_coeff_domain(&exprs, &params, ir).map_err(|e| e.message())
}
