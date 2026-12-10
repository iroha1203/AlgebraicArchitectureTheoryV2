//! `compose --migrate` 用多段 `correspondence` 状態移送（`transfer`）および経路（`path`）構築。

use crate::compose::{ComposeRequest, ComposeUndetPayload, resolve_correspondence_ir};
use crate::poly_lower::{
    PolyLowerEnv, detect_coeff_domain, entity_or_arrow_qname, expr_to_poly,
    formula_to_poly_equations,
};
use crate::shigure_bridge::{
    CompileCtx, build_shigure_provenance, eval_err_to_ir, run_shigure_guarded,
    run_shigure_validated,
};
use archsig_common::control::Signal;
use archsig_eval::EvalError;
use archsig_ir::{
    IrCorrClause, IrCorrespondence, IrInvariant, IrOperation, IrResult, TypedExpr, TypedExprKind,
    UndeterminedCode, UnifiedIr, visit_typed_expr,
};
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::ir::change::{ChangeSpec, ParamDecl};
use archsig_shigure::ir::morphism::{MorphismDirection, StateMorphism};
use archsig_shigure::ir::path::{ModelEndpoint, OneStepRule, PathKind, PathQueryMode, PathSpec};
use archsig_shigure::ir::presentation::{
    ComparisonPair, CoordDecl, LawKind, ObservationDecl, OperationDecl, PhaseDecl, Presentation,
    SortDecl, StateComparison, StateLaw, TranslatedStep, TranslatedWord, WordTranslation,
};
use archsig_shigure::ir::provenance::{MathClause, Provenance, SourceRef};
use archsig_shigure::ir::result::SolverOutcome;
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr};
use archsig_shigure::ir::transfer::{
    CheckedTransferTask, OldWordLiftSpec, TransferSpec, TransferStepSpec, WordCheckSpec,
    WordStepExpr,
};
use archsig_shigure::{solve_path_task, solve_transfer_task};
use std::collections::{BTreeMap, BTreeSet};

pub(crate) enum MigrateCorrOutcome {
    Executed(Box<SolverOutcome>, Box<Option<SolverOutcome>>),
    Unbounded(String),
    Undetermined(Box<ComposeUndetPayload>),
    Interrupted(Signal, String),
}

fn poly_lower_err_to_migrate_corr(
    err: crate::poly_lower::PolyLowerError,
    msg: String,
) -> MigrateCorrOutcome {
    use crate::poly_lower::PolyLowerError;
    match err {
        PolyLowerError::Cancelled { signal, detail } => MigrateCorrOutcome::Interrupted(signal, detail),
        PolyLowerError::ResourceLimitExceeded { info, detail } => {
            MigrateCorrOutcome::Undetermined(ComposeUndetPayload::from_eval(
                UndeterminedCode::ResourceLimitExceeded,
                Some(info),
                BTreeSet::new(),
                Vec::new(),
                detail,
            ))
        }
        PolyLowerError::Unobserved(slots) => {
            MigrateCorrOutcome::Undetermined(ComposeUndetPayload::from_eval(
                UndeterminedCode::UnobservedDependency,
                None,
                crate::shigure_bridge::raw_slots_to_keys(None, &slots),
                Vec::new(),
                msg,
            ))
        }
        PolyLowerError::UnsupportedCoeffDomain(_) => {
            MigrateCorrOutcome::Undetermined(ComposeUndetPayload::simple(
                UndeterminedCode::UnsupportedCoeffRing,
                msg,
            ))
        }
        PolyLowerError::NonPolynomial(_)
        | PolyLowerError::EqualityExpected(_)
        | PolyLowerError::Nonlinear(_) => {
            MigrateCorrOutcome::Undetermined(ComposeUndetPayload::simple(
                UndeterminedCode::ApplicabilityConditionNotMet,
                msg,
            ))
        }
    }
}

pub(crate) fn run_transfer_and_path(
    ctx: &CompileCtx<'_>,
    req: &ComposeRequest,
    max_steps_eff: Option<u64>,
) -> IrResult<Option<MigrateCorrOutcome>> {
    if req.correspondences.is_empty() {
        return Ok(None);
    }
    let mut corrs: Vec<&IrCorrespondence> = Vec::with_capacity(req.correspondences.len());
    for c in &req.correspondences {
        corrs.push(resolve_correspondence_ir(ctx.ir, c)?);
    }

    for c in &corrs {
        for cl in &c.clauses {
            if let IrCorrClause::LiftWord {
                name, max_length, ..
            } = cl
                && max_length.is_none()
                && max_steps_eff.is_none()
            {
                return Ok(Some(MigrateCorrOutcome::Unbounded(format!(
                    "correspondence `{}` lift_word `{name}` has no finite `max_length` or `--max-steps`",
                    c.qname
                ))));
            }
        }
    }

    let domain = match infer_corr_domain(ctx.ir, &corrs) {
        Ok(d) => d,
        Err(msg) => {
            return Ok(Some(MigrateCorrOutcome::Undetermined(
                ComposeUndetPayload::simple(UndeterminedCode::UnsupportedCoeffRing, msg),
            )));
        }
    };
    let mut prov = build_shigure_provenance(ctx.ir, vec![MathClause::G140G1]);
    if prov.origins.is_empty() {
        prov = Provenance::default();
    }
    let sref = prov.origins.first().cloned();

    let mut steps = Vec::with_capacity(corrs.len());
    let mut word_checks = Vec::new();
    let mut old_word_lifts = Vec::new();
    let mut prev_pres: Option<Presentation> = None;
    let mut prev_coords: BTreeSet<String> = BTreeSet::new();
    let mut obs_coords: Vec<String> = Vec::new();

    for (idx, c) in corrs.iter().enumerate() {
        let lp = c
            .left_params
            .first()
            .map_or("before", |(name, _)| name.as_str());
        let rp = c
            .right_params
            .first()
            .map_or("after", |(name, _)| name.as_str());

        let mut has_map_or_lift = false;
        let mut mapped_left = BTreeSet::new();
        let mut target_after = BTreeSet::new();
        let mut explicit_maps: Vec<(String, String)> = Vec::new();
        for cl in &c.clauses {
            match cl {
                IrCorrClause::Map { left, right } => {
                    has_map_or_lift = true;
                    if let (Some(lf), Some(rf)) = (extract_field(left), extract_field(right)) {
                        mapped_left.insert(lf.clone());
                        target_after.insert(rf.clone());
                        explicit_maps.push((lf, rf));
                    }
                }
                IrCorrClause::Lift { field, expr, .. } => {
                    has_map_or_lift = true;
                    target_after.insert(field.clone());
                    collect_expr_fields(expr, lp, &mut mapped_left);
                }
                IrCorrClause::Domain(expr) => {
                    collect_expr_fields(expr, lp, &mut mapped_left);
                }
                _ => {}
            }
        }

        let mut before_coords = if idx == 0 {
            if !mapped_left.is_empty() {
                mapped_left
            } else {
                collect_param_fields(ctx.ir, c.left_params.first(), &BTreeSet::new())
            }
        } else {
            prev_coords.clone()
        };
        let mut after_coords = if has_map_or_lift && !target_after.is_empty() {
            target_after
        } else {
            collect_param_fields(ctx.ir, c.right_params.first(), &before_coords)
        };
        if before_coords.is_empty() {
            before_coords.insert("x".to_owned());
        }
        if after_coords.is_empty() {
            after_coords.extend(before_coords.iter().cloned());
        }

        let mut lift_map = BTreeMap::new();
        let mut domain_laws = Vec::new();
        let mut preserved_invs: Vec<&IrInvariant> = Vec::new();
        let mut translated_ops = Vec::new();
        let mut left_ops_seen = BTreeSet::new();
        let mut right_ops_seen = BTreeSet::new();

        for cl in &c.clauses {
            match cl {
                IrCorrClause::Lift { field, expr, .. } => {
                    after_coords.insert(field.clone());
                    let env = make_corr_env(ctx.ir, &c.module, &domain, lp, &before_coords);
                    match expr_to_poly(expr, &env, 0) {
                        Ok(pe) => {
                            lift_map.insert(field.clone(), pe);
                        }
                        Err(e) => {
                            return Ok(Some(poly_lower_err_to_migrate_corr(
                                e,
                                format!(
                                    "correspondence `{}` lift `{field}` lowering failed",
                                    c.qname
                                ),
                            )));
                        }
                    }
                }
                IrCorrClause::Domain(expr) => {
                    let env = make_corr_env(ctx.ir, &c.module, &domain, lp, &before_coords);
                    match formula_to_poly_equations(expr, &env) {
                        Ok(polys) => {
                            for (di, p) in polys.into_iter().enumerate() {
                                domain_laws.push(StateLaw {
                                    name: format!("dom_{idx}_{di}"),
                                    kind: LawKind::Semantic,
                                    polynomial: p,
                                    provenance: sref.clone(),
                                });
                            }
                        }
                        Err(e) => {
                            return Ok(Some(poly_lower_err_to_migrate_corr(
                                e,
                                format!(
                                    "correspondence `{}` domain clause lowering failed",
                                    c.qname
                                ),
                            )));
                        }
                    }
                }
                IrCorrClause::Preserve(tname) => {
                    if let Some(inv) = resolve_invariant_for_preserve(ctx.ir, &c.module, tname) {
                        preserved_invs.push(inv);
                    } else {
                        return Ok(Some(MigrateCorrOutcome::Undetermined(
                            ComposeUndetPayload::simple(
                                UndeterminedCode::ApplicabilityConditionNotMet,
                                format!(
                                    "correspondence `{}` preserve target `{tname}` is not a resolved invariant",
                                    c.qname
                                ),
                            ),
                        )));
                    }
                }
                IrCorrClause::Translate { from_op, to_ops } => {
                    right_ops_seen.insert(from_op.clone());
                    let from_scalar: Vec<String> = resolve_operation_ir(ctx.ir, &c.module, from_op)
                        .map(|op| {
                            op.params
                                .iter()
                                .filter(|(_, ty)| entity_or_arrow_qname(ty).is_none())
                                .map(|(pn, _)| pn.clone())
                                .collect()
                        })
                        .unwrap_or_default();
                    for t in to_ops {
                        left_ops_seen.insert(t.clone());
                    }
                    translated_ops.push(TranslatedWord {
                        after_operation: op_short_name(from_op),
                        steps: to_ops
                            .iter()
                            .map(|op_name| {
                                let arg_exprs = resolve_operation_ir(ctx.ir, &c.module, op_name)
                                    .map(|bop| {
                                        let b_scalar: Vec<&str> = bop
                                            .params
                                            .iter()
                                            .filter(|(_, ty)| entity_or_arrow_qname(ty).is_none())
                                            .map(|(pn, _)| pn.as_str())
                                            .collect();
                                        b_scalar
                                            .iter()
                                            .enumerate()
                                            .filter_map(|(ti, bp)| {
                                                if from_scalar.iter().any(|fp| fp == bp) {
                                                    Some(PolyExpr::arg(*bp))
                                                } else {
                                                    from_scalar.get(ti).map(PolyExpr::arg)
                                                }
                                            })
                                            .collect()
                                    })
                                    .unwrap_or_default();
                                TranslatedStep {
                                    before_operation: op_short_name(op_name),
                                    arg_exprs,
                                }
                            })
                            .collect(),
                        provenance: sref.clone(),
                    });
                }
                IrCorrClause::CheckWord {
                    name,
                    params: wparams,
                    steps: ws,
                } if idx + 1 == corrs.len() => {
                    let scalar_args = word_scalar_args(c, wparams);
                    let mut w_env = make_corr_env(ctx.ir, &c.module, &domain, rp, &after_coords);
                    for a_name in &scalar_args {
                        w_env
                            .var_polys
                            .insert(a_name.clone(), PolyExpr::arg(a_name));
                    }
                    let mut step_specs = Vec::with_capacity(ws.len());
                    for s in ws {
                        let mut arg_exprs = Vec::with_capacity(s.args.len());
                        for a in &s.args {
                            if is_entity_arg_expr(a, c, wparams) {
                                continue;
                            }
                            match expr_to_poly(a, &w_env, 0) {
                                Ok(pe) => arg_exprs.push(pe),
                                Err(e) => {
                                    return Ok(Some(poly_lower_err_to_migrate_corr(
                                        e,
                                        format!("check_word `{name}` arg lowering failed"),
                                    )));
                                }
                            }
                        }
                        step_specs.push(WordStepExpr {
                            operation: op_short_name(&s.op),
                            arg_exprs,
                        });
                    }
                    word_checks.push(WordCheckSpec {
                        name: name.clone(),
                        args: scalar_args,
                        steps: step_specs,
                        provenance: sref.clone(),
                    });
                }
                IrCorrClause::LiftWord {
                    name,
                    params: wparams,
                    steps: ws,
                    max_length,
                } if idx == 0 => {
                    let scalar_args = word_scalar_args(c, wparams);
                    let mut w_env = make_corr_env(ctx.ir, &c.module, &domain, lp, &before_coords);
                    for a_name in &scalar_args {
                        w_env
                            .var_polys
                            .insert(a_name.clone(), PolyExpr::arg(a_name));
                    }
                    let mut step_specs = Vec::with_capacity(ws.len());
                    for s in ws {
                        let mut arg_exprs = Vec::with_capacity(s.args.len());
                        for a in &s.args {
                            if is_entity_arg_expr(a, c, wparams) {
                                continue;
                            }
                            match expr_to_poly(a, &w_env, 0) {
                                Ok(pe) => arg_exprs.push(pe),
                                Err(e) => {
                                    return Ok(Some(poly_lower_err_to_migrate_corr(
                                        e,
                                        format!("lift_word `{name}` arg lowering failed"),
                                    )));
                                }
                            }
                        }
                        step_specs.push(WordStepExpr {
                            operation: op_short_name(&s.op),
                            arg_exprs,
                        });
                    }
                    old_word_lifts.push(OldWordLiftSpec {
                        name: name.clone(),
                        args: scalar_args,
                        target_steps: step_specs,
                        max_length: max_length.or(max_steps_eff).map(|v| v as usize),
                        provenance: sref.clone(),
                    });
                }
                _ => {}
            }
        }

        for (lf, rf) in &explicit_maps {
            if !lift_map.contains_key(rf) {
                lift_map.insert(rf.clone(), PolyExpr::state(lf));
            }
        }
        for c_name in &after_coords {
            if before_coords.contains(c_name) && !lift_map.contains_key(c_name) {
                lift_map.insert(c_name.clone(), PolyExpr::state(c_name));
            }
        }

        if idx == 0 {
            obs_coords = before_coords
                .intersection(&after_coords)
                .take(1)
                .cloned()
                .collect();
        }
        let stage_obs: Vec<String> = obs_coords
            .iter()
            .filter(|cn| before_coords.contains(*cn) || after_coords.contains(*cn))
            .cloned()
            .collect();

        let before_pres = if let Some(prev) = prev_pres {
            prev
        } else {
            match build_stage_pres(StagePresArgs {
                ir: ctx.ir,
                module_name: &c.module,
                name: &format!("Stage_{idx}_before"),
                domain: &domain,
                coords: &before_coords,
                obs_coords: &stage_obs,
                op_names: &left_ops_seen,
                preserved_invs: &preserved_invs,
                sref: sref.clone(),
                prov: prov.clone(),
            }) {
                Ok(p) => p,
                Err(outcome) => {
                    return Ok(Some(*outcome));
                }
            }
        };
        let after_pres = match build_stage_pres(StagePresArgs {
            ir: ctx.ir,
            module_name: &c.module,
            name: &format!("Stage_{}_after", idx + 1),
            domain: &domain,
            coords: &after_coords,
            obs_coords: &stage_obs,
            op_names: &right_ops_seen,
            preserved_invs: &preserved_invs,
            sref: sref.clone(),
            prov: prov.clone(),
        }) {
            Ok(p) => p,
            Err(outcome) => {
                return Ok(Some(*outcome));
            }
        };

        let mut sc_map: BTreeMap<String, PolyExpr> = BTreeMap::new();
        for (lf, rf) in &explicit_maps {
            if before_coords.contains(lf) && after_coords.contains(rf) {
                sc_map.insert(lf.clone(), PolyExpr::state(rf));
            }
        }
        for bc in &before_coords {
            if !sc_map.contains_key(bc) && after_coords.contains(bc) {
                sc_map.insert(bc.clone(), PolyExpr::state(bc));
            }
        }

        let comparison = ComparisonPair {
            before: before_pres,
            after: after_pres.clone(),
            state_comparisons: vec![StateComparison {
                after_phase: "Idle".to_owned(),
                before_phase: "Idle".to_owned(),
                map: sc_map,
                provenance: sref.clone(),
            }],
            word_translation: WordTranslation {
                entries: translated_ops,
            },
        };

        steps.push(TransferStepSpec {
            name: c.name.clone(),
            comparison,
            source_phase: "Idle".to_owned(),
            domain_laws,
            target_phase: "Idle".to_owned(),
            lift_map,
            provenance: sref.clone(),
        });

        prev_pres = Some(after_pres);
        prev_coords = after_coords;
    }

    let change_spec = ChangeSpec {
        name: "transfer_H".to_owned(),
        coeff_domain: domain.clone(),
        parameters: Vec::<ParamDecl>::new(),
        fixed: Vec::new(),
        editable: Vec::new(),
        provenance: prov.clone(),
    };
    let transfer_spec = TransferSpec {
        name: "migrate_transfer".to_owned(),
        steps: steps.clone(),
        word_checks,
        old_word_lifts,
        change_spec: change_spec.clone(),
        eval_condition: None,
        require_full_domain: req.require_full_domain,
        provenance: prov.clone(),
    };
    let transfer_out =
        match run_shigure_validated(ctx.ir, ctx.control, "transfer_validation", || {
            CheckedTransferTask::validate(transfer_spec)
        })
        .and_then(|checked_transfer| {
            run_shigure_guarded(ctx.ir, ctx.control, || {
                solve_transfer_task(&checked_transfer)
            })
        }) {
            Ok(o) => o,
            Err(EvalError::Interrupted { signal, detail }) => {
                return Ok(Some(MigrateCorrOutcome::Interrupted(signal, detail)));
            }
            Err(EvalError::Undetermined {
                code,
                limit_info,
                detail,
                missing_slots,
                guarded_operations,
            }) => {
                return Ok(Some(MigrateCorrOutcome::Undetermined(
                    ComposeUndetPayload::from_eval(
                        code,
                        limit_info,
                        missing_slots,
                        guarded_operations,
                        detail,
                    ),
                )));
            }
            Err(e) => return Err(eval_err_to_ir(e)),
        };

    let mut path_out = None;
    if let (Some(n_steps), Some(first), Some(last)) = (max_steps_eff, steps.first(), steps.last()) {
        let v_start = first.comparison.before.clone();
        let v_end = last.comparison.after.clone();
        let mut vertices = BTreeMap::from([(v_start.name.clone(), v_start.clone())]);
        vertices.insert(v_end.name.clone(), v_end.clone());
        let mut rules = Vec::new();
        for (si, st) in steps.iter().enumerate() {
            vertices.insert(
                st.comparison.before.name.clone(),
                st.comparison.before.clone(),
            );
            vertices.insert(
                st.comparison.after.name.clone(),
                st.comparison.after.clone(),
            );
            rules.push(OneStepRule {
                name: format!("step_{si}_{}", st.name),
                from_vertex: st.comparison.before.name.clone(),
                to_vertex: st.comparison.after.name.clone(),
                param_guards: Vec::new(),
                param_updates: BTreeMap::new(),
                morphism: StateMorphism::from_comparison_pair(&st.comparison),
                eval_condition: None,
                provenance: sref.clone(),
            });
        }
        let path_spec = PathSpec {
            name: "migrate_path".to_owned(),
            kind: PathKind::FixedProtocolChangePath,
            direction: MorphismDirection::TimeOrder,
            query_mode: PathQueryMode::Find,
            length: Some((n_steps as usize).min(steps.len().max(1))),
            vertices,
            rules,
            start: Some(ModelEndpoint {
                vertex: v_start.name,
                param_values: BTreeMap::new(),
            }),
            end: Some(ModelEndpoint {
                vertex: v_end.name,
                param_values: BTreeMap::new(),
            }),
            protocol: None,
            change_spec,
            eval_condition: None,
            provenance: prov,
        };
        let po = match run_shigure_validated(ctx.ir, ctx.control, "path_validation", || {
            archsig_shigure::ir::path::CheckedPathTask::validate(path_spec)
        })
        .and_then(|checked_path| {
            run_shigure_guarded(ctx.ir, ctx.control, || solve_path_task(&checked_path))
        }) {
            Ok(o) => o,
            Err(EvalError::Interrupted { signal, detail }) => {
                return Ok(Some(MigrateCorrOutcome::Interrupted(signal, detail)));
            }
            Err(EvalError::Undetermined {
                code,
                limit_info,
                detail,
                missing_slots,
                guarded_operations,
            }) => {
                return Ok(Some(MigrateCorrOutcome::Undetermined(
                    ComposeUndetPayload::from_eval(
                        code,
                        limit_info,
                        missing_slots,
                        guarded_operations,
                        detail,
                    ),
                )));
            }
            Err(e) => return Err(eval_err_to_ir(e)),
        };
        path_out = Some(po);
    }

    Ok(Some(MigrateCorrOutcome::Executed(
        Box::new(transfer_out),
        Box::new(path_out),
    )))
}

struct StagePresArgs<'a> {
    ir: &'a UnifiedIr,
    module_name: &'a str,
    name: &'a str,
    domain: &'a CoeffDomain,
    coords: &'a BTreeSet<String>,
    obs_coords: &'a [String],
    op_names: &'a BTreeSet<String>,
    preserved_invs: &'a [&'a IrInvariant],
    sref: Option<SourceRef>,
    prov: Provenance,
}

fn stage_err_msg(msg: String) -> Box<MigrateCorrOutcome> {
    Box::new(MigrateCorrOutcome::Undetermined(
        ComposeUndetPayload::simple(UndeterminedCode::ApplicabilityConditionNotMet, msg),
    ))
}

fn build_stage_pres(args: StagePresArgs<'_>) -> Result<Presentation, Box<MigrateCorrOutcome>> {
    let StagePresArgs {
        ir,
        module_name,
        name,
        domain,
        coords,
        obs_coords,
        op_names,
        preserved_invs,
        sref,
        prov,
    } = args;
    let obs_exprs: Vec<PolyExpr> = obs_coords
        .iter()
        .filter(|c| coords.contains(*c))
        .map(PolyExpr::state)
        .collect();
    let mut id_updates = BTreeMap::new();
    let mut coord_decls = Vec::new();
    for c in coords {
        coord_decls.push(CoordDecl::symbolic(c, "D"));
        id_updates.insert(c.clone(), PolyExpr::state(c));
    }

    // 実際の IrOperation の post_assigns / when_expr を多項式更新として低下
    let mut ops = Vec::with_capacity(op_names.len());
    for op_name in op_names {
        let ir_op = resolve_operation_ir(ir, module_name, op_name).map_err(stage_err_msg)?;
        ops.push(lower_ir_operation(
            ir,
            ir_op,
            domain,
            coords,
            &id_updates,
            sref.clone(),
        )?);
    }

    // Preserve 指定不変条件および段階に閉じた必須不変条件を state_laws へ低下
    let mut state_laws = Vec::new();
    for inv in preserved_invs {
        if !inv.scalar_params.is_empty() {
            return Err(stage_err_msg(format!(
                "preserve invariant `{}` with scalar parameters is not supported",
                inv.qname
            )));
        }
        if inv.when_expr.is_some() {
            return Err(stage_err_msg(format!(
                "migrate does not support conditional `when` guard on preserved invariant `{}`",
                inv.qname
            )));
        }
        if inv.entity_params.len() != 1 {
            return Err(stage_err_msg(format!(
                "preserve invariant `{}` must have 1 entity parameter",
                inv.qname
            )));
        }
        let (ep, _) = &inv.entity_params[0];
        if inv.support_fields.iter().all(|(_, f)| coords.contains(f)) {
            let env = make_corr_env(ir, &inv.module, domain, ep, coords);
            let polys = formula_to_poly_equations(&inv.body, &env).map_err(|e| {
                Box::new(poly_lower_err_to_migrate_corr(
                    e,
                    format!("preserve invariant `{}` lowering failed", inv.qname),
                ))
            })?;
            for (ei, poly) in polys.into_iter().enumerate() {
                state_laws.push(StateLaw {
                    name: format!("{}_{ei}", inv.name),
                    kind: LawKind::Semantic,
                    polynomial: poly,
                    provenance: sref.clone(),
                });
            }
        }
    }

    Ok(Presentation {
        name: name.to_owned(),
        coeff_domain: domain.clone(),
        sorts: vec![SortDecl {
            name: "D".to_owned(),
            rank: 1,
            coeff_domain: domain.clone(),
            provenance: sref.clone(),
        }],
        phases: vec![PhaseDecl {
            name: "Idle".to_owned(),
            coords: coord_decls,
            state_laws,
            provenance: sref.clone(),
        }],
        operations: ops,
        observations: if obs_exprs.is_empty() {
            Vec::new()
        } else {
            vec![ObservationDecl {
                name: "obs".to_owned(),
                phase: "Idle".to_owned(),
                components: obs_exprs,
                provenance: sref,
            }]
        },
        provenance: prov,
    })
}

fn lower_ir_operation(
    ir: &UnifiedIr,
    ir_op: &IrOperation,
    domain: &CoeffDomain,
    stage_coords: &BTreeSet<String>,
    id_updates: &BTreeMap<String, PolyExpr>,
    sref: Option<SourceRef>,
) -> Result<OperationDecl, Box<MigrateCorrOutcome>> {
    let mut entity_params = BTreeSet::new();
    let mut field_vars = BTreeMap::new();
    let mut arg_vars = BTreeMap::new();
    let mut op_args = Vec::new();
    for (pn, ty) in &ir_op.params {
        if entity_or_arrow_qname(ty).is_some() {
            entity_params.insert(pn.clone());
            for c in stage_coords {
                field_vars.insert((pn.clone(), c.clone()), PolyExpr::state(c));
            }
        } else {
            arg_vars.insert(pn.clone(), PolyExpr::arg(pn));
            op_args.push((pn.clone(), "D".to_owned()));
        }
    }
    let env = PolyLowerEnv {
        ir,
        snapshot_id: None,
        module_name: &ir_op.module,
        domain: domain.clone(),
        var_polys: BTreeMap::new(),
        entity_params,
        field_vars,
        post_field_vars: BTreeMap::new(),
        arg_vars,
    };

    let mut updates = id_updates.clone();
    for pa in &ir_op.post_assigns {
        if stage_coords.contains(&pa.field) {
            let pe = expr_to_poly(&pa.value, &env, 0).map_err(|e| {
                Box::new(poly_lower_err_to_migrate_corr(
                    e,
                    format!(
                        "operation `{}` post-assign `{}` lowering failed",
                        ir_op.qname, pa.field
                    ),
                ))
            })?;
            updates.insert(pa.field.clone(), pe);
        }
    }

    let mut domain_laws = Vec::new();
    if let Some(w) = &ir_op.when_expr {
        let polys = formula_to_poly_equations(w, &env).map_err(|e| {
            Box::new(poly_lower_err_to_migrate_corr(
                e,
                format!("operation `{}` guard lowering failed", ir_op.qname),
            ))
        })?;
        for (wi, p) in polys.into_iter().enumerate() {
            domain_laws.push(StateLaw {
                name: format!("{}_guard_{wi}", ir_op.name),
                kind: LawKind::Semantic,
                polynomial: p,
                provenance: sref.clone(),
            });
        }
    }

    Ok(OperationDecl {
        name: ir_op.name.clone(),
        source_phase: "Idle".to_owned(),
        target_phase: "Idle".to_owned(),
        args: op_args,
        domain_laws,
        updates,
        provenance: sref,
    })
}

fn op_short_name(name: &str) -> String {
    name.rsplit('.').next().unwrap_or(name).to_owned()
}

fn resolve_operation_ir<'a>(
    ir: &'a UnifiedIr,
    module_name: &str,
    target: &str,
) -> Result<&'a IrOperation, String> {
    if let Some(op) = ir.operation_system.operations.get(target) {
        return Ok(op);
    }
    let qn = format!("{module_name}.{target}");
    if let Some(op) = ir.operation_system.operations.get(&qn) {
        return Ok(op);
    }
    let matches: Vec<&IrOperation> = ir
        .operation_system
        .operations
        .values()
        .filter(|o| o.name == target)
        .collect();
    match matches.len() {
        1 => Ok(matches[0]),
        0 => Err(format!(
            "unknown operation `{target}` in correspondence transfer"
        )),
        _ => Err(format!(
            "ambiguous operation `{target}` in correspondence transfer"
        )),
    }
}

fn resolve_invariant_for_preserve<'a>(
    ir: &'a UnifiedIr,
    module_name: &str,
    target: &str,
) -> Option<&'a IrInvariant> {
    if let Some(inv) = ir.constraint_system.invariants.get(target) {
        return Some(inv);
    }
    let qn = format!("{module_name}.{target}");
    if let Some(inv) = ir.constraint_system.invariants.get(&qn) {
        return Some(inv);
    }
    let matches: Vec<_> = ir
        .constraint_system
        .invariants
        .values()
        .filter(|i| i.name == target)
        .collect();
    (matches.len() == 1).then(|| matches[0])
}

fn infer_corr_domain(ir: &UnifiedIr, corrs: &[&IrCorrespondence]) -> Result<CoeffDomain, String> {
    let mut exprs = Vec::new();
    let mut params = Vec::new();
    for c in corrs {
        for p in &c.params {
            if !params.iter().any(|(n, _)| n == &p.0) {
                params.push(p.clone());
            }
        }
        for cl in &c.clauses {
            match cl {
                IrCorrClause::Lift { expr, .. } | IrCorrClause::Domain(expr) => {
                    exprs.push(expr);
                }
                _ => {}
            }
        }
    }
    if exprs.is_empty() {
        return Ok(CoeffDomain::Q);
    }
    let mod_name = corrs.first().map_or("", |c| c.module.as_str());
    detect_coeff_domain(&exprs, &params, ir, mod_name).map_err(|e| e.message())
}

fn extract_field(e: &TypedExpr) -> Option<String> {
    match &e.kind {
        TypedExprKind::FieldAccess { field, .. } => Some(field.clone()),
        _ => None,
    }
}

fn collect_expr_fields(e: &TypedExpr, param_name: &str, out: &mut BTreeSet<String>) {
    visit_typed_expr(e, &mut |node| {
        if let TypedExprKind::FieldAccess { target, field, .. } = &node.kind
            && let TypedExprKind::Var(v) = &target.kind
            && v == param_name
        {
            out.insert(field.clone());
        }
    });
}

fn word_scalar_args(corr: &IrCorrespondence, wparams: &[(String, ResolvedType)]) -> Vec<String> {
    wparams
        .iter()
        .filter(|(name, ty)| {
            !corr.left_params.iter().any(|(lp, _)| lp == name)
                && !corr.right_params.iter().any(|(rp, _)| rp == name)
                && entity_or_arrow_qname(ty).is_none()
        })
        .map(|(name, _)| name.clone())
        .collect()
}

fn is_entity_arg_expr(
    e: &TypedExpr,
    corr: &IrCorrespondence,
    wparams: &[(String, ResolvedType)],
) -> bool {
    if let TypedExprKind::Var(v) = &e.kind {
        return corr.left_params.iter().any(|(p, _)| p == v)
            || corr.right_params.iter().any(|(p, _)| p == v)
            || wparams
                .iter()
                .any(|(p, ty)| p == v && entity_or_arrow_qname(ty).is_some());
    }
    false
}

fn collect_param_fields(
    ir: &UnifiedIr,
    param: Option<&(String, ResolvedType)>,
    fallback: &BTreeSet<String>,
) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    if let Some((_, ty)) = param
        && let Some(tname) = entity_or_arrow_qname(ty)
        && let Some(ent) = ir.object_model.entities.get(tname)
    {
        for fdecl in &ent.fields {
            out.insert(fdecl.name.clone());
        }
    }
    if out.is_empty() {
        out.extend(fallback.iter().cloned());
    }
    out
}

fn make_corr_env<'a>(
    ir: &'a UnifiedIr,
    module_name: &'a str,
    domain: &CoeffDomain,
    param_name: &str,
    fields: &BTreeSet<String>,
) -> PolyLowerEnv<'a> {
    let fvars = fields
        .iter()
        .map(|f| ((param_name.to_owned(), f.clone()), PolyExpr::state(f)))
        .collect();
    PolyLowerEnv {
        ir,
        snapshot_id: None,
        module_name,
        domain: domain.clone(),
        var_polys: BTreeMap::new(),
        entity_params: BTreeSet::from([param_name.to_owned()]),
        field_vars: fvars,
        post_field_vars: BTreeMap::new(),
        arg_vars: BTreeMap::new(),
    }
}
