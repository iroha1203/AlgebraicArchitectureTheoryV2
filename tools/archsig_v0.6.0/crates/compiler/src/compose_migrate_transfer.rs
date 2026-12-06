//! `compose --migrate` 用多段 `correspondence` 状態移送（`transfer`）および経路（`path`）構築。

use crate::compose::{ComposeRequest, resolve_correspondence_ir};
use crate::poly_lower::{PolyLowerEnv, detect_coeff_domain, expr_to_poly};
use crate::shigure_bridge::{
    CompileCtx, build_shigure_provenance, eval_err_to_ir, run_shigure_guarded,
};
use archsig_common::control::Signal;
use archsig_eval::EvalError;
use archsig_ir::{IrCorrespondence, IrError, IrResult, UnifiedIr};
use archsig_lang::ast::expr::{Expr, ExprKind};
use archsig_lang::ast::law::CorrClause;
use archsig_shigure::ir::change::{ChangeSpec, ParamDecl};
use archsig_shigure::ir::morphism::{MorphismDirection, StateMorphism};
use archsig_shigure::ir::path::{ModelEndpoint, OneStepRule, PathKind, PathQueryMode, PathSpec};
use archsig_shigure::ir::presentation::{
    ComparisonPair, CoordDecl, LawKind, ObservationDecl, OperationDecl, PhaseDecl, Presentation,
    SortDecl, StateComparison, StateLaw, TranslatedStep, TranslatedWord, WordTranslation,
};
use archsig_shigure::ir::provenance::MathClause;
use archsig_shigure::ir::result::ShigureOutcome;
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use archsig_shigure::ir::transfer::{
    CheckedTransferTask, OldWordLiftSpec, TransferSpec, TransferStepSpec, WordCheckSpec,
    WordStepExpr,
};
use archsig_shigure::{solve_path_task, solve_transfer_task};
use num_bigint::BigInt;
use std::collections::{BTreeMap, BTreeSet};

pub(crate) enum MigrateCorrOutcome {
    Executed(Box<ShigureOutcome>, Box<Option<ShigureOutcome>>),
    Unbounded(String),
    Interrupted(Signal, String),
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

    // 無界 `lift_word` 検査
    for c in &corrs {
        for cl in &c.raw_ast.clauses {
            if let CorrClause::LiftWord {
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

    let domain = infer_corr_domain(ctx.ir, &corrs);
    let mut prov = build_shigure_provenance(ctx.ir, vec![MathClause::G140G1]);
    if prov.origins.is_empty() {
        prov = archsig_shigure::ir::provenance::Provenance::default();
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
            .raw_ast
            .left_params
            .first()
            .map_or("before", |p| p.name.as_str());
        let rp = c
            .raw_ast
            .right_params
            .first()
            .map_or("after", |p| p.name.as_str());

        let extract_field = |e: &Expr| -> Option<String> {
            match &e.kind {
                ExprKind::FieldAccess { field, .. } => Some(field.clone()),
                _ => None,
            }
        };
        let mut has_map_or_lift = false;
        let mut mapped_left = BTreeSet::new();
        let mut target_after = BTreeSet::new();
        for cl in &c.raw_ast.clauses {
            match cl {
                CorrClause::Map { left, right, .. } => {
                    has_map_or_lift = true;
                    if let Some(lf) = extract_field(left) {
                        mapped_left.insert(lf);
                    }
                    if let Some(rf) = extract_field(right) {
                        target_after.insert(rf);
                    }
                }
                CorrClause::Lift { field, .. } => {
                    has_map_or_lift = true;
                    target_after.insert(field.clone());
                }
                _ => {}
            }
        }

        let mut before_coords = if idx == 0 {
            if !mapped_left.is_empty() {
                mapped_left
            } else {
                collect_param_fields(ctx.ir, c.raw_ast.left_params.first(), &BTreeSet::new())
            }
        } else {
            prev_coords.clone()
        };
        let mut after_coords = if has_map_or_lift && !target_after.is_empty() {
            target_after
        } else {
            collect_param_fields(ctx.ir, c.raw_ast.right_params.first(), &before_coords)
        };

        let mut lift_map = BTreeMap::new();
        let mut domain_laws = Vec::new();
        let mut translated_ops = Vec::new();
        let mut left_ops_seen = BTreeSet::new();
        let mut right_ops_seen = BTreeSet::new();

        for cl in &c.raw_ast.clauses {
            match cl {
                CorrClause::Lift { field, expr, .. } => {
                    after_coords.insert(field.clone());
                    let env = make_corr_env(ctx.ir, &c.module, &domain, lp, &before_coords);
                    if let Ok(pe) = expr_to_poly(expr, &env, 0) {
                        lift_map.insert(field.clone(), pe);
                    }
                }
                CorrClause::Domain { expr, .. } => {
                    let env = make_corr_env(ctx.ir, &c.module, &domain, lp, &before_coords);
                    if let Ok(polys) = crate::poly_lower::formula_to_poly_equations(expr, &env) {
                        for (di, p) in polys.into_iter().enumerate() {
                            domain_laws.push(StateLaw {
                                name: format!("dom_{idx}_{di}"),
                                kind: LawKind::Semantic,
                                polynomial: p,
                                provenance: sref.clone(),
                            });
                        }
                    }
                }
                CorrClause::Translate {
                    from_op, to_ops, ..
                } => {
                    right_ops_seen.insert(from_op.clone());
                    for t in to_ops {
                        left_ops_seen.insert(t.clone());
                    }
                    translated_ops.push(TranslatedWord {
                        after_operation: from_op.clone(),
                        steps: to_ops
                            .iter()
                            .map(|op| TranslatedStep {
                                before_operation: op.clone(),
                                arg_exprs: Vec::new(),
                            })
                            .collect(),
                        provenance: sref.clone(),
                    });
                }
                CorrClause::CheckWord {
                    name, steps: ws, ..
                } if idx + 1 == corrs.len() => {
                    word_checks.push(WordCheckSpec {
                        name: name.clone(),
                        args: Vec::new(),
                        steps: ws
                            .iter()
                            .map(|s| WordStepExpr {
                                operation: s.op.clone(),
                                arg_exprs: Vec::new(),
                            })
                            .collect(),
                        provenance: sref.clone(),
                    });
                }
                CorrClause::LiftWord {
                    name,
                    steps: ws,
                    max_length,
                    ..
                } if idx == 0 => {
                    old_word_lifts.push(OldWordLiftSpec {
                        name: name.clone(),
                        args: Vec::new(),
                        target_steps: ws
                            .iter()
                            .map(|s| WordStepExpr {
                                operation: s.op.clone(),
                                arg_exprs: Vec::new(),
                            })
                            .collect(),
                        max_length: max_length.or(max_steps_eff).map(|v| v as usize),
                        provenance: sref.clone(),
                    });
                }
                _ => {}
            }
        }

        if before_coords.is_empty() {
            before_coords.insert("x".to_owned());
        }
        if after_coords.is_empty() {
            after_coords.extend(before_coords.iter().cloned());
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
            .filter(|c| before_coords.contains(*c) || after_coords.contains(*c))
            .cloned()
            .collect();

        let before_pres = prev_pres.unwrap_or_else(|| {
            build_stage_pres(
                &format!("Stage_{idx}_before"),
                &domain,
                &before_coords,
                &stage_obs,
                &left_ops_seen,
                sref.clone(),
                prov.clone(),
            )
        });
        let after_pres = build_stage_pres(
            &format!("Stage_{}_after", idx + 1),
            &domain,
            &after_coords,
            &stage_obs,
            &right_ops_seen,
            sref.clone(),
            prov.clone(),
        );

        let sc_map: BTreeMap<String, PolyExpr> = before_coords
            .iter()
            .filter_map(|bc| {
                if after_coords.contains(bc) {
                    Some((bc.clone(), PolyExpr::state(bc)))
                } else {
                    None
                }
            })
            .collect();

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
        let _ = rp;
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
    let checked_transfer = CheckedTransferTask::validate(transfer_spec)
        .map_err(|e| IrError::invalid("transfer_validation", e.to_string()))?;
    let transfer_out = match run_shigure_guarded(ctx.ir, ctx.control, || {
        solve_transfer_task(&checked_transfer)
    }) {
        Ok(o) => o,
        Err(EvalError::Interrupted { signal, detail }) => {
            return Ok(Some(MigrateCorrOutcome::Interrupted(signal, detail)));
        }
        Err(e) => return Err(eval_err_to_ir(e)),
    };

    // 明示段数 `max_steps` による `PathSpec` 一段変更経路検算（全ステップ長一致検証）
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
        if let Ok(checked_path) = archsig_shigure::ir::path::CheckedPathTask::validate(path_spec) {
            let po =
                match run_shigure_guarded(ctx.ir, ctx.control, || solve_path_task(&checked_path)) {
                    Ok(o) => o,
                    Err(EvalError::Interrupted { signal, detail }) => {
                        return Ok(Some(MigrateCorrOutcome::Interrupted(signal, detail)));
                    }
                    Err(e) => return Err(eval_err_to_ir(e)),
                };
            path_out = Some(po);
        }
    }

    Ok(Some(MigrateCorrOutcome::Executed(
        Box::new(transfer_out),
        Box::new(path_out),
    )))
}

fn infer_corr_domain(ir: &UnifiedIr, corrs: &[&IrCorrespondence]) -> CoeffDomain {
    let mut exprs = Vec::new();
    let mut params = Vec::new();
    for c in corrs {
        for p in &c.params {
            if !params.iter().any(|(n, _)| n == &p.0) {
                params.push(p.clone());
            }
        }
        for cl in &c.raw_ast.clauses {
            match cl {
                CorrClause::Lift { expr, .. } | CorrClause::Domain { expr, .. } => {
                    exprs.push(expr);
                }
                _ => {}
            }
        }
    }
    let mod_name = corrs.first().map_or("", |c| c.module.as_str());
    detect_coeff_domain(&exprs, &params, ir, mod_name)
        .ok()
        .unwrap_or(CoeffDomain::Q)
}

fn collect_param_fields(
    ir: &UnifiedIr,
    param: Option<&archsig_lang::ast::types::Param>,
    fallback: &BTreeSet<String>,
) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    if let Some(p) = param
        && let archsig_lang::ast::types::TypeExprKind::Named(ref_t) = &p.ty.kind
    {
        let tname = ref_t.joined();
        for (qname, ent) in &ir.object_model.entities {
            if qname == &tname || qname.ends_with(&format!(".{tname}")) {
                for fdecl in &ent.fields {
                    out.insert(fdecl.name.clone());
                }
            }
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

fn build_stage_pres(
    name: &str,
    domain: &CoeffDomain,
    coords: &BTreeSet<String>,
    obs_coords: &[String],
    op_names: &BTreeSet<String>,
    sref: Option<archsig_shigure::ir::provenance::SourceRef>,
    prov: archsig_shigure::ir::provenance::Provenance,
) -> Presentation {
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
    let ops = op_names
        .iter()
        .map(|op| OperationDecl {
            name: op.clone(),
            source_phase: "Idle".to_owned(),
            target_phase: "Idle".to_owned(),
            args: Vec::new(),
            domain_laws: Vec::new(),
            updates: id_updates.clone(),
            provenance: sref.clone(),
        })
        .collect();
    let _ = ScalarLit::Z(BigInt::from(0));
    Presentation {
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
            state_laws: Vec::new(),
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
    }
}
