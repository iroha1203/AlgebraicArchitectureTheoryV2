//! `compose --migrate` 用 `ProtocolExecutionSpec`（`EnlargedProtocolExecutionPath`）接続（P5.2）。

use crate::poly_lower::{
    PolyLowerEnv, expr_to_poly, formula_to_poly_equations, provenance_to_source_ref,
};
use crate::shigure_bridge::{
    CompileCtx, build_shigure_provenance, run_shigure_guarded, run_shigure_validated,
};
use archsig_common::control::Signal;
use archsig_eval::EvalError;
use archsig_ir::{IrMigration, IrMigrationClause, IrOperation, IrResult, UnifiedIr};
use archsig_lang::check::schema::ResolvedType;
use archsig_lang::typed::{TypedExpr, TypedExprKind};
use archsig_shigure::ir::change::{ChangeSpec, ParamDecl};
use archsig_shigure::ir::morphism::MorphismDirection;
use archsig_shigure::ir::path::{
    CheckedPathTask, PathKind, PathQueryMode, PathSpec, ProtocolExecutionSpec,
};
use archsig_shigure::ir::presentation::{
    ComparisonPair, CoordDecl, LawKind, OperationDecl, PhaseDecl, Presentation, SortDecl,
    StateComparison, StateLaw, TranslatedStep, TranslatedWord, WordTranslation,
};
use archsig_shigure::ir::provenance::MathClause;
use archsig_shigure::ir::result::morphism_flow::{
    PathOutcomeDetail, PathOutcomeKind, RejectedPathCandidate, RestoredPath,
};
use archsig_shigure::ir::result::{SolverDetail, SolverOutcome, Verdict as ShVerdict};
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr};
use archsig_shigure::solve_path_task;
use std::collections::{BTreeMap, BTreeSet};

pub(crate) struct MigrateProtocolOutcome {
    pub(crate) outcome: SolverOutcome,
    pub(crate) direct_switch_outcome: Option<SolverOutcome>,
    pub(crate) direct_switch_rejected: bool,
    pub(crate) has_direct_declared: bool,
    pub(crate) rejected_direct_step_ids: BTreeSet<String>,
    pub(crate) valid_step_sequences: Vec<Vec<String>>,
    pub(crate) valid_step_ids: BTreeSet<String>,
    pub(crate) rejected_step_sequences: BTreeSet<Vec<String>>,
    pub(crate) checked_lengths: Vec<usize>,
}

pub(crate) enum MigrateProtoExec {
    None,
    Ready(Box<MigrateProtocolOutcome>),
    Inapplicable(String),
    Undetermined(Box<crate::compose::ComposeUndetPayload>),
    Interrupted(Signal, String),
}

fn poly_lower_err_to_migrate_proto(
    err: crate::poly_lower::PolyLowerError,
    inapplicable_msg: String,
) -> MigrateProtoExec {
    use crate::poly_lower::PolyLowerError;
    match err {
        PolyLowerError::Cancelled { signal, detail } => {
            MigrateProtoExec::Interrupted(signal, detail)
        }
        PolyLowerError::ResourceLimitExceeded { info, detail } => {
            MigrateProtoExec::Undetermined(crate::compose::ComposeUndetPayload::from_eval(
                archsig_ir::UndeterminedCode::ResourceLimitExceeded,
                Some(info),
                BTreeSet::new(),
                Vec::new(),
                detail,
            ))
        }
        PolyLowerError::Unobserved(slots) => {
            MigrateProtoExec::Undetermined(crate::compose::ComposeUndetPayload::from_eval(
                archsig_ir::UndeterminedCode::UnobservedDependency,
                None,
                crate::shigure_bridge::raw_slots_to_keys(None, &slots),
                Vec::new(),
                inapplicable_msg,
            ))
        }
        PolyLowerError::UnsupportedCoeffDomain(_) => {
            MigrateProtoExec::Undetermined(crate::compose::ComposeUndetPayload::simple(
                archsig_ir::UndeterminedCode::UnsupportedCoeffRing,
                inapplicable_msg,
            ))
        }
        PolyLowerError::NonPolynomial(_)
        | PolyLowerError::EqualityExpected(_)
        | PolyLowerError::Nonlinear(_) => MigrateProtoExec::Inapplicable(inapplicable_msg),
    }
}

struct ProtoPhaseInfo {
    id: String,
    when_expr: Option<TypedExpr>,
}

struct ProtoStepInfo {
    id: String,
    from_phase: String,
    to_phase: String,
    via: Option<String>,
}

/// `migration` にフェーズ不変条件 (`when`) または操作指定 (`via`) が含まれる場合、
/// SHIGURE `PathKind::EnlargedProtocolExecutionPath` (`ProtocolExecutionSpec`) を実行する。
pub(crate) fn run_migrate_protocol(
    ctx: &CompileCtx<'_>,
    mig: &IrMigration,
    start_phase_opt: Option<&str>,
    end_phase_opt: Option<&str>,
    eff_max_steps: usize,
    width_excluded_steps: &BTreeSet<String>,
) -> IrResult<MigrateProtoExec> {
    let mut phases: Vec<ProtoPhaseInfo> = Vec::new();
    let mut steps: Vec<ProtoStepInfo> = Vec::new();
    for cl in &mig.clauses {
        match cl {
            IrMigrationClause::Phase { id, when_expr, .. } => {
                phases.push(ProtoPhaseInfo {
                    id: id.clone(),
                    when_expr: when_expr.clone(),
                });
            }
            IrMigrationClause::Step {
                id,
                from_phase,
                to_phase,
                via,
                ..
            } => {
                if let (Some(fp), Some(tp)) = (from_phase, to_phase) {
                    steps.push(ProtoStepInfo {
                        id: id.clone(),
                        from_phase: fp.clone(),
                        to_phase: tp.clone(),
                        via: via.clone(),
                    });
                }
            }
            _ => {}
        }
    }

    let has_phase_guards = phases.iter().any(|p| p.when_expr.is_some());
    let has_via_ops = steps.iter().any(|s| s.via.is_some());
    if phases.len() < 2 || (!has_phase_guards && !has_via_ops) || steps.is_empty() {
        return Ok(MigrateProtoExec::None);
    }

    let start_phase = start_phase_opt
        .map(str::to_owned)
        .unwrap_or_else(|| phases[0].id.clone());
    let end_phase = end_phase_opt
        .map(str::to_owned)
        .unwrap_or_else(|| phases[phases.len() - 1].id.clone());

    let domain = CoeffDomain::Q;
    let entity_params: BTreeSet<String> = mig
        .params
        .iter()
        .filter(|(_, ty)| is_entity_ty(ty))
        .map(|(n, _)| n.clone())
        .collect();

    let multi_entity = entity_params.len() > 1;
    let mig_param_by_type = map_unique_param_by_type(&mig.params);
    let mut coord_map: BTreeMap<(String, String), String> = BTreeMap::new();
    let mut reg_coord = |ep: &str, field: &str| {
        let key = if multi_entity {
            format!("{ep}__{field}")
        } else {
            field.to_owned()
        };
        coord_map
            .entry((ep.to_owned(), field.to_owned()))
            .or_insert(key);
    };

    for ph in &phases {
        if let Some(w) = &ph.when_expr {
            let mut pairs = Vec::new();
            collect_param_field_pairs(w, &mut pairs);
            for (ep, f) in pairs {
                let canonical_ep = resolve_mig_param(&ep, None, &entity_params, &mig_param_by_type);
                reg_coord(&canonical_ep, &f);
            }
        }
    }
    for cl in &mig.clauses {
        if let IrMigrationClause::Step {
            id: step_id,
            via,
            changes,
            ..
        } = cl
        {
            for (target, _, f) in changes {
                let Some(canonical_ep) =
                    resolve_mig_param_strict(target, None, &entity_params, &mig_param_by_type)
                else {
                    return Ok(MigrateProtoExec::Inapplicable(format!(
                        "migration step `{step_id}` change target `{target}` cannot be uniquely bound to migration entity parameters [{}]",
                        entity_params.iter().cloned().collect::<Vec<_>>().join(", ")
                    )));
                };
                reg_coord(&canonical_ep, f);
            }
            if let Some(via_name) = via {
                let op_opt = match resolve_op_checked(ctx.ir, &mig.module, via_name) {
                    Ok(op) => Some(op),
                    Err(OpResolveErr::Ambiguous(msg)) => {
                        return Ok(MigrateProtoExec::Inapplicable(format!(
                            "migration step `{step_id}`: {msg}"
                        )));
                    }
                    Err(OpResolveErr::Unknown) => None,
                };
                if let Some(op) = op_opt {
                    let op_param_tys = map_param_types(&op.params);
                    for (op_pname, op_pty) in &op.params {
                        if is_entity_ty(op_pty)
                            && resolve_mig_param_strict(
                                op_pname,
                                Some(op_pty),
                                &entity_params,
                                &mig_param_by_type,
                            )
                            .is_none()
                        {
                            return Ok(MigrateProtoExec::Inapplicable(format!(
                                "migration step `{step_id}` via `{via_name}` has ambiguous entity parameter `{op_pname}` for same-type migration parameters [{}]; align parameter names with the migration declaration",
                                entity_params.iter().cloned().collect::<Vec<_>>().join(", ")
                            )));
                        }
                    }
                    for pa in &op.post_assigns {
                        let op_ty = op_param_tys.get(pa.target.as_str()).copied();
                        let Some(canonical_ep) = resolve_mig_param_strict(
                            &pa.target,
                            op_ty,
                            &entity_params,
                            &mig_param_by_type,
                        ) else {
                            return Ok(MigrateProtoExec::Inapplicable(format!(
                                "migration step `{step_id}` via `{via_name}` post-assigns ambiguous entity parameter `{}`",
                                pa.target
                            )));
                        };
                        reg_coord(&canonical_ep, &pa.field);
                    }
                    if let Some(w) = &op.when_expr {
                        let mut pairs = Vec::new();
                        collect_param_field_pairs(w, &mut pairs);
                        for (op_ep, f) in pairs {
                            let op_ty = op_param_tys.get(op_ep.as_str()).copied();
                            let Some(canonical_ep) = resolve_mig_param_strict(
                                &op_ep,
                                op_ty,
                                &entity_params,
                                &mig_param_by_type,
                            ) else {
                                return Ok(MigrateProtoExec::Inapplicable(format!(
                                    "migration step `{step_id}` via `{via_name}` guard references ambiguous entity parameter `{op_ep}`"
                                )));
                            };
                            reg_coord(&canonical_ep, &f);
                        }
                    }
                }
            }
        }
    }
    let mut coord_names: BTreeSet<String> = coord_map.values().cloned().collect();
    if coord_names.is_empty() {
        coord_names.insert("_state".to_owned());
    }

    let mut prov = build_shigure_provenance(ctx.ir, vec![MathClause::G140P5Dot2]);
    let sref = ctx
        .ir
        .object_model
        .origins
        .values()
        .next()
        .map(provenance_to_source_ref);
    if prov.origins.is_empty()
        && let Some(sr) = &sref
    {
        prov.origins.push(sr.clone());
    }

    let coord_decls: Vec<CoordDecl> = coord_names
        .iter()
        .map(|c| CoordDecl::symbolic(c.clone(), "D"))
        .collect();
    let id_updates: BTreeMap<String, PolyExpr> = coord_names
        .iter()
        .map(|c| (c.clone(), PolyExpr::state(c)))
        .collect();
    let sc_map: BTreeMap<String, PolyExpr> = coord_names
        .iter()
        .map(|c| (c.clone(), PolyExpr::state(c)))
        .collect();

    let before_pres = Presentation {
        name: "ProtoBefore".to_owned(),
        coeff_domain: domain.clone(),
        sorts: vec![SortDecl {
            name: "D".to_owned(),
            rank: 1,
            coeff_domain: domain.clone(),
            provenance: sref.clone(),
        }],
        phases: vec![PhaseDecl {
            name: start_phase.clone(),
            coords: coord_decls.clone(),
            state_laws: Vec::new(),
            provenance: sref.clone(),
        }],
        operations: Vec::new(),
        observations: Vec::new(),
        provenance: prov.clone(),
    };

    let mut phase_laws_map: BTreeMap<String, Vec<StateLaw>> = BTreeMap::new();
    for ph in &phases {
        let mut laws = Vec::new();
        if let Some(w) = &ph.when_expr {
            let env = make_proto_env(&ProtoEnvArgs {
                ir: ctx.ir,
                domain: &domain,
                entity_params: &entity_params,
                coord_map: &coord_map,
                own_params: &mig.params,
                mig_entities: &entity_params,
                unique_by_type: &mig_param_by_type,
            });
            let polys = match lower_proto_formula_with_discrete(w, &env) {
                Ok(p) => p,
                Err(e) => {
                    let msg = match &e {
                        crate::poly_lower::PolyLowerError::EqualityExpected(_) => format!(
                            "phase `{}` `when` clause contains an inequality (`<`/`<=`/`>`/`>=`) not supported by polynomial equality protocol lowering",
                            ph.id
                        ),
                        _ => format!(
                            "phase `{}` `when` clause requires polynomial equality (or Bool/finite nullary data enum equality) for protocol lowering: {}",
                            ph.id,
                            e.message()
                        ),
                    };
                    return Ok(poly_lower_err_to_migrate_proto(e, msg));
                }
            };
            for (li, poly) in polys.into_iter().enumerate() {
                laws.push(StateLaw {
                    name: format!("{}_law_{li}", ph.id),
                    kind: LawKind::Semantic,
                    polynomial: poly,
                    provenance: sref.clone(),
                });
            }
        }
        phase_laws_map.insert(ph.id.clone(), laws);
    }

    let mut ops_declared: Vec<OperationDecl> = Vec::new();
    let mut allowed_ops: Vec<String> = Vec::new();
    let mut width_rejected_candidates: Vec<RejectedPathCandidate> = Vec::new();
    for st in &steps {
        if width_excluded_steps.contains(&st.id) {
            width_rejected_candidates.push(RejectedPathCandidate {
                steps: vec![st.id.clone()],
                failed_step: 1,
                intermediate_state: BTreeMap::new(),
                residuals: Vec::new(),
                reason: format!(
                    "step `{}` excluded because width exceeds max_concurrent_changes",
                    st.id
                ),
            });
            continue;
        }
        let mut updates = id_updates.clone();
        let mut domain_laws = Vec::new();
        if let Some(via_name) = &st.via {
            let op = match resolve_op_checked(ctx.ir, &mig.module, via_name) {
                Ok(op) => op,
                Err(OpResolveErr::Ambiguous(msg)) => {
                    return Ok(MigrateProtoExec::Inapplicable(format!(
                        "step `{}`: {msg}",
                        st.id
                    )));
                }
                Err(OpResolveErr::Unknown) => {
                    return Ok(MigrateProtoExec::Inapplicable(format!(
                        "step `{}` references unknown operation `{via_name}`",
                        st.id
                    )));
                }
            };
            if let Some((arg_name, _)) = op.params.iter().find(|(_, ty)| !is_entity_ty(ty)) {
                return Ok(MigrateProtoExec::Inapplicable(format!(
                    "operation `{via_name}` uses scalar parameter `{arg_name}` unsupported by parameter-free protocol lowering"
                )));
            }
            let op_entities: BTreeSet<String> = op
                .params
                .iter()
                .filter(|(_, ty)| is_entity_ty(ty))
                .map(|(n, _)| n.clone())
                .collect();
            let op_param_tys = map_param_types(&op.params);
            let env = make_proto_env(&ProtoEnvArgs {
                ir: ctx.ir,
                domain: &domain,
                entity_params: &op_entities,
                coord_map: &coord_map,
                own_params: &op.params,
                mig_entities: &entity_params,
                unique_by_type: &mig_param_by_type,
            });
            for pa in &op.post_assigns {
                let op_ty = op_param_tys.get(pa.target.as_str()).copied();
                let canonical_ep =
                    resolve_mig_param(&pa.target, op_ty, &entity_params, &mig_param_by_type);
                let Some(coord_key) = coord_map.get(&(canonical_ep, pa.field.clone())) else {
                    return Ok(MigrateProtoExec::Inapplicable(format!(
                        "operation `{via_name}` post-assigns unmodeled field `{}.{}`",
                        pa.target, pa.field
                    )));
                };
                let pe = match lower_proto_expr_with_discrete(&pa.value, &env) {
                    Ok(p) => p,
                    Err(e) => {
                        return Ok(poly_lower_err_to_migrate_proto(
                            e,
                            format!(
                                "operation `{via_name}` post-assignment to `{}` is non-polynomial",
                                pa.field
                            ),
                        ));
                    }
                };
                updates.insert(coord_key.clone(), pe);
            }
            if let Some(w) = &op.when_expr {
                let polys = match lower_proto_formula_with_discrete(w, &env) {
                    Ok(p) => p,
                    Err(e) => {
                        let msg = match &e {
                            crate::poly_lower::PolyLowerError::EqualityExpected(_) => format!(
                                "operation `{via_name}` `when` guard contains an inequality not supported by polynomial equality protocol lowering"
                            ),
                            _ => format!(
                                "operation `{via_name}` `when` guard requires polynomial (or Bool/enum) equality: {}",
                                e.message()
                            ),
                        };
                        return Ok(poly_lower_err_to_migrate_proto(e, msg));
                    }
                };
                for (wi, p) in polys.into_iter().enumerate() {
                    domain_laws.push(StateLaw {
                        name: format!("{}_guard_{wi}", st.id),
                        kind: LawKind::Semantic,
                        polynomial: p,
                        provenance: sref.clone(),
                    });
                }
            }
        }
        // 中間フェーズの `when` 制約は `op.updates` 適用後・未到着状態の性質として `domain_laws` で検査する。
        if st.to_phase != start_phase
            && st.to_phase != end_phase
            && let Some(mid_laws) = phase_laws_map.get(&st.to_phase)
        {
            for (mi, ml) in mid_laws.iter().enumerate() {
                let pulled =
                    archsig_shigure::algebra::subst_poly_state_vars(&ml.polynomial, &updates);
                domain_laws.push(StateLaw {
                    name: format!("{}_mid_{}_{mi}", st.id, st.to_phase),
                    kind: LawKind::Semantic,
                    polynomial: pulled,
                    provenance: sref.clone(),
                });
            }
        }
        ops_declared.push(OperationDecl {
            name: st.id.clone(),
            source_phase: st.from_phase.clone(),
            target_phase: st.to_phase.clone(),
            args: Vec::new(),
            domain_laws,
            updates,
            provenance: sref.clone(),
        });
        allowed_ops.push(st.id.clone());
    }

    let phase_decls: Vec<PhaseDecl> = phases
        .iter()
        .map(|ph| PhaseDecl {
            name: ph.id.clone(),
            coords: coord_decls.clone(),
            // `phase.state_laws` は全操作の事前検査に使われるため空に保ち、
            // 候補列ごとの個別成否は `start_laws` / `end_laws` / `op.domain_laws` で判定する。
            state_laws: Vec::new(),
            provenance: sref.clone(),
        })
        .collect();

    let start_laws = phase_laws_map
        .get(&start_phase)
        .cloned()
        .unwrap_or_default()
        .into_iter()
        .map(|mut l| {
            l.name = format!("start_{}", l.name);
            l
        })
        .collect::<Vec<_>>();
    let end_laws = phase_laws_map
        .get(&end_phase)
        .cloned()
        .unwrap_or_default()
        .into_iter()
        .map(|mut l| {
            l.name = format!("end_{}", l.name);
            l
        })
        .collect::<Vec<_>>();

    let change_spec = ChangeSpec {
        name: format!("{}_protocol_H", mig.name),
        coeff_domain: domain.clone(),
        parameters: Vec::<ParamDecl>::new(),
        fixed: Vec::new(),
        editable: Vec::new(),
        provenance: prov.clone(),
    };

    if ops_declared.is_empty() {
        let refuted_out = SolverOutcome {
            verdict: ShVerdict::Refuted,
            coeff_domain: domain,
            point_domain: archsig_shigure::ir::change::PointDomain::RationalPoints,
            applicability: Vec::new(),
            provenance: prov,
            residual_ideal: Vec::new(),
            empty_witness: None,
            restored: None,
            interaction: None,
            detail: SolverDetail::Path(Box::new(PathOutcomeDetail {
                path_kind: PathOutcomeKind::EnlargedProtocolExecutionPath,
                direction: MorphismDirection::TimeOrder,
                query_mode: "find".to_owned(),
                length: Some(eff_max_steps.max(1)),
                protocol_preservation_verified: Some(true),
                valid_paths: Vec::new(),
                rejected_candidates: width_rejected_candidates,
            })),
        };
        return Ok(MigrateProtoExec::Ready(Box::new(MigrateProtocolOutcome {
            outcome: refuted_out,
            direct_switch_outcome: None,
            direct_switch_rejected: false,
            has_direct_declared: false,
            rejected_direct_step_ids: BTreeSet::new(),
            valid_step_sequences: Vec::new(),
            valid_step_ids: BTreeSet::new(),
            rejected_step_sequences: BTreeSet::new(),
            checked_lengths: Vec::new(),
        })));
    }

    execute_protocol_direct_and_path_checks(
        ctx,
        mig,
        eff_max_steps,
        PreparedProtocolTask {
            phases,
            start_phase,
            end_phase,
            sref,
            prov,
            domain,
            id_updates,
            sc_map,
            before_pres,
            ops_declared,
            allowed_ops,
            width_rejected_candidates,
            phase_decls,
            start_laws,
            end_laws,
            change_spec,
        },
    )
}

struct PreparedProtocolTask {
    phases: Vec<ProtoPhaseInfo>,
    start_phase: String,
    end_phase: String,
    sref: Option<archsig_shigure::ir::provenance::SourceRef>,
    prov: archsig_shigure::ir::provenance::Provenance,
    domain: CoeffDomain,
    id_updates: BTreeMap<String, PolyExpr>,
    sc_map: BTreeMap<String, PolyExpr>,
    before_pres: Presentation,
    ops_declared: Vec<OperationDecl>,
    allowed_ops: Vec<String>,
    width_rejected_candidates: Vec<RejectedPathCandidate>,
    phase_decls: Vec<PhaseDecl>,
    start_laws: Vec<StateLaw>,
    end_laws: Vec<StateLaw>,
    change_spec: ChangeSpec,
}

fn execute_protocol_direct_and_path_checks(
    ctx: &CompileCtx<'_>,
    mig: &IrMigration,
    eff_max_steps: usize,
    prepared: PreparedProtocolTask,
) -> IrResult<MigrateProtoExec> {
    let PreparedProtocolTask {
        phases,
        start_phase,
        end_phase,
        sref,
        prov,
        domain,
        id_updates,
        sc_map,
        before_pres,
        ops_declared,
        allowed_ops,
        width_rejected_candidates,
        phase_decls,
        start_laws,
        end_laws,
        change_spec,
    } = prepared;
    // 1. 長さ 1 の直接切替検査（宣言済み直接ステップがあれば個別に検査し、無ければ直接切替検査用操作で確認）
    let declared_direct_ops: Vec<OperationDecl> = ops_declared
        .iter()
        .filter(|op| op.source_phase == start_phase && op.target_phase == end_phase)
        .cloned()
        .collect();
    let has_direct_declared = !declared_direct_ops.is_empty();
    let mirror_before_ops = |ops: &[OperationDecl]| -> (Vec<OperationDecl>, WordTranslation) {
        let before_ops = ops
            .iter()
            .map(|op| OperationDecl {
                name: op.name.clone(),
                source_phase: start_phase.clone(),
                target_phase: start_phase.clone(),
                args: op.args.clone(),
                domain_laws: Vec::new(),
                updates: op.updates.clone(),
                provenance: sref.clone(),
            })
            .collect();
        let wt = WordTranslation {
            entries: ops
                .iter()
                .map(|op| TranslatedWord {
                    after_operation: op.name.clone(),
                    steps: vec![TranslatedStep {
                        before_operation: op.name.clone(),
                        arg_exprs: Vec::new(),
                    }],
                    provenance: sref.clone(),
                })
                .collect(),
        };
        (before_ops, wt)
    };
    let all_state_comparisons: Vec<StateComparison> = phases
        .iter()
        .map(|ph| StateComparison {
            after_phase: ph.id.clone(),
            before_phase: start_phase.clone(),
            map: sc_map.clone(),
            provenance: sref.clone(),
        })
        .collect();

    let build_direct_spec = |single_ops: Vec<OperationDecl>, suffix: &str| -> PathSpec {
        let (b_ops, b_wt) = mirror_before_ops(&single_ops);
        let allowed: Vec<String> = single_ops.iter().map(|o| o.name.clone()).collect();
        let cmp = ComparisonPair {
            before: Presentation {
                operations: b_ops,
                ..before_pres.clone()
            },
            after: Presentation {
                name: "ProtoAfterDirect".to_owned(),
                coeff_domain: domain.clone(),
                sorts: before_pres.sorts.clone(),
                phases: phase_decls.clone(),
                operations: single_ops,
                observations: Vec::new(),
                provenance: prov.clone(),
            },
            state_comparisons: all_state_comparisons.clone(),
            word_translation: b_wt,
        };
        PathSpec {
            name: format!("{}_{suffix}", mig.qname),
            kind: PathKind::EnlargedProtocolExecutionPath,
            direction: MorphismDirection::TimeOrder,
            query_mode: PathQueryMode::Find,
            length: Some(1),
            vertices: BTreeMap::new(),
            rules: Vec::new(),
            start: None,
            end: None,
            protocol: Some(ProtocolExecutionSpec {
                comparison: cmp,
                start_phase: start_phase.clone(),
                start_laws: start_laws.clone(),
                end_phase: end_phase.clone(),
                end_laws: end_laws.clone(),
                allowed_ops: allowed,
            }),
            change_spec: change_spec.clone(),
            eval_condition: None,
            provenance: prov.clone(),
        }
    };

    let mut rejected_direct_step_ids = BTreeSet::new();
    let direct_out = if declared_direct_ops.is_empty() {
        let probe_op = OperationDecl {
            name: "__direct_switch_probe".to_owned(),
            source_phase: start_phase.clone(),
            target_phase: end_phase.clone(),
            args: Vec::new(),
            domain_laws: Vec::new(),
            updates: id_updates,
            provenance: sref.clone(),
        };
        let spec = build_direct_spec(vec![probe_op], "direct_switch");
        match eval_path_spec(ctx, spec)? {
            Ok(o) => o,
            Err(early) => return Ok(early),
        }
    } else {
        let mut first_rejected = None;
        let mut first_any = None;
        for (di, dop) in declared_direct_ops.iter().enumerate() {
            let spec = build_direct_spec(vec![dop.clone()], &format!("direct_switch_{di}"));
            let out = match eval_path_spec(ctx, spec)? {
                Ok(o) => o,
                Err(early) => return Ok(early),
            };
            if matches!(out.verdict, ShVerdict::Refuted) {
                rejected_direct_step_ids.insert(dop.name.clone());
                if first_rejected.is_none() {
                    first_rejected = Some(out);
                }
            } else if first_any.is_none() {
                first_any = Some(out);
            }
        }
        first_rejected
            .or(first_any)
            .expect("at least one direct op")
    };
    let direct_switch_rejected = if declared_direct_ops.is_empty() {
        matches!(direct_out.verdict, ShVerdict::Refuted)
    } else {
        !rejected_direct_step_ids.is_empty()
    };

    // 2. 宣言された許容ステップを用いた 1..=eff_max_steps の合法実行経路探索
    let (main_before_ops, main_wt) = mirror_before_ops(&ops_declared);
    let main_before = Presentation {
        operations: main_before_ops,
        ..before_pres
    };
    let after_pres = Presentation {
        name: "ProtoAfter".to_owned(),
        coeff_domain: domain,
        sorts: main_before.sorts.clone(),
        phases: phase_decls,
        operations: ops_declared,
        observations: Vec::new(),
        provenance: prov.clone(),
    };
    let cmp = ComparisonPair {
        before: main_before,
        after: after_pres,
        state_comparisons: all_state_comparisons,
        word_translation: main_wt,
    };

    let mut checked_lengths = Vec::new();
    let mut all_valid_paths: Vec<RestoredPath> = Vec::new();
    let mut all_rejected_candidates: Vec<RejectedPathCandidate> = width_rejected_candidates;
    let mut merged_applicability = Vec::new();
    let mut template_out: Option<SolverOutcome> = None;
    let upper = eff_max_steps.max(1);
    for len in 1..=upper {
        checked_lengths.push(len);
        let path_spec = PathSpec {
            name: format!("{}_protocol_len_{len}", mig.qname),
            kind: PathKind::EnlargedProtocolExecutionPath,
            direction: MorphismDirection::TimeOrder,
            query_mode: PathQueryMode::Find,
            length: Some(len),
            vertices: BTreeMap::new(),
            rules: Vec::new(),
            start: None,
            end: None,
            protocol: Some(ProtocolExecutionSpec {
                comparison: cmp.clone(),
                start_phase: start_phase.clone(),
                start_laws: start_laws.clone(),
                end_phase: end_phase.clone(),
                end_laws: end_laws.clone(),
                allowed_ops: allowed_ops.clone(),
            }),
            change_spec: change_spec.clone(),
            eval_condition: None,
            provenance: prov.clone(),
        };
        let out = match eval_path_spec(ctx, path_spec)? {
            Ok(o) => o,
            Err(early) => return Ok(early),
        };
        if matches!(out.verdict, ShVerdict::Undetermined(_)) {
            return Ok(MigrateProtoExec::Ready(Box::new(MigrateProtocolOutcome {
                outcome: out,
                direct_switch_outcome: Some(direct_out),
                direct_switch_rejected,
                has_direct_declared,
                rejected_direct_step_ids,
                valid_step_sequences: Vec::new(),
                valid_step_ids: BTreeSet::new(),
                rejected_step_sequences: BTreeSet::new(),
                checked_lengths,
            })));
        }
        merged_applicability.extend(out.applicability.clone());
        if let Some(pd) = out.path() {
            for vp in &pd.valid_paths {
                if vp.reeval.matched {
                    all_valid_paths.push(vp.clone());
                } else {
                    all_rejected_candidates.push(RejectedPathCandidate {
                        steps: vp.steps.clone(),
                        failed_step: vp.steps.len(),
                        intermediate_state: BTreeMap::new(),
                        residuals: Vec::new(),
                        reason: format!("protocol path reevaluation failed: {}", vp.reeval.detail),
                    });
                }
            }
            all_rejected_candidates.extend(pd.rejected_candidates.iter().cloned());
        }
        if template_out.is_none() || matches!(out.verdict, ShVerdict::Established) {
            template_out = Some(out);
        }
    }

    let valid_step_sequences: Vec<Vec<String>> =
        all_valid_paths.iter().map(|vp| vp.steps.clone()).collect();
    let mut valid_step_ids = BTreeSet::new();
    for seq in &valid_step_sequences {
        for sid in seq {
            valid_step_ids.insert(sid.clone());
        }
    }
    let rejected_step_sequences: BTreeSet<Vec<String>> = all_rejected_candidates
        .iter()
        .map(|rc| rc.steps.clone())
        .collect();

    let mut outcome = template_out.unwrap_or_else(|| direct_out.clone());
    outcome.verdict = if all_valid_paths.is_empty() {
        ShVerdict::Refuted
    } else {
        ShVerdict::Established
    };
    outcome.applicability = merged_applicability;
    outcome.detail = SolverDetail::Path(Box::new(PathOutcomeDetail {
        path_kind: PathOutcomeKind::EnlargedProtocolExecutionPath,
        direction: MorphismDirection::TimeOrder,
        query_mode: "find".to_owned(),
        length: Some(upper),
        protocol_preservation_verified: Some(true),
        valid_paths: all_valid_paths,
        rejected_candidates: all_rejected_candidates,
    }));

    Ok(MigrateProtoExec::Ready(Box::new(MigrateProtocolOutcome {
        outcome,
        direct_switch_outcome: Some(direct_out),
        direct_switch_rejected,
        has_direct_declared,
        rejected_direct_step_ids,
        valid_step_sequences,
        valid_step_ids,
        rejected_step_sequences,
        checked_lengths,
    })))
}

fn eval_path_spec(
    ctx: &CompileCtx<'_>,
    spec: PathSpec,
) -> IrResult<Result<SolverOutcome, MigrateProtoExec>> {
    match run_shigure_validated(ctx.ir, ctx.control, "protocol_path_validation", || {
        CheckedPathTask::validate(spec)
    })
    .and_then(|checked| run_shigure_guarded(ctx.ir, ctx.control, || solve_path_task(&checked)))
    {
        Ok(o) => Ok(Ok(o)),
        Err(EvalError::Interrupted { signal, detail }) => {
            Ok(Err(MigrateProtoExec::Interrupted(signal, detail)))
        }
        Err(EvalError::Undetermined {
            code,
            limit_info,
            detail,
            missing_slots,
            guarded_operations,
        }) => Ok(Err(MigrateProtoExec::Undetermined(
            crate::compose::ComposeUndetPayload::from_eval(
                code,
                limit_info,
                missing_slots,
                guarded_operations,
                detail,
            ),
        ))),
        Err(e) => Err(crate::shigure_bridge::eval_err_to_ir(e)),
    }
}

enum OpResolveErr {
    Unknown,
    Ambiguous(String),
}

fn resolve_op_checked<'a>(
    ir: &'a UnifiedIr,
    module: &str,
    name: &str,
) -> Result<&'a IrOperation, OpResolveErr> {
    match archsig_ir::resolve_named_decl_in_module(
        &ir.operation_system.operations,
        module,
        name,
        "operation",
    ) {
        Ok((_, op)) => Ok(op),
        Err(e) if e.code == "ambiguous_operation" => Err(OpResolveErr::Ambiguous(e.message)),
        Err(_) => Err(OpResolveErr::Unknown),
    }
}

fn is_entity_ty(ty: &ResolvedType) -> bool {
    matches!(
        ty,
        ResolvedType::Entity(_)
            | ResolvedType::Arrow(_)
            | ResolvedType::Ref(_)
            | ResolvedType::Owned { .. }
    )
}

fn map_param_types(params: &[(String, ResolvedType)]) -> BTreeMap<&str, &ResolvedType> {
    params.iter().map(|(n, ty)| (n.as_str(), ty)).collect()
}

fn map_unique_param_by_type(params: &[(String, ResolvedType)]) -> BTreeMap<String, String> {
    let mut counts: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (n, ty) in params {
        if is_entity_ty(ty) {
            counts.entry(format!("{ty:?}")).or_default().push(n.clone());
        }
    }
    counts
        .into_iter()
        .filter_map(|(k, mut v)| (v.len() == 1).then(|| (k, v.remove(0))))
        .collect()
}

fn resolve_mig_param_strict(
    param_name: &str,
    param_ty: Option<&ResolvedType>,
    mig_entities: &BTreeSet<String>,
    unique_by_type: &BTreeMap<String, String>,
) -> Option<String> {
    if mig_entities.contains(param_name) {
        return Some(param_name.to_owned());
    }
    if let Some(ty) = param_ty
        && let Some(m) = unique_by_type.get(&format!("{ty:?}"))
    {
        return Some(m.clone());
    }
    if mig_entities.len() == 1 {
        return mig_entities.iter().next().cloned();
    }
    None
}

fn resolve_mig_param(
    param_name: &str,
    param_ty: Option<&ResolvedType>,
    mig_entities: &BTreeSet<String>,
    unique_by_type: &BTreeMap<String, String>,
) -> String {
    resolve_mig_param_strict(param_name, param_ty, mig_entities, unique_by_type)
        .unwrap_or_else(|| param_name.to_owned())
}

fn encode_discrete_const_to_poly(expr: &TypedExpr, env: &PolyLowerEnv<'_>) -> Option<PolyExpr> {
    match &expr.kind {
        TypedExprKind::Bool(b) => Some(PolyExpr::constant(
            archsig_shigure::ir::term::ScalarLit::rat(if *b { 1 } else { 0 }, 1)?,
        )),
        TypedExprKind::Ctor {
            data_qname,
            ctor_short,
            args,
            ..
        } if args.is_empty() => {
            let dt = env.ir.object_model.data_types.get(data_qname)?;
            if !dt.ctors.iter().all(|c| c.args.is_empty()) {
                return None;
            }
            let idx = dt.ctors.iter().position(|c| c.name == *ctor_short)?;
            Some(PolyExpr::constant(
                archsig_shigure::ir::term::ScalarLit::rat(idx as i64, 1)?,
            ))
        }
        _ => None,
    }
}

fn lower_proto_expr_with_discrete(
    expr: &TypedExpr,
    env: &PolyLowerEnv<'_>,
) -> Result<PolyExpr, crate::poly_lower::PolyLowerError> {
    if let Some(p) = encode_discrete_const_to_poly(expr, env) {
        return Ok(p);
    }
    expr_to_poly(expr, env, 0)
}

fn lower_proto_formula_with_discrete(
    expr: &TypedExpr,
    env: &PolyLowerEnv<'_>,
) -> Result<Vec<PolyExpr>, crate::poly_lower::PolyLowerError> {
    match &expr.kind {
        TypedExprKind::Binary {
            op: archsig_ir::BinaryOp::And,
            lhs,
            rhs,
        } => {
            let mut out = lower_proto_formula_with_discrete(lhs, env)?;
            out.extend(lower_proto_formula_with_discrete(rhs, env)?);
            Ok(out)
        }
        TypedExprKind::Binary {
            op: archsig_ir::BinaryOp::Eq,
            lhs,
            rhs,
        } => {
            let lp = lower_proto_expr_with_discrete(lhs, env)?;
            let rp = lower_proto_expr_with_discrete(rhs, env)?;
            Ok(vec![PolyExpr::sum(lp, PolyExpr::negate(rp))])
        }
        TypedExprKind::Unary {
            op: archsig_ir::UnaryOp::Not,
            expr: inner,
        } if matches!(inner.ty, ResolvedType::Bool) => {
            let ip = lower_proto_expr_with_discrete(inner, env)?;
            Ok(vec![ip])
        }
        TypedExprKind::FieldAccess { .. } if matches!(expr.ty, ResolvedType::Bool) => {
            let fp = lower_proto_expr_with_discrete(expr, env)?;
            let one = PolyExpr::constant(
                archsig_shigure::ir::term::ScalarLit::rat(1, 1).expect("1/1 is valid rat"),
            );
            Ok(vec![PolyExpr::sum(fp, PolyExpr::negate(one))])
        }
        _ => formula_to_poly_equations(expr, env),
    }
}

struct ProtoEnvArgs<'a> {
    ir: &'a UnifiedIr,
    domain: &'a CoeffDomain,
    entity_params: &'a BTreeSet<String>,
    coord_map: &'a BTreeMap<(String, String), String>,
    own_params: &'a [(String, ResolvedType)],
    mig_entities: &'a BTreeSet<String>,
    unique_by_type: &'a BTreeMap<String, String>,
}

fn make_proto_env<'a>(args: &ProtoEnvArgs<'a>) -> PolyLowerEnv<'a> {
    let ProtoEnvArgs {
        ir,
        domain,
        entity_params,
        coord_map,
        own_params,
        mig_entities,
        unique_by_type,
    } = *args;
    let own_tys = map_param_types(own_params);
    let mut field_vars = BTreeMap::new();
    for ep in entity_params {
        let op_ty = own_tys.get(ep.as_str()).copied();
        let canonical_ep = resolve_mig_param(ep, op_ty, mig_entities, unique_by_type);
        for ((m_ep, fname), coord_key) in coord_map {
            if *m_ep == canonical_ep {
                field_vars.insert((ep.clone(), fname.clone()), PolyExpr::state(coord_key));
            }
        }
    }
    PolyLowerEnv {
        ir,
        snapshot_id: None,
        domain: domain.clone(),
        var_polys: BTreeMap::new(),
        entity_params: entity_params.clone(),
        field_vars,
        post_field_vars: BTreeMap::new(),
        arg_vars: BTreeMap::new(),
    }
}

fn collect_param_field_pairs(expr: &TypedExpr, out: &mut Vec<(String, String)>) {
    archsig_ir::typed::visit_typed_expr(expr, &mut |node| {
        if let TypedExprKind::FieldAccess { target, field, .. } = &node.kind
            && let TypedExprKind::Var(p) = &target.kind
        {
            out.push((p.clone(), field.clone()));
        }
    });
}

#[cfg(test)]
mod op_resolve_tests {
    use super::*;
    use archsig_lang::check::check_bundle;
    use archsig_lang::parser::{
        archmap::parse_archmap_file, law::parse_law_file, schema::parse_schema_file,
        workspace::parse_workspace_file,
    };
    use archsig_lang::span::SourceFile;

    #[test]
    fn resolve_op_checked_detects_ambiguous_operation_across_modules() {
        let f0 = SourceFile::new(
            0,
            "archsig.workspace".to_owned(),
            "workspace T { root \".\"; schemas [\"a.atoms\"]; laws [\"a.law\", \"b.law\"]; maps [\"a.archmap\"]; }\n".to_owned(),
        );
        let f1 = SourceFile::new(
            1,
            "a.atoms".to_owned(),
            "schema S version 1 { entity E \"e\" { a: Z \"a\"; } }\n".to_owned(),
        );
        let f2 = SourceFile::new(
            2,
            "a.law".to_owned(),
            "law ModA using S { operation step_op(x: E) { x.a' = x.a + 1; } }\n".to_owned(),
        );
        let f3 = SourceFile::new(
            3,
            "b.law".to_owned(),
            "law ModB using S { operation step_op(x: E) { x.a' = x.a + 2; } }\n".to_owned(),
        );
        let f4 = SourceFile::new(
            4,
            "a.archmap".to_owned(),
            "archmap M using S { origin o1 observed via static_analysis @ \"a.rs:1\"; snapshot s1 by o1 { subject e1: E { a = 0; } } }\n".to_owned(),
        );
        let bundle = check_bundle(
            vec![f0.clone(), f1.clone(), f2.clone(), f3.clone(), f4.clone()],
            &parse_workspace_file(&f0).unwrap(),
            &[parse_schema_file(&f1).unwrap()],
            &[parse_law_file(&f2).unwrap(), parse_law_file(&f3).unwrap()],
            &[parse_archmap_file(&f4).unwrap()],
            None,
        )
        .unwrap();
        let ir = archsig_ir::lower_bundle(&bundle, None).unwrap();

        // Different module using unqualified `step_op` must report Ambiguous instead of Unknown/silent pick.
        assert!(matches!(
            resolve_op_checked(&ir, "ModC", "step_op"),
            Err(OpResolveErr::Ambiguous(_))
        ));
        // Own module `ModA` still resolves unambiguously to `ModA.step_op`.
        assert_eq!(
            resolve_op_checked(&ir, "ModA", "step_op")
                .ok()
                .map(|o| o.qname.as_str()),
            Some("ModA.step_op")
        );
    }
}
