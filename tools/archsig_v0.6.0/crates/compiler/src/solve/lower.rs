//! `solve` 用 統一 IR 低下器（`change` + `invariant` + `goal` + `invertible` + `when` + `fix`）。

use crate::poly_lower::{
    PolyLowerEnv, detect_coeff_domain, expr_to_poly, provenance_to_source_ref,
    scalar_from_typed_ir_value,
};
use crate::solve::coalgebra_lower::{
    DiscreteParamMeta, DiscreteSlotEvalCtx, DiscreteSlotPost, build_discrete_branches,
    collect_discrete_params, eval_discrete_slot_post, is_discrete_finite_ty, zero_lit_for,
};
use crate::solve::coalgebra_specialize::{
    AllowBranchCtx, BranchLowerOutputs, BranchSpecCtx, DiscreteBranchLoopsCfg,
    lower_allow_value_across_branches, lower_change_branches_tup, lower_fixed_view_branches_tup,
    lower_invariant_branches_tup,
};
use crate::solve::lower_expr::{
    FormulaLowerAcc, MutableScanCtx, TupleEnvArgs, WhenEvalResult, build_tuple_poly_env,
    collect_poly_missing, entity_or_arrow_qname, eval_fixed_when, expr_touches_mutable_or_search,
    lower_constraint_formula, poly_err_to_solve_outcome,
};
use archsig_common::control::{Checkpoint, Control, Signal};
use archsig_eval::{SlotKey, resolve_invariant, resolve_view_decl};
use archsig_ir::{
    FieldState, InvariantRole, IrChange, IrChangeClause, IrError, IrInvariant, IrRat, IrSnapshot,
    IrValue, IrView, ResourceLimitInfo, SourceLocation, TypedExpr, UndeterminedCode, UnifiedIr,
    provenance_to_location,
};
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug)]
pub struct AllowSlotMeta {
    #[allow(dead_code)]
    pub param_name: String,
    pub subject_id: String,
    pub field_name: String,
    pub field_ty: ResolvedType,
    pub cost: IrRat,
    pub post_poly: PolyExpr,
    pub discrete_post: Option<DiscreteSlotPost>,
    pub baseline: Option<IrValue>,
    #[allow(dead_code)]
    pub locations: Vec<SourceLocation>,
}

#[derive(Clone, Debug)]
pub struct LoweredConstraint {
    pub label: String,
    pub poly: PolyExpr,
    #[allow(dead_code)]
    pub locations: Vec<SourceLocation>,
}

#[derive(Clone, Debug)]
pub struct LoweredSolveProblem {
    pub change_qname: String,
    pub change_module: String,
    pub snapshot_id: String,
    pub domain: CoeffDomain,
    pub search_vars: Vec<String>,
    pub discrete_params: Vec<DiscreteParamMeta>,
    #[allow(dead_code)]
    pub entity_bindings: BTreeMap<String, String>,
    pub explicit_bindings: BTreeMap<String, (String, String)>,
    pub active_targets: Vec<String>,
    pub allow_slots: Vec<AllowSlotMeta>,
    pub equalities: Vec<LoweredConstraint>,
    /// 非狭義線形不等式 `poly <= 0`（`Q` のみ許可）
    pub inequalities_le_zero: Vec<LoweredConstraint>,
    pub invertibles: Vec<LoweredConstraint>,
}

#[derive(Debug)]
pub enum SolveLowerOutcome {
    Ready(Box<LoweredSolveProblem>),
    Undetermined {
        code: UndeterminedCode,
        limit_info: Option<ResourceLimitInfo>,
        detail: String,
        missing_slots: BTreeSet<SlotKey>,
        locations: Vec<SourceLocation>,
    },
    Interrupted {
        signal: Signal,
        detail: String,
    },
}

pub fn lower_solve_problem(
    ir: &UnifiedIr,
    snap_id: &str,
    ch: &IrChange,
    targets: &[String],
    explicit_bindings: &BTreeMap<String, (String, String)>,
    control: &Control,
) -> Result<SolveLowerOutcome, IrError> {
    if let Err(sig) = control.checkpoint(Checkpoint::Work) {
        return Ok(SolveLowerOutcome::Interrupted {
            signal: sig,
            detail: "solve lowering cancelled".to_owned(),
        });
    }

    let snap = ir.object_model.snapshots.get(snap_id).ok_or_else(|| {
        IrError::usage("unknown_snapshot", format!("unknown snapshot `{snap_id}`"))
    })?;

    let mut search_vars = Vec::new();
    let mut entity_params: Vec<(String, ResolvedType)> = Vec::new();
    let mut raw_discrete: Vec<(String, ResolvedType)> = Vec::new();
    let mut existing_names: BTreeSet<String> = snap.subjects.keys().cloned().collect();
    for (pname, pty) in &ch.params {
        existing_names.insert(pname.clone());
        if entity_or_arrow_qname(pty).is_some() {
            entity_params.push((pname.clone(), pty.clone()));
        } else if matches!(pty, ResolvedType::Z | ResolvedType::Q | ResolvedType::Fp(_)) {
            search_vars.push(pname.clone());
        } else if is_discrete_finite_ty(pty, ir) {
            raw_discrete.push((pname.clone(), pty.clone()));
        } else {
            return Ok(SolveLowerOutcome::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                limit_info: None,
                detail: format!(
                    "change `{}` mixes unsupported non-numeric parameter `{pname}` with algebraic solver",
                    ch.qname
                ),
                missing_slots: BTreeSet::new(),
                locations: Vec::new(),
            });
        }
    }
    search_vars.sort();
    search_vars.dedup();
    let numeric_search_vars = search_vars.clone();

    let (active_invs, fixed_views) = resolve_active_targets(ir, ch, targets)?;

    let mut domain_exprs: Vec<&TypedExpr> = Vec::new();
    for cl in &ch.clauses {
        match cl {
            IrChangeClause::Allow { value, .. }
            | IrChangeClause::Goal(value)
            | IrChangeClause::Invertible(value) => domain_exprs.push(value),
            IrChangeClause::FixDecl(_)
            | IrChangeClause::FixField { .. }
            | IrChangeClause::ObserveCost { .. } => {}
        }
    }
    for inv in &active_invs {
        domain_exprs.push(&inv.body);
    }
    let mut all_params = ch.params.clone();
    for inv in &active_invs {
        all_params.extend(inv.entity_params.iter().cloned());
        all_params.extend(inv.scalar_params.iter().cloned());
    }
    let domain = match detect_coeff_domain(&domain_exprs, &all_params, ir, &ch.module) {
        Ok(d) => d,
        Err(e) => return Ok(poly_err_to_solve_outcome(&e, Some(snap_id), None, Vec::new())),
    };

    let discrete_collect = match collect_discrete_params(
        ir,
        snap_id,
        &raw_discrete,
        &mut search_vars,
        &mut existing_names,
        &domain,
        control,
    )? {
        Ok(c) => c,
        Err(early) => return Ok(early),
    };
    let discrete_params = discrete_collect.params;
    let mut branches =
        match build_discrete_branches(&discrete_params, snap_id, ir.limits.max_enum_points) {
            Ok(b) => b,
            Err(early) => return Ok(early),
        };
    let single_inds =
        (discrete_params.len() == 1).then(|| discrete_params[0].indicator_vars.as_slice());

    let change_tuples = match resolve_entity_tuples(
        snap_id,
        snap,
        &entity_params,
        explicit_bindings,
        ir.limits.max_enum_points,
    ) {
        Ok(t) => t,
        Err(EntityTupleError::Usage(e)) => return Err(e),
        Err(EntityTupleError::LimitExceeded { max_pts, actual }) => {
            return Ok(SolveLowerOutcome::Undetermined {
                code: UndeterminedCode::ResourceLimitExceeded,
                limit_info: Some(ResourceLimitInfo::new(
                    "max_enum_points",
                    max_pts as u64,
                    actual as u64,
                )),
                detail: format!("entity tuple count {actual} exceeds max_enum_points={max_pts}"),
                missing_slots: BTreeSet::new(),
                locations: Vec::new(),
            });
        }
    };
    if !entity_params.is_empty() && change_tuples.is_empty() {
        return Ok(SolveLowerOutcome::Undetermined {
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            limit_info: None,
            detail: format!("no matching subjects for `{}` in `{snap_id}`", ch.qname),
            missing_slots: BTreeSet::new(),
            locations: Vec::new(),
        });
    }

    let mutable_type_fields: BTreeSet<(String, String)> = ch
        .allows
        .iter()
        .filter(|a| !ch.fixed_fields.contains(&a.type_field))
        .map(|a| a.type_field.clone())
        .collect();

    let mut when_missing = BTreeSet::new();
    let active_change_tuples = if let Some(wexpr) = &ch.when_expr {
        if expr_touches_mutable_or_search(
            wexpr,
            &MutableScanCtx {
                ir,
                module_name: &ch.module,
                using_schemas: &snap.using_schemas,
                entity_params: &entity_params,
                search_vars: &search_vars,
                mutable_type_fields: &mutable_type_fields,
            },
        ) {
            return Ok(SolveLowerOutcome::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                limit_info: None,
                detail: format!(
                    "change `{}` `when` guard references mutable or search variable",
                    ch.qname
                ),
                missing_slots: BTreeSet::new(),
                locations: Vec::new(),
            });
        }
        let mut kept = Vec::new();
        let mut w_missing = BTreeSet::new();
        let mut w_locs = Vec::new();
        for tup in &change_tuples {
            match eval_fixed_when(ir, snap_id, &ch.module, snap, wexpr, tup, control) {
                WhenEvalResult::True => kept.push(tup.clone()),
                WhenEvalResult::False => {}
                WhenEvalResult::Missing { slots, locs } => {
                    w_missing.extend(slots);
                    w_locs.extend(locs);
                }
                WhenEvalResult::Undetermined {
                    code,
                    limit_info,
                    detail,
                } => {
                    return Ok(SolveLowerOutcome::Undetermined {
                        code,
                        limit_info,
                        detail,
                        missing_slots: BTreeSet::new(),
                        locations: Vec::new(),
                    });
                }
                WhenEvalResult::Invalid(msg) => {
                    return Ok(SolveLowerOutcome::Undetermined {
                        code: UndeterminedCode::ApplicabilityConditionNotMet,
                        limit_info: None,
                        detail: msg,
                        missing_slots: BTreeSet::new(),
                        locations: Vec::new(),
                    });
                }
                WhenEvalResult::Interrupted(signal, detail) => {
                    return Ok(SolveLowerOutcome::Interrupted { signal, detail });
                }
            }
        }
        if kept.is_empty() {
            if !w_missing.is_empty() {
                return Ok(SolveLowerOutcome::Undetermined {
                    code: UndeterminedCode::UnobservedDependency,
                    limit_info: None,
                    detail: format!(
                        "change `{}` `when` guard depends on missing slot(s)",
                        ch.qname
                    ),
                    missing_slots: w_missing,
                    locations: w_locs,
                });
            }
            return Ok(SolveLowerOutcome::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                limit_info: None,
                detail: format!("change `{}` `when` guard false on all subjects", ch.qname),
                missing_slots: BTreeSet::new(),
                locations: Vec::new(),
            });
        }
        when_missing.extend(w_missing);
        kept
    } else {
        change_tuples
    };

    let mut arg_vars = BTreeMap::new();
    for sv in &search_vars {
        arg_vars.insert(sv.clone(), PolyExpr::param(sv));
    }

    let default_cost = ch
        .default_cost
        .clone()
        .unwrap_or_else(|| IrRat::from_int(1.into()));

    let mut slot_post_map: BTreeMap<(String, String), PolyExpr> = BTreeMap::new();
    let mut branch_slot_post_maps: Vec<BTreeMap<(String, String), PolyExpr>> =
        vec![BTreeMap::new(); branches.len()];
    let mut allow_slots: Vec<AllowSlotMeta> = Vec::new();
    let mut missing_acc: BTreeSet<SlotKey> = when_missing;
    let mut discrete_mutable_fields: BTreeSet<(String, String)> = BTreeSet::new();
    let mut entity_bindings = BTreeMap::new();
    if active_change_tuples.len() == 1 {
        entity_bindings = active_change_tuples[0].clone();
    }

    let dummy_spec_ctx = BranchSpecCtx {
        ir,
        snap_id,
        snap,
        module_name: &ch.module,
        entity_params: &entity_params,
        numeric_search_vars: &numeric_search_vars,
        mutable_type_fields: &mutable_type_fields,
        separate_pre_post: true,
        domain: &domain,
        control,
    };

    for tup in &active_change_tuples {
        let mut field_vars = BTreeMap::new();
        for (pname, sid) in tup {
            let Some(subj) = snap.subjects.get(sid) else {
                continue;
            };
            for (fname, fstate) in &subj.fields {
                let pe = match fstate {
                    FieldState::Known { value, ty, .. } => {
                        if let Some(lit) = scalar_from_typed_ir_value(value, ty, &domain) {
                            PolyExpr::constant(lit)
                        } else {
                            continue;
                        }
                    }
                    FieldState::Missing { .. } => PolyExpr::unobserved(
                        format!("{sid}.{fname}"),
                        Some(provenance_to_source_ref(&subj.provenance)),
                    ),
                };
                field_vars.insert((pname.clone(), fname.clone()), pe);
            }
        }
        let pre_env = PolyLowerEnv {
            ir,
            snapshot_id: Some(snap_id),
            module_name: &ch.module,
            domain: domain.clone(),
            var_polys: BTreeMap::new(),
            entity_params: tup.keys().cloned().collect(),
            field_vars,
            post_field_vars: BTreeMap::new(),
            arg_vars: arg_vars.clone(),
        };

        for cl in &ch.clauses {
            let IrChangeClause::Allow {
                target,
                field,
                value,
                cost,
                ..
            } = cl
            else {
                continue;
            };
            let Some(sid) = tup.get(target) else {
                continue;
            };
            let Some(subj) = snap.subjects.get(sid) else {
                continue;
            };
            if ch
                .fixed_fields
                .contains(&(subj.type_qname.clone(), field.clone()))
            {
                continue;
            }
            let Some(fstate) = subj.fields.get(field) else {
                continue;
            };
            let fty = match fstate {
                FieldState::Known { ty, .. } | FieldState::Missing { ty } => ty.clone(),
            };
            let baseline = match fstate {
                FieldState::Known { value: v, .. } => Some(v.clone()),
                _ => None,
            };

            let slot_prov = match fstate {
                FieldState::Known { provenance, .. } if provenance.anchor_path.is_some() => {
                    provenance
                }
                _ => &subj.provenance,
            };
            let key = (sid.clone(), field.clone());
            if is_discrete_finite_ty(&fty, ir) && !branches.is_empty() {
                discrete_mutable_fields.insert((subj.type_qname.clone(), field.clone()));
                let dctx = DiscreteSlotEvalCtx {
                    ir,
                    snap_id,
                    module_name: &ch.module,
                    snap,
                    tup,
                    control,
                };
                let dpost = match eval_discrete_slot_post(&dctx, value, &mut branches, &key) {
                    Ok(dp) => dp,
                    Err(early) => return Ok(early),
                };
                if slot_post_map.contains_key(&key) {
                    return Ok(SolveLowerOutcome::Undetermined {
                        code: UndeterminedCode::ApplicabilityConditionNotMet,
                        limit_info: None,
                        detail: format!(
                            "conflicting `allow` updates for discrete slot `{sid}.{field}`"
                        ),
                        missing_slots: BTreeSet::new(),
                        locations: provenance_to_location(slot_prov).into_iter().collect(),
                    });
                }
                let dummy = PolyExpr::Const(zero_lit_for(&domain));
                slot_post_map.insert(key, dummy.clone());
                let eff_cost = cost.clone().unwrap_or_else(|| default_cost.clone());
                allow_slots.push(AllowSlotMeta {
                    param_name: target.clone(),
                    subject_id: sid.clone(),
                    field_name: field.clone(),
                    field_ty: fty,
                    cost: eff_cost,
                    post_poly: dummy,
                    discrete_post: Some(dpost),
                    baseline,
                    locations: provenance_to_location(slot_prov).into_iter().collect(),
                });
                continue;
            }
            let (post_poly, per_branch_polys) = if !branches.is_empty() {
                let actx = AllowBranchCtx {
                    sctx: &dummy_spec_ctx,
                    branches: &branches,
                    single_inds,
                    tup,
                    pre_env: &pre_env,
                };
                match lower_allow_value_across_branches(
                    value,
                    &actx,
                    &format!("{target}.{field}"),
                    provenance_to_location(slot_prov).into_iter().collect(),
                    &mut missing_acc,
                ) {
                    Ok((lin, bpolys)) => (lin, Some(bpolys)),
                    Err(early) => return Ok(early),
                }
            } else {
                let p = match expr_to_poly(value, &pre_env, 0) {
                    Ok(p) => p,
                    Err(e) => {
                        return Ok(poly_err_to_solve_outcome(
                            &e,
                            Some(snap_id),
                            Some(format!("allow `{target}.{field}`: {}", e.message())),
                            provenance_to_location(slot_prov).into_iter().collect(),
                        ));
                    }
                };
                collect_poly_missing(snap_id, &p, &mut missing_acc);
                (p, None)
            };
            if let Some(prev) = slot_post_map.get(&key) {
                if prev != &post_poly {
                    return Ok(SolveLowerOutcome::Undetermined {
                        code: UndeterminedCode::ApplicabilityConditionNotMet,
                        limit_info: None,
                        detail: format!(
                            "conflicting `allow` updates generated for slot `{sid}.{field}`"
                        ),
                        missing_slots: BTreeSet::new(),
                        locations: provenance_to_location(slot_prov).into_iter().collect(),
                    });
                }
            } else {
                slot_post_map.insert(key.clone(), post_poly.clone());
                if let Some(bpolys) = per_branch_polys {
                    for (bmap, bp) in branch_slot_post_maps.iter_mut().zip(bpolys) {
                        bmap.insert(key.clone(), bp);
                    }
                }
                let eff_cost = cost.clone().unwrap_or_else(|| default_cost.clone());
                let locs: Vec<SourceLocation> =
                    provenance_to_location(slot_prov).into_iter().collect();
                allow_slots.push(AllowSlotMeta {
                    param_name: target.clone(),
                    subject_id: sid.clone(),
                    field_name: field.clone(),
                    field_ty: fty,
                    cost: eff_cost,
                    post_poly,
                    discrete_post: None,
                    baseline,
                    locations: locs,
                });
            }
        }
    }

    let numeric_mutable_fields: BTreeSet<(String, String)> = mutable_type_fields
        .difference(&discrete_mutable_fields)
        .cloned()
        .collect();
    let mut equalities = discrete_collect.idempotent_eqs;
    let mut inequalities_le_zero = Vec::new();
    let mut invertibles = Vec::new();
    let branch_cfg = DiscreteBranchLoopsCfg {
        ir,
        snap_id,
        snap,
        entity_params: &entity_params,
        numeric_search_vars: &numeric_search_vars,
        numeric_mutable_fields: &numeric_mutable_fields,
        branches: &branches,
        branch_post_maps: &branch_slot_post_maps,
        single_inds,
        arg_vars: &arg_vars,
        domain: &domain,
        control,
    };

    for (ti, tup) in active_change_tuples.iter().enumerate() {
        if !branches.is_empty() {
            let mut bout = BranchLowerOutputs {
                equalities: &mut equalities,
                inequalities_le_zero: &mut inequalities_le_zero,
                invertibles: &mut invertibles,
                missing_acc: &mut missing_acc,
            };
            if let Some(early) = lower_change_branches_tup(&branch_cfg, ch, ti, tup, &mut bout) {
                return Ok(early);
            }
            continue;
        }
        let goal_env = build_tuple_poly_env(TupleEnvArgs {
            ir,
            snap_id,
            module_name: &ch.module,
            snap,
            domain: &domain,
            tup,
            arg_vars: &arg_vars,
            post_overrides: &slot_post_map,
            separate_pre_post: true,
        });
        for (gi, gexpr) in ch.goal_exprs.iter().enumerate() {
            let mut acc = FormulaLowerAcc {
                ir,
                snap_id,
                snap,
                module_name: &ch.module,
                domain: &domain,
                label_prefix: &format!("goal_{gi}_t{ti}"),
                locs: Vec::new(),
                entity_params: &entity_params,
                search_vars: &search_vars,
                mutable_type_fields: &mutable_type_fields,
                tup,
                post_overrides: &slot_post_map,
                separate_pre_post: true,
                equalities: &mut equalities,
                inequalities_le_zero: &mut inequalities_le_zero,
                missing_acc: &mut missing_acc,
            };
            if let Some(early) = lower_constraint_formula(gexpr, &goal_env, &mut acc, control, 0) {
                return Ok(early);
            }
        }
        for (ii, iexpr) in ch.invertible_exprs.iter().enumerate() {
            match expr_to_poly(iexpr, &goal_env, 0) {
                Ok(poly) => {
                    collect_poly_missing(snap_id, &poly, &mut missing_acc);
                    invertibles.push(LoweredConstraint {
                        label: format!("invertible_{ii}_t{ti}"),
                        poly,
                        locations: Vec::new(),
                    });
                }
                Err(e) => {
                    return Ok(poly_err_to_solve_outcome(
                        &e,
                        Some(snap_id),
                        Some(format!("invertible clause: {}", e.message())),
                        Vec::new(),
                    ));
                }
            }
        }
    }

    for inv in &active_invs {
        if !inv.scalar_params.is_empty() {
            return Ok(SolveLowerOutcome::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                limit_info: None,
                detail: format!(
                    "invariant `{}` has symbolic scalar parameter(s); use `--future-req`",
                    inv.qname
                ),
                missing_slots: BTreeSet::new(),
                locations: Vec::new(),
            });
        }
        let inv_tuples = match resolve_entity_tuples(
            snap_id,
            snap,
            &inv.entity_params,
            explicit_bindings,
            ir.limits.max_enum_points,
        ) {
            Ok(t) => t,
            Err(EntityTupleError::Usage(e)) => return Err(e),
            Err(EntityTupleError::LimitExceeded { max_pts, actual }) => {
                return Ok(SolveLowerOutcome::Undetermined {
                    code: UndeterminedCode::ResourceLimitExceeded,
                    limit_info: Some(ResourceLimitInfo::new(
                        "max_enum_points",
                        max_pts as u64,
                        actual as u64,
                    )),
                    detail: format!(
                        "invariant `{}` entity tuple count {actual} exceeds max_enum_points={max_pts}",
                        inv.qname
                    ),
                    missing_slots: BTreeSet::new(),
                    locations: Vec::new(),
                });
            }
        };
        for (ti, tup) in inv_tuples.iter().enumerate() {
            if let Some(wexpr) = &inv.when_expr {
                if expr_touches_mutable_or_search(
                    wexpr,
                    &MutableScanCtx {
                        ir,
                        module_name: &inv.module,
                        using_schemas: &snap.using_schemas,
                        entity_params: &inv.entity_params,
                        search_vars: &search_vars,
                        mutable_type_fields: &mutable_type_fields,
                    },
                ) {
                    return Ok(SolveLowerOutcome::Undetermined {
                        code: UndeterminedCode::ApplicabilityConditionNotMet,
                        limit_info: None,
                        detail: format!(
                            "invariant `{}` `when` guard references mutable or search variable (`law.md §2.5.3`)",
                            inv.qname
                        ),
                        missing_slots: BTreeSet::new(),
                        locations: Vec::new(),
                    });
                }
                match eval_fixed_when(ir, snap_id, &inv.module, snap, wexpr, tup, control) {
                    WhenEvalResult::True => {}
                    WhenEvalResult::False => continue,
                    WhenEvalResult::Missing { slots, .. } => {
                        missing_acc.extend(slots);
                        continue;
                    }
                    WhenEvalResult::Undetermined {
                        code,
                        limit_info,
                        detail,
                    } => {
                        return Ok(SolveLowerOutcome::Undetermined {
                            code,
                            limit_info,
                            detail,
                            missing_slots: BTreeSet::new(),
                            locations: Vec::new(),
                        });
                    }
                    WhenEvalResult::Invalid(msg) => {
                        return Ok(SolveLowerOutcome::Undetermined {
                            code: UndeterminedCode::ApplicabilityConditionNotMet,
                            limit_info: None,
                            detail: msg,
                            missing_slots: BTreeSet::new(),
                            locations: Vec::new(),
                        });
                    }
                    WhenEvalResult::Interrupted(signal, detail) => {
                        return Ok(SolveLowerOutcome::Interrupted { signal, detail });
                    }
                }
            }
            let inv_locs: Vec<SourceLocation> = tup
                .values()
                .filter_map(|sid| snap.subjects.get(sid))
                .filter_map(|s| provenance_to_location(&s.provenance))
                .collect();
            let label_prefix = format!("{}_t{ti}", inv.qname);
            if !branches.is_empty() {
                let mut bout = BranchLowerOutputs {
                    equalities: &mut equalities,
                    inequalities_le_zero: &mut inequalities_le_zero,
                    invertibles: &mut invertibles,
                    missing_acc: &mut missing_acc,
                };
                if let Some(early) = lower_invariant_branches_tup(
                    &branch_cfg,
                    inv,
                    &label_prefix,
                    &inv_locs,
                    tup,
                    &mut bout,
                ) {
                    return Ok(early);
                }
                continue;
            }
            let inv_env = build_tuple_poly_env(TupleEnvArgs {
                ir,
                snap_id,
                module_name: &inv.module,
                snap,
                domain: &domain,
                tup,
                arg_vars: &arg_vars,
                post_overrides: &slot_post_map,
                separate_pre_post: false,
            });
            let mut acc = FormulaLowerAcc {
                ir,
                snap_id,
                snap,
                module_name: &inv.module,
                domain: &domain,
                label_prefix: &label_prefix,
                locs: inv_locs,
                entity_params: &inv.entity_params,
                search_vars: &search_vars,
                mutable_type_fields: &mutable_type_fields,
                tup,
                post_overrides: &slot_post_map,
                separate_pre_post: false,
                equalities: &mut equalities,
                inequalities_le_zero: &mut inequalities_le_zero,
                missing_acc: &mut missing_acc,
            };
            if let Some(early) = lower_constraint_formula(&inv.body, &inv_env, &mut acc, control, 0)
            {
                return Ok(early);
            }
        }
    }

    for fv in &fixed_views {
        if fv
            .params
            .iter()
            .any(|(_, ty)| entity_or_arrow_qname(ty).is_none())
        {
            return Ok(SolveLowerOutcome::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                limit_info: None,
                detail: format!(
                    "fixed view `{}` takes non-entity scalar parameter(s)",
                    fv.qname
                ),
                missing_slots: BTreeSet::new(),
                locations: Vec::new(),
            });
        }
        let view_tuples = match resolve_entity_tuples(
            snap_id,
            snap,
            &fv.params,
            &BTreeMap::new(),
            ir.limits.max_enum_points,
        ) {
            Ok(t) => t,
            Err(EntityTupleError::Usage(e)) => return Err(e),
            Err(EntityTupleError::LimitExceeded { max_pts, actual }) => {
                return Ok(SolveLowerOutcome::Undetermined {
                    code: UndeterminedCode::ResourceLimitExceeded,
                    limit_info: Some(ResourceLimitInfo::new(
                        "max_enum_points",
                        max_pts as u64,
                        actual as u64,
                    )),
                    detail: format!(
                        "fixed view `{}` entity tuple count {actual} exceeds max_enum_points={max_pts}",
                        fv.qname
                    ),
                    missing_slots: BTreeSet::new(),
                    locations: Vec::new(),
                });
            }
        };
        for (ti, tup) in view_tuples.iter().enumerate() {
            let empty_post = BTreeMap::new();
            let pre_env = build_tuple_poly_env(TupleEnvArgs {
                ir,
                snap_id,
                module_name: &fv.module,
                snap,
                domain: &domain,
                tup,
                arg_vars: &arg_vars,
                post_overrides: &empty_post,
                separate_pre_post: false,
            });
            let post_env = build_tuple_poly_env(TupleEnvArgs {
                ir,
                snap_id,
                module_name: &fv.module,
                snap,
                domain: &domain,
                tup,
                arg_vars: &arg_vars,
                post_overrides: &slot_post_map,
                separate_pre_post: false,
            });
            if !branches.is_empty() {
                if let Some(early) = lower_fixed_view_branches_tup(
                    &branch_cfg,
                    fv,
                    ti,
                    tup,
                    &pre_env,
                    &mut equalities,
                    &mut missing_acc,
                ) {
                    return Ok(early);
                }
                continue;
            }
            match (
                expr_to_poly(&fv.body, &post_env, 0),
                expr_to_poly(&fv.body, &pre_env, 0),
            ) {
                (Ok(p_post), Ok(p_pre)) => {
                    let diff = PolyExpr::diff(p_post, p_pre);
                    collect_poly_missing(snap_id, &diff, &mut missing_acc);
                    equalities.push(LoweredConstraint {
                        label: format!("fix_view_{}_t{ti}", fv.qname),
                        poly: diff,
                        locations: Vec::new(),
                    });
                }
                (Err(e), _) | (_, Err(e)) => {
                    return Ok(poly_err_to_solve_outcome(
                        &e,
                        Some(snap_id),
                        Some(format!("fixed view `{}`: {}", fv.qname, e.message())),
                        Vec::new(),
                    ));
                }
            }
        }
    }

    if !missing_acc.is_empty() {
        return Ok(SolveLowerOutcome::Undetermined {
            code: UndeterminedCode::UnobservedDependency,
            limit_info: None,
            detail: format!(
                "change `{}` depends on {} unobserved slot(s)",
                ch.qname,
                missing_acc.len()
            ),
            missing_slots: missing_acc,
            locations: Vec::new(),
        });
    }

    Ok(SolveLowerOutcome::Ready(Box::new(LoweredSolveProblem {
        change_qname: ch.qname.clone(),
        change_module: ch.module.clone(),
        snapshot_id: snap_id.to_owned(),
        domain,
        search_vars,
        discrete_params,
        entity_bindings,
        explicit_bindings: explicit_bindings.clone(),
        active_targets: active_invs.iter().map(|i| i.qname.clone()).collect(),
        allow_slots,
        equalities,
        inequalities_le_zero,
        invertibles,
    })))
}

fn resolve_active_targets<'a>(
    ir: &'a UnifiedIr,
    ch: &IrChange,
    explicit: &[String],
) -> Result<(Vec<&'a IrInvariant>, Vec<&'a IrView>), IrError> {
    let mut fixed_views = Vec::new();
    let mut fixed_invs = BTreeSet::new();
    for decl in &ch.fixed_decls {
        if let Ok(inv) = resolve_invariant(ir, decl) {
            fixed_invs.insert(inv.qname.clone());
        } else if let Ok(view) = resolve_view_decl(ir, decl) {
            fixed_views.push(view);
        }
    }

    let mut target_names: BTreeSet<String> = if explicit.is_empty() {
        ir.constraint_system
            .invariants
            .values()
            .filter(|i| i.role == InvariantRole::Required)
            .map(|i| i.qname.clone())
            .collect()
    } else {
        let mut set = BTreeSet::new();
        for t in explicit {
            let inv = resolve_invariant(ir, t)
                .map_err(|e| IrError::usage("unknown_target", e.to_string()))?;
            set.insert(inv.qname.clone());
        }
        set
    };
    target_names.extend(fixed_invs);

    let mut invs = Vec::with_capacity(target_names.len());
    for q in target_names {
        if let Some(inv) = ir.constraint_system.invariants.get(&q) {
            invs.push(inv);
        }
    }
    Ok((invs, fixed_views))
}

pub(crate) enum EntityTupleError {
    Usage(IrError),
    LimitExceeded { max_pts: usize, actual: usize },
}

pub(crate) fn resolve_entity_tuples(
    snap_id: &str,
    snap: &IrSnapshot,
    params: &[(String, ResolvedType)],
    explicit_bindings: &BTreeMap<String, (String, String)>,
    max_pts: usize,
) -> Result<Vec<BTreeMap<String, String>>, EntityTupleError> {
    if params.is_empty() {
        return Ok(vec![BTreeMap::new()]);
    }
    let mut per_param: Vec<(String, Vec<String>)> = Vec::with_capacity(params.len());
    let mut total = 1usize;
    for (pname, pty) in params {
        let tq = entity_or_arrow_qname(pty).ok_or_else(|| {
            EntityTupleError::Usage(IrError::usage(
                "invalid_param_type",
                format!("parameter `{pname}` expected entity/arrow type"),
            ))
        })?;
        let choices = if let Some((bsnap, bsubj)) = explicit_bindings.get(pname) {
            if bsnap != snap_id {
                return Err(EntityTupleError::Usage(IrError::usage(
                    "invalid_binding_snapshot",
                    format!(
                        "`--bind {pname}=@{bsnap}/{bsubj}` does not match snapshot `{snap_id}`"
                    ),
                )));
            }
            let subj = snap.subjects.get(bsubj).ok_or_else(|| {
                EntityTupleError::Usage(IrError::usage(
                    "unknown_binding_subject",
                    format!("unknown bound subject `{bsubj}` in `{snap_id}`"),
                ))
            })?;
            if subj.type_qname != tq {
                return Err(EntityTupleError::Usage(IrError::usage(
                    "binding_type_mismatch",
                    format!(
                        "`--bind {pname}=@{bsnap}/{bsubj}` has type `{}`, expected `{tq}`",
                        subj.type_qname
                    ),
                )));
            }
            vec![bsubj.clone()]
        } else {
            let mut sids: Vec<String> = snap
                .subjects
                .iter()
                .filter(|(_, s)| s.type_qname == tq)
                .map(|(k, _)| k.clone())
                .collect();
            sids.sort();
            sids
        };
        total = total.saturating_mul(choices.len());
        if total > max_pts {
            return Err(EntityTupleError::LimitExceeded {
                max_pts,
                actual: total,
            });
        }
        per_param.push((pname.clone(), choices));
    }
    let mut out = vec![BTreeMap::new()];
    for (pname, choices) in per_param {
        let mut next = Vec::with_capacity(out.len().saturating_mul(choices.len()));
        for base in &out {
            for c in &choices {
                let mut m = base.clone();
                m.insert(pname.clone(), c.clone());
                next.push(m);
            }
        }
        out = next;
    }
    Ok(out)
}
