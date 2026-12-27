//! `solve` 用 統一 IR 低下器（`change` + `invariant` + `goal` + `invertible` + `when` + `fix`）。

use crate::poly_lower::{
    PolyLowerEnv, detect_coeff_domain, expr_to_poly, provenance_to_source_ref,
    scalar_from_typed_ir_value,
};
use crate::solve::coalgebra_lower::{
    DiscreteBranch, DiscreteParamMeta, DiscreteSlotEvalCtx, DiscreteSlotPost,
    build_discrete_branches, collect_discrete_params, eval_discrete_slot_post,
    is_discrete_finite_ty,
};
use crate::solve::coalgebra_specialize::{
    AllowBranchCtx, BranchLowerOutputs, BranchSpecCtx, DiscreteBranchLoopsCfg,
    lower_allow_value_across_branches, lower_change_branches_tup, lower_fixed_view_branches_tup,
    lower_invariant_branches_tup,
};
use crate::solve::lower_expr::{
    ChangeConstraintLowerer, FixedViewLowerCall, FormulaTupleLowerCall, TupleEnvArgs,
    WhenFilterPolicy, WhenFilterSpec, build_tuple_poly_env, collect_poly_missing,
    poly_err_to_solve_outcome,
};
use archsig_common::control::{Checkpoint, Control, Signal};
use archsig_eval::{SlotKey, resolve_invariant, resolve_view_decl};
use archsig_ir::{
    FieldState, InvariantRole, IrChange, IrChangeClause, IrError, IrInvariant, IrRat, IrSnapshot,
    IrValue, IrView, ResourceLimitInfo, SourceLocation, TypedExpr, UndeterminedCode, UnifiedIr,
    provenance_to_location,
};
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug)]
pub struct AllowSlotMeta {
    pub subject_id: String,
    pub field_name: String,
    pub field_ty: ResolvedType,
    pub cost: IrRat,
    pub post_poly: PolyExpr,
    pub discrete_post: Option<DiscreteSlotPost>,
    pub baseline: Option<IrValue>,
}

#[derive(Clone, Debug)]
pub struct LoweredConstraint {
    pub label: String,
    pub poly: PolyExpr,
    /// `true` なら狭義不等式 `poly < 0`、`false` なら非狭義 `poly <= 0`（等式・可逆では常に `false`）。
    pub strict: bool,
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
    pub explicit_bindings: BTreeMap<String, (String, String)>,
    pub active_targets: Vec<String>,
    pub allow_slots: Vec<AllowSlotMeta>,
    pub equalities: Vec<LoweredConstraint>,
    /// 線形不等式 `poly <= 0`（`strict == true` のとき `poly < 0`、`Q` / 有界 `Z` で許可）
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

struct PreparedSolveInputs<'a> {
    snap: &'a IrSnapshot,
    search_vars: Vec<String>,
    numeric_search_vars: Vec<String>,
    entity_params: Vec<(String, ResolvedType)>,
    active_invs: Vec<&'a IrInvariant>,
    fixed_views: Vec<&'a IrView>,
    domain: CoeffDomain,
    discrete_params: Vec<DiscreteParamMeta>,
    idempotent_eqs: Vec<LoweredConstraint>,
    branches: Vec<DiscreteBranch>,
    mutable_type_fields: BTreeSet<(String, String)>,
    active_change_tuples: Vec<BTreeMap<String, String>>,
    missing_acc: BTreeSet<SlotKey>,
}

#[derive(Clone, Copy, Debug)]
enum SolveLowerScope<'a> {
    /// 通常の `solve` / `--diagnose` / `--rational-relax`: `allow`・全 `goal`・`invertible`・`active_invs`・`fixed_views` を低下。
    Full,
    /// `solve --why-not` 専用: `allow`・`invertible`・パラメータ依存 `goal` のみを低下し、
    /// `required invariant`・`fixed_views`・パラメータ非依存 `goal` はターゲットオーバーレイ直接評価に委ねる。
    WhyNot(&'a BTreeSet<usize>),
}

impl SolveLowerScope<'_> {
    fn is_full(self) -> bool {
        matches!(self, Self::Full)
    }

    fn includes_goal(self, goal_idx: usize) -> bool {
        match self {
            Self::Full => true,
            Self::WhyNot(param_dep) => param_dep.contains(&goal_idx),
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn prepare_solve_inputs<'a>(
    ir: &'a UnifiedIr,
    snap_id: &str,
    ch: &'a IrChange,
    targets: &[String],
    law_module: Option<&str>,
    explicit_bindings: &BTreeMap<String, (String, String)>,
    scope: SolveLowerScope<'_>,
    control: &Control,
) -> Result<Result<PreparedSolveInputs<'a>, SolveLowerOutcome>, IrError> {
    let snap = ir.object_model.snapshots.get(snap_id).ok_or_else(|| {
        IrError::usage("unknown_snapshot", format!("unknown snapshot `{snap_id}`"))
    })?;

    let mut search_vars = Vec::new();
    let mut entity_params: Vec<(String, ResolvedType)> = Vec::new();
    let mut raw_discrete: Vec<(String, ResolvedType)> = Vec::new();
    let mut existing_names: BTreeSet<String> = snap.subjects.keys().cloned().collect();
    for (pname, pty) in &ch.params {
        existing_names.insert(pname.clone());
        if pty.target_qname().is_some() {
            entity_params.push((pname.clone(), pty.clone()));
        } else if matches!(pty, ResolvedType::Z | ResolvedType::Q | ResolvedType::Fp(_)) {
            search_vars.push(pname.clone());
        } else if is_discrete_finite_ty(pty, ir) {
            raw_discrete.push((pname.clone(), pty.clone()));
        } else {
            return Ok(Err(SolveLowerOutcome::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                limit_info: None,
                detail: format!(
                    "change `{}` mixes unsupported non-numeric parameter `{pname}` with algebraic solver",
                    ch.qname
                ),
                missing_slots: BTreeSet::new(),
                locations: Vec::new(),
            }));
        }
    }
    search_vars.sort();
    search_vars.dedup();
    let numeric_search_vars = search_vars.clone();

    let (active_invs, fixed_views) = resolve_active_targets(ir, ch, targets, law_module)?;

    let mut domain_exprs: Vec<&TypedExpr> = Vec::new();
    let mut goal_idx = 0usize;
    for cl in &ch.clauses {
        match cl {
            IrChangeClause::Allow { value, .. } | IrChangeClause::Invertible(value) => {
                domain_exprs.push(value);
            }
            IrChangeClause::Goal(value) => {
                if scope.includes_goal(goal_idx) {
                    domain_exprs.push(value);
                }
                goal_idx += 1;
            }
            IrChangeClause::FixDecl(_)
            | IrChangeClause::FixField { .. }
            | IrChangeClause::ObserveCost { .. } => {}
        }
    }
    let mut all_params = ch.params.clone();
    if scope.is_full() {
        for inv in &active_invs {
            domain_exprs.push(&inv.body);
            all_params.extend(inv.entity_params.iter().cloned());
            all_params.extend(inv.scalar_params.iter().cloned());
        }
    }
    let domain = match detect_coeff_domain(&domain_exprs, &all_params, ir) {
        Ok(d) => d,
        Err(e) => {
            return Ok(Err(poly_err_to_solve_outcome(
                &e,
                Some(snap_id),
                None,
                Vec::new(),
            )));
        }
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
        Err(early) => return Ok(Err(early)),
    };
    let discrete_params = discrete_collect.params;
    let branches =
        match build_discrete_branches(&discrete_params, snap_id, ir.limits.max_enum_points) {
            Ok(b) => b,
            Err(early) => return Ok(Err(early)),
        };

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
            return Ok(Err(SolveLowerOutcome::Undetermined {
                code: UndeterminedCode::ResourceLimitExceeded,
                limit_info: Some(ResourceLimitInfo::new(
                    "max_enum_points",
                    max_pts as u64,
                    actual as u64,
                )),
                detail: format!("entity tuple count {actual} exceeds max_enum_points={max_pts}"),
                missing_slots: BTreeSet::new(),
                locations: Vec::new(),
            }));
        }
    };
    if !entity_params.is_empty() && change_tuples.is_empty() {
        return Ok(Err(SolveLowerOutcome::Undetermined {
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            limit_info: None,
            detail: format!("no matching subjects for `{}` in `{snap_id}`", ch.qname),
            missing_slots: BTreeSet::new(),
            locations: Vec::new(),
        }));
    }

    let mutable_type_fields: BTreeSet<(String, String)> = ch
        .allows
        .iter()
        .filter(|a| !ch.fixed_fields.contains(&a.type_field))
        .map(|a| a.type_field.clone())
        .collect();

    let lowerer = ChangeConstraintLowerer {
        ir,
        snap_id,
        snap,
        domain: &domain,
        control,
        search_vars: &search_vars,
        mutable_type_fields: &mutable_type_fields,
        allow_inequalities: true,
    };
    let mut missing_acc = BTreeSet::new();
    let ch_owner = format!("change `{}`", ch.qname);
    let active_change_tuples = match lowerer.filter_when_tuples(
        WhenFilterSpec {
            owner_kind_and_name: &ch_owner,
            module_name: &ch.module,
            entity_params: &entity_params,
            when_expr: ch.when_expr.as_ref(),
            policy: WhenFilterPolicy {
                check_mutable_guard: true,
                fail_on_missing: false,
                require_non_empty: true,
            },
        },
        change_tuples,
        &mut missing_acc,
    ) {
        Ok(kept) => kept,
        Err(early) => return Ok(Err(early)),
    };

    Ok(Ok(PreparedSolveInputs {
        snap,
        search_vars,
        numeric_search_vars,
        entity_params,
        active_invs,
        fixed_views,
        domain,
        discrete_params,
        idempotent_eqs: discrete_collect.idempotent_eqs,
        branches,
        mutable_type_fields,
        active_change_tuples,
        missing_acc,
    }))
}

struct AllowLowerOut {
    slot_post_map: BTreeMap<(String, String), PolyExpr>,
    branch_slot_post_maps: Vec<BTreeMap<(String, String), PolyExpr>>,
    allow_slots: Vec<AllowSlotMeta>,
    discrete_mutable_fields: BTreeSet<(String, String)>,
}

fn lower_allow_slots(
    ir: &UnifiedIr,
    snap_id: &str,
    ch: &IrChange,
    control: &Control,
    arg_vars: &BTreeMap<String, PolyExpr>,
    freeze_slots: &[String],
    prep: &mut PreparedSolveInputs<'_>,
) -> Result<AllowLowerOut, SolveLowerOutcome> {
    let default_cost = ch
        .default_cost
        .clone()
        .unwrap_or_else(|| IrRat::from_int(1.into()));
    let single_inds = (prep.discrete_params.len() == 1)
        .then(|| prep.discrete_params[0].indicator_vars.as_slice());

    let mut slot_post_map: BTreeMap<(String, String), PolyExpr> = BTreeMap::new();
    let mut branch_slot_post_maps: Vec<BTreeMap<(String, String), PolyExpr>> =
        vec![BTreeMap::new(); prep.branches.len()];
    let mut allow_slots: Vec<AllowSlotMeta> = Vec::new();
    let mut discrete_mutable_fields: BTreeSet<(String, String)> = BTreeSet::new();

    let dummy_spec_ctx = BranchSpecCtx {
        ir,
        snap_id,
        snap: prep.snap,
        module_name: &ch.module,
        entity_params: &prep.entity_params,
        numeric_search_vars: &prep.numeric_search_vars,
        mutable_type_fields: &prep.mutable_type_fields,
        separate_pre_post: true,
        domain: &prep.domain,
        control,
    };

    for tup in &prep.active_change_tuples {
        let mut field_vars = BTreeMap::new();
        for (pname, sid) in tup {
            let Some(subj) = prep.snap.subjects.get(sid) else {
                continue;
            };
            for (fname, fstate) in &subj.fields {
                let pe = match fstate {
                    FieldState::Known { value, ty, .. } => {
                        if let Some(lit) = scalar_from_typed_ir_value(value, ty, &prep.domain) {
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
            domain: prep.domain.clone(),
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
            let Some(subj) = prep.snap.subjects.get(sid) else {
                continue;
            };
            if ch
                .fixed_fields
                .contains(&(subj.type_qname.clone(), field.clone()))
            {
                continue;
            }
            if !freeze_slots.is_empty() {
                let slot_key = format!("{sid}.{field}");
                if freeze_slots.iter().any(|fs| fs == &slot_key) {
                    continue;
                }
            }
            let Some(fstate) = subj.fields.get(field) else {
                continue;
            };
            let fty = match fstate {
                FieldState::Known { ty, .. } | FieldState::Missing { ty } => ty.clone(),
            };
            let baseline = match fstate {
                FieldState::Known { value: v, .. } => {
                    Some(v.resolve_self_snap(snap_id).into_owned())
                }
                _ => None,
            };
            let slot_prov = match fstate {
                FieldState::Known { provenance, .. } if provenance.anchor_path.is_some() => {
                    provenance
                }
                _ => &subj.provenance,
            };
            let key = (sid.clone(), field.clone());
            if is_discrete_finite_ty(&fty, ir) && !prep.branches.is_empty() {
                discrete_mutable_fields.insert((subj.type_qname.clone(), field.clone()));
                let dctx = DiscreteSlotEvalCtx {
                    ir,
                    snap_id,
                    tup,
                    control,
                };
                let dpost = eval_discrete_slot_post(&dctx, value, &mut prep.branches, &key)?;
                if slot_post_map.contains_key(&key) {
                    return Err(SolveLowerOutcome::Undetermined {
                        code: UndeterminedCode::ApplicabilityConditionNotMet,
                        limit_info: None,
                        detail: format!(
                            "conflicting `allow` updates for discrete slot `{sid}.{field}`"
                        ),
                        missing_slots: BTreeSet::new(),
                        locations: provenance_to_location(slot_prov).into_iter().collect(),
                    });
                }
                let dummy = PolyExpr::Const(
                    ScalarLit::zero_for(&prep.domain).unwrap_or_else(|_| ScalarLit::int(0)),
                );
                slot_post_map.insert(key, dummy.clone());
                allow_slots.push(AllowSlotMeta {
                    subject_id: sid.clone(),
                    field_name: field.clone(),
                    field_ty: fty,
                    cost: cost.clone().unwrap_or_else(|| default_cost.clone()),
                    post_poly: dummy,
                    discrete_post: Some(dpost),
                    baseline,
                });
                continue;
            }

            let (post_poly, per_branch_polys) = if !prep.branches.is_empty() {
                let actx = AllowBranchCtx {
                    sctx: &dummy_spec_ctx,
                    branches: &prep.branches,
                    single_inds,
                    tup,
                    pre_env: &pre_env,
                };
                let (lin, bpolys) = lower_allow_value_across_branches(
                    value,
                    &actx,
                    &format!("{target}.{field}"),
                    provenance_to_location(slot_prov).into_iter().collect(),
                    &mut prep.missing_acc,
                )?;
                (lin, Some(bpolys))
            } else {
                let allow_lowerer = ChangeConstraintLowerer {
                    ir,
                    snap_id,
                    snap: prep.snap,
                    domain: &prep.domain,
                    control,
                    search_vars: &prep.search_vars,
                    mutable_type_fields: &prep.mutable_type_fields,
                    allow_inequalities: true,
                };
                let spec_val = allow_lowerer.specialize_value_expr(
                    &ch.module,
                    &prep.entity_params,
                    value,
                    tup,
                    &pre_env,
                    &mut prep.missing_acc,
                )?;
                let p = expr_to_poly(&spec_val, &pre_env, 0).map_err(|e| {
                    poly_err_to_solve_outcome(
                        &e,
                        Some(snap_id),
                        Some(format!("allow `{target}.{field}`: {}", e.message())),
                        provenance_to_location(slot_prov).into_iter().collect(),
                    )
                })?;
                collect_poly_missing(snap_id, &p, &mut prep.missing_acc);
                (p, None)
            };
            if let Some(prev) = slot_post_map.get(&key) {
                if prev != &post_poly {
                    return Err(SolveLowerOutcome::Undetermined {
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
                allow_slots.push(AllowSlotMeta {
                    subject_id: sid.clone(),
                    field_name: field.clone(),
                    field_ty: fty,
                    cost: cost.clone().unwrap_or_else(|| default_cost.clone()),
                    post_poly,
                    discrete_post: None,
                    baseline,
                });
            }
        }
    }

    Ok(AllowLowerOut {
        slot_post_map,
        branch_slot_post_maps,
        allow_slots,
        discrete_mutable_fields,
    })
}

struct ConstraintAcc {
    equalities: Vec<LoweredConstraint>,
    inequalities_le_zero: Vec<LoweredConstraint>,
    invertibles: Vec<LoweredConstraint>,
    missing_acc: BTreeSet<SlotKey>,
}

struct ConstraintLowerCtx<'a> {
    ir: &'a UnifiedIr,
    snap_id: &'a str,
    ch: &'a IrChange,
    explicit_bindings: &'a BTreeMap<String, (String, String)>,
    control: &'a Control,
}

fn lower_change_and_invariant_constraints(
    ctx: &ConstraintLowerCtx<'_>,
    arg_vars: &BTreeMap<String, PolyExpr>,
    prep: &PreparedSolveInputs<'_>,
    allow_out: &AllowLowerOut,
    scope: SolveLowerScope<'_>,
) -> Result<Result<ConstraintAcc, SolveLowerOutcome>, IrError> {
    let ConstraintLowerCtx {
        ir,
        snap_id,
        ch,
        explicit_bindings,
        control,
    } = *ctx;
    let lowerer = ChangeConstraintLowerer {
        ir,
        snap_id,
        snap: prep.snap,
        domain: &prep.domain,
        control,
        search_vars: &prep.search_vars,
        mutable_type_fields: &prep.mutable_type_fields,
        allow_inequalities: true,
    };
    let numeric_mutable_fields: BTreeSet<(String, String)> = prep
        .mutable_type_fields
        .difference(&allow_out.discrete_mutable_fields)
        .cloned()
        .collect();
    let single_inds = (prep.discrete_params.len() == 1)
        .then(|| prep.discrete_params[0].indicator_vars.as_slice());
    let branch_cfg = DiscreteBranchLoopsCfg {
        ir,
        snap_id,
        snap: prep.snap,
        entity_params: &prep.entity_params,
        numeric_search_vars: &prep.numeric_search_vars,
        numeric_mutable_fields: &numeric_mutable_fields,
        branches: &prep.branches,
        branch_post_maps: &allow_out.branch_slot_post_maps,
        single_inds,
        arg_vars,
        domain: &prep.domain,
        control,
    };

    let mut acc = ConstraintAcc {
        equalities: prep.idempotent_eqs.clone(),
        inequalities_le_zero: Vec::new(),
        invertibles: Vec::new(),
        missing_acc: prep.missing_acc.clone(),
    };

    for (ti, tup) in prep.active_change_tuples.iter().enumerate() {
        if !prep.branches.is_empty() {
            let mut bout = BranchLowerOutputs {
                equalities: &mut acc.equalities,
                inequalities_le_zero: &mut acc.inequalities_le_zero,
                invertibles: &mut acc.invertibles,
                missing_acc: &mut acc.missing_acc,
            };
            let included_goals = match scope {
                SolveLowerScope::Full => None,
                SolveLowerScope::WhyNot(set) => Some(set),
            };
            if let Some(early) =
                lower_change_branches_tup(&branch_cfg, ch, ti, tup, included_goals, &mut bout)
            {
                return Ok(Err(early));
            }
            continue;
        }
        let goal_env = build_tuple_poly_env(TupleEnvArgs {
            ir,
            snap_id,
            snap: prep.snap,
            domain: &prep.domain,
            tup,
            arg_vars,
            post_overrides: &allow_out.slot_post_map,
            separate_pre_post: true,
        });
        for (gi, gexpr) in ch.goal_exprs.iter().enumerate() {
            if !scope.includes_goal(gi) {
                continue;
            }
            let label_prefix = format!("goal_{gi}_t{ti}");
            if let Some(early) = lowerer.lower_formula(
                FormulaTupleLowerCall {
                    module_name: &ch.module,
                    entity_params: &prep.entity_params,
                    expr: gexpr,
                    locs: Vec::new(),
                    label_prefix: &label_prefix,
                    tup,
                    arg_vars,
                    post_overrides: &allow_out.slot_post_map,
                    separate_pre_post: true,
                },
                None,
                &mut acc.equalities,
                &mut acc.inequalities_le_zero,
                Some(&mut acc.invertibles),
                &mut acc.missing_acc,
            ) {
                return Ok(Err(early));
            }
        }
        for (ii, iexpr) in ch.invertible_exprs.iter().enumerate() {
            let spec_iexpr = match lowerer.specialize_value_expr(
                &ch.module,
                &prep.entity_params,
                iexpr,
                tup,
                &goal_env,
                &mut acc.missing_acc,
            ) {
                Ok(e) => e,
                Err(early) => return Ok(Err(early)),
            };
            match expr_to_poly(&spec_iexpr, &goal_env, 0) {
                Ok(poly) => {
                    collect_poly_missing(snap_id, &poly, &mut acc.missing_acc);
                    acc.invertibles.push(LoweredConstraint {
                        label: format!("invertible_{ii}_t{ti}"),
                        poly,
                        strict: false,
                        locations: Vec::new(),
                    });
                }
                Err(e) => {
                    return Ok(Err(poly_err_to_solve_outcome(
                        &e,
                        Some(snap_id),
                        Some(format!("invertible clause: {}", e.message())),
                        Vec::new(),
                    )));
                }
            }
        }
    }

    if !scope.is_full() {
        return Ok(Ok(acc));
    }

    for inv in &prep.active_invs {
        if !inv.scalar_params.is_empty() {
            return Ok(Err(SolveLowerOutcome::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                limit_info: None,
                detail: format!(
                    "invariant `{}` has symbolic scalar parameter(s); use `--future-req`",
                    inv.qname
                ),
                missing_slots: BTreeSet::new(),
                locations: Vec::new(),
            }));
        }
        let inv_tuples = match resolve_entity_tuples(
            snap_id,
            prep.snap,
            &inv.entity_params,
            explicit_bindings,
            ir.limits.max_enum_points,
        ) {
            Ok(t) => t,
            Err(EntityTupleError::Usage(e)) => return Err(e),
            Err(EntityTupleError::LimitExceeded { max_pts, actual }) => {
                return Ok(Err(SolveLowerOutcome::Undetermined {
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
                }));
            }
        };
        let inv_owner = format!("invariant `{}`", inv.qname);
        let kept_inv_tuples = match lowerer.filter_when_tuples(
            WhenFilterSpec {
                owner_kind_and_name: &inv_owner,
                module_name: &inv.module,
                entity_params: &inv.entity_params,
                when_expr: inv.when_expr.as_ref(),
                policy: WhenFilterPolicy {
                    check_mutable_guard: true,
                    fail_on_missing: false,
                    require_non_empty: false,
                },
            },
            inv_tuples,
            &mut acc.missing_acc,
        ) {
            Ok(kept) => kept,
            Err(early) => return Ok(Err(early)),
        };
        for (ti, tup) in kept_inv_tuples.iter().enumerate() {
            let inv_locs: Vec<SourceLocation> = tup
                .values()
                .filter_map(|sid| prep.snap.subjects.get(sid))
                .filter_map(|s| provenance_to_location(&s.provenance))
                .collect();
            let label_prefix = format!("{}_t{ti}", inv.qname);
            if !prep.branches.is_empty() {
                let mut bout = BranchLowerOutputs {
                    equalities: &mut acc.equalities,
                    inequalities_le_zero: &mut acc.inequalities_le_zero,
                    invertibles: &mut acc.invertibles,
                    missing_acc: &mut acc.missing_acc,
                };
                if let Some(early) = lower_invariant_branches_tup(
                    &branch_cfg,
                    inv,
                    &label_prefix,
                    &inv_locs,
                    tup,
                    &mut bout,
                ) {
                    return Ok(Err(early));
                }
                continue;
            }
            if let Some(early) = lowerer.lower_formula(
                FormulaTupleLowerCall {
                    module_name: &inv.module,
                    entity_params: &inv.entity_params,
                    expr: &inv.body,
                    locs: inv_locs,
                    label_prefix: &label_prefix,
                    tup,
                    arg_vars,
                    post_overrides: &allow_out.slot_post_map,
                    separate_pre_post: false,
                },
                None,
                &mut acc.equalities,
                &mut acc.inequalities_le_zero,
                Some(&mut acc.invertibles),
                &mut acc.missing_acc,
            ) {
                return Ok(Err(early));
            }
        }
    }

    for fv in &prep.fixed_views {
        if fv.params.iter().any(|(_, ty)| ty.target_qname().is_none()) {
            return Ok(Err(SolveLowerOutcome::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                limit_info: None,
                detail: format!(
                    "fixed view `{}` takes non-entity scalar parameter(s)",
                    fv.qname
                ),
                missing_slots: BTreeSet::new(),
                locations: Vec::new(),
            }));
        }
        let view_tuples = match resolve_entity_tuples(
            snap_id,
            prep.snap,
            &fv.params,
            &BTreeMap::new(),
            ir.limits.max_enum_points,
        ) {
            Ok(t) => t,
            Err(EntityTupleError::Usage(e)) => return Err(e),
            Err(EntityTupleError::LimitExceeded { max_pts, actual }) => {
                return Ok(Err(SolveLowerOutcome::Undetermined {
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
                }));
            }
        };
        if !prep.branches.is_empty() {
            for (ti, tup) in view_tuples.iter().enumerate() {
                let empty_post = BTreeMap::new();
                let pre_env = build_tuple_poly_env(TupleEnvArgs {
                    ir,
                    snap_id,
                    snap: prep.snap,
                    domain: &prep.domain,
                    tup,
                    arg_vars,
                    post_overrides: &empty_post,
                    separate_pre_post: false,
                });
                if let Some(early) = lower_fixed_view_branches_tup(
                    &branch_cfg,
                    fv,
                    ti,
                    tup,
                    &pre_env,
                    &mut acc.equalities,
                    &mut acc.missing_acc,
                ) {
                    return Ok(Err(early));
                }
            }
        } else if let Err(early) = lowerer.lower_fixed_view_diffs(
            FixedViewLowerCall {
                view: fv,
                view_tuples: &view_tuples,
                arg_vars,
                post_overrides: &allow_out.slot_post_map,
            },
            None,
            &mut acc.equalities,
            &mut acc.missing_acc,
        ) {
            return Ok(Err(early));
        }
    }

    Ok(Ok(acc))
}

pub fn lower_solve_problem_in_module(
    ir: &UnifiedIr,
    snap_id: &str,
    ch: &IrChange,
    targets: &[String],
    law_module: Option<&str>,
    explicit_bindings: &BTreeMap<String, (String, String)>,
    control: &Control,
) -> Result<SolveLowerOutcome, IrError> {
    lower_solve_problem_with_scope(
        ir,
        snap_id,
        ch,
        targets,
        law_module,
        explicit_bindings,
        &[],
        SolveLowerScope::Full,
        control,
    )
}

#[allow(clippy::too_many_arguments)]
pub fn lower_solve_problem_in_module_with_freeze(
    ir: &UnifiedIr,
    snap_id: &str,
    ch: &IrChange,
    targets: &[String],
    law_module: Option<&str>,
    explicit_bindings: &BTreeMap<String, (String, String)>,
    freeze_slots: &[String],
    control: &Control,
) -> Result<SolveLowerOutcome, IrError> {
    lower_solve_problem_with_scope(
        ir,
        snap_id,
        ch,
        targets,
        law_module,
        explicit_bindings,
        freeze_slots,
        SolveLowerScope::Full,
        control,
    )
}

/// `solve --why-not` 専用低下器。
///
/// `required invariant`・`fixed_views`・パラメータ非依存 `goal` の多項式低下を行わず、
/// 対象 `change` の `allow`・`invertible`・パラメータ依存 `goal` のみを低下する。
#[allow(clippy::too_many_arguments)]
pub fn lower_solve_problem_for_why_not(
    ir: &UnifiedIr,
    snap_id: &str,
    ch: &IrChange,
    targets: &[String],
    law_module: Option<&str>,
    explicit_bindings: &BTreeMap<String, (String, String)>,
    param_dependent_goal_indices: &BTreeSet<usize>,
    control: &Control,
) -> Result<SolveLowerOutcome, IrError> {
    lower_solve_problem_with_scope(
        ir,
        snap_id,
        ch,
        targets,
        law_module,
        explicit_bindings,
        &[],
        SolveLowerScope::WhyNot(param_dependent_goal_indices),
        control,
    )
}

#[allow(clippy::too_many_arguments)]
fn lower_solve_problem_with_scope(
    ir: &UnifiedIr,
    snap_id: &str,
    ch: &IrChange,
    targets: &[String],
    law_module: Option<&str>,
    explicit_bindings: &BTreeMap<String, (String, String)>,
    freeze_slots: &[String],
    scope: SolveLowerScope<'_>,
    control: &Control,
) -> Result<SolveLowerOutcome, IrError> {
    if let Err(sig) = control.checkpoint(Checkpoint::Work) {
        return Ok(SolveLowerOutcome::Interrupted {
            signal: sig,
            detail: "solve lowering cancelled".to_owned(),
        });
    }

    let mut prep = match prepare_solve_inputs(
        ir,
        snap_id,
        ch,
        targets,
        law_module,
        explicit_bindings,
        scope,
        control,
    )? {
        Ok(p) => p,
        Err(early) => return Ok(early),
    };

    let mut arg_vars = BTreeMap::new();
    for sv in &prep.search_vars {
        arg_vars.insert(sv.clone(), PolyExpr::param(sv));
    }

    let allow_out =
        match lower_allow_slots(ir, snap_id, ch, control, &arg_vars, freeze_slots, &mut prep) {
            Ok(a) => a,
            Err(early) => return Ok(early),
        };

    let constraint_ctx = ConstraintLowerCtx {
        ir,
        snap_id,
        ch,
        explicit_bindings,
        control,
    };
    let acc = match lower_change_and_invariant_constraints(
        &constraint_ctx,
        &arg_vars,
        &prep,
        &allow_out,
        scope,
    )? {
        Ok(a) => a,
        Err(early) => return Ok(early),
    };

    if !acc.missing_acc.is_empty() {
        return Ok(SolveLowerOutcome::Undetermined {
            code: UndeterminedCode::UnobservedDependency,
            limit_info: None,
            detail: format!(
                "change `{}` depends on {} unobserved slot(s)",
                ch.qname,
                acc.missing_acc.len()
            ),
            missing_slots: acc.missing_acc,
            locations: Vec::new(),
        });
    }

    Ok(SolveLowerOutcome::Ready(Box::new(LoweredSolveProblem {
        change_qname: ch.qname.clone(),
        change_module: ch.module.clone(),
        snapshot_id: snap_id.to_owned(),
        domain: prep.domain,
        search_vars: prep.search_vars,
        discrete_params: prep.discrete_params,
        explicit_bindings: explicit_bindings.clone(),
        active_targets: prep.active_invs.iter().map(|i| i.qname.clone()).collect(),
        allow_slots: allow_out.allow_slots,
        equalities: acc.equalities,
        inequalities_le_zero: acc.inequalities_le_zero,
        invertibles: acc.invertibles,
    })))
}

pub(crate) fn resolve_active_targets<'a>(
    ir: &'a UnifiedIr,
    ch: &IrChange,
    explicit: &[String],
    law_module: Option<&str>,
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
        let mut seed_types: BTreeSet<String> = BTreeSet::new();
        for (_, pty) in &ch.params {
            if let Some(tq) = pty.target_qname() {
                seed_types.insert(tq.to_owned());
            }
        }
        for allow in &ch.allows {
            seed_types.insert(allow.type_field.0.clone());
        }
        for (tq, _) in &ch.target_fields {
            seed_types.insert(tq.clone());
        }
        for (tq, _) in &ch.fixed_fields {
            seed_types.insert(tq.clone());
        }
        for view in &fixed_views {
            for (_, pty) in &view.params {
                if let Some(tq) = pty.target_qname() {
                    seed_types.insert(tq.to_owned());
                }
            }
            for (tq, _) in &view.support_fields {
                seed_types.insert(tq.clone());
            }
        }
        for q in &fixed_invs {
            if let Some(inv) = ir.constraint_system.invariants.get(q) {
                for (_, pty) in &inv.entity_params {
                    if let Some(tq) = pty.target_qname() {
                        seed_types.insert(tq.to_owned());
                    }
                }
                for (tq, _) in &inv.support_fields {
                    seed_types.insert(tq.clone());
                }
            }
        }
        if seed_types.is_empty() {
            ir.constraint_system
                .invariants
                .values()
                .filter(|i| {
                    i.role == InvariantRole::Required && law_module.is_none_or(|lm| i.module == lm)
                })
                .map(|i| i.qname.clone())
                .collect()
        } else {
            // 連結成分閉包: 対象エンティティ型と同一 invariant を共有するエンティティ型へ拡張
            let req_invs: Vec<&IrInvariant> = ir
                .constraint_system
                .invariants
                .values()
                .filter(|i| {
                    i.role == InvariantRole::Required && law_module.is_none_or(|lm| i.module == lm)
                })
                .collect();
            let mut component = seed_types;
            let mut changed = true;
            while changed {
                changed = false;
                for inv in &req_invs {
                    let mut inv_types: BTreeSet<&str> = BTreeSet::new();
                    for (_, pty) in &inv.entity_params {
                        if let Some(tq) = pty.target_qname() {
                            inv_types.insert(tq);
                        }
                    }
                    for (tq, _) in &inv.support_fields {
                        inv_types.insert(tq.as_str());
                    }
                    if inv_types.iter().any(|t| component.contains(*t)) {
                        for t in inv_types {
                            if component.insert(t.to_owned()) {
                                changed = true;
                            }
                        }
                    }
                }
            }
            req_invs
                .into_iter()
                .filter(|inv| {
                    (inv.entity_params.is_empty() && inv.support_fields.is_empty())
                        || inv
                            .entity_params
                            .iter()
                            .filter_map(|(_, pty)| pty.target_qname())
                            .any(|t| component.contains(t))
                        || inv
                            .support_fields
                            .iter()
                            .any(|(tq, _)| component.contains(tq))
                })
                .map(|i| i.qname.clone())
                .collect()
        }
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
        let tq = pty.target_qname().ok_or_else(|| {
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
