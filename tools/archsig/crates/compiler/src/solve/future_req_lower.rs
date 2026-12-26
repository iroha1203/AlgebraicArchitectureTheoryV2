//! `solve --future-req` 用の IR 低下・比較理論・基点・方向解析ヘルパー。

use crate::poly_lower::expr_to_poly;
use crate::shigure_bridge::{CompileCtx, build_shigure_provenance, run_shigure_guarded};
use crate::solve::SolveRequest;
use crate::solve::lower::{EntityTupleError, SolveLowerOutcome, resolve_entity_tuples};
use crate::solve::lower_expr::{
    ChangeConstraintLowerer, FixedViewLowerCall, FormulaTupleLowerCall, TupleEnvArgs,
    WhenFilterPolicy, WhenFilterSpec, build_tuple_poly_env, collect_poly_missing,
};
use archsig_common::control::Signal;
use archsig_eval::{EvalError, SlotKey, resolve_view_decl};
use archsig_ir::{
    IrChange, IrChangeClause, IrError, IrInvariant, IrSnapshot, ResourceLimitInfo, UndeterminedCode,
};
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::algebra::ExprBindings;
use archsig_shigure::algebra::artin::{AffineSolutionField, solve_affine_field};
use archsig_shigure::algebra::poly::{AlgebraError, Poly, try_affine_rows};
use archsig_shigure::algebra::scalar::{FpElem, Rat};
use archsig_shigure::algebra::scalar_lit::{PolyVarRef, map_poly_vars};
use archsig_shigure::ir::multi_lift::{
    MultiLiftFutureReqSpec, MultiLiftLawSpec, MultiLiftNamedVecSpec, MultiLiftTaskSpec,
    MultiLiftTheoryCompSpec,
};
use archsig_shigure::ir::provenance::{MathClause, OriginKind, Provenance, SourceRef};
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use num_bigint::BigInt;
use std::collections::{BTreeMap, BTreeSet};

pub(crate) enum FreqErrKind {
    Error(IrError),
    Interrupted(Signal, String),
    Undetermined {
        code: UndeterminedCode,
        limit_info: Option<ResourceLimitInfo>,
        detail: String,
        missing_slots: BTreeSet<SlotKey>,
    },
}

fn freq_undet(code: UndeterminedCode, detail: String) -> FreqErrKind {
    FreqErrKind::Undetermined {
        code,
        limit_info: None,
        detail,
        missing_slots: BTreeSet::new(),
    }
}

fn poly_lower_err_to_freq_err(
    snap_id: &str,
    err: crate::poly_lower::PolyLowerError,
    context: &str,
) -> FreqErrKind {
    use crate::poly_lower::PolyLowerError;
    match err {
        PolyLowerError::Cancelled { signal, detail } => FreqErrKind::Interrupted(signal, detail),
        PolyLowerError::ResourceLimitExceeded { info, detail } => FreqErrKind::Undetermined {
            code: UndeterminedCode::ResourceLimitExceeded,
            limit_info: Some(info),
            detail,
            missing_slots: BTreeSet::new(),
        },
        PolyLowerError::Unobserved(slots) => {
            let joined = slots.iter().cloned().collect::<Vec<_>>().join(", ");
            FreqErrKind::Undetermined {
                code: UndeterminedCode::UnobservedDependency,
                limit_info: None,
                detail: format!("{context}: unobserved slot(s): {joined}"),
                missing_slots: crate::shigure_bridge::raw_slots_to_keys(Some(snap_id), &slots),
            }
        }
        PolyLowerError::UnsupportedCoeffDomain(detail) => freq_undet(
            UndeterminedCode::UnsupportedCoeffRing,
            format!("{context}: {detail}"),
        ),
        PolyLowerError::NonPolynomial(detail)
        | PolyLowerError::EqualityExpected(detail)
        | PolyLowerError::Nonlinear(detail) => freq_undet(
            UndeterminedCode::ApplicabilityConditionNotMet,
            format!("{context}: {detail}"),
        ),
    }
}

fn map_freq_tuples(
    res: Result<Vec<BTreeMap<String, String>>, EntityTupleError>,
    owner: &str,
) -> Result<Vec<BTreeMap<String, String>>, FreqErrKind> {
    match res {
        Ok(t) => Ok(t),
        Err(EntityTupleError::Usage(e)) => Err(FreqErrKind::Error(e)),
        Err(EntityTupleError::LimitExceeded { max_pts, actual }) => {
            Err(FreqErrKind::Undetermined {
                code: UndeterminedCode::ResourceLimitExceeded,
                limit_info: Some(ResourceLimitInfo::new(
                    "max_enum_points",
                    max_pts as u64,
                    actual as u64,
                )),
                detail: format!(
                    "`{owner}` entity tuple count {actual} exceeds max_enum_points={max_pts}"
                ),
                missing_slots: BTreeSet::new(),
            })
        }
    }
}

fn solve_outcome_to_freq_err(e: SolveLowerOutcome) -> FreqErrKind {
    match e {
        SolveLowerOutcome::Interrupted { signal, detail } => {
            FreqErrKind::Interrupted(signal, detail)
        }
        SolveLowerOutcome::Undetermined {
            code,
            limit_info,
            detail,
            missing_slots,
            ..
        } => FreqErrKind::Undetermined {
            code,
            limit_info,
            detail,
            missing_slots,
        },
        SolveLowerOutcome::Ready(_) => freq_undet(
            UndeterminedCode::ApplicabilityConditionNotMet,
            "unexpected Ready outcome during future_req lowering".to_owned(),
        ),
    }
}

pub(crate) struct FutureReqSpecArgs<'a> {
    pub(crate) ctx: &'a CompileCtx<'a>,
    pub(crate) snap_id: &'a str,
    pub(crate) ch: &'a IrChange,
    pub(crate) freq_inv: &'a IrInvariant,
    pub(crate) base_invs: &'a [&'a IrInvariant],
    pub(crate) comp_invs: &'a [(String, Vec<&'a IrInvariant>)],
    pub(crate) req_vars: &'a [String],
    pub(crate) internal_vars: &'a [String],
    pub(crate) requirements: Vec<MultiLiftNamedVecSpec>,
    pub(crate) domain: &'a CoeffDomain,
    pub(crate) req: &'a SolveRequest,
}

struct LowerInvCtx<'a> {
    snap_id: &'a str,
    arg_vars: &'a BTreeMap<String, PolyExpr>,
    slot_post_map: &'a BTreeMap<(String, String), PolyExpr>,
    explicit_bindings: &'a BTreeMap<String, (String, String)>,
    lowerer: &'a ChangeConstraintLowerer<'a>,
}

pub(crate) fn build_future_req_spec(
    args: FutureReqSpecArgs<'_>,
) -> Result<MultiLiftTaskSpec, FreqErrKind> {
    let FutureReqSpecArgs {
        ctx,
        snap_id,
        ch,
        freq_inv,
        base_invs,
        comp_invs,
        req_vars,
        internal_vars,
        requirements,
        domain,
        req,
    } = args;
    let snap = &ctx.ir.object_model.snapshots[snap_id];
    let mut arg_vars = BTreeMap::new();
    for rv in req_vars {
        arg_vars.insert(rv.clone(), PolyExpr::param(rv));
    }
    for iv in internal_vars {
        arg_vars.insert(iv.clone(), PolyExpr::param(iv));
    }

    let mutable_type_fields: BTreeSet<(String, String)> = ch
        .allows
        .iter()
        .filter(|a| !ch.fixed_fields.contains(&a.type_field))
        .map(|a| a.type_field.clone())
        .collect();
    let mut all_search_vars: Vec<String> = internal_vars.to_vec();
    all_search_vars.extend(req_vars.iter().cloned());

    let lowerer = ChangeConstraintLowerer {
        ir: ctx.ir,
        snap_id,
        snap,
        domain,
        control: ctx.control,
        search_vars: &all_search_vars,
        mutable_type_fields: &mutable_type_fields,
        allow_inequalities: false,
    };

    let (active_tuples, slot_post_map) = lower_change_allow_posts(&AllowPostsCtx {
        ctx,
        snap_id,
        ch,
        snap,
        arg_vars: &arg_vars,
        domain,
        explicit_bindings: &req.bindings,
        lowerer: &lowerer,
    })?;

    let inv_ctx = LowerInvCtx {
        snap_id,
        arg_vars: &arg_vars,
        slot_post_map: &slot_post_map,
        explicit_bindings: &req.bindings,
        lowerer: &lowerer,
    };

    let mut laws = Vec::new();
    let mut seen_law_names = BTreeSet::new();
    lower_change_goals_into_laws(&inv_ctx, ch, &active_tuples, &mut laws, &mut seen_law_names)?;
    lower_fixed_views_into_laws(&inv_ctx, ch, &mut laws, &mut seen_law_names)?;
    lower_inv_into_laws(&inv_ctx, freq_inv, &mut laws, &mut seen_law_names)?;
    for binv in base_invs {
        if binv.qname == freq_inv.qname {
            continue;
        }
        lower_inv_into_laws(&inv_ctx, binv, &mut laws, &mut seen_law_names)?;
    }

    let mut theory_comparisons = Vec::new();
    for (mod_name, cinvs) in comp_invs {
        let mut extra_laws = Vec::new();
        let mut tc_seen = BTreeSet::new();
        for ci in cinvs {
            lower_inv_into_laws(&inv_ctx, ci, &mut extra_laws, &mut tc_seen)?;
        }
        theory_comparisons.push(MultiLiftTheoryCompSpec {
            name: mod_name.clone(),
            extra_laws,
        });
    }

    let candidates = solve_base_point_candidates(ctx, req_vars, internal_vars, &laws, domain)?;

    let mut prov = build_shigure_provenance(ctx.ir, vec![MathClause::AatCh12Prop12Dot20]);
    if prov.origins.is_empty() {
        prov = Provenance::new(
            vec![SourceRef::new("future_req", OriginKind::StaticAnalysis)],
            vec![MathClause::AatCh12Prop12Dot20],
        );
    }

    Ok(MultiLiftTaskSpec {
        name: format!("future_req:{}", freq_inv.qname),
        coeff_domain: domain.clone(),
        provenance: prov,
        triple_lift: None,
        nonabelian_overlap: None,
        future_req: Some(MultiLiftFutureReqSpec {
            req_vars: req_vars.to_vec(),
            internal_vars: internal_vars.to_vec(),
            laws,
            base_ring_contrast: None,
            candidates,
            requirements,
            theory_comparisons,
        }),
        unobserved_slots: Vec::new(),
    })
}

fn map_base_point_err<T>(
    res: Result<Result<Option<T>, AlgebraError>, EvalError>,
) -> Result<Option<T>, FreqErrKind> {
    match res {
        Ok(Ok(vals)) => Ok(vals),
        Ok(Err(AlgebraError::Cancelled { signal, detail }))
        | Err(EvalError::Interrupted { signal, detail }) => {
            Err(FreqErrKind::Interrupted(signal, detail))
        }
        Ok(Err(AlgebraError::ResourceLimitExceeded {
            limit_name,
            limit,
            observed,
            detail,
        })) => Err(FreqErrKind::Undetermined {
            code: UndeterminedCode::ResourceLimitExceeded,
            limit_info: Some(ResourceLimitInfo::new(limit_name, limit, observed)),
            detail,
            missing_slots: BTreeSet::new(),
        }),
        Ok(Err(_)) | Err(_) => Ok(None),
    }
}

fn solve_base_point_candidates(
    ctx: &CompileCtx<'_>,
    req_vars: &[String],
    internal_vars: &[String],
    laws: &[MultiLiftLawSpec],
    domain: &CoeffDomain,
) -> Result<Vec<MultiLiftNamedVecSpec>, FreqErrKind> {
    let zero_lit = match domain {
        CoeffDomain::Fp(p) => ScalarLit::Fp {
            value: num_bigint::BigUint::from(0u32),
            modulus: p.clone(),
        },
        _ => ScalarLit::Q {
            num: BigInt::from(0),
            den: BigInt::from(1),
        },
    };

    let mut values = BTreeMap::new();
    for rv in req_vars {
        values.insert(rv.clone(), zero_lit.clone());
    }
    for iv in internal_vars {
        values.insert(iv.clone(), zero_lit.clone());
    }

    // `t = 0` 上の基底解が線形系で求まる場合は自明零より優先して有効基点を構成する
    if let Ok((vord, bind)) = ExprBindings::from_slices(&[], &[], internal_vars) {
        let t_zero_laws: Vec<PolyExpr> = laws
            .iter()
            .map(|l| subst_zero_req_vars(&l.poly, req_vars, &zero_lit))
            .collect();
        let solved: Option<Vec<Option<ScalarLit>>> = match domain {
            CoeffDomain::Q => map_base_point_err(run_shigure_guarded(ctx.ir, ctx.control, || {
                let mut polys = Vec::with_capacity(t_zero_laws.len());
                for p in &t_zero_laws {
                    polys.push(Poly::from_expr_q(p, &bind)?);
                }
                if let Some((mat, rhs)) = try_affine_rows(&polys, vord.len())
                    && let AffineSolutionField::Consistent { particular, .. } =
                        solve_affine_field(&mat, &rhs, vord.len(), &Rat::zero())?
                {
                    return Ok(Some(
                        particular
                            .into_iter()
                            .map(|val| ScalarLit::rat(val.num().clone(), val.den().clone()))
                            .collect(),
                    ));
                }
                Ok(None)
            }))?,
            CoeffDomain::Fp(p) => {
                map_base_point_err(run_shigure_guarded(ctx.ir, ctx.control, || {
                    let z = FpElem::try_zero(p.clone())?;
                    let mut polys = Vec::with_capacity(t_zero_laws.len());
                    for pe in &t_zero_laws {
                        polys.push(Poly::from_expr_fp(pe, &bind, p)?);
                    }
                    if let Some((mat, rhs)) = try_affine_rows(&polys, vord.len())
                        && let AffineSolutionField::Consistent { particular, .. } =
                            solve_affine_field(&mat, &rhs, vord.len(), &z)?
                    {
                        return Ok(Some(
                            particular
                                .into_iter()
                                .map(|val| {
                                    ScalarLit::fp(
                                        BigInt::from(val.value().clone()),
                                        val.modulus().clone(),
                                    )
                                })
                                .collect(),
                        ));
                    }
                    Ok(None)
                }))?
            }
            CoeffDomain::Z => None,
        };
        if let Some(lits) = solved {
            for (iv, lit) in internal_vars
                .iter()
                .zip(lits)
                .filter_map(|(k, v)| v.map(|l| (k, l)))
            {
                values.insert(iv.clone(), lit);
            }
        }
    }

    Ok(vec![MultiLiftNamedVecSpec {
        id: "base".to_owned(),
        values,
    }])
}

fn subst_zero_req_vars(p: &PolyExpr, req_vars: &[String], zero: &ScalarLit) -> PolyExpr {
    archsig_shigure::algebra::map_poly_vars(p, |v| {
        let name = v.name();
        if req_vars.iter().any(|r| r == name) {
            Some(PolyExpr::Const(zero.clone()))
        } else {
            Some(PolyExpr::ParamVar(name.to_owned()))
        }
    })
}

struct AllowPostsCtx<'a> {
    ctx: &'a CompileCtx<'a>,
    snap_id: &'a str,
    ch: &'a IrChange,
    snap: &'a IrSnapshot,
    arg_vars: &'a BTreeMap<String, PolyExpr>,
    domain: &'a CoeffDomain,
    explicit_bindings: &'a BTreeMap<String, (String, String)>,
    lowerer: &'a ChangeConstraintLowerer<'a>,
}

type ActivePostsResult = (
    Vec<BTreeMap<String, String>>,
    BTreeMap<(String, String), PolyExpr>,
);

fn lower_change_allow_posts(ac: &AllowPostsCtx<'_>) -> Result<ActivePostsResult, FreqErrKind> {
    let ent_params: Vec<(String, ResolvedType)> = ac
        .ch
        .params
        .iter()
        .filter(|(_, t)| t.target_qname().is_some())
        .cloned()
        .collect();
    let tuples = map_freq_tuples(
        resolve_entity_tuples(
            ac.snap_id,
            ac.snap,
            &ent_params,
            ac.explicit_bindings,
            ac.ctx.ir.limits.max_enum_points,
        ),
        &ac.ch.qname,
    )?;
    if !ent_params.is_empty() && tuples.is_empty() {
        return Err(freq_undet(
            UndeterminedCode::ApplicabilityConditionNotMet,
            format!(
                "no matching subjects for `{}` in `{}`",
                ac.ch.qname, ac.snap_id
            ),
        ));
    }

    let mut dummy_missing = BTreeSet::new();
    let ch_owner = format!("change `{}`", ac.ch.qname);
    let active_tuples = ac
        .lowerer
        .filter_when_tuples(
            WhenFilterSpec {
                owner_kind_and_name: &ch_owner,
                module_name: &ac.ch.module,
                entity_params: &ent_params,
                when_expr: ac.ch.when_expr.as_ref(),
                policy: WhenFilterPolicy {
                    check_mutable_guard: true,
                    fail_on_missing: true,
                    require_non_empty: true,
                },
            },
            tuples,
            &mut dummy_missing,
        )
        .map_err(solve_outcome_to_freq_err)?;

    let empty_post = BTreeMap::new();
    let mut slot_post_map = BTreeMap::new();
    for tup in &active_tuples {
        let pre_env = build_tuple_poly_env(TupleEnvArgs {
            ir: ac.ctx.ir,
            snap_id: ac.snap_id,
            snap: ac.snap,
            domain: ac.domain,
            tup,
            arg_vars: ac.arg_vars,
            post_overrides: &empty_post,
            separate_pre_post: false,
        });
        for cl in &ac.ch.clauses {
            if let IrChangeClause::Allow {
                target,
                field,
                value,
                ..
            } = cl
                && let Some(sid) = tup.get(target)
                && let Some(subj) = ac.snap.subjects.get(sid)
                && !ac
                    .ch
                    .fixed_fields
                    .contains(&(subj.type_qname.clone(), field.clone()))
            {
                let mut missing = BTreeSet::new();
                let spec_val = ac
                    .lowerer
                    .specialize_value_expr(
                        &ac.ch.module,
                        &ent_params,
                        value,
                        tup,
                        &pre_env,
                        &mut missing,
                    )
                    .map_err(solve_outcome_to_freq_err)?;
                let p = expr_to_poly(&spec_val, &pre_env, 0).map_err(|e| {
                    poly_lower_err_to_freq_err(ac.snap_id, e, &format!("allow `{target}.{field}`"))
                })?;
                collect_poly_missing(ac.snap_id, &p, &mut missing);
                if !missing.is_empty() {
                    return Err(FreqErrKind::Undetermined {
                        code: UndeterminedCode::UnobservedDependency,
                        detail: format!(
                            "allow `{target}.{field}` depends on {} unobserved slot(s)",
                            missing.len()
                        ),
                        missing_slots: missing,
                        limit_info: None,
                    });
                }
                if let Some(prev) = slot_post_map.get(&(sid.clone(), field.clone())) {
                    if prev != &p {
                        return Err(freq_undet(
                            UndeterminedCode::ApplicabilityConditionNotMet,
                            format!("conflicting `allow` updates for `{sid}.{field}`"),
                        ));
                    }
                } else {
                    slot_post_map.insert((sid.clone(), field.clone()), p);
                }
            }
        }
    }
    Ok((active_tuples, slot_post_map))
}

fn lower_change_goals_into_laws(
    inv_ctx: &LowerInvCtx<'_>,
    ch: &IrChange,
    active_tuples: &[BTreeMap<String, String>],
    out_laws: &mut Vec<MultiLiftLawSpec>,
    seen: &mut BTreeSet<String>,
) -> Result<(), FreqErrKind> {
    if ch.goal_exprs.is_empty() {
        return Ok(());
    }
    let ch_ent_params: Vec<(String, ResolvedType)> = ch
        .params
        .iter()
        .filter(|(_, t)| t.target_qname().is_some())
        .cloned()
        .collect();
    let mut unused_ineqs = Vec::new();
    for (ti, tup) in active_tuples.iter().enumerate() {
        for (gi, gexpr) in ch.goal_exprs.iter().enumerate() {
            let mut eqs = Vec::new();
            let mut missing = BTreeSet::new();
            let label = format!("{}__goal_{gi}_t{ti}", ch.qname);
            if let Some(early) = inv_ctx.lowerer.lower_formula(
                FormulaTupleLowerCall {
                    module_name: &ch.module,
                    entity_params: &ch_ent_params,
                    expr: gexpr,
                    locs: Vec::new(),
                    label_prefix: &label,
                    tup,
                    arg_vars: inv_ctx.arg_vars,
                    post_overrides: inv_ctx.slot_post_map,
                    separate_pre_post: true,
                },
                None,
                &mut eqs,
                &mut unused_ineqs,
                None,
                &mut missing,
            ) {
                return Err(solve_outcome_to_freq_err(early));
            }
            if !missing.is_empty() {
                return Err(FreqErrKind::Undetermined {
                    code: UndeterminedCode::UnobservedDependency,
                    detail: format!("goal depends on {} unobserved slot(s)", missing.len()),
                    missing_slots: missing,
                    limit_info: None,
                });
            }
            for (ei, c) in eqs.into_iter().enumerate() {
                let lname = format!("{label}_e{ei}");
                if seen.insert(lname.clone()) {
                    out_laws.push(MultiLiftLawSpec {
                        name: lname,
                        poly: normalize_poly_arg_to_state(&c.poly),
                    });
                }
            }
        }
    }
    Ok(())
}

fn lower_fixed_views_into_laws(
    inv_ctx: &LowerInvCtx<'_>,
    ch: &IrChange,
    out_laws: &mut Vec<MultiLiftLawSpec>,
    seen: &mut BTreeSet<String>,
) -> Result<(), FreqErrKind> {
    for decl in &ch.fixed_decls {
        let Ok(vw) = resolve_view_decl(inv_ctx.lowerer.ir, decl) else {
            continue;
        };
        if vw.params.iter().any(|(_, t)| t.target_qname().is_none()) {
            return Err(freq_undet(
                UndeterminedCode::ApplicabilityConditionNotMet,
                format!(
                    "fixed view `{}` takes non-entity scalar parameter(s)",
                    vw.qname
                ),
            ));
        }
        let tuples = map_freq_tuples(
            resolve_entity_tuples(
                inv_ctx.snap_id,
                inv_ctx.lowerer.snap,
                &vw.params,
                &BTreeMap::new(),
                inv_ctx.lowerer.ir.limits.max_enum_points,
            ),
            &vw.qname,
        )?;
        let mut eqs = Vec::new();
        let mut missing = BTreeSet::new();
        inv_ctx
            .lowerer
            .lower_fixed_view_diffs(
                FixedViewLowerCall {
                    view: vw,
                    view_tuples: &tuples,
                    arg_vars: inv_ctx.arg_vars,
                    post_overrides: inv_ctx.slot_post_map,
                },
                None,
                &mut eqs,
                &mut missing,
            )
            .map_err(solve_outcome_to_freq_err)?;
        if !missing.is_empty() {
            return Err(FreqErrKind::Undetermined {
                code: UndeterminedCode::UnobservedDependency,
                detail: format!(
                    "fixed view `{}` depends on {} unobserved slot(s)",
                    vw.qname,
                    missing.len()
                ),
                missing_slots: missing,
                limit_info: None,
            });
        }
        for c in eqs {
            if seen.insert(c.label.clone()) {
                out_laws.push(MultiLiftLawSpec {
                    name: c.label,
                    poly: normalize_poly_arg_to_state(&c.poly),
                });
            }
        }
    }
    Ok(())
}

fn lower_inv_into_laws(
    inv_ctx: &LowerInvCtx<'_>,
    inv: &IrInvariant,
    out_laws: &mut Vec<MultiLiftLawSpec>,
    seen: &mut BTreeSet<String>,
) -> Result<(), FreqErrKind> {
    let raw_tuples = map_freq_tuples(
        resolve_entity_tuples(
            inv_ctx.snap_id,
            inv_ctx.lowerer.snap,
            &inv.entity_params,
            inv_ctx.explicit_bindings,
            inv_ctx.lowerer.ir.limits.max_enum_points,
        ),
        &inv.qname,
    )?;
    let mut dummy_missing = BTreeSet::new();
    let inv_owner = format!("invariant `{}`", inv.qname);
    let kept = inv_ctx
        .lowerer
        .filter_when_tuples(
            WhenFilterSpec {
                owner_kind_and_name: &inv_owner,
                module_name: &inv.module,
                entity_params: &inv.entity_params,
                when_expr: inv.when_expr.as_ref(),
                policy: WhenFilterPolicy {
                    check_mutable_guard: true,
                    fail_on_missing: true,
                    require_non_empty: false,
                },
            },
            raw_tuples,
            &mut dummy_missing,
        )
        .map_err(solve_outcome_to_freq_err)?;

    let mut unused_ineqs = Vec::new();
    for (ti, tup) in kept.iter().enumerate() {
        let mut eqs = Vec::new();
        let mut missing = BTreeSet::new();
        let label = format!("{}_t{ti}", inv.qname);
        if let Some(early) = inv_ctx.lowerer.lower_formula(
            FormulaTupleLowerCall {
                module_name: &inv.module,
                entity_params: &inv.entity_params,
                expr: &inv.body,
                locs: Vec::new(),
                label_prefix: &label,
                tup,
                arg_vars: inv_ctx.arg_vars,
                post_overrides: inv_ctx.slot_post_map,
                separate_pre_post: false,
            },
            None,
            &mut eqs,
            &mut unused_ineqs,
            None,
            &mut missing,
        ) {
            return Err(solve_outcome_to_freq_err(early));
        }
        if !missing.is_empty() {
            return Err(FreqErrKind::Undetermined {
                code: UndeterminedCode::UnobservedDependency,
                detail: format!(
                    "future_req invariant `{}` depends on {} missing slot(s)",
                    inv.qname,
                    missing.len()
                ),
                missing_slots: missing,
                limit_info: None,
            });
        }
        for (ei, c) in eqs.into_iter().enumerate() {
            let lname = format!("{label}_e{ei}");
            if seen.insert(lname.clone()) {
                out_laws.push(MultiLiftLawSpec {
                    name: lname,
                    poly: normalize_poly_arg_to_state(&c.poly),
                });
            }
        }
    }
    Ok(())
}

fn normalize_poly_arg_to_state(p: &PolyExpr) -> PolyExpr {
    map_poly_vars(p, |v| match v {
        PolyVarRef::Param(name) | PolyVarRef::Arg(name) | PolyVarRef::State(name) => {
            Some(PolyExpr::StateVar(name.to_owned()))
        }
    })
}
