//! `solve --future-req` 用の IR 低下・比較理論・基点・方向解析ヘルパー。

use crate::poly_lower::{
    PolyLowerEnv, expr_to_poly, formula_to_poly_equations, provenance_to_source_ref,
    scalar_from_typed_ir_value,
};
use crate::shigure_bridge::{CompileCtx, build_shigure_provenance, run_shigure_guarded};
use crate::solve::SolveRequest;
use crate::solve::lower::{EntityTupleError, resolve_entity_tuples};
use crate::solve::lower_expr::{
    MutableScanCtx, TupleEnvArgs, WhenEvalResult, build_tuple_poly_env, collect_poly_missing,
    entity_or_arrow_qname, eval_fixed_when, expr_touches_mutable_or_search,
};
use archsig_common::control::Signal;
use archsig_eval::{EvalError, SlotKey, resolve_view_decl};
use archsig_ir::{
    FieldState, IrChange, IrChangeClause, IrError, IrInvariant, IrSnapshot, IrView,
    ResourceLimitInfo, UndeterminedCode, UnifiedIr,
};
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::algebra::ExprBindings;
use archsig_shigure::algebra::artin::{AffineSolutionField, solve_affine_field};
use archsig_shigure::algebra::poly::{AlgebraError, Poly, try_affine_rows};
use archsig_shigure::algebra::scalar::{FpElem, Rat};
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
    ir: &'a UnifiedIr,
    snap_id: &'a str,
    snap: &'a IrSnapshot,
    arg_vars: &'a BTreeMap<String, PolyExpr>,
    slot_post_map: &'a BTreeMap<(String, String), PolyExpr>,
    domain: &'a CoeffDomain,
    explicit_bindings: &'a BTreeMap<String, (String, String)>,
    mutable_type_fields: &'a BTreeSet<(String, String)>,
    all_search_vars: &'a [String],
    control: &'a archsig_common::control::Control,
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

    let (active_tuples, slot_post_map) = lower_change_allow_posts(&AllowPostsCtx {
        ctx,
        snap_id,
        ch,
        snap,
        arg_vars: &arg_vars,
        domain,
        explicit_bindings: &req.bindings,
        mutable_type_fields: &mutable_type_fields,
        all_search_vars: &all_search_vars,
    })?;

    let inv_ctx = LowerInvCtx {
        ir: ctx.ir,
        snap_id,
        snap,
        arg_vars: &arg_vars,
        slot_post_map: &slot_post_map,
        domain,
        explicit_bindings: &req.bindings,
        mutable_type_fields: &mutable_type_fields,
        all_search_vars: &all_search_vars,
        control: ctx.control,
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
    match p {
        PolyExpr::ParamVar(v) | PolyExpr::ArgVar(v) | PolyExpr::StateVar(v)
            if req_vars.iter().any(|r| r == v) =>
        {
            PolyExpr::Const(zero.clone())
        }
        PolyExpr::ParamVar(v) | PolyExpr::ArgVar(v) | PolyExpr::StateVar(v) => {
            PolyExpr::ParamVar(v.clone())
        }
        PolyExpr::Neg(a) => PolyExpr::Neg(Box::new(subst_zero_req_vars(a, req_vars, zero))),
        PolyExpr::Add(a, b) => PolyExpr::Add(
            Box::new(subst_zero_req_vars(a, req_vars, zero)),
            Box::new(subst_zero_req_vars(b, req_vars, zero)),
        ),
        PolyExpr::Sub(a, b) => PolyExpr::Sub(
            Box::new(subst_zero_req_vars(a, req_vars, zero)),
            Box::new(subst_zero_req_vars(b, req_vars, zero)),
        ),
        PolyExpr::Mul(a, b) => PolyExpr::Mul(
            Box::new(subst_zero_req_vars(a, req_vars, zero)),
            Box::new(subst_zero_req_vars(b, req_vars, zero)),
        ),
        PolyExpr::Pow(a, e) => PolyExpr::Pow(Box::new(subst_zero_req_vars(a, req_vars, zero)), *e),
        other => other.clone(),
    }
}

struct AllowPostsCtx<'a> {
    ctx: &'a CompileCtx<'a>,
    snap_id: &'a str,
    ch: &'a IrChange,
    snap: &'a IrSnapshot,
    arg_vars: &'a BTreeMap<String, PolyExpr>,
    domain: &'a CoeffDomain,
    explicit_bindings: &'a BTreeMap<String, (String, String)>,
    mutable_type_fields: &'a BTreeSet<(String, String)>,
    all_search_vars: &'a [String],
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
        .filter(|(_, t)| crate::solve::lower_expr::entity_or_arrow_qname(t).is_some())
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

    let mut active_tuples = Vec::new();
    if let Some(wexpr) = &ac.ch.when_expr {
        if expr_touches_mutable_or_search(
            wexpr,
            &MutableScanCtx {
                ir: ac.ctx.ir,
                module_name: &ac.ch.module,
                using_schemas: &ac.snap.using_schemas,
                entity_params: &ent_params,
                search_vars: ac.all_search_vars,
                mutable_type_fields: ac.mutable_type_fields,
            },
        ) {
            return Err(freq_undet(
                UndeterminedCode::ApplicabilityConditionNotMet,
                format!(
                    "change `{}` `when` guard references mutable or search variable",
                    ac.ch.qname
                ),
            ));
        }
        let mut w_missing = BTreeSet::new();
        for tup in tuples {
            match eval_fixed_when(
                ac.ctx.ir,
                ac.snap_id,
                &ac.ch.module,
                ac.snap,
                wexpr,
                &tup,
                ac.ctx.control,
            ) {
                WhenEvalResult::True => active_tuples.push(tup),
                WhenEvalResult::False => {}
                WhenEvalResult::Missing { slots, .. } => w_missing.extend(slots),
                WhenEvalResult::Interrupted(sig, msg) => {
                    return Err(FreqErrKind::Interrupted(sig, msg));
                }
                WhenEvalResult::Undetermined {
                    code,
                    limit_info,
                    detail,
                } => {
                    return Err(FreqErrKind::Undetermined {
                        code,
                        detail,
                        missing_slots: BTreeSet::new(),
                        limit_info,
                    });
                }
                WhenEvalResult::Invalid(msg) => {
                    return Err(freq_undet(
                        UndeterminedCode::ApplicabilityConditionNotMet,
                        msg,
                    ));
                }
            }
        }
        if !w_missing.is_empty() {
            return Err(FreqErrKind::Undetermined {
                code: UndeterminedCode::UnobservedDependency,
                detail: format!(
                    "change `{}` `when` guard depends on {} missing slot(s)",
                    ac.ch.qname,
                    w_missing.len()
                ),
                missing_slots: w_missing,
                limit_info: None,
            });
        }
        if active_tuples.is_empty() {
            return Err(freq_undet(
                UndeterminedCode::ApplicabilityConditionNotMet,
                format!(
                    "change `{}` `when` guard false on all subjects",
                    ac.ch.qname
                ),
            ));
        }
    } else {
        active_tuples = tuples;
    }

    let mut slot_post_map = BTreeMap::new();
    for tup in &active_tuples {
        let mut field_vars = BTreeMap::new();
        insert_tuple_field_polys(ac.snap, tup, ac.domain, None, &mut field_vars);
        let pre_env = PolyLowerEnv {
            ir: ac.ctx.ir,
            snapshot_id: Some(ac.snap_id),
            module_name: &ac.ch.module,
            domain: ac.domain.clone(),
            var_polys: BTreeMap::new(),
            entity_params: tup.keys().cloned().collect(),
            field_vars,
            post_field_vars: BTreeMap::new(),
            arg_vars: ac.arg_vars.clone(),
        };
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
                let p = expr_to_poly(value, &pre_env, 0).map_err(|e| {
                    poly_lower_err_to_freq_err(ac.snap_id, e, &format!("allow `{target}.{field}`"))
                })?;
                let mut missing = BTreeSet::new();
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
    for (ti, tup) in active_tuples.iter().enumerate() {
        let env = build_tuple_poly_env(TupleEnvArgs {
            ir: inv_ctx.ir,
            snap_id: inv_ctx.snap_id,
            module_name: &ch.module,
            snap: inv_ctx.snap,
            domain: inv_ctx.domain,
            tup,
            arg_vars: inv_ctx.arg_vars,
            post_overrides: inv_ctx.slot_post_map,
            separate_pre_post: true,
        });
        for (gi, gexpr) in ch.goal_exprs.iter().enumerate() {
            let polys = formula_to_poly_equations(gexpr, &env).map_err(|e| {
                poly_lower_err_to_freq_err(inv_ctx.snap_id, e, "goal lowering")
            })?;
            for (ei, p) in polys.into_iter().enumerate() {
                let mut missing = BTreeSet::new();
                collect_poly_missing(inv_ctx.snap_id, &p, &mut missing);
                if !missing.is_empty() {
                    return Err(FreqErrKind::Undetermined {
                        code: UndeterminedCode::UnobservedDependency,
                        detail: format!("goal depends on {} unobserved slot(s)", missing.len()),
                        missing_slots: missing,
                        limit_info: None,
                    });
                }
                let lname = format!("{}__goal_{gi}_t{ti}_e{ei}", ch.qname);
                if seen.insert(lname.clone()) {
                    out_laws.push(MultiLiftLawSpec {
                        name: lname,
                        poly: normalize_poly_arg_to_state(&p),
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
        let Ok(vw) = resolve_view_decl(inv_ctx.ir, decl) else {
            continue;
        };
        if vw
            .params
            .iter()
            .any(|(_, t)| entity_or_arrow_qname(t).is_none())
        {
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
                inv_ctx.snap,
                &vw.params,
                &BTreeMap::new(),
                inv_ctx.ir.limits.max_enum_points,
            ),
            &vw.qname,
        )?;
        lower_one_fixed_view(inv_ctx, vw, &tuples, out_laws, seen)?;
    }
    Ok(())
}

fn lower_one_fixed_view(
    inv_ctx: &LowerInvCtx<'_>,
    vw: &IrView,
    tuples: &[BTreeMap<String, String>],
    out_laws: &mut Vec<MultiLiftLawSpec>,
    seen: &mut BTreeSet<String>,
) -> Result<(), FreqErrKind> {
    let empty_post = BTreeMap::new();
    for (ti, tup) in tuples.iter().enumerate() {
        let pre_env = build_tuple_poly_env(TupleEnvArgs {
            ir: inv_ctx.ir,
            snap_id: inv_ctx.snap_id,
            module_name: &vw.module,
            snap: inv_ctx.snap,
            domain: inv_ctx.domain,
            tup,
            arg_vars: inv_ctx.arg_vars,
            post_overrides: &empty_post,
            separate_pre_post: false,
        });
        let post_env = build_tuple_poly_env(TupleEnvArgs {
            ir: inv_ctx.ir,
            snap_id: inv_ctx.snap_id,
            module_name: &vw.module,
            snap: inv_ctx.snap,
            domain: inv_ctx.domain,
            tup,
            arg_vars: inv_ctx.arg_vars,
            post_overrides: inv_ctx.slot_post_map,
            separate_pre_post: false,
        });
        let p_post = expr_to_poly(&vw.body, &post_env, 0).map_err(|e| {
            poly_lower_err_to_freq_err(inv_ctx.snap_id, e, &format!("fixed view `{}`", vw.qname))
        })?;
        let p_pre = expr_to_poly(&vw.body, &pre_env, 0).map_err(|e| {
            poly_lower_err_to_freq_err(inv_ctx.snap_id, e, &format!("fixed view `{}`", vw.qname))
        })?;
        let diff = PolyExpr::diff(p_post, p_pre);
        let mut missing = BTreeSet::new();
        collect_poly_missing(inv_ctx.snap_id, &diff, &mut missing);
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
        let lname = format!("fix_view_{}_t{ti}", vw.qname);
        if seen.insert(lname.clone()) {
            out_laws.push(MultiLiftLawSpec {
                name: lname,
                poly: normalize_poly_arg_to_state(&diff),
            });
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
    let tuples = map_freq_tuples(
        resolve_entity_tuples(
            inv_ctx.snap_id,
            inv_ctx.snap,
            &inv.entity_params,
            inv_ctx.explicit_bindings,
            inv_ctx.ir.limits.max_enum_points,
        ),
        &inv.qname,
    )?;
    for (ti, tup) in tuples.iter().enumerate() {
        if let Some(wexpr) = &inv.when_expr {
            if expr_touches_mutable_or_search(
                wexpr,
                &MutableScanCtx {
                    ir: inv_ctx.ir,
                    module_name: &inv.module,
                    using_schemas: &inv_ctx.snap.using_schemas,
                    entity_params: &inv.entity_params,
                    search_vars: inv_ctx.all_search_vars,
                    mutable_type_fields: inv_ctx.mutable_type_fields,
                },
            ) {
                return Err(freq_undet(
                    UndeterminedCode::ApplicabilityConditionNotMet,
                    format!(
                        "invariant `{}` `when` guard references mutable or search variable",
                        inv.qname
                    ),
                ));
            }
            match eval_fixed_when(
                inv_ctx.ir,
                inv_ctx.snap_id,
                &inv.module,
                inv_ctx.snap,
                wexpr,
                tup,
                inv_ctx.control,
            ) {
                WhenEvalResult::True => {}
                WhenEvalResult::False => continue,
                WhenEvalResult::Missing { slots, .. } => {
                    return Err(FreqErrKind::Undetermined {
                        code: UndeterminedCode::UnobservedDependency,
                        detail: format!(
                            "invariant `{}` `when` guard depends on {} unobserved slot(s)",
                            inv.qname,
                            slots.len()
                        ),
                        missing_slots: slots,
                        limit_info: None,
                    });
                }
                WhenEvalResult::Interrupted(sig, msg) => {
                    return Err(FreqErrKind::Interrupted(sig, msg));
                }
                WhenEvalResult::Undetermined {
                    code,
                    limit_info,
                    detail,
                } => {
                    return Err(FreqErrKind::Undetermined {
                        code,
                        detail,
                        missing_slots: BTreeSet::new(),
                        limit_info,
                    });
                }
                WhenEvalResult::Invalid(msg) => {
                    return Err(freq_undet(
                        UndeterminedCode::ApplicabilityConditionNotMet,
                        msg,
                    ));
                }
            }
        }
        let mut field_vars = BTreeMap::new();
        insert_tuple_field_polys(
            inv_ctx.snap,
            tup,
            inv_ctx.domain,
            Some(inv_ctx.slot_post_map),
            &mut field_vars,
        );
        let env = PolyLowerEnv {
            ir: inv_ctx.ir,
            snapshot_id: Some(inv_ctx.snap_id),
            module_name: &inv.module,
            domain: inv_ctx.domain.clone(),
            var_polys: BTreeMap::new(),
            entity_params: tup.keys().cloned().collect(),
            field_vars,
            post_field_vars: BTreeMap::new(),
            arg_vars: inv_ctx.arg_vars.clone(),
        };
        let polys = formula_to_poly_equations(&inv.body, &env).map_err(|e| {
            poly_lower_err_to_freq_err(
                inv_ctx.snap_id,
                e,
                &format!("future_req invariant `{}`", inv.qname),
            )
        })?;
        for (ei, p) in polys.into_iter().enumerate() {
            let mut missing = BTreeSet::new();
            collect_poly_missing(inv_ctx.snap_id, &p, &mut missing);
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
            let lname = format!("{}_t{ti}_e{ei}", inv.qname);
            if seen.insert(lname.clone()) {
                out_laws.push(MultiLiftLawSpec {
                    name: lname,
                    poly: normalize_poly_arg_to_state(&p),
                });
            }
        }
    }
    Ok(())
}

fn insert_tuple_field_polys(
    snap: &IrSnapshot,
    tup: &BTreeMap<String, String>,
    domain: &CoeffDomain,
    slot_post_map: Option<&BTreeMap<(String, String), PolyExpr>>,
    field_vars: &mut BTreeMap<(String, String), PolyExpr>,
) {
    for (pname, sid) in tup {
        let Some(subj) = snap.subjects.get(sid) else {
            continue;
        };
        for (fname, fstate) in &subj.fields {
            if let Some(pm) = slot_post_map
                && let Some(ov) = pm.get(&(sid.clone(), fname.clone()))
            {
                field_vars.insert((pname.clone(), fname.clone()), ov.clone());
                continue;
            }
            match fstate {
                FieldState::Known { value, ty, .. } => {
                    if let Some(lit) = scalar_from_typed_ir_value(value, ty, domain) {
                        field_vars.insert((pname.clone(), fname.clone()), PolyExpr::constant(lit));
                    }
                }
                FieldState::Missing { .. } => {
                    field_vars.insert(
                        (pname.clone(), fname.clone()),
                        PolyExpr::unobserved(
                            format!("{sid}.{fname}"),
                            Some(provenance_to_source_ref(&subj.provenance)),
                        ),
                    );
                }
            }
        }
    }
}

fn normalize_poly_arg_to_state(p: &PolyExpr) -> PolyExpr {
    match p {
        PolyExpr::ParamVar(v) | PolyExpr::ArgVar(v) | PolyExpr::StateVar(v) => {
            PolyExpr::StateVar(v.clone())
        }
        PolyExpr::Neg(a) => PolyExpr::Neg(Box::new(normalize_poly_arg_to_state(a))),
        PolyExpr::Add(a, b) => PolyExpr::Add(
            Box::new(normalize_poly_arg_to_state(a)),
            Box::new(normalize_poly_arg_to_state(b)),
        ),
        PolyExpr::Sub(a, b) => PolyExpr::Sub(
            Box::new(normalize_poly_arg_to_state(a)),
            Box::new(normalize_poly_arg_to_state(b)),
        ),
        PolyExpr::Mul(a, b) => PolyExpr::Mul(
            Box::new(normalize_poly_arg_to_state(a)),
            Box::new(normalize_poly_arg_to_state(b)),
        ),
        PolyExpr::Pow(a, e) => PolyExpr::Pow(Box::new(normalize_poly_arg_to_state(a)), *e),
        other => other.clone(),
    }
}
