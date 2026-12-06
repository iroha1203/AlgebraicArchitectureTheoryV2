//! `solve --future-req` 用の IR 低下・比較理論・基点・方向解析ヘルパー。

use crate::poly_lower::{
    PolyLowerEnv, expr_to_poly, formula_to_poly_equations, provenance_to_source_ref,
    scalar_from_typed_ir_value,
};
use crate::shigure_bridge::{CompileCtx, build_shigure_provenance};
use crate::solve::SolveRequest;
use crate::solve_lower::resolve_entity_tuples;
use crate::solve_lower_expr::{
    MutableScanCtx, TupleEnvArgs, WhenEvalResult, build_tuple_poly_env, eval_fixed_when,
    expr_touches_mutable_or_search,
};
use archsig_ir::{
    FieldState, IrChange, IrError, IrInvariant, IrResult, IrSnapshot, IrValue, UndeterminedCode,
    UnifiedIr,
};
use archsig_lang::ast::law::{ChangeClause, InvariantRole};
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::algebra::ExprBindings;
use archsig_shigure::algebra::artin::{AffineSolutionField, solve_affine_field};
use archsig_shigure::algebra::poly::Poly;
use archsig_shigure::algebra::scalar::{FpElem, Rat, RingCoeff};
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
    Undetermined(UndeterminedCode, String),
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

    let candidates = solve_base_point_candidates(req_vars, internal_vars, &laws, domain);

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

fn solve_base_point_candidates(
    req_vars: &[String],
    internal_vars: &[String],
    laws: &[MultiLiftLawSpec],
    domain: &CoeffDomain,
) -> Vec<MultiLiftNamedVecSpec> {
    let zero_lit = match domain {
        CoeffDomain::Fp(p) => ScalarLit::fp(BigInt::from(0), p.clone())
            .unwrap_or_else(|| ScalarLit::int(BigInt::from(0))),
        _ => ScalarLit::rat(BigInt::from(0), BigInt::from(1))
            .unwrap_or_else(|| ScalarLit::int(BigInt::from(0))),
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
        match domain {
            CoeffDomain::Q => {
                let polys: Vec<Poly<Rat>> = t_zero_laws
                    .iter()
                    .filter_map(|p| Poly::from_expr_q(p, &bind).ok())
                    .collect();
                if polys.len() == laws.len() && polys.iter().all(Poly::is_affine) {
                    let (mat, rhs) = polys_to_affine_field(&polys, vord.len(), &Rat::zero());
                    if let Ok(AffineSolutionField::Consistent { particular, .. }) =
                        solve_affine_field(&mat, &rhs, vord.len(), &Rat::zero())
                    {
                        for (iv, val) in internal_vars.iter().zip(particular) {
                            if let Some(lit) = ScalarLit::rat(val.num().clone(), val.den().clone())
                            {
                                values.insert(iv.clone(), lit);
                            }
                        }
                    }
                }
            }
            CoeffDomain::Fp(p) => {
                if let Some(z) = FpElem::zero(p.clone()) {
                    let polys: Vec<Poly<FpElem>> = t_zero_laws
                        .iter()
                        .filter_map(|pe| Poly::from_expr_fp(pe, &bind, p).ok())
                        .collect();
                    if polys.len() == laws.len() && polys.iter().all(Poly::is_affine) {
                        let (mat, rhs) = polys_to_affine_field(&polys, vord.len(), &z);
                        if let Ok(AffineSolutionField::Consistent { particular, .. }) =
                            solve_affine_field(&mat, &rhs, vord.len(), &z)
                        {
                            for (iv, val) in internal_vars.iter().zip(particular) {
                                if let Some(lit) = ScalarLit::fp(
                                    BigInt::from(val.value().clone()),
                                    val.modulus().clone(),
                                ) {
                                    values.insert(iv.clone(), lit);
                                }
                            }
                        }
                    }
                }
            }
            CoeffDomain::Z => {}
        }
    }

    vec![MultiLiftNamedVecSpec {
        id: "base".to_owned(),
        values,
    }]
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

fn polys_to_affine_field<C: RingCoeff>(
    polys: &[Poly<C>],
    n: usize,
    zero: &C,
) -> (Vec<Vec<C>>, Vec<C>) {
    let mut mat = Vec::with_capacity(polys.len());
    let mut rhs = Vec::with_capacity(polys.len());
    for poly in polys {
        let mut row = vec![zero.clone(); n];
        let mut constant = zero.clone();
        for (mono, coeff) in poly.terms() {
            if mono.is_one() {
                constant = coeff.clone();
            } else if let Some((idx, _)) = mono.exps().iter().enumerate().find(|(_, e)| **e == 1) {
                row[idx] = coeff.clone();
            }
        }
        mat.push(row);
        rhs.push(constant.neg_ref());
    }
    (mat, rhs)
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
        .filter(|(_, t)| crate::solve_lower_expr::entity_or_arrow_qname(t).is_some())
        .cloned()
        .collect();
    let tuples = resolve_entity_tuples(
        ac.snap_id,
        ac.snap,
        &ent_params,
        ac.explicit_bindings,
        ac.ctx.ir.limits.max_enum_points,
    )
    .map_err(FreqErrKind::Error)?;

    let mut active_tuples = Vec::new();
    if let Some(wexpr) = &ac.ch.raw_ast.when_expr {
        if expr_touches_mutable_or_search(
            wexpr,
            &MutableScanCtx {
                ir: ac.ctx.ir,
                module_name: &ac.ch.module,
                entity_params: &ent_params,
                search_vars: ac.all_search_vars,
                mutable_type_fields: ac.mutable_type_fields,
            },
        ) {
            return Err(FreqErrKind::Undetermined(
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
                WhenEvalResult::Invalid(msg) | WhenEvalResult::Interrupted(_, msg) => {
                    return Err(FreqErrKind::Undetermined(
                        UndeterminedCode::ApplicabilityConditionNotMet,
                        msg,
                    ));
                }
            }
        }
        if !w_missing.is_empty() {
            return Err(FreqErrKind::Undetermined(
                UndeterminedCode::UnobservedDependency,
                format!(
                    "change `{}` `when` guard depends on {} missing slot(s)",
                    ac.ch.qname,
                    w_missing.len()
                ),
            ));
        }
        if active_tuples.is_empty() {
            return Err(FreqErrKind::Undetermined(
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
        for (pname, sid) in tup {
            let Some(subj) = ac.snap.subjects.get(sid) else {
                continue;
            };
            for (fname, fstate) in &subj.fields {
                if let FieldState::Known { value, ty, .. } = fstate
                    && let Some(lit) = scalar_from_typed_ir_value(value, ty, ac.domain)
                {
                    field_vars.insert((pname.clone(), fname.clone()), PolyExpr::constant(lit));
                }
            }
        }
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
        for cl in &ac.ch.raw_ast.clauses {
            if let ChangeClause::Allow {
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
                    FreqErrKind::Undetermined(
                        UndeterminedCode::ApplicabilityConditionNotMet,
                        format!("allow `{target}.{field}`: {}", e.message()),
                    )
                })?;
                if let Some(prev) = slot_post_map.get(&(sid.clone(), field.clone())) {
                    if prev != &p {
                        return Err(FreqErrKind::Undetermined(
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
                FreqErrKind::Undetermined(
                    UndeterminedCode::ApplicabilityConditionNotMet,
                    format!("goal lowering: {}", e.message()),
                )
            })?;
            for (ei, p) in polys.into_iter().enumerate() {
                let mut raw = BTreeSet::new();
                p.collect_unobserved(&mut raw);
                if !raw.is_empty() {
                    return Err(FreqErrKind::Undetermined(
                        UndeterminedCode::UnobservedDependency,
                        format!(
                            "goal depends on missing slot(s): {}",
                            raw.into_iter().collect::<Vec<_>>().join(", ")
                        ),
                    ));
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

fn lower_inv_into_laws(
    inv_ctx: &LowerInvCtx<'_>,
    inv: &IrInvariant,
    out_laws: &mut Vec<MultiLiftLawSpec>,
    seen: &mut BTreeSet<String>,
) -> Result<(), FreqErrKind> {
    let tuples = resolve_entity_tuples(
        inv_ctx.snap_id,
        inv_ctx.snap,
        &inv.entity_params,
        inv_ctx.explicit_bindings,
        inv_ctx.ir.limits.max_enum_points,
    )
    .map_err(FreqErrKind::Error)?;
    for (ti, tup) in tuples.iter().enumerate() {
        if let Some(wexpr) = &inv.raw_ast.when_expr {
            if expr_touches_mutable_or_search(
                wexpr,
                &MutableScanCtx {
                    ir: inv_ctx.ir,
                    module_name: &inv.module,
                    entity_params: &inv.entity_params,
                    search_vars: inv_ctx.all_search_vars,
                    mutable_type_fields: inv_ctx.mutable_type_fields,
                },
            ) {
                return Err(FreqErrKind::Undetermined(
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
                    return Err(FreqErrKind::Undetermined(
                        UndeterminedCode::UnobservedDependency,
                        format!(
                            "invariant `{}` `when` guard depends on {} unobserved slot(s)",
                            inv.qname,
                            slots.len()
                        ),
                    ));
                }
                WhenEvalResult::Invalid(msg) | WhenEvalResult::Interrupted(_, msg) => {
                    return Err(FreqErrKind::Undetermined(
                        UndeterminedCode::ApplicabilityConditionNotMet,
                        msg,
                    ));
                }
            }
        }
        let mut field_vars = BTreeMap::new();
        for (pname, sid) in tup {
            let Some(subj) = inv_ctx.snap.subjects.get(sid) else {
                continue;
            };
            for (fname, fstate) in &subj.fields {
                if let Some(ov) = inv_ctx.slot_post_map.get(&(sid.clone(), fname.clone())) {
                    field_vars.insert((pname.clone(), fname.clone()), ov.clone());
                } else if let FieldState::Known {
                    value,
                    ty,
                    provenance,
                } = fstate
                {
                    if matches!(value, IrValue::Missing) {
                        field_vars.insert(
                            (pname.clone(), fname.clone()),
                            PolyExpr::unobserved(
                                format!("{sid}.{fname}"),
                                Some(provenance_to_source_ref(provenance)),
                            ),
                        );
                    } else if let Some(lit) = scalar_from_typed_ir_value(value, ty, inv_ctx.domain)
                    {
                        field_vars.insert((pname.clone(), fname.clone()), PolyExpr::constant(lit));
                    }
                }
            }
        }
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
        let polys = formula_to_poly_equations(&inv.raw_ast.body, &env).map_err(|e| {
            FreqErrKind::Undetermined(UndeterminedCode::ApplicabilityConditionNotMet, e.message())
        })?;
        for (ei, p) in polys.into_iter().enumerate() {
            let mut raw = BTreeSet::new();
            p.collect_unobserved(&mut raw);
            if !raw.is_empty() {
                return Err(FreqErrKind::Undetermined(
                    UndeterminedCode::UnobservedDependency,
                    format!(
                        "future_req invariant `{}` depends on missing slot(s): {}",
                        inv.qname,
                        raw.into_iter().collect::<Vec<_>>().join(", ")
                    ),
                ));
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

pub(crate) fn collect_compare_invs<'a>(
    ctx: &'a CompileCtx<'_>,
    compare_laws: &[String],
) -> IrResult<Vec<(String, Vec<&'a IrInvariant>)>> {
    let mut out = Vec::with_capacity(compare_laws.len());
    for mod_name in compare_laws {
        let mut found: Vec<&IrInvariant> = ctx
            .ir
            .constraint_system
            .invariants
            .values()
            .filter(|i| i.module == *mod_name && i.role == InvariantRole::Required)
            .collect();
        if found.is_empty() {
            let has_module = ctx
                .ir
                .constraint_system
                .invariants
                .values()
                .any(|i| i.module == *mod_name)
                || ctx
                    .ir
                    .visibility_cover
                    .views
                    .values()
                    .any(|v| v.module == *mod_name)
                || ctx
                    .ir
                    .change_model
                    .changes
                    .values()
                    .any(|c| c.module == *mod_name);
            if !has_module {
                return Err(IrError::usage(
                    "unknown_compare_law",
                    format!("unknown law module `{mod_name}` in `--compare-law`"),
                ));
            }
        }
        found.sort_by(|a, b| a.qname.cmp(&b.qname));
        out.push((mod_name.clone(), found));
    }
    Ok(out)
}

pub(crate) fn parse_req_directions(
    req_vars: &[String],
    req_dirs: &BTreeMap<String, String>,
    domain: &CoeffDomain,
) -> IrResult<Vec<MultiLiftNamedVecSpec>> {
    let zero = match domain {
        CoeffDomain::Fp(p) => ScalarLit::fp(BigInt::from(0), p.clone())
            .ok_or_else(|| IrError::usage("invalid_modulus", "invalid prime modulus"))?,
        _ => ScalarLit::rat(BigInt::from(0), BigInt::from(1))
            .ok_or_else(|| IrError::usage("invalid_rat", "bad 0/1"))?,
    };
    let one = match domain {
        CoeffDomain::Fp(p) => ScalarLit::fp(BigInt::from(1), p.clone())
            .ok_or_else(|| IrError::usage("invalid_modulus", "invalid prime modulus"))?,
        _ => ScalarLit::rat(BigInt::from(1), BigInt::from(1))
            .ok_or_else(|| IrError::usage("invalid_rat", "bad 1/1"))?,
    };

    if req_dirs.is_empty() {
        return Ok(req_vars
            .iter()
            .map(|rv| {
                let mut vals = BTreeMap::new();
                for v in req_vars {
                    vals.insert(v.clone(), if v == rv { one.clone() } else { zero.clone() });
                }
                MultiLiftNamedVecSpec {
                    id: format!("dir_{rv}"),
                    values: vals,
                }
            })
            .collect());
    }

    let mut vals = BTreeMap::new();
    for rv in req_vars {
        if let Some(raw) = req_dirs.get(rv) {
            vals.insert(rv.clone(), parse_field_scalar_str(raw, domain)?);
        } else {
            vals.insert(rv.clone(), zero.clone());
        }
    }
    Ok(vec![MultiLiftNamedVecSpec {
        id: "dir_custom".to_owned(),
        values: vals,
    }])
}

fn parse_field_scalar_str(raw: &str, domain: &CoeffDomain) -> IrResult<ScalarLit> {
    let s = raw.trim();
    match domain {
        CoeffDomain::Q => {
            if let Some((a, b)) = s.split_once('/') {
                let num: BigInt = a.trim().parse().map_err(|_| {
                    IrError::usage("invalid_req_dir_value", format!("invalid Q scalar `{raw}`"))
                })?;
                let den: BigInt = b.trim().parse().map_err(|_| {
                    IrError::usage("invalid_req_dir_value", format!("invalid Q scalar `{raw}`"))
                })?;
                ScalarLit::rat(num, den).ok_or_else(|| {
                    IrError::usage(
                        "invalid_req_dir_value",
                        format!("zero denominator in `{raw}`"),
                    )
                })
            } else {
                let n: BigInt = s.parse().map_err(|_| {
                    IrError::usage("invalid_req_dir_value", format!("invalid Q scalar `{raw}`"))
                })?;
                ScalarLit::rat(n, BigInt::from(1)).ok_or_else(|| {
                    IrError::usage("invalid_req_dir_value", format!("invalid Q scalar `{raw}`"))
                })
            }
        }
        CoeffDomain::Fp(p) => {
            let n: BigInt = s.parse().map_err(|_| {
                IrError::usage(
                    "invalid_req_dir_value",
                    format!("invalid Fp scalar `{raw}`"),
                )
            })?;
            ScalarLit::fp(n, p.clone()).ok_or_else(|| {
                IrError::usage(
                    "invalid_req_dir_value",
                    format!("invalid Fp scalar `{raw}`"),
                )
            })
        }
        CoeffDomain::Z => Err(IrError::usage(
            "invalid_domain",
            "expected field scalar for `--req-dir`",
        )),
    }
}
