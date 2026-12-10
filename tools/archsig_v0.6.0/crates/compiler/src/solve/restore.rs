//! `solve` 候補復元・独立再評価検算・`CandidateEntry` 構築。

use crate::shigure_bridge::CompileCtx;
use crate::solve::coalgebra_lower::{
    ReconstructedDiscrete, format_discrete_param_assignments, reconstruct_discrete_assignments,
};
use crate::solve::lower::{EntityTupleError, LoweredSolveProblem, resolve_entity_tuples};
use archsig_common::control::{Checkpoint, Control};
use archsig_eval::repair::resolve_change_decl;
use archsig_eval::{
    EvalCtx, EvalError, EvalTrace, EvalVal, InvariantStatus, SnapshotOverlay, VerifyEvalOptions,
    encode_ir_value, evaluate_invariants, format_ir_value, normalize_value_for_type, values_equal,
};
use archsig_ir::{
    CandidateEntry, IrRat, IrValue, ResourceLimitInfo, WireJson,
};
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::algebra::poly::Poly;
use archsig_shigure::algebra::scalar::{FpElem, Rat, RingCoeff};
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::Zero;
use std::collections::{BTreeMap, BTreeSet};

pub(crate) struct RestoredCandidate {
    pub(crate) entry: CandidateEntry,
    pub(crate) cost: IrRat,
    pub(crate) reeval_ok: bool,
    pub(crate) detail_msg: String,
}

fn check_scalar_bits(s: &ScalarLit, max_bits: u64, context: &str) -> Result<(), EvalError> {
    let over = |bits: u64, what: &str| {
        Err(EvalError::resource_limit(
            ResourceLimitInfo::new("max_bigint_bits", max_bits, bits),
            format!("{context}: {what} bit length {bits} exceeds max_bigint_bits={max_bits}"),
        ))
    };
    match s {
        ScalarLit::Z(n) => {
            if n.bits() > max_bits {
                return over(n.bits(), "bigint");
            }
        }
        ScalarLit::Q { num, den } => {
            if num.bits() > max_bits {
                return over(num.bits(), "rational numerator");
            }
            if den.bits() > max_bits {
                return over(den.bits(), "rational denominator");
            }
        }
        ScalarLit::Fp { value, modulus } => {
            if modulus.bits() > max_bits {
                return over(modulus.bits(), "Fp modulus");
            }
            if value.bits() > max_bits {
                return over(value.bits(), "Fp value");
            }
        }
    }
    Ok(())
}

pub(crate) fn eval_poly_expr_at_checked(
    poly: &PolyExpr,
    params: &BTreeMap<String, ScalarLit>,
    domain: &CoeffDomain,
    max_bits: u64,
    control: &Control,
) -> Result<ScalarLit, EvalError> {
    if let Err(sig) = control.checkpoint(Checkpoint::Work) {
        return Err(EvalError::interrupted(
            sig,
            "cancelled during restore polynomial evaluation",
        ));
    }
    let out = match poly {
        PolyExpr::Const(s) => s.clone(),
        PolyExpr::ParamVar(v) | PolyExpr::ArgVar(v) | PolyExpr::StateVar(v) => params
            .get(v)
            .cloned()
            .ok_or_else(|| EvalError::invalid(format!("missing assignment for `{v}`")))?,
        PolyExpr::Unobserved { slot, .. } => {
            return Err(EvalError::invalid(format!("unobserved slot `{slot}`")));
        }
        PolyExpr::Neg(a) => {
            let av = eval_poly_expr_at_checked(a, params, domain, max_bits, control)?;
            scalar_neg(&av, domain).map_err(EvalError::invalid)?
        }
        PolyExpr::Add(a, b) => {
            let av = eval_poly_expr_at_checked(a, params, domain, max_bits, control)?;
            let bv = eval_poly_expr_at_checked(b, params, domain, max_bits, control)?;
            scalar_add(&av, &bv, domain).map_err(EvalError::invalid)?
        }
        PolyExpr::Sub(a, b) => {
            let av = eval_poly_expr_at_checked(a, params, domain, max_bits, control)?;
            let bv_raw = eval_poly_expr_at_checked(b, params, domain, max_bits, control)?;
            let bv = scalar_neg(&bv_raw, domain).map_err(EvalError::invalid)?;
            scalar_add(&av, &bv, domain).map_err(EvalError::invalid)?
        }
        PolyExpr::Mul(a, b) => {
            let av = eval_poly_expr_at_checked(a, params, domain, max_bits, control)?;
            let bv = eval_poly_expr_at_checked(b, params, domain, max_bits, control)?;
            scalar_mul(&av, &bv, domain).map_err(EvalError::invalid)?
        }
        PolyExpr::Pow(a, e) => {
            let mut exp = *e;
            let mut acc = one_scalar(domain).map_err(EvalError::invalid)?;
            if exp == 0 {
                check_scalar_bits(&acc, max_bits, "restore_eval")?;
                return Ok(acc);
            }
            let mut base = eval_poly_expr_at_checked(a, params, domain, max_bits, control)?;
            loop {
                if let Err(sig) = control.checkpoint(Checkpoint::Work) {
                    return Err(EvalError::interrupted(
                        sig,
                        "cancelled during restore exponentiation",
                    ));
                }
                if exp & 1 == 1 {
                    acc = scalar_mul(&acc, &base, domain).map_err(EvalError::invalid)?;
                    check_scalar_bits(&acc, max_bits, "restore_eval_pow")?;
                }
                exp >>= 1;
                if exp == 0 {
                    break;
                }
                base = scalar_mul(&base, &base, domain).map_err(EvalError::invalid)?;
                check_scalar_bits(&base, max_bits, "restore_eval_pow")?;
            }
            acc
        }
    };
    check_scalar_bits(&out, max_bits, "restore_eval")?;
    Ok(out)
}

pub(crate) fn restore_and_reeval_candidate(
    ctx: &CompileCtx<'_>,
    prob: &LoweredSolveProblem,
    idx: usize,
    param_lits: &BTreeMap<String, ScalarLit>,
) -> Result<RestoredCandidate, EvalError> {
    let mut overlay = SnapshotOverlay::for_snapshot(prob.snapshot_id.clone());
    let mut assignments = BTreeMap::new();
    let mut changed_scope: BTreeSet<(String, String)> = BTreeSet::new();
    let mut total_cost = IrRat::from_int(BigInt::from(0));

    let reconstructed = if !prob.discrete_params.is_empty() {
        Some(reconstruct_discrete_assignments(prob, param_lits)?)
    } else {
        None
    };

    for slot in &prob.allow_slots {
        let ir_val = if let Some(dpost) = &slot.discrete_post {
            let idx = reconstructed
                .as_ref()
                .map(|r| r.active_combo_idx)
                .ok_or_else(|| {
                    EvalError::invalid("missing reconstructed discrete state for slot")
                })?;
            dpost
                .branch_values
                .get(idx)
                .cloned()
                .ok_or_else(|| EvalError::invalid("discrete slot branch index out of bounds"))?
        } else {
            let post_lit = eval_poly_expr_at_checked(
                &slot.post_poly,
                param_lits,
                &prob.domain,
                ctx.ir.limits.max_bigint_bits,
                ctx.control,
            )?;
            scalar_to_typed_ir_value(&post_lit, &slot.field_ty)?
        };
        let key = (slot.subject_id.clone(), slot.field_name.clone());
        overlay.insert_known(key.clone(), ir_val.clone());
        assignments.insert(key.clone(), ir_val.clone());
        let is_changed = !slot
            .baseline
            .as_ref()
            .is_some_and(|b| values_equal(b, &ir_val));
        if is_changed {
            changed_scope.insert(key);
            total_cost = add_rat(&total_cost, &slot.cost)?;
        }
    }

    let (reeval_ok, detail_msg) =
        independent_reevaluate(ctx, prob, param_lits, reconstructed.as_ref(), &overlay)?;

    let assign_json: Vec<WireJson> = assignments
        .iter()
        .map(|((subj, field), val)| {
            WireJson::obj([
                ("subject", WireJson::Str(subj.clone())),
                ("field", WireJson::Str(field.clone())),
                ("value", encode_ir_value(val)),
            ])
        })
        .collect();
    let scope_json: Vec<WireJson> = changed_scope
        .iter()
        .map(|(s, f)| WireJson::Str(format!("{s}.{f}")))
        .collect();
    let mut display_params: BTreeMap<String, String> = param_lits
        .iter()
        .filter(|(k, _)| {
            reconstructed
                .as_ref()
                .is_none_or(|r| !r.indicator_vars.contains(*k))
        })
        .map(|(k, v)| (k.clone(), v.to_string()))
        .collect();
    if let Some(rec) = &reconstructed {
        display_params.extend(format_discrete_param_assignments(rec));
    }
    let param_json: BTreeMap<String, WireJson> = display_params
        .iter()
        .map(|(k, v)| (k.clone(), WireJson::Str(v.clone())))
        .collect();

    let label = if !display_params.is_empty() {
        display_params
            .iter()
            .map(|(k, v)| format!("{k}={v}"))
            .collect::<Vec<_>>()
            .join(", ")
    } else if !assignments.is_empty() {
        assignments
            .iter()
            .map(|((s, f), v)| format!("{s}.{f}={}", format_ir_value(v)))
            .collect::<Vec<_>>()
            .join(", ")
    } else {
        "noop".to_owned()
    };

    let entry = CandidateEntry {
        index: idx,
        kind: "repair".to_owned(),
        label,
        cost: Some(total_cost.to_display_string()),
        payload: WireJson::obj([
            ("snapshot", WireJson::Str(prob.snapshot_id.clone())),
            ("assignments", WireJson::Arr(assign_json)),
            ("param_assignments", WireJson::Obj(param_json.into())),
            ("changed_scope", WireJson::Arr(scope_json)),
            ("total_cost", WireJson::Str(total_cost.to_display_string())),
            ("reevaluation_verified", WireJson::Bool(reeval_ok)),
        ]),
    };

    Ok(RestoredCandidate {
        entry,
        cost: total_cost,
        reeval_ok,
        detail_msg,
    })
}

fn independent_reevaluate(
    ctx: &CompileCtx<'_>,
    prob: &LoweredSolveProblem,
    param_lits: &BTreeMap<String, ScalarLit>,
    reconstructed: Option<&ReconstructedDiscrete>,
    overlay: &SnapshotOverlay,
) -> Result<(bool, String), EvalError> {
    let ch = resolve_change_decl(ctx.ir, &prob.change_qname)?;
    let mut inv_targets = prob.active_targets.clone();
    for decl in &ch.fixed_decls {
        if ctx.ir.constraint_system.invariants.contains_key(decl) {
            inv_targets.push(decl.clone());
        }
    }
    inv_targets.sort();
    inv_targets.dedup();
    if !inv_targets.is_empty() {
        let eval_res = evaluate_invariants(
            ctx.ir,
            &VerifyEvalOptions {
                snapshot: Some(prob.snapshot_id.clone()),
                targets: inv_targets,
                bindings: prob.explicit_bindings.clone(),
                overlay: Some(overlay.clone()),
                excluded_subjects: None,
            },
            Some(ctx.control),
        )?;
        for out in &eval_res {
            match &out.status {
                InvariantStatus::Established { .. } => {}
                InvariantStatus::Refuted { detail, .. } => {
                    return Ok((
                        false,
                        format!("invariant `{}` refuted: {detail}", out.qname),
                    ));
                }
                InvariantStatus::Undetermined { detail, .. } => {
                    return Ok((
                        false,
                        format!("invariant `{}` undetermined: {detail}", out.qname),
                    ));
                }
            }
        }
    }

    let snap = &ctx.ir.object_model.snapshots[&prob.snapshot_id];
    if !ch.fixed_fields.is_empty() {
        for (sid, subj) in &snap.subjects {
            for (tq, fname) in &ch.fixed_fields {
                if &subj.type_qname != tq {
                    continue;
                }
                let post_v = overlay.lookup_field(ctx.ir, &prob.snapshot_id, sid, fname);
                match (subj.fields.get(fname), post_v.known_value()) {
                    (Some(archsig_ir::FieldState::Known { value: pre_v, .. }), Some(pv)) => {
                        if !values_equal(pre_v, pv) {
                            return Ok((
                                false,
                                format!("fixed field `{sid}.{fname}` changed value during solve"),
                            ));
                        }
                    }
                    (Some(archsig_ir::FieldState::Known { .. }), None) => {
                        return Ok((
                            false,
                            format!("fixed field `{sid}.{fname}` became unobserved"),
                        ));
                    }
                    _ => {}
                }
            }
        }
    }
    if !ch.fixed_decls.is_empty() {
        let pre_vctx = EvalCtx {
            ir: ctx.ir,
            snapshot_id: &prob.snapshot_id,
            overlay: None,
            post_overlay: None,
            module_name: &ch.module,
            using_schemas: &snap.using_schemas,
            control: Some(ctx.control),
            excluded_subjects: None,
        };
        let post_vctx = EvalCtx {
            ir: ctx.ir,
            snapshot_id: &prob.snapshot_id,
            overlay: Some(overlay),
            post_overlay: None,
            module_name: &ch.module,
            using_schemas: &snap.using_schemas,
            control: Some(ctx.control),
            excluded_subjects: None,
        };
        for decl in &ch.fixed_decls {
            let Some(view) = ctx.ir.visibility_cover.views.get(decl) else {
                continue;
            };
            let tuples = resolve_entity_tuples(
                &prob.snapshot_id,
                snap,
                &view.params,
                &prob.explicit_bindings,
                ctx.ir.limits.max_enum_points,
            )
            .map_err(|e| match e {
                EntityTupleError::Usage(ir) => EvalError::invalid(ir.message),
                EntityTupleError::LimitExceeded { max_pts, actual } => {
                    EvalError::resource_limit(
                        ResourceLimitInfo::new("max_enum_points", max_pts as u64, actual as u64),
                        format!(
                            "fixed view `{}` tuple count {actual} exceeds max_enum_points={max_pts}",
                            view.qname
                        ),
                    )
                }
            })?;
            for tup in tuples {
                let mut venv = BTreeMap::new();
                for (pn, sid) in &tup {
                    venv.insert(
                        pn.clone(),
                        EvalVal::Known(IrValue::SubjectRef {
                            snapshot: prob.snapshot_id.clone(),
                            subject: sid.clone(),
                        }),
                    );
                }
                let mut t1 = EvalTrace::default();
                let mut t2 = EvalTrace::default();
                let pre_val = archsig_eval::eval_expr(&pre_vctx, &view.body, &venv, &mut t1, 0)?;
                let post_val = archsig_eval::eval_expr(&post_vctx, &view.body, &venv, &mut t2, 0)?;
                match (pre_val.into_ir_value(), post_val.into_ir_value()) {
                    (Some(a), Some(b)) if values_equal(&a, &b) => {}
                    _ => {
                        return Ok((
                            false,
                            format!(
                                "fixed declaration `{}` changed value during solve",
                                view.qname
                            ),
                        ));
                    }
                }
            }
        }
    }
    if !ch.goal_exprs.is_empty() || !ch.invertible_exprs.is_empty() {
        let ent_params: Vec<(String, ResolvedType)> = ch
            .params
            .iter()
            .filter(|(_, ty)| {
                matches!(
                    ty,
                    ResolvedType::Entity(_)
                        | ResolvedType::Ref(_)
                        | ResolvedType::Owned { .. }
                        | ResolvedType::Arrow(_)
                )
            })
            .cloned()
            .collect();
        let tuples = resolve_entity_tuples(
            &prob.snapshot_id,
            snap,
            &ent_params,
            &prob.explicit_bindings,
            ctx.ir.limits.max_enum_points,
        )
        .map_err(|e| match e {
            EntityTupleError::Usage(ir) => EvalError::invalid(ir.message),
            EntityTupleError::LimitExceeded { max_pts, actual } => EvalError::resource_limit(
                ResourceLimitInfo::new("max_enum_points", max_pts as u64, actual as u64),
                format!("entity tuple count {actual} exceeds max_enum_points={max_pts}"),
            ),
        })?;
        let pre_ctx = EvalCtx {
            ir: ctx.ir,
            snapshot_id: &prob.snapshot_id,
            overlay: None,
            post_overlay: None,
            module_name: &ch.module,
            using_schemas: &snap.using_schemas,
            control: Some(ctx.control),
            excluded_subjects: None,
        };
        let ectx = EvalCtx {
            ir: ctx.ir,
            snapshot_id: &prob.snapshot_id,
            overlay: None,
            post_overlay: Some(overlay),
            module_name: &ch.module,
            using_schemas: &snap.using_schemas,
            control: Some(ctx.control),
            excluded_subjects: None,
        };
        for tup in tuples {
            let mut env = BTreeMap::new();
            for (pn, sid) in &tup {
                env.insert(
                    pn.clone(),
                    EvalVal::Known(IrValue::SubjectRef {
                        snapshot: prob.snapshot_id.clone(),
                        subject: sid.clone(),
                    }),
                );
            }
            if let Some(wexpr) = &ch.when_expr {
                let mut wtrace = EvalTrace::default();
                match archsig_eval::eval_expr(&pre_ctx, wexpr, &env, &mut wtrace, 0)? {
                    EvalVal::Known(IrValue::Bool(true)) => {}
                    EvalVal::Known(IrValue::Bool(false)) => continue,
                    _ => {
                        return Ok((
                            false,
                            "change `when` guard could not be confirmed true during reevaluation"
                                .to_owned(),
                        ));
                    }
                }
            }
            for (pname, lit) in param_lits {
                if reconstructed.is_some_and(|r| r.indicator_vars.contains(pname)) {
                    continue;
                }
                let pty = ch
                    .params
                    .iter()
                    .find(|(n, _)| n == pname)
                    .map(|(_, t)| t.clone())
                    .unwrap_or(ResolvedType::Q);
                env.insert(
                    pname.clone(),
                    EvalVal::Known(scalar_to_typed_ir_value(lit, &pty)?),
                );
            }
            if let Some(rec) = reconstructed {
                for (dname, dval) in &rec.values {
                    env.insert(dname.clone(), EvalVal::Known(dval.clone()));
                }
            }
            let mut trace = EvalTrace::default();
            for g in &ch.goal_exprs {
                match archsig_eval::eval_expr(&ectx, g, &env, &mut trace, 0)? {
                    EvalVal::Known(IrValue::Bool(true)) => {}
                    _ => return Ok((false, "goal expression failed reevaluation".to_owned())),
                }
            }
            for inv_e in &ch.invertible_exprs {
                match archsig_eval::eval_expr(&ectx, inv_e, &env, &mut trace, 0)? {
                    EvalVal::Known(val) => {
                        if !is_unit_ir_value(&val, &prob.domain) {
                            return Ok((
                                false,
                                "invertible expression failed ring unit reevaluation".to_owned(),
                            ));
                        }
                    }
                    _ => {
                        return Ok((
                            false,
                            "invertible expression is unobserved during reevaluation".to_owned(),
                        ));
                    }
                }
            }
        }
    }

    for inv_c in &prob.invertibles {
        let val = eval_poly_expr_at_checked(
            &inv_c.poly,
            param_lits,
            &prob.domain,
            ctx.ir.limits.max_bigint_bits,
            ctx.control,
        )?;
        if !is_unit_scalar(&val, &prob.domain) {
            return Ok((
                false,
                format!("invertible `{}` is not a ring unit", inv_c.label),
            ));
        }
    }

    Ok((true, "independent model reevaluation matched".to_owned()))
}

fn is_unit_ir_value(val: &IrValue, domain: &CoeffDomain) -> bool {
    match (val, domain) {
        (IrValue::Int(n), CoeffDomain::Z) => *n == BigInt::from(1) || *n == BigInt::from(-1),
        (IrValue::Rat(r), CoeffDomain::Q) => !r.num().is_zero(),
        (IrValue::Int(n), CoeffDomain::Q) => !n.is_zero(),
        (IrValue::Fp { value, modulus }, CoeffDomain::Fp(m)) if modulus == m => {
            !m.is_zero() && !value.mod_floor(&BigInt::from(m.clone())).is_zero()
        }
        (IrValue::Int(n), CoeffDomain::Fp(m)) => {
            !m.is_zero() && !n.mod_floor(&BigInt::from(m.clone())).is_zero()
        }
        _ => false,
    }
}

pub(crate) fn sort_and_reindex_candidates(items: &mut [RestoredCandidate]) {
    items.sort_by(|a, b| {
        a.cost
            .cmp_math(&b.cost)
            .then_with(|| a.entry.label.cmp(&b.entry.label))
    });
    for (idx, item) in items.iter_mut().enumerate() {
        item.entry.index = idx;
    }
}

pub(crate) fn is_unit_scalar(s: &ScalarLit, domain: &CoeffDomain) -> bool {
    match (s, domain) {
        (ScalarLit::Z(n), CoeffDomain::Z) => *n == BigInt::from(1) || *n == BigInt::from(-1),
        (ScalarLit::Q { num, .. }, CoeffDomain::Q) => !num.is_zero(),
        (ScalarLit::Fp { value, modulus }, CoeffDomain::Fp(p)) if modulus == p => {
            !BigInt::from(value.clone()).is_zero()
        }
        _ => false,
    }
}

pub(crate) fn sample_affine_points_q(
    particular: &[Rat],
    kernel_basis: &[Vec<Rat>],
    invs_q: &[Poly<Rat>],
    max_candidates: usize,
) -> Vec<Vec<Rat>> {
    let mut samples = Vec::new();
    let satisfies_invs = |pt: &[Rat]| -> bool {
        invs_q
            .iter()
            .all(|g| g.eval_at(pt).is_ok_and(|v| !v.coeff_is_zero()))
    };
    if satisfies_invs(particular) {
        samples.push(particular.to_vec());
    }
    if kernel_basis.is_empty() {
        return samples;
    }
    let shifts = [1i64, -1, 2, -2, 3, -3, 4, -4, 5, -5, 6, -6];
    'outer: for vec in kernel_basis {
        for &k in &shifts {
            if samples.len() >= max_candidates {
                break 'outer;
            }
            let cand: Vec<Rat> = particular
                .iter()
                .zip(vec)
                .map(|(a, b)| a.clone() + Rat::from_int(BigInt::from(k)) * b.clone())
                .collect();
            if satisfies_invs(&cand) && !samples.iter().any(|p| p == &cand) {
                samples.push(cand);
            }
        }
    }
    samples
}

pub(crate) fn sample_affine_points_z(
    particular: &[BigInt],
    kernel_basis: &[Vec<BigInt>],
    max_candidates: usize,
) -> Vec<Vec<BigInt>> {
    let mut samples = vec![particular.to_vec()];
    let shifts = [1i64, -1, 2, -2];
    'outer: for vec in kernel_basis {
        for &k in &shifts {
            if samples.len() >= max_candidates {
                break 'outer;
            }
            let cand: Vec<BigInt> = particular
                .iter()
                .zip(vec)
                .map(|(a, b)| a + BigInt::from(k) * b)
                .collect();
            if !samples.iter().any(|p| p == &cand) {
                samples.push(cand);
            }
        }
    }
    samples
}

pub(crate) fn fp_elems_to_param_map(
    var_names: &[String],
    vals: &[FpElem],
) -> BTreeMap<String, ScalarLit> {
    var_names
        .iter()
        .zip(vals)
        .filter_map(|(name, v)| {
            ScalarLit::fp(BigInt::from(v.value().clone()), v.modulus().clone())
                .map(|lit| (name.clone(), lit))
        })
        .collect()
}

pub(crate) fn rat_slice_to_param_map(
    var_names: &[String],
    vals: &[Rat],
) -> BTreeMap<String, ScalarLit> {
    var_names
        .iter()
        .zip(vals)
        .filter_map(|(name, v)| {
            ScalarLit::rat(v.num().clone(), v.den().clone()).map(|lit| (name.clone(), lit))
        })
        .collect()
}

pub(crate) fn bigint_slice_to_param_map(
    var_names: &[String],
    vals: &[BigInt],
) -> BTreeMap<String, ScalarLit> {
    var_names
        .iter()
        .zip(vals)
        .map(|(name, v)| (name.clone(), ScalarLit::int(v.clone())))
        .collect()
}

pub(crate) fn scalar_to_typed_ir_value(
    s: &ScalarLit,
    ty: &ResolvedType,
) -> Result<IrValue, EvalError> {
    let raw = match s {
        ScalarLit::Z(n) => IrValue::Int(n.clone()),
        ScalarLit::Q { num, den } => IrValue::Rat(
            IrRat::try_new(num.clone(), den.clone())
                .ok_or_else(|| EvalError::invalid("zero denominator in rational"))?,
        ),
        ScalarLit::Fp { value, modulus } => IrValue::Fp {
            value: BigInt::from(value.clone()),
            modulus: modulus.clone(),
        },
    };
    Ok(normalize_value_for_type(&raw, ty))
}

fn add_rat(a: &IrRat, b: &IrRat) -> Result<IrRat, EvalError> {
    IrRat::try_new(
        a.num() * b.den() + b.num() * a.den(),
        a.den() * b.den(),
    )
    .ok_or_else(|| EvalError::invalid("zero denominator in rational"))
}

fn one_scalar(domain: &CoeffDomain) -> Result<ScalarLit, String> {
    match domain {
        CoeffDomain::Z => Ok(ScalarLit::int(BigInt::from(1))),
        CoeffDomain::Q => {
            ScalarLit::rat(BigInt::from(1), BigInt::from(1)).ok_or_else(|| "bad 1/1".to_owned())
        }
        CoeffDomain::Fp(p) => {
            ScalarLit::fp(BigInt::from(1), p.clone()).ok_or_else(|| "bad 1 mod p".to_owned())
        }
    }
}

fn scalar_neg(s: &ScalarLit, domain: &CoeffDomain) -> Result<ScalarLit, String> {
    match (s, domain) {
        (ScalarLit::Z(n), CoeffDomain::Z) => Ok(ScalarLit::int(-n)),
        (ScalarLit::Q { num, den }, CoeffDomain::Q) => {
            ScalarLit::rat(-num, den.clone()).ok_or_else(|| "bad rat neg".to_owned())
        }
        (ScalarLit::Fp { value, modulus }, CoeffDomain::Fp(p)) if modulus == p => {
            let m = BigInt::from(p.clone());
            let v = (-BigInt::from(value.clone())).mod_floor(&m);
            ScalarLit::fp(v, p.clone()).ok_or_else(|| "bad fp neg".to_owned())
        }
        _ => Err("scalar domain mismatch".to_owned()),
    }
}

fn scalar_add(a: &ScalarLit, b: &ScalarLit, domain: &CoeffDomain) -> Result<ScalarLit, String> {
    match (a, b, domain) {
        (ScalarLit::Z(x), ScalarLit::Z(y), CoeffDomain::Z) => Ok(ScalarLit::int(x + y)),
        (ScalarLit::Q { num: an, den: ad }, ScalarLit::Q { num: bn, den: bd }, CoeffDomain::Q) => {
            ScalarLit::rat(an * bd + bn * ad, ad * bd).ok_or_else(|| "bad rat add".to_owned())
        }
        (
            ScalarLit::Fp {
                value: x,
                modulus: xm,
            },
            ScalarLit::Fp {
                value: y,
                modulus: ym,
            },
            CoeffDomain::Fp(p),
        ) if xm == p && ym == p => {
            let sum = BigInt::from(x.clone()) + BigInt::from(y.clone());
            ScalarLit::fp(sum, p.clone()).ok_or_else(|| "bad fp add".to_owned())
        }
        _ => Err("scalar domain mismatch".to_owned()),
    }
}

fn scalar_mul(a: &ScalarLit, b: &ScalarLit, domain: &CoeffDomain) -> Result<ScalarLit, String> {
    match (a, b, domain) {
        (ScalarLit::Z(x), ScalarLit::Z(y), CoeffDomain::Z) => Ok(ScalarLit::int(x * y)),
        (ScalarLit::Q { num: an, den: ad }, ScalarLit::Q { num: bn, den: bd }, CoeffDomain::Q) => {
            ScalarLit::rat(an * bn, ad * bd).ok_or_else(|| "bad rat mul".to_owned())
        }
        (
            ScalarLit::Fp {
                value: x,
                modulus: xm,
            },
            ScalarLit::Fp {
                value: y,
                modulus: ym,
            },
            CoeffDomain::Fp(p),
        ) if xm == p && ym == p => {
            let prod = BigInt::from(x.clone()) * BigInt::from(y.clone());
            ScalarLit::fp(prod, p.clone()).ok_or_else(|| "bad fp mul".to_owned())
        }
        _ => Err("scalar domain mismatch".to_owned()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use archsig_ir::UndeterminedCode;

    fn dummy_cand(label: &str, cost: IrRat) -> RestoredCandidate {
        RestoredCandidate {
            entry: CandidateEntry {
                index: 99,
                kind: "repair".to_owned(),
                label: label.to_owned(),
                // 表示文字列が壊れていても IrRat 実体で数学比較されることを検証するため意図的に不整合値を入れる。
                cost: Some("not-a-number".to_owned()),
                payload: WireJson::Null,
            },
            cost,
            reeval_ok: true,
            detail_msg: String::new(),
        }
    }

    #[test]
    fn p6_sort_and_reindex_uses_exact_ir_rat_mathematical_order() {
        let mut items = vec![
            dummy_cand("one", IrRat::try_new(BigInt::from(1), BigInt::from(1)).unwrap()),
            dummy_cand("half", IrRat::try_new(BigInt::from(1), BigInt::from(2)).unwrap()),
            dummy_cand("third", IrRat::try_new(BigInt::from(1), BigInt::from(3)).unwrap()),
            dummy_cand("two_thirds", IrRat::try_new(BigInt::from(2), BigInt::from(3)).unwrap()),
            dummy_cand(
                "huge",
                IrRat::try_new(BigInt::from(10_000_000_000_i64), BigInt::from(3)).unwrap(),
            ),
            dummy_cand("neg_quarter", IrRat::try_new(BigInt::from(-1), BigInt::from(4)).unwrap()),
        ];
        sort_and_reindex_candidates(&mut items);
        let labels: Vec<&str> = items.iter().map(|c| c.entry.label.as_str()).collect();
        assert_eq!(
            labels,
            vec!["neg_quarter", "third", "half", "two_thirds", "one", "huge"]
        );
        for (i, c) in items.iter().enumerate() {
            assert_eq!(c.entry.index, i);
        }
    }

    #[test]
    fn eval_poly_expr_at_checked_bounds_large_pow_and_cancellation() {
        let pow_expr = PolyExpr::Pow(Box::new(PolyExpr::Const(ScalarLit::int(2))), 1_000_000);
        let err = eval_poly_expr_at_checked(
            &pow_expr,
            &BTreeMap::new(),
            &CoeffDomain::Z,
            64,
            &Control::unlimited(),
        )
        .unwrap_err();
        assert!(
            matches!(
                err,
                EvalError::Undetermined {
                    code: UndeterminedCode::ResourceLimitExceeded,
                    ..
                }
            ),
            "expected ResourceLimitExceeded for large exponent, got {err:?}"
        );

        let oversized_lit = PolyExpr::Const(ScalarLit::int(BigInt::from(1u8) << 128));
        let bits_err = eval_poly_expr_at_checked(
            &oversized_lit,
            &BTreeMap::new(),
            &CoeffDomain::Z,
            64,
            &Control::unlimited(),
        )
        .unwrap_err();
        assert!(
            matches!(
                bits_err,
                EvalError::Undetermined {
                    code: UndeterminedCode::ResourceLimitExceeded,
                    limit_info: Some(ResourceLimitInfo {
                        ref limit_name,
                        limit: 64,
                        observed: 129,
                    }),
                    ..
                } if limit_name == "max_bigint_bits"
            ),
            "expected structured max_bigint_bits ResourceLimitInfo from check_scalar_bits, got {bits_err:?}"
        );

        let cancel_ctl = Control::new(|pt| {
            if pt == Checkpoint::Work {
                Some(archsig_common::control::Signal::Timeout)
            } else {
                None
            }
        });
        let cancel_err = eval_poly_expr_at_checked(
            &pow_expr,
            &BTreeMap::new(),
            &CoeffDomain::Z,
            64,
            &cancel_ctl,
        )
        .unwrap_err();
        assert!(
            matches!(cancel_err, EvalError::Interrupted { .. }),
            "expected Interrupted on cancelled restore eval, got {cancel_err:?}"
        );
    }
}
