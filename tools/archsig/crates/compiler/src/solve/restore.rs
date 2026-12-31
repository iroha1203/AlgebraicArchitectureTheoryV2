//! `solve` 候補復元・独立再評価検算・`CandidateEntry` 構築。

use crate::shigure_bridge::CompileCtx;
use crate::solve::coalgebra_lower::{
    ReconstructedDiscrete, format_discrete_param_assignments, reconstruct_discrete_assignments,
};
use crate::solve::finite_repair::resolve_change_decl;
use crate::solve::finite_repair_helpers::{
    FiniteOverlayCheckOutcome, OverlayGoalCheckArgs, check_fixed_views_and_goals_with_bound_views,
    collect_finite_entity_tuples, evaluate_change_when,
};
use crate::solve::lower::LoweredSolveProblem;
use archsig_common::control::Control;
use archsig_eval::{
    EvalCtx, EvalError, EvalTrace, EvalVal, InvariantStatus, VerifyEvalOptions,
    evaluate_invariants, format_ir_value, normalize_value_for_type, values_equal,
};
use archsig_ir::{
    CandidateEntry, IrRat, IrValue, ResourceLimitInfo, SnapshotOverlay, WireJson, encode_ir_value,
};
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::algebra::poly::AlgebraError;
use archsig_shigure::algebra::scalar::{FpElem, Rat};
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::Zero;
use std::collections::{BTreeMap, BTreeSet};

pub(crate) struct RestoredCandidate {
    pub(crate) entry: CandidateEntry,
    pub(crate) cost: IrRat,
    pub(crate) changed_count: usize,
    pub(crate) l1_delta: IrRat,
    pub(crate) reeval_ok: bool,
    pub(crate) detail_msg: String,
}

pub(crate) fn eval_poly_expr_at_checked(
    poly: &PolyExpr,
    params: &BTreeMap<String, ScalarLit>,
    domain: &CoeffDomain,
    max_bits: u64,
    control: &Control,
) -> Result<ScalarLit, EvalError> {
    archsig_shigure::algebra::eval_poly_expr_at_checked(poly, params, domain, max_bits, control)
        .map_err(|err| match err {
            AlgebraError::Cancelled { signal, detail } => EvalError::interrupted(signal, detail),
            AlgebraError::ResourceLimitExceeded {
                limit_name,
                limit,
                observed,
                detail,
            } => EvalError::resource_limit(
                ResourceLimitInfo::new(limit_name, limit, observed),
                detail,
            ),
            AlgebraError::UnobservedDependency { slots } => EvalError::invalid(format!(
                "unobserved slot `{}`",
                slots.first().map_or("", String::as_str)
            )),
            AlgebraError::UnknownVariable { name } => {
                EvalError::invalid(format!("missing assignment for `{name}`"))
            }
            other => EvalError::invalid(other.to_string()),
        })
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
    let mut l1_delta = IrRat::from_int(BigInt::from(0));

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
        let norm_baseline = slot
            .baseline
            .as_ref()
            .map(|b| normalize_value_for_type(b, &slot.field_ty));
        let is_changed = !norm_baseline
            .as_ref()
            .is_some_and(|norm_b| values_equal(norm_b, &ir_val));
        if is_changed {
            changed_scope.insert(key);
            total_cost = total_cost
                .checked_add(&slot.cost)
                .ok_or_else(|| EvalError::invalid("zero denominator in rational"))?;
            if let Some(delta) = norm_baseline
                .as_ref()
                .and_then(|norm_b| numeric_abs_diff(norm_b, &ir_val))
            {
                l1_delta = l1_delta
                    .checked_add(&delta)
                    .ok_or_else(|| EvalError::invalid("zero denominator in rational"))?;
            }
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
        changed_count: changed_scope.len(),
        l1_delta,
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
                        let pre_res = pre_v.resolve_self_snap(&prob.snapshot_id);
                        let post_res = pv.resolve_self_snap(&prob.snapshot_id);
                        if !values_equal(&pre_res, &post_res) {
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
    let mut extra_scalar_env = BTreeMap::new();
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
        extra_scalar_env.insert(pname.clone(), scalar_to_typed_ir_value(lit, &pty)?);
    }
    if let Some(rec) = reconstructed {
        for (dname, dval) in &rec.values {
            extra_scalar_env.insert(dname.clone(), dval.clone());
        }
    }

    let (when_active, when_missing) =
        if !ch.goal_exprs.is_empty() || !ch.invertible_exprs.is_empty() {
            evaluate_change_when(
                ctx.ir,
                &prob.snapshot_id,
                ch,
                &prob.explicit_bindings,
                Some(ctx.control),
            )?
        } else {
            (None, BTreeSet::new())
        };
    if !when_missing.is_empty() {
        return Ok((
            false,
            "change `when` guard could not be confirmed true during reevaluation".to_owned(),
        ));
    }

    if !ch.fixed_decls.is_empty() || !ch.goal_exprs.is_empty() {
        match check_fixed_views_and_goals_with_bound_views(OverlayGoalCheckArgs {
            ir: ctx.ir,
            snap_id: &prob.snapshot_id,
            ch,
            bindings: &prob.explicit_bindings,
            overlay,
            when_active_tuples: when_active.as_deref(),
            extra_scalar_env: &extra_scalar_env,
            control: Some(ctx.control),
        })? {
            FiniteOverlayCheckOutcome::Ready {
                failed_views,
                failed_goals,
            } => {
                if let Some(v) = failed_views.first() {
                    return Ok((
                        false,
                        format!("fixed declaration `{v}` changed value during solve"),
                    ));
                }
                if !failed_goals.is_empty() {
                    return Ok((false, "goal expression failed reevaluation".to_owned()));
                }
            }
            FiniteOverlayCheckOutcome::Undetermined { detail, .. } => {
                return Ok((false, detail));
            }
        }
    }

    if !ch.invertible_exprs.is_empty() {
        let tuples = match when_active {
            Some(active) => active,
            None => collect_finite_entity_tuples(
                ctx.ir,
                &prob.snapshot_id,
                ch,
                &prob.explicit_bindings,
                Some(ctx.control),
            )?,
        };
        let ectx = EvalCtx {
            ir: ctx.ir,
            snapshot_id: &prob.snapshot_id,
            overlay: None,
            post_overlay: Some(overlay),
            control: Some(ctx.control),
            excluded_subjects: None,
        };
        let mut trace = EvalTrace::default();
        for tup in tuples {
            let mut env: BTreeMap<String, EvalVal> = tup
                .into_iter()
                .map(|(pn, v)| (pn, EvalVal::Known(v)))
                .collect();
            for (k, v) in &extra_scalar_env {
                env.insert(k.clone(), EvalVal::Known(v.clone()));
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

fn numeric_abs_diff(a: &IrValue, b: &IrValue) -> Option<IrRat> {
    let to_rat = |v: &IrValue| -> Option<(BigInt, BigInt)> {
        match v {
            IrValue::Int(n) => Some((n.clone(), BigInt::from(1u8))),
            IrValue::Rat(r) => Some((r.num().clone(), r.den().clone())),
            _ => None,
        }
    };
    let (an, ad) = to_rat(a)?;
    let (bn, bd) = to_rat(b)?;
    let diff_num = &an * &bd - &bn * &ad;
    let abs_num = if diff_num < BigInt::zero() {
        -diff_num
    } else {
        diff_num
    };
    IrRat::try_new(abs_num, &ad * &bd)
}

pub(crate) fn sort_and_reindex_candidates(items: &mut [RestoredCandidate]) {
    items.sort_by(|a, b| {
        a.cost
            .cmp_math(&b.cost)
            .then_with(|| a.changed_count.cmp(&b.changed_count))
            .then_with(|| a.l1_delta.cmp_math(&b.l1_delta))
            .then_with(|| a.entry.label.cmp(&b.entry.label))
    });
    for (idx, item) in items.iter_mut().enumerate() {
        item.entry.index = idx;
    }
}

pub(crate) fn is_unit_scalar(s: &ScalarLit, domain: &CoeffDomain) -> bool {
    ScalarLit::is_unit_in(s, domain)
}

pub(crate) use archsig_shigure::algebra::sample_affine_points_z;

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

#[cfg(test)]
mod tests {
    use super::*;
    use archsig_common::control::Checkpoint;
    use archsig_ir::UndeterminedCode;

    fn dummy_cand(label: &str, cost: IrRat) -> RestoredCandidate {
        dummy_cand_with_delta(label, cost, 0, IrRat::from_int(BigInt::from(0)))
    }

    fn dummy_cand_with_delta(
        label: &str,
        cost: IrRat,
        changed_count: usize,
        l1_delta: IrRat,
    ) -> RestoredCandidate {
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
            changed_count,
            l1_delta,
            reeval_ok: true,
            detail_msg: String::new(),
        }
    }

    #[test]
    fn sort_and_reindex_prefers_smaller_l1_delta_over_lexicographic_label() {
        let cost = IrRat::from_int(BigInt::from(1));
        let mut items = vec![
            dummy_cand_with_delta("d_db=-100", cost.clone(), 1, IrRat::from_i64(100)),
            dummy_cand_with_delta("d_db=-50", cost.clone(), 1, IrRat::from_i64(50)),
            dummy_cand_with_delta("d_db=-51", cost.clone(), 1, IrRat::from_i64(51)),
        ];
        sort_and_reindex_candidates(&mut items);
        let labels: Vec<&str> = items.iter().map(|c| c.entry.label.as_str()).collect();
        assert_eq!(labels, vec!["d_db=-50", "d_db=-51", "d_db=-100"]);
        for (i, c) in items.iter().enumerate() {
            assert_eq!(c.entry.index, i);
        }
    }

    #[test]
    fn p6_sort_and_reindex_uses_exact_ir_rat_mathematical_order() {
        let mut items = vec![
            dummy_cand(
                "one",
                IrRat::try_new(BigInt::from(1), BigInt::from(1)).unwrap(),
            ),
            dummy_cand(
                "half",
                IrRat::try_new(BigInt::from(1), BigInt::from(2)).unwrap(),
            ),
            dummy_cand(
                "third",
                IrRat::try_new(BigInt::from(1), BigInt::from(3)).unwrap(),
            ),
            dummy_cand(
                "two_thirds",
                IrRat::try_new(BigInt::from(2), BigInt::from(3)).unwrap(),
            ),
            dummy_cand(
                "huge",
                IrRat::try_new(BigInt::from(10_000_000_000_i64), BigInt::from(3)).unwrap(),
            ),
            dummy_cand(
                "neg_quarter",
                IrRat::try_new(BigInt::from(-1), BigInt::from(4)).unwrap(),
            ),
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
        let pow_expr = PolyExpr::Pow(
            std::sync::Arc::new(PolyExpr::Const(ScalarLit::int(2))),
            1_000_000,
        );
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
