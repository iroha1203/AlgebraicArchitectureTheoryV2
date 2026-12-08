//! `solve --why-not` 用の候補独立再評価・Fp 複数解 goal 走査・スカラー環境構築ヘルパ。

use crate::poly_lower::scalar_from_typed_ir_value;
use crate::shigure_bridge::{CompileCtx, eval_err_to_ir};
use crate::solve::lower::LoweredSolveProblem;
use crate::solve::restore::{eval_poly_expr_at, is_unit_scalar, scalar_to_typed_ir_value};
use crate::solve::{SolveRequest, WhyNotAssignment};
use archsig_eval::repair::{format_repair_assignments, format_repair_scope};
use archsig_eval::{
    EvalError, FiniteOverlayCheckOutcome, InvariantStatus, OverlayGoalCheckArgs, SlotKey,
    SnapshotOverlay, VerifyEvalOptions, check_fixed_views_and_goals_on_overlay,
    encode_opt_ir_value, evaluate_invariants, format_ir_value, normalize_value_for_type,
    values_equal,
};
use archsig_ir::{
    CandidateEntry, FieldState, Finding, FindingKind, IrChange, IrError, IrResult, IrSnapshot,
    IrValue, Severity, UndeterminedCode, WireJson,
};
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::ir::term::ScalarLit;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct NormAssign {
    pub(super) subject: String,
    pub(super) field: String,
    pub(super) value: Option<IrValue>,
    pub(super) raw_repr: String,
    pub(super) changed_from_baseline: bool,
}

pub(super) enum FpMultiGoalOutcome {
    Matched {
        witness_lits: BTreeMap<String, ScalarLit>,
        scalar_env: BTreeMap<String, IrValue>,
        failed_views: Vec<String>,
    },
    AllFailed {
        failed_views: Vec<String>,
        failed_goals: Vec<String>,
    },
    Undetermined {
        code: UndeterminedCode,
        detail: String,
        missing_slots: BTreeSet<SlotKey>,
    },
    Interrupted {
        signal: archsig_common::control::Signal,
        detail: String,
    },
}

#[allow(clippy::too_many_arguments)]
pub(super) fn eval_fp_multi_solution_goals(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    ch: &IrChange,
    req: &SolveRequest,
    ov: &SnapshotOverlay,
    when_tuples: Option<&[BTreeMap<String, IrValue>]>,
    fp_sols: &[BTreeMap<String, ScalarLit>],
) -> IrResult<FpMultiGoalOutcome> {
    let mut last_failed_views: Vec<String> = Vec::new();
    let mut last_failed_goals: Vec<String> = Vec::new();
    let mut any_undet: Option<(UndeterminedCode, String, BTreeSet<SlotKey>)> = None;

    for sol_lits in fp_sols {
        let cand_env = build_scalar_env(ch, sol_lits);
        match check_fixed_views_and_goals_on_overlay(OverlayGoalCheckArgs {
            ir: ctx.ir,
            snap_id,
            ch,
            bindings: &req.bindings,
            overlay: ov,
            when_active_tuples: when_tuples,
            extra_scalar_env: &cand_env,
            control: Some(ctx.control),
        }) {
            Ok(FiniteOverlayCheckOutcome::Ready {
                failed_views,
                failed_goals,
            }) => {
                if failed_goals.is_empty() {
                    return Ok(FpMultiGoalOutcome::Matched {
                        witness_lits: sol_lits.clone(),
                        scalar_env: cand_env,
                        failed_views,
                    });
                }
                last_failed_views = failed_views;
                last_failed_goals = failed_goals;
            }
            Ok(FiniteOverlayCheckOutcome::Undetermined {
                code,
                detail,
                missing_slots,
            }) => {
                any_undet = Some((code, detail, missing_slots));
            }
            Err(EvalError::Interrupted { signal, detail }) => {
                return Ok(FpMultiGoalOutcome::Interrupted { signal, detail });
            }
            Err(EvalError::Undetermined {
                code,
                detail,
                missing_slots,
            }) => {
                any_undet = Some((code, detail, missing_slots));
            }
            Err(e) => return Err(eval_err_to_ir(e)),
        }
    }

    if let Some((code, detail, missing_slots)) = any_undet {
        Ok(FpMultiGoalOutcome::Undetermined {
            code,
            detail,
            missing_slots,
        })
    } else {
        Ok(FpMultiGoalOutcome::AllFailed {
            failed_views: last_failed_views,
            failed_goals: last_failed_goals,
        })
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn reevaluate_established_candidate(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    ch: &IrChange,
    req: &SolveRequest,
    norm_assigns: &[NormAssign],
    fixed_slots_set: &BTreeSet<(String, String)>,
    when_tuples: Option<&[BTreeMap<String, IrValue>]>,
    eff_targets: &[String],
    lowered_prob: Option<&LoweredSolveProblem>,
    witness_param_lits: Option<&BTreeMap<String, ScalarLit>>,
    extra_scalar_env: &BTreeMap<String, IrValue>,
) -> IrResult<Result<(), String>> {
    let mut fresh_ov = SnapshotOverlay::default();
    let mut assign_lookup: BTreeMap<(String, String), Option<IrValue>> = BTreeMap::new();
    for a in norm_assigns {
        let key = (a.subject.clone(), a.field.clone());
        if fixed_slots_set.contains(&key) && a.changed_from_baseline {
            return Ok(Err(format!(
                "candidate modifies fixed slot `{}.{}`",
                a.subject, a.field
            )));
        }
        match &a.value {
            Some(v) => fresh_ov.insert_known(key.clone(), v.clone()),
            None => fresh_ov.insert_missing(key.clone()),
        }
        assign_lookup.insert(key, a.value.clone());
    }

    if let (Some(prob), Some(param_lits)) = (lowered_prob, witness_param_lits) {
        for slot in &prob.allow_slots {
            let key = (slot.subject_id.clone(), slot.field_name.clone());
            let expected_ir = match assign_lookup.get(&key) {
                Some(Some(v)) => v.clone(),
                Some(None) => {
                    return Ok(Err(format!(
                        "algebraic allow slot `{}.{}` assigned missing",
                        slot.subject_id, slot.field_name
                    )));
                }
                None => match &slot.baseline {
                    Some(b) => b.clone(),
                    None => {
                        return Ok(Err(format!(
                            "unspecified allow slot `{}.{}` has missing baseline",
                            slot.subject_id, slot.field_name
                        )));
                    }
                },
            };
            let Some(expected_lit) =
                scalar_from_typed_ir_value(&expected_ir, &slot.field_ty, &prob.domain)
            else {
                return Ok(Err(format!(
                    "slot `{}.{}` value incompatible with algebraic domain",
                    slot.subject_id, slot.field_name
                )));
            };
            let actual_lit = match eval_poly_expr_at(&slot.post_poly, param_lits, &prob.domain) {
                Ok(v) => v,
                Err(e) => return Ok(Err(e)),
            };
            if actual_lit != expected_lit {
                return Ok(Err(format!(
                    "witness parameters do not reproduce `{}.{}` value",
                    slot.subject_id, slot.field_name
                )));
            }
        }
        for inv_c in &prob.invertibles {
            match eval_poly_expr_at(&inv_c.poly, param_lits, &prob.domain) {
                Ok(v) if is_unit_scalar(&v, &prob.domain) => {}
                Ok(_) => {
                    return Ok(Err(format!(
                        "witness parameters violate invertible `{}`",
                        inv_c.label
                    )));
                }
                Err(e) => return Ok(Err(e)),
            }
        }
    }

    match check_fixed_views_and_goals_on_overlay(OverlayGoalCheckArgs {
        ir: ctx.ir,
        snap_id,
        ch,
        bindings: &req.bindings,
        overlay: &fresh_ov,
        when_active_tuples: when_tuples,
        extra_scalar_env,
        control: Some(ctx.control),
    }) {
        Ok(FiniteOverlayCheckOutcome::Ready {
            failed_views,
            failed_goals,
        }) if failed_views.is_empty() && failed_goals.is_empty() => {}
        Ok(FiniteOverlayCheckOutcome::Ready {
            failed_views,
            failed_goals,
        }) => {
            return Ok(Err(format!(
                "overlay reevaluation failed views={failed_views:?}, goals={failed_goals:?}"
            )));
        }
        Ok(FiniteOverlayCheckOutcome::Undetermined { detail, .. }) => return Ok(Err(detail)),
        Err(e) => return Ok(Err(e.to_string())),
    }

    match evaluate_invariants(
        ctx.ir,
        &VerifyEvalOptions {
            snapshot: Some(snap_id.to_owned()),
            targets: eff_targets.to_vec(),
            bindings: req.bindings.clone(),
            overlay: Some(fresh_ov),
            excluded_subjects: None,
        },
        Some(ctx.control),
    ) {
        Ok(outcomes) => {
            for out in outcomes {
                if !matches!(out.status, InvariantStatus::Established { .. }) {
                    return Ok(Err(format!(
                        "invariant `{}` not established during independent reevaluation",
                        out.qname
                    )));
                }
            }
            Ok(Ok(()))
        }
        Err(e) => Ok(Err(e.to_string())),
    }
}

pub(super) fn build_scalar_env(
    ch: &IrChange,
    param_lits: &BTreeMap<String, ScalarLit>,
) -> BTreeMap<String, IrValue> {
    let mut env = BTreeMap::new();
    for (pname, lit) in param_lits {
        let pty = ch
            .params
            .iter()
            .find(|(n, _)| n == pname)
            .map(|(_, t)| t.clone())
            .unwrap_or(ResolvedType::Q);
        env.insert(pname.clone(), scalar_to_typed_ir_value(lit, &pty));
    }
    env
}

pub(super) fn push_failed_view_findings(
    violation_findings: &mut Vec<Finding>,
    failed_views: Vec<String>,
) {
    for (i, vq) in failed_views.into_iter().enumerate() {
        let msg = format!("assignment fails to preserve `fix` view `{vq}`");
        violation_findings.push(Finding {
            id: format!("f_whynot_fix_view_{i}"),
            kind: FindingKind::Violation,
            severity: Severity::Blocking,
            code: "why_not_fix_violated".to_owned(),
            title: msg.clone(),
            detail: archsig_ir::finding_detail::why_not_fix_detail("view", vq, msg),
            locations: Vec::new(),
        });
    }
}

pub(super) fn build_established_candidate(
    snap_id: &str,
    norm_assigns: &[NormAssign],
    ov_json_items: Vec<WireJson>,
    assigns_desc: &str,
) -> CandidateEntry {
    let mut concrete_assigns = BTreeMap::new();
    let mut scope = BTreeSet::new();
    for a in norm_assigns {
        if let Some(v) = &a.value {
            concrete_assigns.insert((a.subject.clone(), a.field.clone()), v.clone());
        }
        if a.changed_from_baseline {
            scope.insert((a.subject.clone(), a.field.clone()));
        }
    }
    let payload = WireJson::obj([
        ("snapshot", WireJson::Str(snap_id.to_owned())),
        ("assignments", WireJson::Arr(ov_json_items)),
        (
            "scope",
            WireJson::Arr(
                scope
                    .iter()
                    .map(|(s, f)| WireJson::Str(format!("{s}.{f}")))
                    .collect(),
            ),
        ),
    ]);
    let label = if concrete_assigns.is_empty() {
        assigns_desc.to_owned()
    } else {
        format!(
            "assign {} [scope: {}]",
            format_repair_assignments(&concrete_assigns),
            format_repair_scope(&scope)
        )
    };
    CandidateEntry {
        index: 0,
        kind: "repair_candidate".to_owned(),
        label,
        cost: Some("0".to_owned()),
        payload,
    }
}

pub(super) struct NormalizedWhyNotInputs {
    pub(super) norm_assigns: Vec<NormAssign>,
    pub(super) overlay: SnapshotOverlay,
    pub(super) assign_map: BTreeMap<(String, String), Option<IrValue>>,
    pub(super) ov_json_items: Vec<WireJson>,
}

pub(super) fn normalize_why_not_assignments(
    snap_id: &str,
    snap: &IrSnapshot,
    raw_assigns: &[WhyNotAssignment],
) -> IrResult<NormalizedWhyNotInputs> {
    let mut norm_assigns = Vec::with_capacity(raw_assigns.len());
    let mut overlay = SnapshotOverlay::default();
    let mut assign_map: BTreeMap<(String, String), Option<IrValue>> = BTreeMap::new();
    let mut ov_json_items = Vec::with_capacity(raw_assigns.len());

    for a in raw_assigns {
        let subj = snap.subjects.get(&a.subject).ok_or_else(|| {
            IrError::invalid(
                "unknown_subject",
                format!("unknown subject `{}` in snapshot `{snap_id}`", a.subject),
            )
        })?;
        let base_state = subj.fields.get(&a.field);
        let field_ty = base_state.map(|st| match st {
            FieldState::Known { ty, .. } | FieldState::Missing { ty } => ty,
        });
        let norm_val = match (&a.value, field_ty) {
            (Some(v), Some(ty)) => Some(normalize_value_for_type(v, ty)),
            (Some(v), None) => Some(v.clone()),
            (None, _) => None,
        };
        let changed = match (base_state, &norm_val) {
            (Some(FieldState::Known { value: bv, ty, .. }), Some(nv)) => {
                let bnorm = normalize_value_for_type(bv, ty);
                !values_equal(&bnorm, nv)
            }
            (Some(FieldState::Known { .. }), None) => true,
            (Some(FieldState::Missing { .. }) | None, Some(_)) => true,
            (Some(FieldState::Missing { .. }) | None, None) => false,
        };
        let ov_key = (a.subject.clone(), a.field.clone());
        match &norm_val {
            Some(v) => overlay.insert_known(ov_key.clone(), v.clone()),
            None => overlay.insert_missing(ov_key.clone()),
        }
        assign_map.insert(ov_key, norm_val.clone());
        ov_json_items.push(WireJson::obj([
            ("subject", WireJson::Str(a.subject.clone())),
            ("field", WireJson::Str(a.field.clone())),
            ("value", encode_opt_ir_value(norm_val.as_ref())),
        ]));
        norm_assigns.push(NormAssign {
            subject: a.subject.clone(),
            field: a.field.clone(),
            value: norm_val,
            raw_repr: a.raw_repr.clone(),
            changed_from_baseline: changed,
        });
    }
    Ok(NormalizedWhyNotInputs {
        norm_assigns,
        overlay,
        assign_map,
        ov_json_items,
    })
}

pub(super) fn display_opt_val(val: Option<&IrValue>) -> String {
    val.map_or_else(|| "missing".to_owned(), format_ir_value)
}
