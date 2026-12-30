//! `solve --why-not` 用の候補独立再評価・Fp 複数解 goal 走査・スカラー環境構築ヘルパ。

use crate::poly_lower::scalar_from_typed_ir_value;
use crate::shigure_bridge::{CompileCtx, eval_err_to_ir, make_undetermined_finding};
use crate::solve::coalgebra_lower::reconstruct_discrete_assignments;
use crate::solve::finite_repair::{format_repair_assignments, format_repair_scope};
use crate::solve::finite_repair_helpers::{
    FiniteChangeSlotInfo, FiniteOverlayCheckOutcome, OverlayGoalCheckArgs,
    check_fixed_views_and_goals_on_overlay,
};
use crate::solve::lower::{LoweredConstraint, LoweredSolveProblem};
use crate::solve::restore::{eval_poly_expr_at_checked, is_unit_scalar, scalar_to_typed_ir_value};
use crate::solve::{SolveRequest, WhyNotAssignment};
use archsig_eval::{
    EvalError, InvariantStatus, SlotKey, VerifyEvalOptions, evaluate_invariants, format_ir_value,
    normalize_value_for_type, values_equal,
};
use archsig_ir::{
    CandidateEntry, FieldState, Finding, FindingCode, FindingKind, IrChange, IrError, IrResult,
    IrSnapshot, IrValue, ResourceLimitInfo, Severity, SnapshotOverlay, UndeterminedCode, WireJson,
    encode_opt_ir_value,
};
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::ir::term::{CoeffDomain, ScalarLit};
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
        limit_info: Option<ResourceLimitInfo>,
        detail: String,
        missing_slots: BTreeSet<SlotKey>,
    },
    Interrupted {
        signal: archsig_common::control::Signal,
        detail: String,
    },
}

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
    let mut any_undet: Option<(
        UndeterminedCode,
        Option<ResourceLimitInfo>,
        String,
        BTreeSet<SlotKey>,
    )> = None;

    for sol_lits in fp_sols {
        let cand_env =
            build_scalar_env(ch, sol_lits).map_err(crate::shigure_bridge::eval_err_to_ir)?;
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
                any_undet = Some((code, None, detail, missing_slots));
            }
            Err(EvalError::Interrupted { signal, detail }) => {
                return Ok(FpMultiGoalOutcome::Interrupted { signal, detail });
            }
            Err(EvalError::Undetermined {
                code,
                limit_info,
                detail,
                missing_slots,
                ..
            }) => {
                any_undet = Some((code, limit_info, detail, missing_slots));
            }
            Err(e) => return Err(eval_err_to_ir(e)),
        }
    }

    if let Some((code, limit_info, detail, missing_slots)) = any_undet {
        Ok(FpMultiGoalOutcome::Undetermined {
            code,
            limit_info,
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

pub(super) enum ReevalOutcome {
    Verified,
    Failed(String),
    Undetermined {
        code: UndeterminedCode,
        limit_info: Option<ResourceLimitInfo>,
        detail: String,
        missing_slots: BTreeSet<SlotKey>,
    },
    Interrupted {
        signal: archsig_common::control::Signal,
        detail: String,
    },
}

pub(super) struct ReevalCandidateArgs<'a> {
    pub(super) snap_id: &'a str,
    pub(super) ch: &'a IrChange,
    pub(super) req: &'a SolveRequest,
    pub(super) is_alg: bool,
    pub(super) norm_assigns: &'a [NormAssign],
    pub(super) fixed_slots_set: &'a BTreeSet<(String, String)>,
    pub(super) slot_info_opt: Option<&'a FiniteChangeSlotInfo>,
    pub(super) when_tuples: Option<&'a [BTreeMap<String, IrValue>]>,
    pub(super) eff_targets: &'a [String],
    pub(super) lowered_prob: Option<&'a LoweredSolveProblem>,
    pub(super) effective_invertibles: &'a [LoweredConstraint],
    pub(super) witness_param_lits: Option<&'a BTreeMap<String, ScalarLit>>,
    pub(super) extra_scalar_env: &'a BTreeMap<String, IrValue>,
}

pub(super) fn reevaluate_established_candidate(
    ctx: &CompileCtx<'_>,
    args: ReevalCandidateArgs<'_>,
) -> IrResult<ReevalOutcome> {
    let mut fresh_ov = SnapshotOverlay::default();
    let mut assign_lookup: BTreeMap<(String, String), Option<IrValue>> = BTreeMap::new();
    let alg_allow_keys: BTreeSet<(String, String)> = args
        .lowered_prob
        .map(|p| {
            p.allow_slots
                .iter()
                .map(|s| (s.subject_id.clone(), s.field_name.clone()))
                .collect()
        })
        .unwrap_or_default();

    for a in args.norm_assigns {
        let key = (a.subject.clone(), a.field.clone());
        if args.fixed_slots_set.contains(&key) && a.changed_from_baseline {
            return Ok(ReevalOutcome::Failed(format!(
                "candidate modifies fixed slot `{}.{}`",
                a.subject, a.field
            )));
        }
        // F-7: 変更スロットが `allow` 許容範囲内であることも独立に再検証する。
        if !args.is_alg {
            let Some(info) = args.slot_info_opt else {
                return Ok(ReevalOutcome::Failed(
                    "finite candidate missing applicable slot domain info".to_owned(),
                ));
            };
            if let Some(allowed) = info.allow_domains.get(&key) {
                let ok = a
                    .value
                    .as_ref()
                    .is_some_and(|v| allowed.iter().any(|av| values_equal(av, v)));
                if !ok {
                    return Ok(ReevalOutcome::Failed(format!(
                        "finite candidate assigns out-of-domain value to `{}.{}`",
                        a.subject, a.field
                    )));
                }
            } else if a.changed_from_baseline {
                return Ok(ReevalOutcome::Failed(format!(
                    "finite candidate modifies non-allow slot `{}.{}`",
                    a.subject, a.field
                )));
            }
        } else if a.changed_from_baseline && !alg_allow_keys.contains(&key) {
            return Ok(ReevalOutcome::Failed(format!(
                "algebraic candidate modifies non-allow slot `{}.{}`",
                a.subject, a.field
            )));
        }

        match &a.value {
            Some(v) => fresh_ov.insert_known(key.clone(), v.clone()),
            None => fresh_ov.insert_missing(key.clone()),
        }
        assign_lookup.insert(key, a.value.clone());
    }

    if args.is_alg {
        let Some(prob) = args.lowered_prob else {
            return Ok(ReevalOutcome::Failed(
                "algebraic candidate missing lowered solve problem".to_owned(),
            ));
        };
        let Some(param_lits) = args.witness_param_lits else {
            return Ok(ReevalOutcome::Failed(
                "algebraic candidate missing witness parameters".to_owned(),
            ));
        };
        // F-2: 離散パラメータ併用時は直交冪等・離散枝復元を必ず検証する。
        let reconstructed = if !prob.discrete_params.is_empty() {
            match reconstruct_discrete_assignments(prob, param_lits) {
                Ok(r) => Some(r),
                Err(e) => {
                    return Ok(ReevalOutcome::Failed(format!(
                        "discrete parameter idempotent reconstruction failed: {e}"
                    )));
                }
            }
        } else {
            None
        };
        for slot in &prob.allow_slots {
            let key = (slot.subject_id.clone(), slot.field_name.clone());
            let expected_ir = match assign_lookup.get(&key) {
                Some(Some(v)) => v.clone(),
                Some(None) => {
                    return Ok(ReevalOutcome::Failed(format!(
                        "algebraic allow slot `{}.{}` assigned missing",
                        slot.subject_id, slot.field_name
                    )));
                }
                None => match &slot.baseline {
                    Some(b) => b.clone(),
                    None => {
                        return Ok(ReevalOutcome::Failed(format!(
                            "unspecified allow slot `{}.{}` has missing baseline",
                            slot.subject_id, slot.field_name
                        )));
                    }
                },
            };
            if let Some(dpost) = &slot.discrete_post {
                let Some(rec) = reconstructed.as_ref() else {
                    return Ok(ReevalOutcome::Failed(format!(
                        "missing reconstructed discrete state for `{}.{}`",
                        slot.subject_id, slot.field_name
                    )));
                };
                let Some(branch_val) = dpost.branch_values.get(rec.active_combo_idx) else {
                    return Ok(ReevalOutcome::Failed(format!(
                        "discrete branch index out of bounds for `{}.{}`",
                        slot.subject_id, slot.field_name
                    )));
                };
                if !values_equal(branch_val, &expected_ir) {
                    return Ok(ReevalOutcome::Failed(format!(
                        "discrete branch value does not reproduce `{}.{}`",
                        slot.subject_id, slot.field_name
                    )));
                }
                continue;
            }
            let Some(expected_lit) =
                scalar_from_typed_ir_value(&expected_ir, &slot.field_ty, &prob.domain)
            else {
                return Ok(ReevalOutcome::Failed(format!(
                    "slot `{}.{}` value incompatible with algebraic domain",
                    slot.subject_id, slot.field_name
                )));
            };
            let actual_lit = match eval_poly_expr_at_checked(
                &slot.post_poly,
                param_lits,
                &prob.domain,
                ctx.ir.limits.max_bigint_bits,
                ctx.control,
            ) {
                Ok(v) => v,
                Err(EvalError::Interrupted { signal, detail }) => {
                    return Ok(ReevalOutcome::Interrupted { signal, detail });
                }
                Err(EvalError::Undetermined {
                    code,
                    limit_info,
                    detail,
                    missing_slots,
                    ..
                }) => {
                    return Ok(ReevalOutcome::Undetermined {
                        code,
                        limit_info,
                        detail,
                        missing_slots,
                    });
                }
                Err(e) => return Ok(ReevalOutcome::Failed(e.to_string())),
            };
            if actual_lit != expected_lit {
                return Ok(ReevalOutcome::Failed(format!(
                    "witness parameters do not reproduce `{}.{}` value",
                    slot.subject_id, slot.field_name
                )));
            }
        }
        for inv_c in args.effective_invertibles {
            match eval_poly_expr_at_checked(
                &inv_c.poly,
                param_lits,
                &prob.domain,
                ctx.ir.limits.max_bigint_bits,
                ctx.control,
            ) {
                Ok(v) if is_unit_scalar(&v, &prob.domain) => {}
                Ok(_) => {
                    return Ok(ReevalOutcome::Failed(format!(
                        "witness parameters violate invertible `{}`",
                        inv_c.label
                    )));
                }
                Err(EvalError::Interrupted { signal, detail }) => {
                    return Ok(ReevalOutcome::Interrupted { signal, detail });
                }
                Err(EvalError::Undetermined {
                    code,
                    limit_info,
                    detail,
                    missing_slots,
                    ..
                }) => {
                    return Ok(ReevalOutcome::Undetermined {
                        code,
                        limit_info,
                        detail,
                        missing_slots,
                    });
                }
                Err(e) => return Ok(ReevalOutcome::Failed(e.to_string())),
            }
        }
    }

    match check_fixed_views_and_goals_on_overlay(OverlayGoalCheckArgs {
        ir: ctx.ir,
        snap_id: args.snap_id,
        ch: args.ch,
        bindings: &args.req.bindings,
        overlay: &fresh_ov,
        when_active_tuples: args.when_tuples,
        extra_scalar_env: args.extra_scalar_env,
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
            return Ok(ReevalOutcome::Failed(format!(
                "overlay reevaluation failed views={failed_views:?}, goals={failed_goals:?}"
            )));
        }
        Ok(FiniteOverlayCheckOutcome::Undetermined {
            code,
            detail,
            missing_slots,
        }) => {
            return Ok(ReevalOutcome::Undetermined {
                code,
                limit_info: None,
                detail,
                missing_slots,
            });
        }
        Err(EvalError::Interrupted { signal, detail }) => {
            return Ok(ReevalOutcome::Interrupted { signal, detail });
        }
        Err(EvalError::Undetermined {
            code,
            limit_info,
            detail,
            missing_slots,
            ..
        }) => {
            return Ok(ReevalOutcome::Undetermined {
                code,
                limit_info,
                detail,
                missing_slots,
            });
        }
        Err(e) => return Ok(ReevalOutcome::Failed(e.to_string())),
    }

    let eval_res = if args.req.law_module.is_some() && args.eff_targets.is_empty() {
        Ok(Vec::new())
    } else {
        evaluate_invariants(
            ctx.ir,
            &VerifyEvalOptions {
                snapshot: Some(args.snap_id.to_owned()),
                targets: args.eff_targets.to_vec(),
                bindings: args.req.bindings.clone(),
                overlay: Some(fresh_ov),
                excluded_subjects: None,
            },
            Some(ctx.control),
        )
    };
    match eval_res {
        Ok(outcomes) => {
            for out in outcomes {
                match out.status {
                    InvariantStatus::Established { .. } => {}
                    InvariantStatus::Undetermined {
                        code,
                        missing_slots,
                        detail,
                        limit_info,
                        ..
                    } => {
                        return Ok(ReevalOutcome::Undetermined {
                            code,
                            limit_info,
                            detail,
                            missing_slots,
                        });
                    }
                    InvariantStatus::Refuted { .. } => {
                        return Ok(ReevalOutcome::Failed(format!(
                            "invariant `{}` not established during independent reevaluation",
                            out.qname
                        )));
                    }
                }
            }
            Ok(ReevalOutcome::Verified)
        }
        Err(EvalError::Interrupted { signal, detail }) => {
            Ok(ReevalOutcome::Interrupted { signal, detail })
        }
        Err(EvalError::Undetermined {
            code,
            limit_info,
            detail,
            missing_slots,
            ..
        }) => Ok(ReevalOutcome::Undetermined {
            code,
            limit_info,
            detail,
            missing_slots,
        }),
        Err(e) => Ok(ReevalOutcome::Failed(e.to_string())),
    }
}

pub(super) fn build_scalar_env(
    ch: &IrChange,
    param_lits: &BTreeMap<String, ScalarLit>,
) -> Result<BTreeMap<String, IrValue>, EvalError> {
    let mut env = BTreeMap::new();
    for (pname, lit) in param_lits {
        let pty = ch
            .params
            .iter()
            .find(|(n, _)| n == pname)
            .map(|(_, t)| t.clone())
            .unwrap_or(ResolvedType::Q);
        env.insert(pname.clone(), scalar_to_typed_ir_value(lit, &pty)?);
    }
    Ok(env)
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
            code: FindingCode::Domain(archsig_ir::DomainFindingCode::WhyNotFixViolated),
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
    cost_str: &str,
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
        ("total_cost", WireJson::Str(cost_str.to_owned())),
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
        cost: Some(cost_str.to_owned()),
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
                let bres = bv.resolve_self_snap(snap_id);
                let bnorm = normalize_value_for_type(&bres, ty);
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

pub(super) fn check_invertibles_on_sample(
    ctx: &CompileCtx<'_>,
    invertibles: &[LoweredConstraint],
    sample_params: &BTreeMap<String, ScalarLit>,
    domain: &CoeffDomain,
    alg_params_unique: bool,
    violation_findings: &mut Vec<Finding>,
    undet_findings: &mut Vec<Finding>,
) -> Result<bool, (archsig_common::control::Signal, String)> {
    let mut any_undet = false;
    for (idx, inv_c) in invertibles.iter().enumerate() {
        match eval_poly_expr_at_checked(
            &inv_c.poly,
            sample_params,
            domain,
            ctx.ir.limits.max_bigint_bits,
            ctx.control,
        ) {
            Ok(val) if !is_unit_scalar(&val, domain) => {
                if alg_params_unique {
                    let msg = format!(
                        "assignment violates invertible unit constraint `{}`",
                        inv_c.label
                    );
                    violation_findings.push(Finding {
                        id: format!("f_whynot_invertible_{idx}"),
                        kind: FindingKind::Obstruction,
                        severity: Severity::Blocking,
                        code: FindingCode::Domain(
                            archsig_ir::DomainFindingCode::WhyNotGoalViolated,
                        ),
                        title: msg.clone(),
                        detail: archsig_ir::finding_detail::why_not_goal_detail(
                            "invertible",
                            &inv_c.label,
                            msg,
                        ),
                        locations: inv_c.locations.clone(),
                    });
                } else {
                    any_undet = true;
                    let msg = format!(
                        "cannot refute `invertible` constraint `{}` from a single particular parameter point while free parameters remain",
                        inv_c.label
                    );
                    undet_findings.push(make_undetermined_finding(
                        format!("f_whynot_invertible_free_{idx}"),
                        UndeterminedCode::NonlinearPointExistenceOutOfScope,
                        msg.clone(),
                        msg,
                        &[],
                    ));
                }
            }
            Ok(_) => {}
            Err(EvalError::Interrupted { signal, detail }) => return Err((signal, detail)),
            Err(EvalError::Undetermined {
                code,
                limit_info,
                detail,
                missing_slots,
                guarded_operations,
            }) => {
                any_undet = true;
                let fid = format!("f_whynot_invertible_undet_{idx}");
                let finding = if code == UndeterminedCode::ResourceLimitExceeded
                    && let Some(info) = &limit_info
                {
                    crate::shigure_bridge::make_resource_limit_finding(
                        fid,
                        detail.clone(),
                        detail,
                        info,
                    )
                } else if code == UndeterminedCode::GuardedOperationRequiresModelCheck {
                    let ops = if guarded_operations.is_empty() {
                        crate::shigure_bridge::collect_ir_guarded_operations(ctx.ir)
                    } else {
                        guarded_operations
                    };
                    crate::shigure_bridge::make_guarded_undetermined_finding(
                        fid,
                        detail.clone(),
                        detail,
                        ops,
                        None,
                    )
                } else {
                    let snap_ref = missing_slots
                        .iter()
                        .next()
                        .map_or("", |k| k.snapshot.as_str());
                    let mslots = crate::shigure_bridge::slot_keys_to_missing_slots(
                        ctx.ir,
                        snap_ref,
                        &missing_slots,
                    );
                    make_undetermined_finding(fid, code, detail.clone(), detail, &mslots)
                };
                undet_findings.push(finding);
            }
            Err(err) => {
                let err_msg = err.to_string();
                any_undet = true;
                undet_findings.push(make_undetermined_finding(
                    format!("f_whynot_invertible_undet_{idx}"),
                    UndeterminedCode::NonlinearPointExistenceOutOfScope,
                    err_msg.clone(),
                    err_msg,
                    &[],
                ));
            }
        }
    }
    Ok(any_undet)
}
