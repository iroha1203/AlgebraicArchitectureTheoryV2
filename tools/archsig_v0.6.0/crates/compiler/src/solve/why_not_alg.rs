//! `solve --why-not` の代数的 `allow` 像到達可能性・未指定 baseline 固定競合帰属・自由パラメータ連立 `goal` 求解。

use crate::poly_lower::scalar_from_typed_ir_value;
use crate::shigure_bridge::CompileCtx;
use crate::solve::lower::{LoweredConstraint, LoweredSolveProblem};
use crate::solve::restore::{eval_poly_expr_at_checked, is_unit_scalar};
use crate::solve::why_not_alg_solve::{
    OverlayGoalLowerOutcome, RawSystemResult, build_overlay_goals_and_invertibles,
    map_algebra_err_raw, solve_eq_system,
};
use archsig_eval::{EvalError, SlotKey, format_ir_value};
use archsig_ir::{IrChange, IrValue, ResourceLimitInfo, UndeterminedCode};
use archsig_shigure::algebra::ExprBindings;
use archsig_shigure::algebra::poly::{AlgebraError, VarOrder};
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug)]
struct SlotEq {
    subject: String,
    field: String,
    val_repr: String,
    poly: PolyExpr,
}

pub(super) struct AlgSolution {
    pub(super) sample_params: BTreeMap<String, ScalarLit>,
    /// 解空間が 1 点に一意確定しているか（`false` のとき自由パラメータ残存）。
    pub(super) is_unique: bool,
    /// `Fp` 全列挙で得られた全パラメータ解（`invertible` 適用済み）。
    pub(super) fp_solutions: Option<Vec<BTreeMap<String, ScalarLit>>>,
    /// ターゲットオーバーレイ反映済みの `invertible` 制約（`why_not.rs` での評価と共有）。
    pub(super) invertibles: Vec<LoweredConstraint>,
}

pub(super) struct WhyNotAlgArgs<'a> {
    pub(super) ch: &'a IrChange,
    pub(super) prob: &'a LoweredSolveProblem,
    pub(super) assign_map: &'a BTreeMap<(String, String), Option<IrValue>>,
    pub(super) param_dependent_goal_indices: &'a BTreeSet<usize>,
    pub(super) param_goal_expr_summary: &'a str,
    pub(super) when_tuples: Option<&'a [BTreeMap<String, IrValue>]>,
}

pub(super) struct UnreachableCause {
    pub(super) detail: String,
    /// 違反帰属先として最も直接的な `(subject, field, assigned_repr)`。
    pub(super) blamed_slot: Option<(String, String, String)>,
    /// 未指定で baseline 固定された連動 `allow` スロットとの競合時の一覧。
    pub(super) pinned_unspecified_slots: Vec<String>,
}

pub(super) enum AlgReachability {
    Reachable(AlgSolution),
    Unreachable(UnreachableCause),
    /// `allow` 自体は到達可能だが、`allow + goal` または `allow + invertible` が連立で不成立。
    JointGoalUnsat {
        goal_kind: &'static str,
        expression: String,
        detail: String,
    },
    Undetermined {
        code: UndeterminedCode,
        limit_info: Option<ResourceLimitInfo>,
        detail: String,
        missing_slots: Vec<SlotKey>,
    },
    Interrupted {
        signal: archsig_common::control::Signal,
        detail: String,
    },
}

pub(super) fn check_algebraic_allow_reachability(
    ctx: &CompileCtx<'_>,
    args: WhyNotAlgArgs<'_>,
) -> AlgReachability {
    let prob = args.prob;
    let assign_map = args.assign_map;
    // F-2: 離散有限パラメータ併用時は指示変数の直交冪等制約を要するため、単一アフィン系で到達可能と誤判定せず
    // fail-closed に `Undetermined` へ落とす。
    if !prob.discrete_params.is_empty() {
        return AlgReachability::Undetermined {
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            limit_info: None,
            detail: format!(
                "algebraic `--why-not` with discrete/numeric mixed parameters in `{}` is outside exact single-system reachability scope",
                prob.change_qname
            ),
            missing_slots: Vec::new(),
        };
    }

    let mut assigned_eqs: Vec<SlotEq> = Vec::new();
    let mut pinned_eqs: Vec<SlotEq> = Vec::new();
    let mut missing_unspecified: Vec<SlotKey> = Vec::new();

    for slot in &prob.allow_slots {
        let key = (slot.subject_id.clone(), slot.field_name.clone());
        let is_assigned = assign_map.contains_key(&key);
        let (target_ir, val_repr) = match assign_map.get(&key) {
            Some(Some(v)) => (v.clone(), format_ir_value(v)),
            Some(None) => {
                return AlgReachability::Unreachable(UnreachableCause {
                    detail: format!(
                        "`{}.{}` cannot be set to `missing` under algebraic `allow` in `{}`",
                        slot.subject_id, slot.field_name, prob.change_qname
                    ),
                    blamed_slot: Some((
                        slot.subject_id.clone(),
                        slot.field_name.clone(),
                        "missing".to_owned(),
                    )),
                    pinned_unspecified_slots: Vec::new(),
                });
            }
            None => match &slot.baseline {
                Some(b) => (b.clone(), format_ir_value(b)),
                None => {
                    missing_unspecified.push(SlotKey::new(
                        prob.snapshot_id.clone(),
                        slot.subject_id.clone(),
                        slot.field_name.clone(),
                    ));
                    continue;
                }
            },
        };
        let Some(lit) = scalar_from_typed_ir_value(&target_ir, &slot.field_ty, &prob.domain) else {
            if is_assigned {
                return AlgReachability::Unreachable(UnreachableCause {
                    detail: format!(
                        "`{}.{}` = {val_repr} is incompatible with algebraic domain {:?}",
                        slot.subject_id, slot.field_name, prob.domain
                    ),
                    blamed_slot: Some((slot.subject_id.clone(), slot.field_name.clone(), val_repr)),
                    pinned_unspecified_slots: Vec::new(),
                });
            }
            return AlgReachability::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                limit_info: None,
                detail: format!(
                    "unspecified allow slot `{}.{}` has non-scalar baseline `{val_repr}` for domain {:?} in `{}`",
                    slot.subject_id, slot.field_name, prob.domain, prob.change_qname
                ),
                missing_slots: Vec::new(),
            };
        };
        let eq = SlotEq {
            subject: slot.subject_id.clone(),
            field: slot.field_name.clone(),
            val_repr,
            poly: PolyExpr::diff(slot.post_poly.clone(), PolyExpr::Const(lit)),
        };
        if is_assigned {
            assigned_eqs.push(eq);
        } else {
            pinned_eqs.push(eq);
        }
    }

    let all_allow_exprs: Vec<PolyExpr> = assigned_eqs
        .iter()
        .chain(pinned_eqs.iter())
        .map(|s| s.poly.clone())
        .collect();

    if prob.search_vars.is_empty() {
        return check_zero_param_allow(ctx, &args, &assigned_eqs, &pinned_eqs, missing_unspecified);
    }

    let var_order = match VarOrder::new(prob.search_vars.clone()) {
        Ok(v) => v,
        Err(e) => return map_algebra_err(e),
    };
    let bindings = ExprBindings::params_only(&var_order);

    // 1. まず `allow` 等式単独（`invertible`・`goal` なし）の到達可能性を検査する。
    //    R2-2: `goal`/`invertible` の再低下より先に実行し、非 `allow` 上書きの欠測等で `allow` 違反を抑圧しない。
    let (sample_allow, allow_unique, allow_fp_sols) =
        match solve_eq_system(ctx, prob, &all_allow_exprs, &[], &var_order, &bindings) {
            RawSystemResult::Inconsistent => {
                return attribute_allow_unreachable(
                    ctx,
                    prob,
                    &assigned_eqs,
                    &pinned_eqs,
                    &var_order,
                    &bindings,
                );
            }
            RawSystemResult::Interrupted { signal, detail } => {
                return AlgReachability::Interrupted { signal, detail };
            }
            RawSystemResult::Undetermined {
                code,
                limit_info,
                detail,
            } => {
                return AlgReachability::Undetermined {
                    code,
                    limit_info,
                    detail,
                    missing_slots: Vec::new(),
                };
            }
            RawSystemResult::Consistent {
                sample,
                is_unique,
                fp_solutions,
            } => (sample, is_unique, fp_solutions),
        };

    // 2. S-2: 既知/指定 allow 等式が整合しているとき、未指定 allow スロットの欠測 baseline は
    // 「baseline 維持」の完全パッチ照会を判定不能にするため `UnobservedDependency` + `missing_slots` を返す。
    if !missing_unspecified.is_empty() {
        let labels: Vec<String> = missing_unspecified
            .iter()
            .map(|k| format!("{}.{}", k.subject, k.display_field()))
            .collect();
        return AlgReachability::Undetermined {
            code: UndeterminedCode::UnobservedDependency,
            limit_info: None,
            detail: format!(
                "unspecified `allow` slot(s) have unobserved baseline in `{}`: {}",
                prob.change_qname,
                labels.join(", ")
            ),
            missing_slots: missing_unspecified,
        };
    }

    // 3. 一意解なら `goal` は `why_not.rs` が一意点上で直接評価できるため `invertible` のみ構築して返す。
    if allow_unique {
        let effective_invertibles = match build_overlay_goals_and_invertibles(ctx, &args, false) {
            OverlayGoalLowerOutcome::Ready { invertibles, .. } => invertibles,
            OverlayGoalLowerOutcome::Early(early) => return early,
        };
        return AlgReachability::Reachable(AlgSolution {
            sample_params: sample_allow,
            is_unique: true,
            fp_solutions: allow_fp_sols,
            invertibles: effective_invertibles,
        });
    }

    // 4. Fp で複数解がある場合: `invertible` で絞り込み、全候補解を `why_not.rs` へ渡して `goal` を全点検査する。
    if let Some(fp_sols) = allow_fp_sols {
        let effective_invertibles = match build_overlay_goals_and_invertibles(ctx, &args, false) {
            OverlayGoalLowerOutcome::Ready { invertibles, .. } => invertibles,
            OverlayGoalLowerOutcome::Early(early) => return early,
        };
        return filter_fp_invertibles(ctx, prob, fp_sols, effective_invertibles);
    }

    // 5. Z/Q で自由パラメータが残る場合: `goal` や `invertible` がパラメータを参照しないなら特殊解 1 点で十分。
    let goals_ref_params = !args.param_dependent_goal_indices.is_empty();
    if !goals_ref_params && args.ch.invertible_exprs.is_empty() {
        return AlgReachability::Reachable(AlgSolution {
            sample_params: sample_allow,
            is_unique: false,
            fp_solutions: None,
            invertibles: Vec::new(),
        });
    }

    // 6. S-1 / F-3: 自由パラメータ残存時のみ、ターゲットオーバーレイを反映したパラメータ依存 `goal` と
    //    `invertible` を連立して求解する。
    let (goal_eqs, effective_invertibles) =
        match build_overlay_goals_and_invertibles(ctx, &args, true) {
            OverlayGoalLowerOutcome::Ready {
                goal_eqs,
                invertibles,
            } => (goal_eqs, invertibles),
            OverlayGoalLowerOutcome::Early(early) => return early,
        };
    let inv_polys: Vec<PolyExpr> = effective_invertibles
        .iter()
        .map(|c| c.poly.clone())
        .collect();

    if !goal_eqs.is_empty() {
        let mut joint_eqs = all_allow_exprs.clone();
        joint_eqs.extend(goal_eqs.iter().cloned());
        match solve_eq_system(ctx, prob, &joint_eqs, &[], &var_order, &bindings) {
            RawSystemResult::Inconsistent => {
                let expr_desc = if args.param_goal_expr_summary.is_empty() {
                    "goal".to_owned()
                } else {
                    args.param_goal_expr_summary.to_owned()
                };
                return AlgReachability::JointGoalUnsat {
                    goal_kind: "goal",
                    expression: expr_desc.clone(),
                    detail: format!(
                        "no parameter assignment in `allow` image satisfies `goal` condition(s) `{expr_desc}` in `{}`",
                        prob.change_qname
                    ),
                };
            }
            RawSystemResult::Consistent {
                sample, is_unique, ..
            } => {
                if inv_polys.is_empty() || is_unique {
                    return AlgReachability::Reachable(AlgSolution {
                        sample_params: sample,
                        is_unique,
                        fp_solutions: None,
                        invertibles: effective_invertibles,
                    });
                }
                return check_with_invertibles(
                    ctx,
                    prob,
                    &joint_eqs,
                    &inv_polys,
                    &var_order,
                    &bindings,
                    effective_invertibles,
                );
            }
            RawSystemResult::Interrupted { signal, detail } => {
                return AlgReachability::Interrupted { signal, detail };
            }
            RawSystemResult::Undetermined {
                code,
                limit_info,
                detail,
            } => {
                return AlgReachability::Undetermined {
                    code,
                    limit_info,
                    detail,
                    missing_slots: Vec::new(),
                };
            }
        }
    }

    if !inv_polys.is_empty() {
        return check_with_invertibles(
            ctx,
            prob,
            &all_allow_exprs,
            &inv_polys,
            &var_order,
            &bindings,
            effective_invertibles,
        );
    }

    AlgReachability::Reachable(AlgSolution {
        sample_params: sample_allow,
        is_unique: false,
        fp_solutions: None,
        invertibles: effective_invertibles,
    })
}

fn filter_fp_invertibles(
    ctx: &CompileCtx<'_>,
    prob: &LoweredSolveProblem,
    fp_sols: Vec<BTreeMap<String, ScalarLit>>,
    invertibles: Vec<LoweredConstraint>,
) -> AlgReachability {
    if invertibles.is_empty() {
        let sample = fp_sols[0].clone();
        return AlgReachability::Reachable(AlgSolution {
            sample_params: sample,
            is_unique: fp_sols.len() == 1,
            fp_solutions: Some(fp_sols),
            invertibles,
        });
    }
    let mut filtered = Vec::new();
    for sol in fp_sols {
        let mut all_ok = true;
        for inv_c in &invertibles {
            match eval_poly_expr_at_checked(
                &inv_c.poly,
                &sol,
                &prob.domain,
                ctx.ir.limits.max_bigint_bits,
                ctx.control,
            ) {
                Ok(v) if is_unit_scalar(&v, &prob.domain) => {}
                Ok(_) => {
                    all_ok = false;
                    break;
                }
                Err(EvalError::Interrupted { signal, detail }) => {
                    return AlgReachability::Interrupted { signal, detail };
                }
                Err(EvalError::Undetermined {
                    code,
                    limit_info,
                    detail,
                    missing_slots,
                    ..
                }) => {
                    return AlgReachability::Undetermined {
                        code,
                        limit_info,
                        detail,
                        missing_slots: missing_slots.into_iter().collect(),
                    };
                }
                Err(e) => {
                    return AlgReachability::Undetermined {
                        code: UndeterminedCode::ApplicabilityConditionNotMet,
                        limit_info: None,
                        detail: e.to_string(),
                        missing_slots: Vec::new(),
                    };
                }
            }
        }
        if all_ok {
            filtered.push(sol);
        }
    }
    if filtered.is_empty() {
        let inv_labels = join_invertible_labels(&invertibles);
        return AlgReachability::JointGoalUnsat {
            goal_kind: "invertible",
            expression: inv_labels.clone(),
            detail: format!(
                "no parameter solution in `allow` image satisfies `invertible` constraint(s) `{inv_labels}` in `{}`",
                prob.change_qname
            ),
        };
    }
    let sample = filtered[0].clone();
    AlgReachability::Reachable(AlgSolution {
        sample_params: sample,
        is_unique: filtered.len() == 1,
        fp_solutions: Some(filtered),
        invertibles,
    })
}

fn check_zero_param_allow(
    ctx: &CompileCtx<'_>,
    args: &WhyNotAlgArgs<'_>,
    assigned_eqs: &[SlotEq],
    pinned_eqs: &[SlotEq],
    missing_unspecified: Vec<SlotKey>,
) -> AlgReachability {
    let prob = args.prob;
    let empty = BTreeMap::new();
    for eq in assigned_eqs.iter().chain(pinned_eqs.iter()) {
        match eval_poly_expr_at_checked(
            &eq.poly,
            &empty,
            &prob.domain,
            ctx.ir.limits.max_bigint_bits,
            ctx.control,
        ) {
            Ok(val) if !is_zero_scalar(&val) => {
                let is_pinned = pinned_eqs
                    .iter()
                    .any(|p| p.subject == eq.subject && p.field == eq.field);
                let pinned_list = if is_pinned {
                    vec![format!("{}.{}={}", eq.subject, eq.field, eq.val_repr)]
                } else {
                    Vec::new()
                };
                let detail = if is_pinned {
                    format!(
                        "assignment conflicts with unspecified allow slot `{}.{}` pinned to baseline `{}` in `{}`",
                        eq.subject, eq.field, eq.val_repr, prob.change_qname
                    )
                } else {
                    format!(
                        "`{}.{}` = {} violates fixed algebraic allow relation in `{}`",
                        eq.subject, eq.field, eq.val_repr, prob.change_qname
                    )
                };
                return AlgReachability::Unreachable(UnreachableCause {
                    detail,
                    blamed_slot: Some((eq.subject.clone(), eq.field.clone(), eq.val_repr.clone())),
                    pinned_unspecified_slots: pinned_list,
                });
            }
            Ok(_) => {}
            Err(EvalError::Interrupted { signal, detail }) => {
                return AlgReachability::Interrupted { signal, detail };
            }
            Err(EvalError::Undetermined {
                code,
                limit_info,
                detail,
                missing_slots,
                ..
            }) => {
                return AlgReachability::Undetermined {
                    code,
                    limit_info,
                    detail,
                    missing_slots: missing_slots.into_iter().collect(),
                };
            }
            Err(e) => {
                return AlgReachability::Undetermined {
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    limit_info: None,
                    detail: e.to_string(),
                    missing_slots: Vec::new(),
                };
            }
        }
    }
    if !missing_unspecified.is_empty() {
        let labels: Vec<String> = missing_unspecified
            .iter()
            .map(|k| format!("{}.{}", k.subject, k.display_field()))
            .collect();
        return AlgReachability::Undetermined {
            code: UndeterminedCode::UnobservedDependency,
            limit_info: None,
            detail: format!(
                "unspecified `allow` slot(s) have unobserved baseline in `{}`: {}",
                prob.change_qname,
                labels.join(", ")
            ),
            missing_slots: missing_unspecified,
        };
    }
    let invertibles = match build_overlay_goals_and_invertibles(ctx, args, false) {
        OverlayGoalLowerOutcome::Ready { invertibles, .. } => invertibles,
        OverlayGoalLowerOutcome::Early(early) => return early,
    };
    AlgReachability::Reachable(AlgSolution {
        sample_params: empty,
        is_unique: true,
        fp_solutions: None,
        invertibles,
    })
}

fn attribute_allow_unreachable(
    ctx: &CompileCtx<'_>,
    prob: &LoweredSolveProblem,
    assigned_eqs: &[SlotEq],
    pinned_eqs: &[SlotEq],
    var_order: &VarOrder,
    bindings: &ExprBindings,
) -> AlgReachability {
    let assigned_polys: Vec<PolyExpr> = assigned_eqs.iter().map(|s| s.poly.clone()).collect();
    // R2-1: `assigned_polys` が空（非 allow スロットのみ指定し、未指定 allow baseline 自体が像外/矛盾）の場合も
    // `pinned_eqs` 側の競合帰属を実行する。
    if !pinned_eqs.is_empty() {
        let assigned_not_inconsistent = if assigned_polys.is_empty() {
            true
        } else {
            let assigned_alone =
                solve_eq_system(ctx, prob, &assigned_polys, &[], var_order, bindings);
            if let RawSystemResult::Interrupted { signal, detail } = assigned_alone {
                return AlgReachability::Interrupted { signal, detail };
            }
            // F-8: 非線形 `allow` では `assigned_alone` が `Undetermined` になる場合でも、未指定固定スロット
            // 追加により `Inconsistent` となった以上、競合帰属プローブを実施する。
            !matches!(assigned_alone, RawSystemResult::Inconsistent)
        };
        if assigned_not_inconsistent {
            let mut conflicting: Vec<&SlotEq> = Vec::new();
            for p in pinned_eqs {
                let mut probe = assigned_polys.clone();
                probe.push(p.poly.clone());
                match solve_eq_system(ctx, prob, &probe, &[], var_order, bindings) {
                    RawSystemResult::Inconsistent => conflicting.push(p),
                    RawSystemResult::Interrupted { signal, detail } => {
                        return AlgReachability::Interrupted { signal, detail };
                    }
                    _ => {}
                }
            }
            if conflicting.is_empty() {
                // R2-1: `connected_pinned_eqs` が返した部分集合で実際に `Inconsistent` になるか必ず検算し、
                // 矛盾が別成分の pinned 同士にある場合は `pinned_eqs` 全体から最小化して無関係スロットを除去する。
                let mut related: Vec<&SlotEq> = Vec::new();
                if !assigned_polys.is_empty() {
                    let conn = connected_pinned_eqs(&assigned_polys, pinned_eqs);
                    if !conn.is_empty() {
                        let mut probe = assigned_polys.clone();
                        probe.extend(conn.iter().map(|p| p.poly.clone()));
                        match solve_eq_system(ctx, prob, &probe, &[], var_order, bindings) {
                            RawSystemResult::Inconsistent => related = conn,
                            RawSystemResult::Interrupted { signal, detail } => {
                                return AlgReachability::Interrupted { signal, detail };
                            }
                            _ => {}
                        }
                    }
                }
                if related.is_empty() {
                    related.extend(pinned_eqs.iter());
                }
                let mut idx = 0usize;
                while idx < related.len() && related.len() > 1 {
                    let mut probe = assigned_polys.clone();
                    for (j, p) in related.iter().enumerate() {
                        if j != idx {
                            probe.push(p.poly.clone());
                        }
                    }
                    match solve_eq_system(ctx, prob, &probe, &[], var_order, bindings) {
                        RawSystemResult::Inconsistent => {
                            related.remove(idx);
                        }
                        RawSystemResult::Interrupted { signal, detail } => {
                            return AlgReachability::Interrupted { signal, detail };
                        }
                        _ => {
                            idx += 1;
                        }
                    }
                }
                conflicting = related;
            }
            let pinned_labels: Vec<String> = conflicting
                .iter()
                .map(|p| format!("{}.{}={}", p.subject, p.field, p.val_repr))
                .collect();
            let first = conflicting[0];
            return AlgReachability::Unreachable(UnreachableCause {
                detail: format!(
                    "assignment conflicts with unspecified coupled `allow` slot(s) pinned to baseline in `{}`: {} (specify coupled slots explicitly in `--why-not`)",
                    prob.change_qname,
                    pinned_labels.join(", ")
                ),
                blamed_slot: Some((
                    first.subject.clone(),
                    first.field.clone(),
                    first.val_repr.clone(),
                )),
                pinned_unspecified_slots: pinned_labels,
            });
        }
    }

    let mut blamed = assigned_eqs
        .first()
        .or_else(|| pinned_eqs.first())
        .map(|s| (s.subject.clone(), s.field.clone(), s.val_repr.clone()));
    for s in assigned_eqs {
        match solve_eq_system(
            ctx,
            prob,
            std::slice::from_ref(&s.poly),
            &[],
            var_order,
            bindings,
        ) {
            RawSystemResult::Inconsistent => {
                blamed = Some((s.subject.clone(), s.field.clone(), s.val_repr.clone()));
                break;
            }
            RawSystemResult::Interrupted { signal, detail } => {
                return AlgReachability::Interrupted { signal, detail };
            }
            _ => {}
        }
    }
    let dom_label = match &prob.domain {
        CoeffDomain::Z => "Z".to_owned(),
        CoeffDomain::Q => "Q".to_owned(),
        CoeffDomain::Fp(m) => format!("Fp({m})"),
    };
    AlgReachability::Unreachable(UnreachableCause {
        detail: format!(
            "assignment is unreachable in {dom_label} `allow` image of `{}`",
            prob.change_qname
        ),
        blamed_slot: blamed,
        pinned_unspecified_slots: Vec::new(),
    })
}

fn check_with_invertibles(
    ctx: &CompileCtx<'_>,
    prob: &LoweredSolveProblem,
    eq_exprs: &[PolyExpr],
    inv_exprs: &[PolyExpr],
    var_order: &VarOrder,
    bindings: &ExprBindings,
    invertibles: Vec<LoweredConstraint>,
) -> AlgReachability {
    match solve_eq_system(ctx, prob, eq_exprs, inv_exprs, var_order, bindings) {
        RawSystemResult::Consistent {
            sample,
            is_unique,
            fp_solutions,
        } => AlgReachability::Reachable(AlgSolution {
            sample_params: sample,
            is_unique,
            fp_solutions,
            invertibles,
        }),
        RawSystemResult::Inconsistent => {
            let inv_labels = join_invertible_labels(&invertibles);
            AlgReachability::JointGoalUnsat {
                goal_kind: "invertible",
                expression: inv_labels.clone(),
                detail: format!(
                    "no parameter assignment in `allow` image satisfies `invertible` constraint(s) `{inv_labels}` in `{}`",
                    prob.change_qname
                ),
            }
        }
        RawSystemResult::Undetermined {
            code,
            limit_info,
            detail,
        } => AlgReachability::Undetermined {
            code,
            limit_info,
            detail,
            missing_slots: Vec::new(),
        },
        RawSystemResult::Interrupted { signal, detail } => {
            AlgReachability::Interrupted { signal, detail }
        }
    }
}

fn join_invertible_labels(invertibles: &[LoweredConstraint]) -> String {
    invertibles
        .iter()
        .map(|c| c.label.as_str())
        .collect::<Vec<_>>()
        .join(", ")
}

fn collect_poly_vars(expr: &PolyExpr, out: &mut BTreeSet<String>) {
    let mut stack = vec![expr];
    while let Some(cur) = stack.pop() {
        match cur {
            PolyExpr::Const(_) | PolyExpr::Unobserved { .. } => {}
            PolyExpr::ParamVar(n) | PolyExpr::StateVar(n) | PolyExpr::ArgVar(n) => {
                out.insert(n.clone());
            }
            PolyExpr::Neg(inner) | PolyExpr::Pow(inner, _) => stack.push(inner),
            PolyExpr::Add(a, b) | PolyExpr::Sub(a, b) | PolyExpr::Mul(a, b) => {
                stack.push(a);
                stack.push(b);
            }
        }
    }
}

fn connected_pinned_eqs<'a>(
    assigned_polys: &[PolyExpr],
    pinned_eqs: &'a [SlotEq],
) -> Vec<&'a SlotEq> {
    let mut active_vars = BTreeSet::new();
    for p in assigned_polys {
        collect_poly_vars(p, &mut active_vars);
    }
    let pinned_vars: Vec<BTreeSet<String>> = pinned_eqs
        .iter()
        .map(|s| {
            let mut vs = BTreeSet::new();
            collect_poly_vars(&s.poly, &mut vs);
            vs
        })
        .collect();
    let mut included = vec![false; pinned_eqs.len()];
    let mut changed = true;
    while changed {
        changed = false;
        for (i, vs) in pinned_vars.iter().enumerate() {
            if !included[i] && vs.iter().any(|v| active_vars.contains(v)) {
                included[i] = true;
                active_vars.extend(vs.iter().cloned());
                changed = true;
            }
        }
    }
    pinned_eqs
        .iter()
        .enumerate()
        .filter(|(i, _)| included[*i])
        .map(|(_, s)| s)
        .collect()
}

fn map_algebra_err(err: AlgebraError) -> AlgReachability {
    match map_algebra_err_raw(err) {
        RawSystemResult::Interrupted { signal, detail } => {
            AlgReachability::Interrupted { signal, detail }
        }
        RawSystemResult::Undetermined {
            code,
            limit_info,
            detail,
        } => AlgReachability::Undetermined {
            code,
            limit_info,
            detail,
            missing_slots: Vec::new(),
        },
        _ => unreachable!(),
    }
}

fn is_zero_scalar(s: &ScalarLit) -> bool {
    match s {
        ScalarLit::Z(n) => n == &num_bigint::BigInt::default(),
        ScalarLit::Q { num, .. } => num == &num_bigint::BigInt::default(),
        ScalarLit::Fp { value, .. } => value == &num_bigint::BigUint::default(),
    }
}
