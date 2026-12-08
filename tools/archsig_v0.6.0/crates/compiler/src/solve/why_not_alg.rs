//! `solve --why-not` の代数的 `allow` 像到達可能性・未指定 baseline 固定競合帰属・自由パラメータ連立 `goal` 求解。

use crate::poly_lower::scalar_from_typed_ir_value;
use crate::shigure_bridge::CompileCtx;
use crate::solve::lower::LoweredSolveProblem;
use crate::solve::restore::{eval_poly_expr_at, is_unit_scalar};
use crate::solve::why_not_alg_solve::{RawSystemResult, map_algebra_err_raw, solve_eq_system};
use archsig_eval::{SlotKey, format_ir_value};
use archsig_ir::{IrValue, UndeterminedCode};
use archsig_shigure::algebra::ExprBindings;
use archsig_shigure::algebra::poly::{AlgebraError, VarOrder};
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use std::collections::BTreeMap;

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
    prob: &LoweredSolveProblem,
    assign_map: &BTreeMap<(String, String), Option<IrValue>>,
    goals_ref_params: bool,
    goal_expr_summary: &str,
) -> AlgReachability {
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
                    missing_unspecified.push((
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
        return check_zero_param_allow(prob, &assigned_eqs, &pinned_eqs, missing_unspecified);
    }

    let var_order = match VarOrder::new(prob.search_vars.clone()) {
        Ok(v) => v,
        Err(e) => return map_algebra_err(e),
    };
    let bindings = ExprBindings::params_only(&var_order);

    // 1. まず `allow` 等式単独（`invertible`・`goal` なし）の到達可能性を検査する。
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
            RawSystemResult::Undetermined { code, detail } => {
                return AlgReachability::Undetermined {
                    code,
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
            .map(|(_, s, f)| format!("{s}.{f}"))
            .collect();
        return AlgReachability::Undetermined {
            code: UndeterminedCode::UnobservedDependency,
            detail: format!(
                "unspecified `allow` slot(s) have unobserved baseline in `{}`: {}",
                prob.change_qname,
                labels.join(", ")
            ),
            missing_slots: missing_unspecified,
        };
    }

    // 3. 一意解ならそのまま返す（`why_not.rs` で各 `invertible`・`goal` を一意点上で厳密評価）。
    if allow_unique {
        return AlgReachability::Reachable(AlgSolution {
            sample_params: sample_allow,
            is_unique: true,
            fp_solutions: allow_fp_sols,
        });
    }

    // 4. Fp で複数解がある場合: `invertible` で絞り込み、全候補解を `why_not.rs` へ渡して `goal` を全点検査する。
    if let Some(fp_sols) = allow_fp_sols {
        return filter_fp_invertibles(prob, fp_sols);
    }

    // 5. Z/Q で自由パラメータが残る場合: `goal` や `invertible` がパラメータを参照しないなら特殊解 1 点で十分。
    if !goals_ref_params && prob.invertibles.is_empty() {
        return AlgReachability::Reachable(AlgSolution {
            sample_params: sample_allow,
            is_unique: false,
            fp_solutions: None,
        });
    }

    // 6. S-1: `allow` 等式と `goal` 等式（および `invertible`）を連立して求解する。
    let goal_eqs: Vec<PolyExpr> = prob
        .equalities
        .iter()
        .filter(|c| c.label.starts_with("goal_"))
        .map(|c| c.poly.clone())
        .collect();
    let inv_polys: Vec<PolyExpr> = prob.invertibles.iter().map(|c| c.poly.clone()).collect();

    if !goal_eqs.is_empty() {
        let mut joint_eqs = all_allow_exprs.clone();
        joint_eqs.extend(goal_eqs.iter().cloned());
        match solve_eq_system(ctx, prob, &joint_eqs, &[], &var_order, &bindings) {
            RawSystemResult::Inconsistent => {
                let expr_desc = if goal_expr_summary.is_empty() {
                    "goal".to_owned()
                } else {
                    goal_expr_summary.to_owned()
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
                    });
                }
                return check_with_invertibles(
                    ctx, prob, &joint_eqs, &inv_polys, &var_order, &bindings,
                );
            }
            RawSystemResult::Interrupted { signal, detail } => {
                return AlgReachability::Interrupted { signal, detail };
            }
            RawSystemResult::Undetermined { code, detail } => {
                return AlgReachability::Undetermined {
                    code,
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
        );
    }

    AlgReachability::Reachable(AlgSolution {
        sample_params: sample_allow,
        is_unique: false,
        fp_solutions: None,
    })
}

fn filter_fp_invertibles(
    prob: &LoweredSolveProblem,
    fp_sols: Vec<BTreeMap<String, ScalarLit>>,
) -> AlgReachability {
    if prob.invertibles.is_empty() {
        let sample = fp_sols[0].clone();
        return AlgReachability::Reachable(AlgSolution {
            sample_params: sample,
            is_unique: fp_sols.len() == 1,
            fp_solutions: Some(fp_sols),
        });
    }
    let mut filtered = Vec::new();
    for sol in fp_sols {
        let mut all_ok = true;
        for inv_c in &prob.invertibles {
            match eval_poly_expr_at(&inv_c.poly, &sol, &prob.domain) {
                Ok(v) if is_unit_scalar(&v, &prob.domain) => {}
                Ok(_) => {
                    all_ok = false;
                    break;
                }
                Err(e) => {
                    return AlgReachability::Undetermined {
                        code: UndeterminedCode::ApplicabilityConditionNotMet,
                        detail: e,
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
        let inv_labels = join_invertible_labels(prob);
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
    })
}

fn check_zero_param_allow(
    prob: &LoweredSolveProblem,
    assigned_eqs: &[SlotEq],
    pinned_eqs: &[SlotEq],
    missing_unspecified: Vec<SlotKey>,
) -> AlgReachability {
    let empty = BTreeMap::new();
    for eq in assigned_eqs.iter().chain(pinned_eqs.iter()) {
        match eval_poly_expr_at(&eq.poly, &empty, &prob.domain) {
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
            Err(e) => {
                return AlgReachability::Undetermined {
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    detail: e,
                    missing_slots: Vec::new(),
                };
            }
        }
    }
    if !missing_unspecified.is_empty() {
        let labels: Vec<String> = missing_unspecified
            .iter()
            .map(|(_, s, f)| format!("{s}.{f}"))
            .collect();
        return AlgReachability::Undetermined {
            code: UndeterminedCode::UnobservedDependency,
            detail: format!(
                "unspecified `allow` slot(s) have unobserved baseline in `{}`: {}",
                prob.change_qname,
                labels.join(", ")
            ),
            missing_slots: missing_unspecified,
        };
    }
    AlgReachability::Reachable(AlgSolution {
        sample_params: empty,
        is_unique: true,
        fp_solutions: None,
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
    if !pinned_eqs.is_empty() && !assigned_polys.is_empty() {
        let assigned_alone = solve_eq_system(ctx, prob, &assigned_polys, &[], var_order, bindings);
        if matches!(assigned_alone, RawSystemResult::Consistent { .. }) {
            let mut conflicting: Vec<&SlotEq> = Vec::new();
            for p in pinned_eqs {
                let mut probe = assigned_polys.clone();
                probe.push(p.poly.clone());
                if matches!(
                    solve_eq_system(ctx, prob, &probe, &[], var_order, bindings),
                    RawSystemResult::Inconsistent
                ) {
                    conflicting.push(p);
                }
            }
            if conflicting.is_empty() {
                conflicting.extend(pinned_eqs.iter());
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
        if matches!(
            solve_eq_system(
                ctx,
                prob,
                std::slice::from_ref(&s.poly),
                &[],
                var_order,
                bindings
            ),
            RawSystemResult::Inconsistent
        ) {
            blamed = Some((s.subject.clone(), s.field.clone(), s.val_repr.clone()));
            break;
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
        }),
        RawSystemResult::Inconsistent => {
            let inv_labels = join_invertible_labels(prob);
            AlgReachability::JointGoalUnsat {
                goal_kind: "invertible",
                expression: inv_labels.clone(),
                detail: format!(
                    "no parameter assignment in `allow` image satisfies `invertible` constraint(s) `{inv_labels}` in `{}`",
                    prob.change_qname
                ),
            }
        }
        RawSystemResult::Undetermined { code, detail } => AlgReachability::Undetermined {
            code,
            detail,
            missing_slots: Vec::new(),
        },
        RawSystemResult::Interrupted { signal, detail } => {
            AlgReachability::Interrupted { signal, detail }
        }
    }
}

fn join_invertible_labels(prob: &LoweredSolveProblem) -> String {
    prob.invertibles
        .iter()
        .map(|c| c.label.as_str())
        .collect::<Vec<_>>()
        .join(", ")
}

fn map_algebra_err(err: AlgebraError) -> AlgReachability {
    match map_algebra_err_raw(err) {
        RawSystemResult::Interrupted { signal, detail } => {
            AlgReachability::Interrupted { signal, detail }
        }
        RawSystemResult::Undetermined { code, detail } => AlgReachability::Undetermined {
            code,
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
