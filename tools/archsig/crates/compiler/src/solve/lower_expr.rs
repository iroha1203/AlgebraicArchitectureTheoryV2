//! `solve`・`--optimize`・`--future-req` 共用 IR 式・ガード・制約式低下器 (`ChangeConstraintLowerer`)。

use crate::poly_lower::{
    PolyLowerEnv, PolyLowerError, build_view_sub_env, expr_to_poly, int_to_scalar,
    provenance_to_source_ref, scalar_from_typed_ir_value,
};
use crate::solve::lower::{LoweredConstraint, SolveLowerOutcome};
use archsig_common::control::{Checkpoint, Control, Signal};
use archsig_eval::value_ops::match_pattern;
use archsig_eval::{
    EvalCtx, EvalError, EvalTrace, EvalVal, SlotKey, enumerate_domain_values, eval_expr,
};
use archsig_ir::typed_walk::for_each_scoped_child;
use archsig_ir::{
    BinaryOp, FieldState, IrRat, IrSnapshot, IrValue, IrView, ProvenanceRef, ResourceLimitInfo,
    SourceLocation, TypedExpr, TypedExprKind, TypedQuantDomain, UnaryOp, UndeterminedCode,
    UnifiedIr,
};
use archsig_lang::ast::expr::QuantKind;
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use num_bigint::BigInt;
use num_traits::One;
use std::collections::{BTreeMap, BTreeSet};

pub(crate) struct MutableScanCtx<'a> {
    pub(crate) ir: &'a UnifiedIr,
    pub(crate) module_name: &'a str,
    pub(crate) using_schemas: &'a [String],
    pub(crate) entity_params: &'a [(String, ResolvedType)],
    pub(crate) search_vars: &'a [String],
    pub(crate) mutable_type_fields: &'a BTreeSet<(String, String)>,
}

struct ScanEnv<'a> {
    ir: &'a UnifiedIr,
    mutable_type_fields: &'a BTreeSet<(String, String)>,
}

pub(crate) fn expr_touches_mutable_or_search(expr: &TypedExpr, ctx: &MutableScanCtx<'_>) -> bool {
    let _ = (ctx.module_name, ctx.using_schemas);
    let mut param_types = BTreeMap::new();
    for (pname, pty) in ctx.entity_params {
        if let Some(tq) = pty.target_qname() {
            param_types.insert(pname.as_str(), tq);
        }
    }
    let search_set: BTreeSet<&str> = ctx.search_vars.iter().map(String::as_str).collect();
    let senv = ScanEnv {
        ir: ctx.ir,
        mutable_type_fields: ctx.mutable_type_fields,
    };
    scan_expr_mutable(expr, &senv, &param_types, &search_set, 0)
}

fn scan_expr_mutable(
    expr: &TypedExpr,
    senv: &ScanEnv<'_>,
    param_types: &BTreeMap<&str, &str>,
    search_set: &BTreeSet<&str>,
    depth: usize,
) -> bool {
    if depth > 64 {
        return true;
    }
    match &expr.kind {
        TypedExprKind::Var(name) => search_set.contains(name.as_str()),
        TypedExprKind::ViewCall { view_qname, args } => {
            if args
                .iter()
                .any(|a| scan_expr_mutable(a, senv, param_types, search_set, depth))
            {
                return true;
            }
            let Some(v) = senv.ir.visibility_cover.views.get(view_qname) else {
                return true;
            };
            let mut sub_pt = BTreeMap::new();
            for ((vp, vty), arg) in v.params.iter().zip(args) {
                if let Some(tq) = vty.target_qname() {
                    sub_pt.insert(vp.as_str(), tq);
                } else if let TypedExprKind::Var(orig) = &arg.kind
                    && let Some(&tq) = param_types.get(orig.as_str())
                {
                    sub_pt.insert(vp.as_str(), tq);
                }
            }
            let empty_sv = BTreeSet::new();
            scan_expr_mutable(&v.body, senv, &sub_pt, &empty_sv, depth + 1)
        }
        TypedExprKind::FieldAccess {
            target,
            owner_type_qname,
            field,
            ..
        } => {
            let tq = if let TypedExprKind::Var(pname) = &target.kind
                && let Some(&ptq) = param_types.get(pname.as_str())
            {
                ptq
            } else {
                owner_type_qname.as_str()
            };
            if !tq.is_empty()
                && senv
                    .mutable_type_fields
                    .contains(&(tq.to_owned(), field.clone()))
            {
                return true;
            }
            scan_expr_mutable(target, senv, param_types, search_set, depth)
        }
        TypedExprKind::Let {
            name,
            value: a,
            body: b,
        } => {
            if scan_expr_mutable(a, senv, param_types, search_set, depth) {
                return true;
            }
            let mut sub_pt = param_types.clone();
            if let TypedExprKind::Var(orig) = &a.kind
                && let Some(&tq) = param_types.get(orig.as_str())
            {
                sub_pt.insert(name.as_str(), tq);
            } else {
                sub_pt.remove(name.as_str());
            }
            let mut sub_sv = search_set.clone();
            sub_sv.remove(name.as_str());
            scan_expr_mutable(b, senv, &sub_pt, &sub_sv, depth)
        }
        TypedExprKind::Quant {
            var, domain, body, ..
        } => {
            let d_hit = match domain {
                TypedQuantDomain::Collection(e) => {
                    scan_expr_mutable(e, senv, param_types, search_set, depth)
                }
                TypedQuantDomain::Type(_) => false,
            };
            if d_hit {
                return true;
            }
            let mut next_pt = param_types.clone();
            let mut next_sv = search_set.clone();
            next_sv.remove(var.as_str());
            if let TypedQuantDomain::Type(rty) = domain
                && let Some(tq) = rty.target_qname()
            {
                next_pt.insert(var.as_str(), tq);
            } else {
                next_pt.remove(var.as_str());
            }
            scan_expr_mutable(body, senv, &next_pt, &next_sv, depth)
        }
        _ => {
            let mut hit = false;
            for_each_scoped_child(expr, &mut |child| {
                if hit {
                    return;
                }
                if child.newly_bound.is_empty() {
                    if scan_expr_mutable(child.expr, senv, param_types, search_set, depth) {
                        hit = true;
                    }
                } else {
                    let mut next_pt = param_types.clone();
                    let mut next_sv = search_set.clone();
                    for b in &child.newly_bound {
                        next_pt.remove(b.as_str());
                        next_sv.remove(b.as_str());
                    }
                    if scan_expr_mutable(child.expr, senv, &next_pt, &next_sv, depth) {
                        hit = true;
                    }
                }
            });
            hit
        }
    }
}

/// `--optimize` 向けに、走査された既知数値スロット `(subject, field)` を一意な仮変数へ割り当てる収集器。
#[derive(Default)]
pub(crate) struct SymbolicSlotCollector {
    pub(crate) v0_map: BTreeMap<(String, String), ScalarLit>,
    temp_vars: BTreeMap<(String, String), String>,
}

pub(crate) struct FinalizedSymbolicInputs {
    pub(crate) input_slots: Vec<(String, String)>,
    pub(crate) input_vars: Vec<String>,
    pub(crate) input_idx_map: BTreeMap<(String, String), usize>,
    pub(crate) v0_lits: Vec<ScalarLit>,
    pub(crate) param_subst: BTreeMap<String, PolyExpr>,
}

impl SymbolicSlotCollector {
    pub(crate) fn register_slot(&mut self, key: (String, String), lit: ScalarLit) -> &str {
        self.v0_map.entry(key.clone()).or_insert(lit);
        let next_idx = self.temp_vars.len();
        self.temp_vars
            .entry(key)
            .or_insert_with(|| format!("__sym_slot_{next_idx}"))
            .as_str()
    }

    pub(crate) fn register_subject_known_slots(
        &mut self,
        snap: &IrSnapshot,
        sid: &str,
        domain: &CoeffDomain,
    ) {
        let Some(subj) = snap.subjects.get(sid) else {
            return;
        };
        for (fname, fstate) in &subj.fields {
            if let FieldState::Known { value, ty, .. } = fstate
                && let Some(lit) = scalar_from_typed_ir_value(value, ty, domain)
            {
                self.register_slot((sid.to_owned(), fname.clone()), lit);
            }
        }
    }

    pub(crate) fn register_tuple_known_slots(
        &mut self,
        snap: &IrSnapshot,
        tup: &BTreeMap<String, String>,
        domain: &CoeffDomain,
    ) {
        for sid in tup.values() {
            self.register_subject_known_slots(snap, sid, domain);
        }
    }

    pub(crate) fn finalize(&self) -> FinalizedSymbolicInputs {
        let input_slots: Vec<(String, String)> = self.v0_map.keys().cloned().collect();
        let n = input_slots.len();
        let input_vars: Vec<String> = (0..n).map(|c| format!("__opt_in_{c}")).collect();
        let input_idx_map: BTreeMap<(String, String), usize> = input_slots
            .iter()
            .enumerate()
            .map(|(c, key)| (key.clone(), c))
            .collect();
        let v0_lits: Vec<ScalarLit> = input_slots.iter().map(|k| self.v0_map[k].clone()).collect();
        let mut param_subst = BTreeMap::new();
        for (key, temp_var) in &self.temp_vars {
            let idx = input_idx_map[key];
            param_subst.insert(temp_var.clone(), PolyExpr::param(&input_vars[idx]));
        }
        FinalizedSymbolicInputs {
            input_slots,
            input_vars,
            input_idx_map,
            v0_lits,
            param_subst,
        }
    }
}

pub(crate) struct FormulaLowerAcc<'a> {
    pub(crate) ir: &'a UnifiedIr,
    pub(crate) snap_id: &'a str,
    pub(crate) snap: &'a IrSnapshot,
    pub(crate) module_name: &'a str,
    pub(crate) domain: &'a CoeffDomain,
    pub(crate) label_prefix: &'a str,
    pub(crate) locs: Vec<SourceLocation>,
    pub(crate) entity_params: &'a [(String, ResolvedType)],
    pub(crate) search_vars: &'a [String],
    pub(crate) mutable_type_fields: &'a BTreeSet<(String, String)>,
    pub(crate) tup: &'a BTreeMap<String, String>,
    pub(crate) post_overrides: &'a BTreeMap<(String, String), PolyExpr>,
    pub(crate) separate_pre_post: bool,
    pub(crate) allow_inequalities: bool,
    pub(crate) collector: Option<&'a mut SymbolicSlotCollector>,
    pub(crate) equalities: &'a mut Vec<LoweredConstraint>,
    pub(crate) inequalities_le_zero: &'a mut Vec<LoweredConstraint>,
    pub(crate) invertibles: Option<&'a mut Vec<LoweredConstraint>>,
    pub(crate) fixed_locals: BTreeMap<String, EvalVal>,
    pub(crate) missing_acc: &'a mut BTreeSet<SlotKey>,
}

pub(crate) fn lower_constraint_formula(
    expr: &TypedExpr,
    env: &PolyLowerEnv<'_>,
    acc: &mut FormulaLowerAcc<'_>,
    control: &Control,
    depth: usize,
) -> Option<SolveLowerOutcome> {
    if depth > 64 {
        return Some(SolveLowerOutcome::Undetermined {
            code: UndeterminedCode::ResourceLimitExceeded,
            limit_info: Some(ResourceLimitInfo::new(
                "constraint_lowering_depth",
                64,
                depth as u64,
            )),
            detail: "constraint lowering recursion limit exceeded (max depth 64 for nested quantifiers/lets/views)".to_owned(),
            missing_slots: BTreeSet::new(),
            locations: acc.locs.clone(),
        });
    }
    if let Err(sig) = control.checkpoint(Checkpoint::Expression) {
        return Some(SolveLowerOutcome::Interrupted {
            signal: sig,
            detail: "solve formula lowering cancelled".to_owned(),
        });
    }
    match &expr.kind {
        TypedExprKind::Bool(true) => None,
        TypedExprKind::Bool(false) => {
            let one = match int_to_scalar(&BigInt::from(1), acc.domain) {
                Ok(s) => s,
                Err(e) => {
                    return Some(poly_err_to_solve_outcome(
                        &e,
                        Some(acc.snap_id),
                        None,
                        acc.locs.clone(),
                    ));
                }
            };
            acc.equalities.push(LoweredConstraint {
                label: format!("{}_{}", acc.label_prefix, acc.equalities.len()),
                poly: PolyExpr::constant(one),
                strict: false,
                locations: acc.locs.clone(),
            });
            None
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            if let Some(extra_env) = collect_fixed_eval_bindings_inner(cond, env, acc, true) {
                return match eval_fixed_when_with_env(
                    acc.ir,
                    acc.snap_id,
                    cond,
                    acc.tup,
                    &extra_env,
                    control,
                ) {
                    WhenEvalResult::True => {
                        lower_constraint_formula(then_branch, env, acc, control, depth + 1)
                    }
                    WhenEvalResult::False => {
                        lower_constraint_formula(else_branch, env, acc, control, depth + 1)
                    }
                    WhenEvalResult::Missing { slots, .. } => {
                        acc.missing_acc.extend(slots);
                        None
                    }
                    WhenEvalResult::Interrupted(signal, detail) => {
                        Some(SolveLowerOutcome::Interrupted { signal, detail })
                    }
                    WhenEvalResult::Undetermined {
                        code,
                        limit_info,
                        detail,
                    } => Some(SolveLowerOutcome::Undetermined {
                        code,
                        limit_info,
                        detail,
                        missing_slots: BTreeSet::new(),
                        locations: acc.locs.clone(),
                    }),
                    WhenEvalResult::Invalid(msg) => Some(SolveLowerOutcome::Undetermined {
                        code: UndeterminedCode::ApplicabilityConditionNotMet,
                        limit_info: None,
                        detail: msg,
                        missing_slots: BTreeSet::new(),
                        locations: acc.locs.clone(),
                    }),
                };
            }
            Some(SolveLowerOutcome::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                limit_info: None,
                detail:
                    "constraint contains `if` condition depending on mutable or search variable"
                        .to_owned(),
                missing_slots: BTreeSet::new(),
                locations: acc.locs.clone(),
            })
        }
        TypedExprKind::Match { scrutinee, arms } => {
            if let Some(extra_env) = collect_fixed_eval_bindings_inner(scrutinee, env, acc, true) {
                return match eval_fixed_value_with_env(
                    acc.ir,
                    acc.snap_id,
                    scrutinee,
                    acc.tup,
                    &extra_env,
                    control,
                ) {
                    FixedValueEval::Known(val) => {
                        for arm in arms {
                            let mut binds = BTreeMap::new();
                            if match_pattern(&arm.pattern, &val, &mut binds) {
                                let (sub_env, saved_locals) = bind_pattern_values(env, acc, &binds);
                                let res = lower_constraint_formula(
                                    &arm.body,
                                    &sub_env,
                                    acc,
                                    control,
                                    depth + 1,
                                );
                                acc.fixed_locals = saved_locals;
                                return res;
                            }
                        }
                        Some(SolveLowerOutcome::Undetermined {
                            code: UndeterminedCode::ApplicabilityConditionNotMet,
                            limit_info: None,
                            detail: "non-exhaustive `match` on fixed scrutinee in constraint"
                                .to_owned(),
                            missing_slots: BTreeSet::new(),
                            locations: acc.locs.clone(),
                        })
                    }
                    FixedValueEval::Missing { slots } => {
                        acc.missing_acc.extend(slots);
                        None
                    }
                    FixedValueEval::Interrupted(signal, detail) => {
                        Some(SolveLowerOutcome::Interrupted { signal, detail })
                    }
                    FixedValueEval::Undetermined {
                        code,
                        limit_info,
                        detail,
                    } => Some(SolveLowerOutcome::Undetermined {
                        code,
                        limit_info,
                        detail,
                        missing_slots: BTreeSet::new(),
                        locations: acc.locs.clone(),
                    }),
                    FixedValueEval::Invalid(msg) => Some(SolveLowerOutcome::Undetermined {
                        code: UndeterminedCode::ApplicabilityConditionNotMet,
                        limit_info: None,
                        detail: msg,
                        missing_slots: BTreeSet::new(),
                        locations: acc.locs.clone(),
                    }),
                };
            }
            Some(SolveLowerOutcome::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                limit_info: None,
                detail:
                    "constraint contains `match` scrutinee depending on mutable or search variable"
                        .to_owned(),
                missing_slots: BTreeSet::new(),
                locations: acc.locs.clone(),
            })
        }
        TypedExprKind::Unary {
            op: UnaryOp::Not,
            expr: inner,
        } => {
            if let Some(res) = try_eval_fixed_constraint_inner(expr, env, acc, control, true) {
                return res;
            }
            if let Some(negated) = try_negate_formula_expr(inner) {
                return lower_constraint_formula(&negated, env, acc, control, depth + 1);
            }
            Some(SolveLowerOutcome::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                limit_info: None,
                detail: "negated constraint depends on mutable or search variable".to_owned(),
                missing_slots: BTreeSet::new(),
                locations: acc.locs.clone(),
            })
        }
        TypedExprKind::Binary {
            op: BinaryOp::And,
            lhs,
            rhs,
        } => {
            let mut stack = vec![rhs.as_ref(), lhs.as_ref()];
            while let Some(node) = stack.pop() {
                if let Err(sig) = control.checkpoint(Checkpoint::Expression) {
                    return Some(SolveLowerOutcome::Interrupted {
                        signal: sig,
                        detail: "solve formula lowering cancelled".to_owned(),
                    });
                }
                if let TypedExprKind::Binary {
                    op: BinaryOp::And,
                    lhs: l,
                    rhs: r,
                } = &node.kind
                {
                    stack.push(r.as_ref());
                    stack.push(l.as_ref());
                } else if let Some(stop) = lower_constraint_formula(node, env, acc, control, depth)
                {
                    return Some(stop);
                }
            }
            None
        }
        TypedExprKind::Binary {
            op: BinaryOp::Implies,
            lhs,
            rhs,
        } => {
            if let Some(extra_env) = collect_fixed_eval_bindings_inner(lhs, env, acc, true) {
                return match eval_fixed_when_with_env(
                    acc.ir,
                    acc.snap_id,
                    lhs,
                    acc.tup,
                    &extra_env,
                    control,
                ) {
                    WhenEvalResult::False => None,
                    WhenEvalResult::True => {
                        lower_constraint_formula(rhs, env, acc, control, depth + 1)
                    }
                    WhenEvalResult::Missing { slots, .. } => {
                        acc.missing_acc.extend(slots);
                        None
                    }
                    WhenEvalResult::Interrupted(signal, detail) => {
                        Some(SolveLowerOutcome::Interrupted { signal, detail })
                    }
                    WhenEvalResult::Undetermined {
                        code,
                        limit_info,
                        detail,
                    } => Some(SolveLowerOutcome::Undetermined {
                        code,
                        limit_info,
                        detail,
                        missing_slots: BTreeSet::new(),
                        locations: acc.locs.clone(),
                    }),
                    WhenEvalResult::Invalid(msg) => Some(SolveLowerOutcome::Undetermined {
                        code: UndeterminedCode::ApplicabilityConditionNotMet,
                        limit_info: None,
                        detail: msg,
                        missing_slots: BTreeSet::new(),
                        locations: acc.locs.clone(),
                    }),
                };
            }
            if let Some(extra_env) = collect_fixed_eval_bindings_inner(rhs, env, acc, true) {
                return match eval_fixed_when_with_env(
                    acc.ir,
                    acc.snap_id,
                    rhs,
                    acc.tup,
                    &extra_env,
                    control,
                ) {
                    WhenEvalResult::True => None,
                    WhenEvalResult::False => {
                        if let Some(neg_lhs) = try_negate_formula_expr(lhs) {
                            lower_constraint_formula(&neg_lhs, env, acc, control, depth + 1)
                        } else {
                            Some(SolveLowerOutcome::Undetermined {
                                code: UndeterminedCode::ApplicabilityConditionNotMet,
                                limit_info: None,
                                detail: "implication with false consequent requires negatable antecedent"
                                    .to_owned(),
                                missing_slots: BTreeSet::new(),
                                locations: acc.locs.clone(),
                            })
                        }
                    }
                    WhenEvalResult::Missing { slots, .. } => {
                        acc.missing_acc.extend(slots);
                        None
                    }
                    WhenEvalResult::Interrupted(signal, detail) => {
                        Some(SolveLowerOutcome::Interrupted { signal, detail })
                    }
                    WhenEvalResult::Undetermined {
                        code,
                        limit_info,
                        detail,
                    } => Some(SolveLowerOutcome::Undetermined {
                        code,
                        limit_info,
                        detail,
                        missing_slots: BTreeSet::new(),
                        locations: acc.locs.clone(),
                    }),
                    WhenEvalResult::Invalid(msg) => Some(SolveLowerOutcome::Undetermined {
                        code: UndeterminedCode::ApplicabilityConditionNotMet,
                        limit_info: None,
                        detail: msg,
                        missing_slots: BTreeSet::new(),
                        locations: acc.locs.clone(),
                    }),
                };
            }
            Some(SolveLowerOutcome::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                limit_info: None,
                detail: "implication (`=>`) depends on mutable or search variables on both sides"
                    .to_owned(),
                missing_slots: BTreeSet::new(),
                locations: acc.locs.clone(),
            })
        }
        TypedExprKind::Binary {
            op: BinaryOp::Or,
            lhs,
            rhs,
        } => {
            if let Some(extra_env) = collect_fixed_eval_bindings_inner(lhs, env, acc, true) {
                return match eval_fixed_when_with_env(
                    acc.ir,
                    acc.snap_id,
                    lhs,
                    acc.tup,
                    &extra_env,
                    control,
                ) {
                    WhenEvalResult::True => None,
                    WhenEvalResult::False => {
                        lower_constraint_formula(rhs, env, acc, control, depth + 1)
                    }
                    WhenEvalResult::Missing { slots, .. } => {
                        acc.missing_acc.extend(slots);
                        None
                    }
                    WhenEvalResult::Interrupted(signal, detail) => {
                        Some(SolveLowerOutcome::Interrupted { signal, detail })
                    }
                    WhenEvalResult::Undetermined {
                        code,
                        limit_info,
                        detail,
                    } => Some(SolveLowerOutcome::Undetermined {
                        code,
                        limit_info,
                        detail,
                        missing_slots: BTreeSet::new(),
                        locations: acc.locs.clone(),
                    }),
                    WhenEvalResult::Invalid(msg) => Some(SolveLowerOutcome::Undetermined {
                        code: UndeterminedCode::ApplicabilityConditionNotMet,
                        limit_info: None,
                        detail: msg,
                        missing_slots: BTreeSet::new(),
                        locations: acc.locs.clone(),
                    }),
                };
            }
            if let Some(extra_env) = collect_fixed_eval_bindings_inner(rhs, env, acc, true) {
                return match eval_fixed_when_with_env(
                    acc.ir,
                    acc.snap_id,
                    rhs,
                    acc.tup,
                    &extra_env,
                    control,
                ) {
                    WhenEvalResult::True => None,
                    WhenEvalResult::False => {
                        lower_constraint_formula(lhs, env, acc, control, depth + 1)
                    }
                    WhenEvalResult::Missing { slots, .. } => {
                        acc.missing_acc.extend(slots);
                        None
                    }
                    WhenEvalResult::Interrupted(signal, detail) => {
                        Some(SolveLowerOutcome::Interrupted { signal, detail })
                    }
                    WhenEvalResult::Undetermined {
                        code,
                        limit_info,
                        detail,
                    } => Some(SolveLowerOutcome::Undetermined {
                        code,
                        limit_info,
                        detail,
                        missing_slots: BTreeSet::new(),
                        locations: acc.locs.clone(),
                    }),
                    WhenEvalResult::Invalid(msg) => Some(SolveLowerOutcome::Undetermined {
                        code: UndeterminedCode::ApplicabilityConditionNotMet,
                        limit_info: None,
                        detail: msg,
                        missing_slots: BTreeSet::new(),
                        locations: acc.locs.clone(),
                    }),
                };
            }
            Some(SolveLowerOutcome::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                limit_info: None,
                detail: "disjunction (`or`) depends on mutable or search variables on both sides"
                    .to_owned(),
                missing_slots: BTreeSet::new(),
                locations: acc.locs.clone(),
            })
        }
        TypedExprKind::Binary { op, lhs, rhs } => {
            let fixed_eligible = matches!(
                op,
                BinaryOp::LtEq
                    | BinaryOp::GtEq
                    | BinaryOp::Lt
                    | BinaryOp::Gt
                    | BinaryOp::NotEq
                    | BinaryOp::In
                    | BinaryOp::Or
                    | BinaryOp::Implies
            ) || (matches!(op, BinaryOp::Eq)
                && !matches!(
                    lhs.ty,
                    ResolvedType::Z | ResolvedType::Q | ResolvedType::Fp(_)
                ));
            if fixed_eligible && let Some(res) = try_eval_fixed_constraint(expr, env, acc, control)
            {
                return res;
            }
            lower_binary_constraint(*op, lhs, rhs, env, acc, control)
        }
        TypedExprKind::Quant {
            kind,
            var,
            domain,
            body,
            ..
        } => lower_quant_constraint(
            QuantParts {
                kind: *kind,
                var,
                domain,
                body,
            },
            env,
            acc,
            control,
            depth,
        ),
        TypedExprKind::Let { name, value, body } => {
            let spec_val = match specialize_fixed_value_expr(value, env, acc, control, depth + 1) {
                Ok(v) => v,
                Err(stop) => return Some(stop),
            };
            match expr_to_poly(&spec_val, env, 0) {
                Ok(vp) => {
                    let mut sub = env.clone();
                    sub.var_polys.insert(name.clone(), vp);
                    let prev_local = acc.fixed_locals.remove(name);
                    let res = lower_constraint_formula(body, &sub, acc, control, depth + 1);
                    if let Some(prev) = prev_local {
                        acc.fixed_locals.insert(name.clone(), prev);
                    }
                    res
                }
                Err(e) => {
                    if let Some(extra_env) =
                        collect_fixed_eval_bindings_inner(&spec_val, env, acc, true)
                    {
                        match eval_fixed_value_with_env(
                            acc.ir,
                            acc.snap_id,
                            &spec_val,
                            acc.tup,
                            &extra_env,
                            control,
                        ) {
                            FixedValueEval::Known(v) => {
                                let saved = acc.fixed_locals.clone();
                                acc.fixed_locals.insert(name.clone(), EvalVal::Known(v));
                                let res =
                                    lower_constraint_formula(body, env, acc, control, depth + 1);
                                acc.fixed_locals = saved;
                                return res;
                            }
                            FixedValueEval::Missing { slots } => {
                                let saved = acc.fixed_locals.clone();
                                acc.fixed_locals.insert(
                                    name.clone(),
                                    EvalVal::Unknown {
                                        missing_slots: slots,
                                    },
                                );
                                let res =
                                    lower_constraint_formula(body, env, acc, control, depth + 1);
                                acc.fixed_locals = saved;
                                return res;
                            }
                            FixedValueEval::Interrupted(signal, detail) => {
                                return Some(SolveLowerOutcome::Interrupted { signal, detail });
                            }
                            FixedValueEval::Undetermined {
                                code,
                                limit_info,
                                detail,
                            } => {
                                return Some(SolveLowerOutcome::Undetermined {
                                    code,
                                    limit_info,
                                    detail,
                                    missing_slots: BTreeSet::new(),
                                    locations: acc.locs.clone(),
                                });
                            }
                            FixedValueEval::Invalid(_) => {}
                        }
                    }
                    Some(poly_err_to_solve_outcome(
                        &e,
                        Some(acc.snap_id),
                        None,
                        acc.locs.clone(),
                    ))
                }
            }
        }
        TypedExprKind::ViewCall { view_qname, args } => {
            let Some(view) = env.ir.visibility_cover.views.get(view_qname) else {
                return Some(SolveLowerOutcome::Undetermined {
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    limit_info: None,
                    detail: format!("view `{view_qname}` not found"),
                    missing_slots: BTreeSet::new(),
                    locations: acc.locs.clone(),
                });
            };
            match build_view_sub_env(view, args, env, depth) {
                Ok(sub) => {
                    let mut view_tup = BTreeMap::new();
                    for ((vp, vty), arg) in view.params.iter().zip(args.iter()) {
                        if vty.target_qname().is_some()
                            && let TypedExprKind::Var(orig) = &arg.kind
                            && let Some(sid) = acc.tup.get(orig)
                        {
                            view_tup.insert(vp.clone(), sid.clone());
                        }
                    }
                    let mut view_acc = FormulaLowerAcc {
                        ir: acc.ir,
                        snap_id: acc.snap_id,
                        snap: acc.snap,
                        module_name: acc.module_name,
                        domain: acc.domain,
                        label_prefix: acc.label_prefix,
                        locs: acc.locs.clone(),
                        entity_params: &view.params,
                        search_vars: acc.search_vars,
                        mutable_type_fields: acc.mutable_type_fields,
                        tup: &view_tup,
                        post_overrides: acc.post_overrides,
                        separate_pre_post: acc.separate_pre_post,
                        allow_inequalities: acc.allow_inequalities,
                        collector: acc.collector.as_deref_mut(),
                        equalities: acc.equalities,
                        inequalities_le_zero: acc.inequalities_le_zero,
                        invertibles: acc.invertibles.as_deref_mut(),
                        fixed_locals: BTreeMap::new(),
                        missing_acc: acc.missing_acc,
                    };
                    lower_constraint_formula(&view.body, &sub, &mut view_acc, control, depth + 1)
                }
                Err(e) => Some(poly_err_to_solve_outcome(
                    &e,
                    Some(acc.snap_id),
                    None,
                    acc.locs.clone(),
                )),
            }
        }
        _ => {
            if let Some(res) = try_eval_fixed_constraint(expr, env, acc, control) {
                return res;
            }
            Some(SolveLowerOutcome::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                limit_info: None,
                detail: "constraint contains branching or non-algebraic formula construct"
                    .to_owned(),
                missing_slots: BTreeSet::new(),
                locations: acc.locs.clone(),
            })
        }
    }
}

fn lower_binary_constraint(
    op: BinaryOp,
    lhs: &TypedExpr,
    rhs: &TypedExpr,
    env: &PolyLowerEnv<'_>,
    acc: &mut FormulaLowerAcc<'_>,
    control: &Control,
) -> Option<SolveLowerOutcome> {
    let spec_lhs = match specialize_fixed_value_expr(lhs, env, acc, control, 0) {
        Ok(e) => e,
        Err(stop) => return Some(stop),
    };
    let spec_rhs = match specialize_fixed_value_expr(rhs, env, acc, control, 0) {
        Ok(e) => e,
        Err(stop) => return Some(stop),
    };
    match op {
        BinaryOp::Eq => match (
            expr_to_poly(&spec_lhs, env, 0),
            expr_to_poly(&spec_rhs, env, 0),
        ) {
            (Ok(lp), Ok(rp)) => {
                let p = PolyExpr::diff(lp, rp);
                collect_poly_missing(acc.snap_id, &p, acc.missing_acc);
                acc.equalities.push(LoweredConstraint {
                    label: format!("{}_{}", acc.label_prefix, acc.equalities.len()),
                    poly: p,
                    strict: false,
                    locations: acc.locs.clone(),
                });
                None
            }
            (Err(e), _) | (_, Err(e)) => Some(poly_err_to_solve_outcome(
                &e,
                Some(acc.snap_id),
                None,
                acc.locs.clone(),
            )),
        },
        BinaryOp::NotEq => {
            if matches!(acc.domain, CoeffDomain::Z) {
                return Some(SolveLowerOutcome::Undetermined {
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    limit_info: None,
                    detail: "inequality `!=` over Z cannot be lowered to unit `invertible` (±1); fail-closed"
                        .to_owned(),
                    missing_slots: BTreeSet::new(),
                    locations: acc.locs.clone(),
                });
            }
            if !matches!(acc.domain, CoeffDomain::Q | CoeffDomain::Fp(_))
                || !matches!(lhs.ty, ResolvedType::Q | ResolvedType::Fp(_))
            {
                return Some(SolveLowerOutcome::Undetermined {
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    limit_info: None,
                    detail: format!(
                        "operator `!=` requires Q or Fp field domain for invertible lowering, found {}",
                        acc.domain
                    ),
                    missing_slots: BTreeSet::new(),
                    locations: acc.locs.clone(),
                });
            }
            let Some(inv_out) = acc.invertibles.as_deref_mut() else {
                return Some(SolveLowerOutcome::Undetermined {
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    limit_info: None,
                    detail: "open inequality `!=` is not supported in linear equality-only mode"
                        .to_owned(),
                    missing_slots: BTreeSet::new(),
                    locations: acc.locs.clone(),
                });
            };
            match (
                expr_to_poly(&spec_lhs, env, 0),
                expr_to_poly(&spec_rhs, env, 0),
            ) {
                (Ok(lp), Ok(rp)) => {
                    let p = PolyExpr::diff(lp, rp);
                    collect_poly_missing(acc.snap_id, &p, acc.missing_acc);
                    inv_out.push(LoweredConstraint {
                        label: format!("{}_neq_{}", acc.label_prefix, inv_out.len()),
                        poly: p,
                        strict: false,
                        locations: acc.locs.clone(),
                    });
                    None
                }
                (Err(e), _) | (_, Err(e)) => Some(poly_err_to_solve_outcome(
                    &e,
                    Some(acc.snap_id),
                    None,
                    acc.locs.clone(),
                )),
            }
        }
        BinaryOp::LtEq | BinaryOp::GtEq | BinaryOp::Lt | BinaryOp::Gt => {
            if !acc.allow_inequalities {
                return Some(SolveLowerOutcome::Undetermined {
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    limit_info: None,
                    detail: "inequality constraints (`<=`, `>=`, `<`, `>`) require linear equality form in this mode".to_owned(),
                    missing_slots: BTreeSet::new(),
                    locations: acc.locs.clone(),
                });
            }
            if !matches!(acc.domain, CoeffDomain::Q | CoeffDomain::Z) {
                return Some(SolveLowerOutcome::Undetermined {
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    limit_info: None,
                    detail: format!(
                        "order inequality requires Q or Z domain, found {}",
                        acc.domain
                    ),
                    missing_slots: BTreeSet::new(),
                    locations: acc.locs.clone(),
                });
            }
            let strict = matches!(op, BinaryOp::Lt | BinaryOp::Gt);
            match (
                expr_to_poly(&spec_lhs, env, 0),
                expr_to_poly(&spec_rhs, env, 0),
            ) {
                (Ok(lp), Ok(rp)) => {
                    let le_zero = if matches!(op, BinaryOp::LtEq | BinaryOp::Lt) {
                        PolyExpr::diff(lp, rp)
                    } else {
                        PolyExpr::diff(rp, lp)
                    };
                    collect_poly_missing(acc.snap_id, &le_zero, acc.missing_acc);
                    acc.inequalities_le_zero.push(LoweredConstraint {
                        label: format!(
                            "{}_ineq_{}",
                            acc.label_prefix,
                            acc.inequalities_le_zero.len()
                        ),
                        poly: le_zero,
                        strict,
                        locations: acc.locs.clone(),
                    });
                    None
                }
                (Err(e), _) | (_, Err(e)) => Some(poly_err_to_solve_outcome(
                    &e,
                    Some(acc.snap_id),
                    None,
                    acc.locs.clone(),
                )),
            }
        }
        _ => Some(SolveLowerOutcome::Undetermined {
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            limit_info: None,
            detail: format!(
                "boolean operator `{op:?}` cannot be lowered to polynomial/halfspace constraints"
            ),
            missing_slots: BTreeSet::new(),
            locations: acc.locs.clone(),
        }),
    }
}

struct QuantParts<'a> {
    kind: QuantKind,
    var: &'a str,
    domain: &'a TypedQuantDomain,
    body: &'a TypedExpr,
}

fn check_quant_enum_limit(
    var: &str,
    count: usize,
    acc: &FormulaLowerAcc<'_>,
) -> Option<SolveLowerOutcome> {
    (count > acc.ir.limits.max_enum_points).then(|| SolveLowerOutcome::Undetermined {
        code: UndeterminedCode::ResourceLimitExceeded,
        limit_info: Some(ResourceLimitInfo::new(
            "max_enum_points",
            acc.ir.limits.max_enum_points as u64,
            count as u64,
        )),
        detail: format!(
            "quantifier `{var}` domain size {count} exceeds max_enum_points={}",
            acc.ir.limits.max_enum_points
        ),
        missing_slots: BTreeSet::new(),
        locations: acc.locs.clone(),
    })
}

fn lower_quant_constraint(
    q: QuantParts<'_>,
    env: &PolyLowerEnv<'_>,
    acc: &mut FormulaLowerAcc<'_>,
    control: &Control,
    depth: usize,
) -> Option<SolveLowerOutcome> {
    let QuantParts {
        kind,
        var,
        domain,
        body,
    } = q;
    if !matches!(kind, QuantKind::Forall) {
        return Some(SolveLowerOutcome::Undetermined {
            code: UndeterminedCode::RationalChangeQuantification,
            limit_info: None,
            detail: "existential quantifier inside solve constraint is out of scope".to_owned(),
            missing_slots: BTreeSet::new(),
            locations: acc.locs.clone(),
        });
    }
    match domain {
        TypedQuantDomain::Type(rty) => {
            if matches!(rty, ResolvedType::Q | ResolvedType::Z) {
                return Some(SolveLowerOutcome::Undetermined {
                    code: UndeterminedCode::RationalChangeQuantification,
                    limit_info: None,
                    detail: format!("unexpanded infinite quantifier over `{var}` is out of scope"),
                    missing_slots: BTreeSet::new(),
                    locations: acc.locs.clone(),
                });
            }
            let vals = match enumerate_domain_values(acc.ir, acc.snap_id, rty, Some(control)) {
                Ok(vs) => vs,
                Err(EvalError::Interrupted { signal, detail }) => {
                    return Some(SolveLowerOutcome::Interrupted { signal, detail });
                }
                Err(EvalError::Undetermined {
                    code,
                    limit_info,
                    detail,
                    missing_slots,
                    ..
                }) => {
                    return Some(SolveLowerOutcome::Undetermined {
                        code,
                        limit_info,
                        detail,
                        missing_slots,
                        locations: acc.locs.clone(),
                    });
                }
                Err(_) => {
                    return Some(SolveLowerOutcome::Undetermined {
                        code: UndeterminedCode::RationalChangeQuantification,
                        limit_info: None,
                        detail: format!("non-finite quantifier domain for `{var}`"),
                        missing_slots: BTreeSet::new(),
                        locations: acc.locs.clone(),
                    });
                }
            };
            if let Some(stop) = check_quant_enum_limit(var, vals.len(), acc) {
                return Some(stop);
            }
            let prev_local = acc.fixed_locals.remove(var);
            for v in vals {
                let mut sub = env.clone();
                match v {
                    IrValue::SubjectRef { subject, .. } => {
                        if let Some(subj) = acc.snap.subjects.get(&subject) {
                            sub.entity_params.insert(var.to_string());
                            for (fname, fstate) in &subj.fields {
                                let post_ov =
                                    acc.post_overrides.get(&(subject.clone(), fname.clone()));
                                if acc.separate_pre_post {
                                    if let Some(p) = field_state_to_poly_for_env_with_collector(
                                        &subject,
                                        fname,
                                        fstate,
                                        &subj.provenance,
                                        acc.domain,
                                        None,
                                        acc.collector.as_deref_mut(),
                                    ) {
                                        sub.field_vars.insert((var.to_string(), fname.clone()), p);
                                    }
                                    if let Some(ov) = post_ov {
                                        sub.post_field_vars
                                            .insert((var.to_string(), fname.clone()), ov.clone());
                                    }
                                } else if let Some(p) = field_state_to_poly_for_env_with_collector(
                                    &subject,
                                    fname,
                                    fstate,
                                    &subj.provenance,
                                    acc.domain,
                                    post_ov,
                                    acc.collector.as_deref_mut(),
                                ) {
                                    sub.field_vars.insert((var.to_string(), fname.clone()), p);
                                }
                            }
                        }
                    }
                    other => {
                        if let Some(lit) = scalar_from_typed_ir_value(&other, rty, acc.domain) {
                            sub.var_polys
                                .insert(var.to_string(), PolyExpr::constant(lit));
                        } else {
                            if let Some(prev) = prev_local {
                                acc.fixed_locals.insert(var.to_owned(), prev);
                            }
                            return Some(SolveLowerOutcome::Undetermined {
                                code: UndeterminedCode::RationalChangeQuantification,
                                limit_info: None,
                                detail: format!("cannot lower quantified value for `{var}`"),
                                missing_slots: BTreeSet::new(),
                                locations: acc.locs.clone(),
                            });
                        }
                    }
                }
                if let Some(stop) = lower_constraint_formula(body, &sub, acc, control, depth + 1) {
                    if let Some(prev) = prev_local {
                        acc.fixed_locals.insert(var.to_owned(), prev);
                    }
                    return Some(stop);
                }
            }
            if let Some(prev) = prev_local {
                acc.fixed_locals.insert(var.to_owned(), prev);
            }
            None
        }
        TypedQuantDomain::Collection(col_expr) => {
            let vals = match eval_ground_collection(
                acc.ir,
                acc.snap_id,
                acc.module_name,
                acc.snap,
                col_expr,
                control,
            ) {
                Ok(vs) => vs,
                Err(reason) => return Some(reason),
            };
            if let Some(stop) = check_quant_enum_limit(var, vals.len(), acc) {
                return Some(stop);
            }
            let prev_local = acc.fixed_locals.remove(var);
            for v in vals {
                let mut sub = env.clone();
                if let IrValue::Int(n) = &v
                    && let Ok(sc) = int_to_scalar(n, acc.domain)
                {
                    sub.var_polys
                        .insert(var.to_string(), PolyExpr::constant(sc));
                } else if let IrValue::Rat(r) = &v
                    && matches!(acc.domain, CoeffDomain::Q)
                    && let Some(sc) = ScalarLit::rat(r.num().clone(), r.den().clone())
                {
                    sub.var_polys
                        .insert(var.to_string(), PolyExpr::constant(sc));
                } else {
                    if let Some(prev) = prev_local {
                        acc.fixed_locals.insert(var.to_owned(), prev);
                    }
                    return Some(SolveLowerOutcome::Undetermined {
                        code: UndeterminedCode::RationalChangeQuantification,
                        limit_info: None,
                        detail: format!("unsupported quantified element type for `{var}`"),
                        missing_slots: BTreeSet::new(),
                        locations: acc.locs.clone(),
                    });
                }
                if let Some(stop) = lower_constraint_formula(body, &sub, acc, control, depth + 1) {
                    if let Some(prev) = prev_local {
                        acc.fixed_locals.insert(var.to_owned(), prev);
                    }
                    return Some(stop);
                }
            }
            if let Some(prev) = prev_local {
                acc.fixed_locals.insert(var.to_owned(), prev);
            }
            None
        }
    }
}

fn eval_ground_collection(
    ir: &UnifiedIr,
    snap_id: &str,
    _module_name: &str,
    _snap: &IrSnapshot,
    col_expr: &TypedExpr,
    control: &Control,
) -> Result<Vec<IrValue>, SolveLowerOutcome> {
    let ctx = EvalCtx {
        ir,
        snapshot_id: snap_id,
        overlay: None,
        post_overlay: None,
        control: Some(control),
        excluded_subjects: None,
    };
    let env = BTreeMap::new();
    let mut trace = EvalTrace::default();
    match eval_expr(&ctx, col_expr, &env, &mut trace, 0) {
        Ok(EvalVal::Known(IrValue::List(xs) | IrValue::Set(xs))) => Ok(xs),
        Ok(EvalVal::Unknown { missing_slots }) => Err(SolveLowerOutcome::Undetermined {
            code: UndeterminedCode::UnobservedDependency,
            limit_info: None,
            detail: "quantifier collection depends on missing slot(s)".to_owned(),
            missing_slots,
            locations: trace.to_locations(),
        }),
        Err(EvalError::Interrupted { signal, detail }) => {
            Err(SolveLowerOutcome::Interrupted { signal, detail })
        }
        Err(EvalError::Undetermined {
            code,
            limit_info,
            detail,
            missing_slots,
            ..
        }) => Err(SolveLowerOutcome::Undetermined {
            code,
            limit_info,
            detail,
            missing_slots,
            locations: trace.to_locations(),
        }),
        _ => Err(SolveLowerOutcome::Undetermined {
            code: UndeterminedCode::RationalChangeQuantification,
            limit_info: None,
            detail: "quantifier collection cannot be statically evaluated".to_owned(),
            missing_slots: BTreeSet::new(),
            locations: Vec::new(),
        }),
    }
}

pub(crate) struct TupleEnvArgs<'a> {
    pub(crate) ir: &'a UnifiedIr,
    pub(crate) snap_id: &'a str,
    pub(crate) snap: &'a IrSnapshot,
    pub(crate) domain: &'a CoeffDomain,
    pub(crate) tup: &'a BTreeMap<String, String>,
    pub(crate) arg_vars: &'a BTreeMap<String, PolyExpr>,
    pub(crate) post_overrides: &'a BTreeMap<(String, String), PolyExpr>,
    pub(crate) separate_pre_post: bool,
}

pub(crate) fn build_tuple_poly_env<'a>(args: TupleEnvArgs<'a>) -> PolyLowerEnv<'a> {
    build_tuple_poly_env_with_collector(args, None)
}

pub(crate) fn build_tuple_poly_env_with_collector<'a>(
    args: TupleEnvArgs<'a>,
    mut collector: Option<&mut SymbolicSlotCollector>,
) -> PolyLowerEnv<'a> {
    let mut field_vars = BTreeMap::new();
    let mut post_field_vars = BTreeMap::new();
    for (pname, sid) in args.tup {
        let Some(subj) = args.snap.subjects.get(sid) else {
            continue;
        };
        for (fname, fstate) in &subj.fields {
            let pre_pe = field_state_to_poly_for_env_with_collector(
                sid,
                fname,
                fstate,
                &subj.provenance,
                args.domain,
                None,
                collector.as_deref_mut(),
            );
            let post_pe = field_state_to_poly_for_env_with_collector(
                sid,
                fname,
                fstate,
                &subj.provenance,
                args.domain,
                args.post_overrides.get(&(sid.clone(), fname.clone())),
                collector.as_deref_mut(),
            );
            if args.separate_pre_post {
                if let Some(p) = pre_pe {
                    field_vars.insert((pname.clone(), fname.clone()), p);
                }
                if let Some(p) = post_pe {
                    post_field_vars.insert((pname.clone(), fname.clone()), p);
                }
            } else if let Some(p) = post_pe {
                field_vars.insert((pname.clone(), fname.clone()), p);
            }
        }
    }
    PolyLowerEnv {
        ir: args.ir,
        snapshot_id: Some(args.snap_id),
        domain: args.domain.clone(),
        var_polys: BTreeMap::new(),
        entity_params: args.tup.keys().cloned().collect(),
        field_vars,
        post_field_vars,
        arg_vars: args.arg_vars.clone(),
    }
}

fn field_state_to_poly_for_env_with_collector(
    sid: &str,
    fname: &str,
    fstate: &FieldState,
    subj_prov: &ProvenanceRef,
    domain: &CoeffDomain,
    post_override: Option<&PolyExpr>,
    collector: Option<&mut SymbolicSlotCollector>,
) -> Option<PolyExpr> {
    if let Some(ov) = post_override {
        return Some(ov.clone());
    }
    match fstate {
        FieldState::Known { value, ty, .. } => {
            let lit = scalar_from_typed_ir_value(value, ty, domain)?;
            if let Some(col) = collector {
                let var = col.register_slot((sid.to_owned(), fname.to_owned()), lit);
                Some(PolyExpr::param(var))
            } else {
                Some(PolyExpr::constant(lit))
            }
        }
        FieldState::Missing { .. } => Some(PolyExpr::unobserved(
            format!("{sid}.{fname}"),
            Some(provenance_to_source_ref(subj_prov)),
        )),
    }
}

pub(crate) enum WhenEvalResult {
    True,
    False,
    Missing {
        slots: BTreeSet<SlotKey>,
        locs: Vec<SourceLocation>,
    },
    Undetermined {
        code: UndeterminedCode,
        limit_info: Option<ResourceLimitInfo>,
        detail: String,
    },
    Invalid(String),
    Interrupted(Signal, String),
}

const MAX_CONST_POLY_BITS: u64 = 4_096;

pub(crate) fn poly_expr_to_const_scalar(poly: &PolyExpr, depth: usize) -> Option<ScalarLit> {
    let mut memo: std::collections::HashMap<usize, ScalarLit> = std::collections::HashMap::new();
    poly_expr_to_const_scalar_memo(poly, depth, &mut memo)
}

pub(crate) fn poly_expr_to_const_scalar_memo(
    poly: &PolyExpr,
    depth: usize,
    memo: &mut std::collections::HashMap<usize, ScalarLit>,
) -> Option<ScalarLit> {
    if depth > 64 {
        return None;
    }
    let ptr = poly as *const PolyExpr as usize;
    if let Some(cached) = memo.get(&ptr) {
        return Some(cached.clone());
    }
    let res = match poly {
        PolyExpr::Const(lit) => Some(lit.clone()),
        PolyExpr::StateVar(_)
        | PolyExpr::ArgVar(_)
        | PolyExpr::ParamVar(_)
        | PolyExpr::Unobserved { .. } => None,
        PolyExpr::Neg(inner) => match poly_expr_to_const_scalar_memo(inner, depth + 1, memo)? {
            ScalarLit::Z(n) => Some(ScalarLit::Z(-n)),
            ScalarLit::Q { num, den } => ScalarLit::rat(-num, den),
            ScalarLit::Fp { value, modulus } => ScalarLit::fp(-BigInt::from(value), modulus),
        },
        PolyExpr::Add(a, b) => {
            let la = poly_expr_to_const_scalar_memo(a, depth + 1, memo)?;
            let lb = poly_expr_to_const_scalar_memo(b, depth + 1, memo)?;
            match (la, lb) {
                (ScalarLit::Z(x), ScalarLit::Z(y)) => {
                    let s = x + y;
                    (s.bits() <= MAX_CONST_POLY_BITS).then_some(ScalarLit::Z(s))
                }
                (ScalarLit::Q { num: n1, den: d1 }, ScalarLit::Q { num: n2, den: d2 }) => {
                    let num = n1 * &d2 + n2 * &d1;
                    let den = d1 * d2;
                    if num.bits() > MAX_CONST_POLY_BITS || den.bits() > MAX_CONST_POLY_BITS {
                        return None;
                    }
                    ScalarLit::rat(num, den)
                }
                (
                    ScalarLit::Fp {
                        value: v1,
                        modulus: m1,
                    },
                    ScalarLit::Fp {
                        value: v2,
                        modulus: m2,
                    },
                ) if m1 == m2 => ScalarLit::fp(BigInt::from(v1) + BigInt::from(v2), m1),
                _ => None,
            }
        }
        PolyExpr::Sub(a, b) => {
            let la = poly_expr_to_const_scalar_memo(a, depth + 1, memo)?;
            let lb = poly_expr_to_const_scalar_memo(b, depth + 1, memo)?;
            match (la, lb) {
                (ScalarLit::Z(x), ScalarLit::Z(y)) => {
                    let s = x - y;
                    (s.bits() <= MAX_CONST_POLY_BITS).then_some(ScalarLit::Z(s))
                }
                (ScalarLit::Q { num: n1, den: d1 }, ScalarLit::Q { num: n2, den: d2 }) => {
                    let num = n1 * &d2 - n2 * &d1;
                    let den = d1 * d2;
                    if num.bits() > MAX_CONST_POLY_BITS || den.bits() > MAX_CONST_POLY_BITS {
                        return None;
                    }
                    ScalarLit::rat(num, den)
                }
                (
                    ScalarLit::Fp {
                        value: v1,
                        modulus: m1,
                    },
                    ScalarLit::Fp {
                        value: v2,
                        modulus: m2,
                    },
                ) if m1 == m2 => ScalarLit::fp(BigInt::from(v1) - BigInt::from(v2), m1),
                _ => None,
            }
        }
        PolyExpr::Mul(a, b) => {
            let la = poly_expr_to_const_scalar_memo(a, depth + 1, memo)?;
            let lb = poly_expr_to_const_scalar_memo(b, depth + 1, memo)?;
            match (la, lb) {
                (ScalarLit::Z(x), ScalarLit::Z(y)) => {
                    let p = x * y;
                    (p.bits() <= MAX_CONST_POLY_BITS).then_some(ScalarLit::Z(p))
                }
                (ScalarLit::Q { num: n1, den: d1 }, ScalarLit::Q { num: n2, den: d2 }) => {
                    let num = n1 * n2;
                    let den = d1 * d2;
                    if num.bits() > MAX_CONST_POLY_BITS || den.bits() > MAX_CONST_POLY_BITS {
                        return None;
                    }
                    ScalarLit::rat(num, den)
                }
                (
                    ScalarLit::Fp {
                        value: v1,
                        modulus: m1,
                    },
                    ScalarLit::Fp {
                        value: v2,
                        modulus: m2,
                    },
                ) if m1 == m2 => ScalarLit::fp(BigInt::from(v1) * BigInt::from(v2), m1),
                _ => None,
            }
        }
        PolyExpr::Pow(base, exp) => {
            if *exp > 64 {
                return None;
            }
            let b = poly_expr_to_const_scalar_memo(base, depth + 1, memo)?;
            match b {
                ScalarLit::Z(x) => {
                    let p = x.pow(*exp);
                    (p.bits() <= MAX_CONST_POLY_BITS).then_some(ScalarLit::Z(p))
                }
                ScalarLit::Q { num, den } => {
                    let n = num.pow(*exp);
                    let d = den.pow(*exp);
                    if n.bits() > MAX_CONST_POLY_BITS || d.bits() > MAX_CONST_POLY_BITS {
                        return None;
                    }
                    ScalarLit::rat(n, d)
                }
                ScalarLit::Fp { value, modulus } => {
                    let m = BigInt::from(modulus.clone());
                    let p = BigInt::from(value).modpow(&BigInt::from(*exp), &m);
                    ScalarLit::fp(p, modulus)
                }
            }
        }
    }?;
    memo.insert(ptr, res.clone());
    Some(res)
}

fn scalar_lit_to_ir_value(lit: &ScalarLit, ty: &ResolvedType) -> Option<IrValue> {
    match (lit, ty) {
        (ScalarLit::Z(n), ResolvedType::Z) => Some(IrValue::Int(n.clone())),
        (ScalarLit::Z(n), ResolvedType::Q) => Some(IrValue::Rat(IrRat::from_int(n.clone()))),
        (ScalarLit::Q { num, den }, ResolvedType::Z) if den.is_one() => {
            Some(IrValue::Int(num.clone()))
        }
        (ScalarLit::Q { num, den }, ResolvedType::Q) => {
            IrRat::try_new(num.clone(), den.clone()).map(IrValue::Rat)
        }
        (ScalarLit::Fp { value, modulus }, ResolvedType::Fp(p)) if modulus == p => {
            Some(IrValue::Fp {
                value: BigInt::from(value.clone()),
                modulus: modulus.clone(),
            })
        }
        _ => None,
    }
}

fn collect_free_vars(
    expr: &TypedExpr,
    bound: &BTreeSet<String>,
    free: &mut BTreeMap<String, ResolvedType>,
    depth: usize,
) -> bool {
    if depth > 64 {
        return false;
    }
    if let TypedExprKind::Var(name) = &expr.kind {
        if !bound.contains(name.as_str()) {
            free.entry(name.clone()).or_insert_with(|| expr.ty.clone());
        }
        return true;
    }
    let mut ok = true;
    for_each_scoped_child(expr, &mut |child| {
        if !ok {
            return;
        }
        if child.newly_bound.is_empty() {
            if !collect_free_vars(child.expr, bound, free, depth + 1) {
                ok = false;
            }
        } else {
            let mut next_bound = bound.clone();
            for b in &child.newly_bound {
                next_bound.insert(b.clone());
            }
            if !collect_free_vars(child.expr, &next_bound, free, depth + 1) {
                ok = false;
            }
        }
    });
    ok
}

/// 変更対象変数・探索パラメータを一切含まず、かつ 1 つ以上の `Unobserved` スロットを含む場合に限り
/// `true` を返して未観測スロット名を収集する。
fn poly_expr_unobserved_only(
    poly: &PolyExpr,
    _depth: usize,
    out: &mut BTreeSet<String>,
) -> Option<bool> {
    let mut states = BTreeSet::new();
    let mut args = BTreeSet::new();
    let mut params = BTreeSet::new();
    poly.collect_vars(&mut states, &mut args, &mut params);
    if !states.is_empty() || !args.is_empty() || !params.is_empty() {
        return None;
    }
    let before = out.len();
    poly.collect_unobserved(out);
    Some(
        out.len() > before || {
            let mut check = BTreeSet::new();
            poly.collect_unobserved(&mut check);
            !check.is_empty()
        },
    )
}

fn collect_fixed_eval_bindings_inner(
    expr: &TypedExpr,
    env: &PolyLowerEnv<'_>,
    acc: &FormulaLowerAcc<'_>,
    allow_with_collector: bool,
) -> Option<BTreeMap<String, EvalVal>> {
    if !allow_with_collector && acc.collector.is_some() {
        return None;
    }
    if expr_touches_mutable_or_search(
        expr,
        &MutableScanCtx {
            ir: acc.ir,
            module_name: acc.module_name,
            using_schemas: &acc.snap.using_schemas,
            entity_params: acc.entity_params,
            search_vars: acc.search_vars,
            mutable_type_fields: acc.mutable_type_fields,
        },
    ) {
        return None;
    }
    let mut free = BTreeMap::new();
    if !collect_free_vars(expr, &BTreeSet::new(), &mut free, 0) {
        return None;
    }
    let mut extra_env = BTreeMap::new();
    for (vname, vty) in free {
        if let Some(ev) = acc.fixed_locals.get(&vname) {
            extra_env.insert(vname, ev.clone());
            continue;
        }
        // 内側の `let` / `forall` / `view` 仮引数束縛（`env.var_polys`）を外側 `acc.tup` より優先する。
        if let Some(poly) = env.var_polys.get(&vname) {
            if let Some(lit) = poly_expr_to_const_scalar(poly, 0) {
                let ir_val = scalar_lit_to_ir_value(&lit, &vty)?;
                extra_env.insert(vname, EvalVal::Known(ir_val));
                continue;
            }
            let mut raw_missing = BTreeSet::new();
            if poly_expr_unobserved_only(poly, 0, &mut raw_missing) == Some(true) {
                let missing_slots =
                    crate::shigure_bridge::raw_slots_to_keys(Some(acc.snap_id), &raw_missing);
                extra_env.insert(vname, EvalVal::Unknown { missing_slots });
                continue;
            }
            return None;
        }
        if acc.tup.contains_key(&vname) {
            continue;
        }
        return None;
    }
    Some(extra_env)
}

fn try_eval_fixed_constraint(
    expr: &TypedExpr,
    env: &PolyLowerEnv<'_>,
    acc: &mut FormulaLowerAcc<'_>,
    control: &Control,
) -> Option<Option<SolveLowerOutcome>> {
    try_eval_fixed_constraint_inner(expr, env, acc, control, false)
}

fn try_eval_fixed_constraint_inner(
    expr: &TypedExpr,
    env: &PolyLowerEnv<'_>,
    acc: &mut FormulaLowerAcc<'_>,
    control: &Control,
    allow_with_collector: bool,
) -> Option<Option<SolveLowerOutcome>> {
    let extra_env = collect_fixed_eval_bindings_inner(expr, env, acc, allow_with_collector)?;
    let res =
        match eval_fixed_when_with_env(acc.ir, acc.snap_id, expr, acc.tup, &extra_env, control) {
            WhenEvalResult::True => None,
            WhenEvalResult::False => {
                let one = match int_to_scalar(&BigInt::from(1), acc.domain) {
                    Ok(s) => s,
                    Err(e) => {
                        return Some(Some(poly_err_to_solve_outcome(
                            &e,
                            Some(acc.snap_id),
                            None,
                            acc.locs.clone(),
                        )));
                    }
                };
                acc.equalities.push(LoweredConstraint {
                    label: format!("{}_{}", acc.label_prefix, acc.equalities.len()),
                    poly: PolyExpr::constant(one),
                    strict: false,
                    locations: acc.locs.clone(),
                });
                None
            }
            WhenEvalResult::Missing { slots, .. } => {
                acc.missing_acc.extend(slots);
                None
            }
            WhenEvalResult::Interrupted(signal, detail) => {
                Some(SolveLowerOutcome::Interrupted { signal, detail })
            }
            WhenEvalResult::Undetermined {
                code,
                limit_info,
                detail,
            } => Some(SolveLowerOutcome::Undetermined {
                code,
                limit_info,
                detail,
                missing_slots: BTreeSet::new(),
                locations: acc.locs.clone(),
            }),
            WhenEvalResult::Invalid(msg) => Some(SolveLowerOutcome::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                limit_info: None,
                detail: msg,
                missing_slots: BTreeSet::new(),
                locations: acc.locs.clone(),
            }),
        };
    Some(res)
}

enum FixedValueEval {
    Known(IrValue),
    Missing {
        slots: BTreeSet<SlotKey>,
    },
    Undetermined {
        code: UndeterminedCode,
        limit_info: Option<ResourceLimitInfo>,
        detail: String,
    },
    Invalid(String),
    Interrupted(Signal, String),
}

fn eval_fixed_value_with_env(
    ir: &UnifiedIr,
    snap_id: &str,
    expr: &TypedExpr,
    tup: &BTreeMap<String, String>,
    extra_env: &BTreeMap<String, EvalVal>,
    control: &Control,
) -> FixedValueEval {
    let ctx = EvalCtx {
        ir,
        snapshot_id: snap_id,
        overlay: None,
        post_overlay: None,
        control: Some(control),
        excluded_subjects: None,
    };
    let mut env = BTreeMap::new();
    for (pname, sid) in tup {
        env.insert(
            pname.clone(),
            EvalVal::Known(IrValue::SubjectRef {
                snapshot: snap_id.to_owned(),
                subject: sid.clone(),
            }),
        );
    }
    for (k, v) in extra_env {
        env.insert(k.clone(), v.clone());
    }
    let mut trace = EvalTrace::default();
    match eval_expr(&ctx, expr, &env, &mut trace, 0) {
        Ok(EvalVal::Known(v)) => FixedValueEval::Known(v),
        Ok(EvalVal::Unknown { missing_slots }) => FixedValueEval::Missing {
            slots: missing_slots,
        },
        Err(EvalError::Interrupted { signal, detail }) => {
            FixedValueEval::Interrupted(signal, detail)
        }
        Err(EvalError::Undetermined {
            code,
            limit_info,
            detail,
            missing_slots,
            ..
        }) => {
            if code == UndeterminedCode::UnobservedDependency && !missing_slots.is_empty() {
                FixedValueEval::Missing {
                    slots: missing_slots,
                }
            } else {
                FixedValueEval::Undetermined {
                    code,
                    limit_info,
                    detail,
                }
            }
        }
        Err(e) => FixedValueEval::Invalid(e.to_string()),
    }
}

fn bind_pattern_values<'a>(
    env: &PolyLowerEnv<'a>,
    acc: &mut FormulaLowerAcc<'_>,
    binds: &BTreeMap<String, EvalVal>,
) -> (PolyLowerEnv<'a>, BTreeMap<String, EvalVal>) {
    let mut sub_env = env.clone();
    let saved_locals = acc.fixed_locals.clone();
    for (name, ev) in binds {
        acc.fixed_locals.insert(name.clone(), ev.clone());
        if let EvalVal::Known(val) = ev {
            let inferred_ty = match val {
                IrValue::Int(_) => Some(ResolvedType::Z),
                IrValue::Rat(_) => Some(ResolvedType::Q),
                IrValue::Fp { modulus, .. } => Some(ResolvedType::Fp(modulus.clone())),
                _ => None,
            };
            if let Some(ty) = inferred_ty
                && let Some(lit) = scalar_from_typed_ir_value(val, &ty, acc.domain)
            {
                sub_env
                    .var_polys
                    .insert(name.clone(), PolyExpr::constant(lit));
            }
        }
    }
    (sub_env, saved_locals)
}

fn try_negate_formula_expr(expr: &TypedExpr) -> Option<TypedExpr> {
    let wrap = |kind: TypedExprKind| TypedExpr {
        kind,
        ty: ResolvedType::Bool,
    };
    match &expr.kind {
        TypedExprKind::Bool(b) => Some(wrap(TypedExprKind::Bool(!b))),
        TypedExprKind::Unary {
            op: UnaryOp::Not,
            expr: inner,
        } => Some((**inner).clone()),
        TypedExprKind::Binary { op, lhs, rhs } => {
            let flipped = match op {
                BinaryOp::Eq => BinaryOp::NotEq,
                BinaryOp::NotEq => BinaryOp::Eq,
                BinaryOp::Lt => BinaryOp::GtEq,
                BinaryOp::LtEq => BinaryOp::Gt,
                BinaryOp::Gt => BinaryOp::LtEq,
                BinaryOp::GtEq => BinaryOp::Lt,
                BinaryOp::Or => {
                    let nl = try_negate_formula_expr(lhs)?;
                    let nr = try_negate_formula_expr(rhs)?;
                    return Some(wrap(TypedExprKind::Binary {
                        op: BinaryOp::And,
                        lhs: Box::new(nl),
                        rhs: Box::new(nr),
                    }));
                }
                _ => return None,
            };
            Some(wrap(TypedExprKind::Binary {
                op: flipped,
                lhs: lhs.clone(),
                rhs: rhs.clone(),
            }))
        }
        _ => None,
    }
}

fn specialize_fixed_value_expr(
    expr: &TypedExpr,
    env: &PolyLowerEnv<'_>,
    acc: &mut FormulaLowerAcc<'_>,
    control: &Control,
    depth: usize,
) -> Result<TypedExpr, SolveLowerOutcome> {
    if depth > 64 {
        return Err(SolveLowerOutcome::Undetermined {
            code: UndeterminedCode::ResourceLimitExceeded,
            limit_info: Some(ResourceLimitInfo::new(
                "constraint_lowering_depth",
                64,
                depth as u64,
            )),
            detail: "fixed-condition value specialization depth exceeded (max 64)".to_owned(),
            missing_slots: BTreeSet::new(),
            locations: acc.locs.clone(),
        });
    }
    if let Err(sig) = control.checkpoint(Checkpoint::Expression) {
        return Err(SolveLowerOutcome::Interrupted {
            signal: sig,
            detail: "fixed-condition value specialization cancelled".to_owned(),
        });
    }
    let wrap = |kind: TypedExprKind| TypedExpr {
        kind,
        ty: expr.ty.clone(),
    };
    match &expr.kind {
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            if let Some(extra_env) = collect_fixed_eval_bindings_inner(cond, env, acc, true) {
                match eval_fixed_when_with_env(
                    acc.ir,
                    acc.snap_id,
                    cond,
                    acc.tup,
                    &extra_env,
                    control,
                ) {
                    WhenEvalResult::True => {
                        return specialize_fixed_value_expr(
                            then_branch,
                            env,
                            acc,
                            control,
                            depth + 1,
                        );
                    }
                    WhenEvalResult::False => {
                        return specialize_fixed_value_expr(
                            else_branch,
                            env,
                            acc,
                            control,
                            depth + 1,
                        );
                    }
                    WhenEvalResult::Missing { slots, locs } => {
                        acc.missing_acc.extend(slots.clone());
                        return Err(SolveLowerOutcome::Undetermined {
                            code: UndeterminedCode::UnobservedDependency,
                            limit_info: None,
                            detail: "fixed `if` condition depends on unobserved slot(s)".to_owned(),
                            missing_slots: slots,
                            locations: locs,
                        });
                    }
                    WhenEvalResult::Interrupted(signal, detail) => {
                        return Err(SolveLowerOutcome::Interrupted { signal, detail });
                    }
                    WhenEvalResult::Undetermined {
                        code,
                        limit_info,
                        detail,
                    } => {
                        return Err(SolveLowerOutcome::Undetermined {
                            code,
                            limit_info,
                            detail,
                            missing_slots: BTreeSet::new(),
                            locations: acc.locs.clone(),
                        });
                    }
                    WhenEvalResult::Invalid(msg) => {
                        return Err(SolveLowerOutcome::Undetermined {
                            code: UndeterminedCode::ApplicabilityConditionNotMet,
                            limit_info: None,
                            detail: msg,
                            missing_slots: BTreeSet::new(),
                            locations: acc.locs.clone(),
                        });
                    }
                }
            }
            Ok(expr.clone())
        }
        TypedExprKind::Match { scrutinee, arms } => {
            if let Some(extra_env) = collect_fixed_eval_bindings_inner(scrutinee, env, acc, true) {
                match eval_fixed_value_with_env(
                    acc.ir,
                    acc.snap_id,
                    scrutinee,
                    acc.tup,
                    &extra_env,
                    control,
                ) {
                    FixedValueEval::Known(val) => {
                        for arm in arms {
                            let mut binds = BTreeMap::new();
                            if match_pattern(&arm.pattern, &val, &mut binds) {
                                let (sub_env, saved_locals) = bind_pattern_values(env, acc, &binds);
                                let res = specialize_fixed_value_expr(
                                    &arm.body,
                                    &sub_env,
                                    acc,
                                    control,
                                    depth + 1,
                                );
                                acc.fixed_locals = saved_locals;
                                return res;
                            }
                        }
                        return Err(SolveLowerOutcome::Undetermined {
                            code: UndeterminedCode::ApplicabilityConditionNotMet,
                            limit_info: None,
                            detail: "non-exhaustive `match` on fixed scrutinee in value expression"
                                .to_owned(),
                            missing_slots: BTreeSet::new(),
                            locations: acc.locs.clone(),
                        });
                    }
                    FixedValueEval::Missing { slots } => {
                        acc.missing_acc.extend(slots.clone());
                        return Err(SolveLowerOutcome::Undetermined {
                            code: UndeterminedCode::UnobservedDependency,
                            limit_info: None,
                            detail: "fixed `match` scrutinee depends on unobserved slot(s)"
                                .to_owned(),
                            missing_slots: slots,
                            locations: acc.locs.clone(),
                        });
                    }
                    FixedValueEval::Interrupted(signal, detail) => {
                        return Err(SolveLowerOutcome::Interrupted { signal, detail });
                    }
                    FixedValueEval::Undetermined {
                        code,
                        limit_info,
                        detail,
                    } => {
                        return Err(SolveLowerOutcome::Undetermined {
                            code,
                            limit_info,
                            detail,
                            missing_slots: BTreeSet::new(),
                            locations: acc.locs.clone(),
                        });
                    }
                    FixedValueEval::Invalid(msg) => {
                        return Err(SolveLowerOutcome::Undetermined {
                            code: UndeterminedCode::ApplicabilityConditionNotMet,
                            limit_info: None,
                            detail: msg,
                            missing_slots: BTreeSet::new(),
                            locations: acc.locs.clone(),
                        });
                    }
                }
            }
            Ok(expr.clone())
        }
        TypedExprKind::Var(name) => {
            if let Some(EvalVal::Known(val)) = acc.fixed_locals.get(name)
                && let Some(lit) = crate::solve::coalgebra_specialize::ir_value_to_typed_expr(
                    acc.ir, val, &expr.ty,
                )
            {
                return Ok(lit);
            }
            Ok(expr.clone())
        }
        TypedExprKind::Binary { op, lhs, rhs } => {
            let sl = specialize_fixed_value_expr(lhs, env, acc, control, depth + 1)?;
            let sr = specialize_fixed_value_expr(rhs, env, acc, control, depth + 1)?;
            Ok(wrap(TypedExprKind::Binary {
                op: *op,
                lhs: Box::new(sl),
                rhs: Box::new(sr),
            }))
        }
        TypedExprKind::Unary { op, expr: inner } => {
            let si = specialize_fixed_value_expr(inner, env, acc, control, depth + 1)?;
            Ok(wrap(TypedExprKind::Unary {
                op: *op,
                expr: Box::new(si),
            }))
        }
        TypedExprKind::Pow { base, exp } => {
            let sb = specialize_fixed_value_expr(base, env, acc, control, depth + 1)?;
            Ok(wrap(TypedExprKind::Pow {
                base: Box::new(sb),
                exp: *exp,
            }))
        }
        TypedExprKind::Let { name, value, body } => {
            let sv = specialize_fixed_value_expr(value, env, acc, control, depth + 1)?;
            let saved = acc.fixed_locals.clone();
            if let Some(extra_env) = collect_fixed_eval_bindings_inner(&sv, env, acc, true) {
                match eval_fixed_value_with_env(
                    acc.ir,
                    acc.snap_id,
                    &sv,
                    acc.tup,
                    &extra_env,
                    control,
                ) {
                    FixedValueEval::Known(v) => {
                        let can_inline =
                            crate::solve::coalgebra_specialize::ir_value_to_typed_expr(
                                acc.ir, &v, &sv.ty,
                            )
                            .is_some();
                        acc.fixed_locals.insert(name.clone(), EvalVal::Known(v));
                        let sb = specialize_fixed_value_expr(body, env, acc, control, depth + 1);
                        acc.fixed_locals = saved;
                        let sb = sb?;
                        if can_inline {
                            return Ok(sb);
                        }
                        return Ok(wrap(TypedExprKind::Let {
                            name: name.clone(),
                            value: Box::new(sv),
                            body: Box::new(sb),
                        }));
                    }
                    FixedValueEval::Missing { slots } => {
                        acc.fixed_locals.insert(
                            name.clone(),
                            EvalVal::Unknown {
                                missing_slots: slots,
                            },
                        );
                        let sb = specialize_fixed_value_expr(body, env, acc, control, depth + 1);
                        acc.fixed_locals = saved;
                        let sb = sb?;
                        return Ok(wrap(TypedExprKind::Let {
                            name: name.clone(),
                            value: Box::new(sv),
                            body: Box::new(sb),
                        }));
                    }
                    FixedValueEval::Interrupted(signal, detail) => {
                        acc.fixed_locals = saved;
                        return Err(SolveLowerOutcome::Interrupted { signal, detail });
                    }
                    FixedValueEval::Undetermined {
                        code,
                        limit_info,
                        detail,
                    } => {
                        acc.fixed_locals = saved;
                        return Err(SolveLowerOutcome::Undetermined {
                            code,
                            limit_info,
                            detail,
                            missing_slots: BTreeSet::new(),
                            locations: acc.locs.clone(),
                        });
                    }
                    FixedValueEval::Invalid(msg) => {
                        acc.fixed_locals = saved;
                        return Err(SolveLowerOutcome::Undetermined {
                            code: UndeterminedCode::ApplicabilityConditionNotMet,
                            limit_info: None,
                            detail: msg,
                            missing_slots: BTreeSet::new(),
                            locations: acc.locs.clone(),
                        });
                    }
                }
            }
            // 非固定 let 束縛が外側の同名 fixed_locals をシャドーするため、body 走査中は明示的に除去して復元する
            acc.fixed_locals.remove(name);
            let sb = specialize_fixed_value_expr(body, env, acc, control, depth + 1);
            acc.fixed_locals = saved;
            let sb = sb?;
            Ok(wrap(TypedExprKind::Let {
                name: name.clone(),
                value: Box::new(sv),
                body: Box::new(sb),
            }))
        }
        TypedExprKind::ViewCall { view_qname, args } => {
            let mut sargs = Vec::with_capacity(args.len());
            for a in args {
                sargs.push(specialize_fixed_value_expr(
                    a,
                    env,
                    acc,
                    control,
                    depth + 1,
                )?);
            }
            Ok(wrap(TypedExprKind::ViewCall {
                view_qname: view_qname.clone(),
                args: sargs,
            }))
        }
        _ => Ok(expr.clone()),
    }
}

pub(crate) fn eval_fixed_when(
    ir: &UnifiedIr,
    snap_id: &str,
    _module_name: &str,
    _snap: &IrSnapshot,
    wexpr: &TypedExpr,
    tup: &BTreeMap<String, String>,
    control: &Control,
) -> WhenEvalResult {
    eval_fixed_when_with_env(ir, snap_id, wexpr, tup, &BTreeMap::new(), control)
}

fn eval_fixed_when_with_env(
    ir: &UnifiedIr,
    snap_id: &str,
    wexpr: &TypedExpr,
    tup: &BTreeMap<String, String>,
    extra_env: &BTreeMap<String, EvalVal>,
    control: &Control,
) -> WhenEvalResult {
    let ctx = EvalCtx {
        ir,
        snapshot_id: snap_id,
        overlay: None,
        post_overlay: None,
        control: Some(control),
        excluded_subjects: None,
    };
    let mut env = BTreeMap::new();
    for (pname, sid) in tup {
        env.insert(
            pname.clone(),
            EvalVal::Known(IrValue::SubjectRef {
                snapshot: snap_id.to_owned(),
                subject: sid.clone(),
            }),
        );
    }
    for (k, v) in extra_env {
        env.insert(k.clone(), v.clone());
    }
    let mut trace = EvalTrace::default();
    match eval_expr(&ctx, wexpr, &env, &mut trace, 0) {
        Ok(EvalVal::Known(IrValue::Bool(true))) => WhenEvalResult::True,
        Ok(EvalVal::Known(IrValue::Bool(false))) => WhenEvalResult::False,
        Ok(EvalVal::Unknown { missing_slots }) => WhenEvalResult::Missing {
            slots: missing_slots,
            locs: trace.to_locations(),
        },
        Ok(_) => WhenEvalResult::Invalid("`when` guard must evaluate to Bool".to_owned()),
        Err(EvalError::Interrupted { signal, detail }) => {
            WhenEvalResult::Interrupted(signal, detail)
        }
        Err(EvalError::Undetermined {
            code,
            limit_info,
            detail,
            missing_slots,
            ..
        }) => {
            if code == UndeterminedCode::UnobservedDependency && !missing_slots.is_empty() {
                WhenEvalResult::Missing {
                    slots: missing_slots,
                    locs: trace.to_locations(),
                }
            } else {
                WhenEvalResult::Undetermined {
                    code,
                    limit_info,
                    detail,
                }
            }
        }
        Err(e) => WhenEvalResult::Invalid(e.to_string()),
    }
}

fn push_raw_missing_slots<'a>(
    snap_id: &str,
    raw: impl IntoIterator<Item = &'a String>,
    out: &mut BTreeSet<SlotKey>,
) {
    out.extend(crate::shigure_bridge::raw_slots_to_keys(Some(snap_id), raw));
}

pub(crate) fn collect_poly_missing(snap_id: &str, poly: &PolyExpr, out: &mut BTreeSet<SlotKey>) {
    let mut raw = BTreeSet::new();
    poly.collect_unobserved(&mut raw);
    push_raw_missing_slots(snap_id, &raw, out);
}

pub(crate) fn poly_err_to_solve_outcome(
    e: &PolyLowerError,
    snap_id: Option<&str>,
    detail: Option<String>,
    locations: Vec<SourceLocation>,
) -> SolveLowerOutcome {
    if let PolyLowerError::Cancelled { signal, detail } = e {
        return SolveLowerOutcome::Interrupted {
            signal: *signal,
            detail: detail.clone(),
        };
    }
    let limit_info = match e {
        PolyLowerError::ResourceLimitExceeded { info, .. } => Some(info.clone()),
        _ => None,
    };
    let mut missing_slots = BTreeSet::new();
    if let (PolyLowerError::Unobserved(raw), Some(sid)) = (e, snap_id) {
        push_raw_missing_slots(sid, raw, &mut missing_slots);
    }
    SolveLowerOutcome::Undetermined {
        code: map_poly_lower_code(e),
        limit_info,
        detail: detail.unwrap_or_else(|| e.message()),
        missing_slots,
        locations,
    }
}

pub(crate) fn map_poly_lower_code(e: &PolyLowerError) -> UndeterminedCode {
    match e {
        PolyLowerError::UnsupportedCoeffDomain(_) => UndeterminedCode::UnsupportedCoeffRing,
        PolyLowerError::Unobserved(_) => UndeterminedCode::UnobservedDependency,
        PolyLowerError::ResourceLimitExceeded { .. } => UndeterminedCode::ResourceLimitExceeded,
        PolyLowerError::NonPolynomial(_)
        | PolyLowerError::EqualityExpected(_)
        | PolyLowerError::Nonlinear(_)
        | PolyLowerError::Cancelled { .. } => UndeterminedCode::ApplicabilityConditionNotMet,
    }
}

/// `solve` / `--optimize` / `--future-req` 共通の `when` ガード絞り込み・式低下・固定ビュー差分低下器。
pub(crate) struct ChangeConstraintLowerer<'a> {
    pub(crate) ir: &'a UnifiedIr,
    pub(crate) snap_id: &'a str,
    pub(crate) snap: &'a IrSnapshot,
    pub(crate) domain: &'a CoeffDomain,
    pub(crate) control: &'a Control,
    pub(crate) search_vars: &'a [String],
    pub(crate) mutable_type_fields: &'a BTreeSet<(String, String)>,
    pub(crate) allow_inequalities: bool,
}

#[derive(Clone, Copy)]
pub(crate) struct WhenFilterPolicy {
    pub(crate) check_mutable_guard: bool,
    pub(crate) fail_on_missing: bool,
    pub(crate) require_non_empty: bool,
}

pub(crate) struct WhenFilterSpec<'a> {
    pub(crate) owner_kind_and_name: &'a str,
    pub(crate) module_name: &'a str,
    pub(crate) entity_params: &'a [(String, ResolvedType)],
    pub(crate) when_expr: Option<&'a TypedExpr>,
    pub(crate) policy: WhenFilterPolicy,
}

pub(crate) struct FixedViewLowerCall<'a> {
    pub(crate) view: &'a IrView,
    pub(crate) view_tuples: &'a [BTreeMap<String, String>],
    pub(crate) arg_vars: &'a BTreeMap<String, PolyExpr>,
    pub(crate) post_overrides: &'a BTreeMap<(String, String), PolyExpr>,
}

pub(crate) struct FormulaTupleLowerCall<'a> {
    pub(crate) module_name: &'a str,
    pub(crate) entity_params: &'a [(String, ResolvedType)],
    pub(crate) expr: &'a TypedExpr,
    pub(crate) locs: Vec<SourceLocation>,
    pub(crate) label_prefix: &'a str,
    pub(crate) tup: &'a BTreeMap<String, String>,
    pub(crate) arg_vars: &'a BTreeMap<String, PolyExpr>,
    pub(crate) post_overrides: &'a BTreeMap<(String, String), PolyExpr>,
    pub(crate) separate_pre_post: bool,
}

impl<'a> ChangeConstraintLowerer<'a> {
    pub(crate) fn filter_when_tuples(
        &self,
        spec: WhenFilterSpec<'_>,
        raw_tuples: Vec<BTreeMap<String, String>>,
        missing_out: &mut BTreeSet<SlotKey>,
    ) -> Result<Vec<BTreeMap<String, String>>, SolveLowerOutcome> {
        let WhenFilterSpec {
            owner_kind_and_name,
            module_name,
            entity_params,
            when_expr,
            policy,
        } = spec;
        let Some(wexpr) = when_expr else {
            return Ok(raw_tuples);
        };
        if policy.check_mutable_guard
            && expr_touches_mutable_or_search(
                wexpr,
                &MutableScanCtx {
                    ir: self.ir,
                    module_name,
                    using_schemas: &self.snap.using_schemas,
                    entity_params,
                    search_vars: self.search_vars,
                    mutable_type_fields: self.mutable_type_fields,
                },
            )
        {
            return Err(SolveLowerOutcome::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                limit_info: None,
                detail: format!(
                    "{owner_kind_and_name} `when` guard references mutable or search variable (`law.md §2.5.3`)"
                ),
                missing_slots: BTreeSet::new(),
                locations: Vec::new(),
            });
        }
        let mut kept = Vec::new();
        let mut w_missing = BTreeSet::new();
        let mut w_locs = Vec::new();
        for tup in raw_tuples {
            match eval_fixed_when(
                self.ir,
                self.snap_id,
                module_name,
                self.snap,
                wexpr,
                &tup,
                self.control,
            ) {
                WhenEvalResult::True => kept.push(tup),
                WhenEvalResult::False => {}
                WhenEvalResult::Missing { slots, locs } => {
                    w_missing.extend(slots);
                    w_locs.extend(locs);
                }
                WhenEvalResult::Undetermined {
                    code,
                    limit_info,
                    detail,
                } => {
                    return Err(SolveLowerOutcome::Undetermined {
                        code,
                        limit_info,
                        detail,
                        missing_slots: BTreeSet::new(),
                        locations: Vec::new(),
                    });
                }
                WhenEvalResult::Invalid(msg) => {
                    return Err(SolveLowerOutcome::Undetermined {
                        code: UndeterminedCode::ApplicabilityConditionNotMet,
                        limit_info: None,
                        detail: msg,
                        missing_slots: BTreeSet::new(),
                        locations: Vec::new(),
                    });
                }
                WhenEvalResult::Interrupted(signal, detail) => {
                    return Err(SolveLowerOutcome::Interrupted { signal, detail });
                }
            }
        }
        if policy.fail_on_missing && !w_missing.is_empty() {
            return Err(SolveLowerOutcome::Undetermined {
                code: UndeterminedCode::UnobservedDependency,
                limit_info: None,
                detail: format!("{owner_kind_and_name} `when` guard depends on missing slot(s)"),
                missing_slots: w_missing,
                locations: w_locs,
            });
        }
        if policy.require_non_empty && kept.is_empty() {
            if !w_missing.is_empty() {
                return Err(SolveLowerOutcome::Undetermined {
                    code: UndeterminedCode::UnobservedDependency,
                    limit_info: None,
                    detail: format!(
                        "{owner_kind_and_name} `when` guard depends on missing slot(s)"
                    ),
                    missing_slots: w_missing,
                    locations: w_locs,
                });
            }
            return Err(SolveLowerOutcome::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                limit_info: None,
                detail: format!("{owner_kind_and_name} `when` guard false on all subjects"),
                missing_slots: BTreeSet::new(),
                locations: Vec::new(),
            });
        }
        missing_out.extend(w_missing);
        Ok(kept)
    }

    pub(crate) fn lower_formula(
        &self,
        call: FormulaTupleLowerCall<'_>,
        mut collector: Option<&mut SymbolicSlotCollector>,
        equalities: &mut Vec<LoweredConstraint>,
        inequalities_le_zero: &mut Vec<LoweredConstraint>,
        invertibles: Option<&mut Vec<LoweredConstraint>>,
        missing_acc: &mut BTreeSet<SlotKey>,
    ) -> Option<SolveLowerOutcome> {
        let env = build_tuple_poly_env_with_collector(
            TupleEnvArgs {
                ir: self.ir,
                snap_id: self.snap_id,
                snap: self.snap,
                domain: self.domain,
                tup: call.tup,
                arg_vars: call.arg_vars,
                post_overrides: call.post_overrides,
                separate_pre_post: call.separate_pre_post,
            },
            collector.as_deref_mut(),
        );
        let mut acc = FormulaLowerAcc {
            ir: self.ir,
            snap_id: self.snap_id,
            snap: self.snap,
            module_name: call.module_name,
            domain: self.domain,
            label_prefix: call.label_prefix,
            locs: call.locs,
            entity_params: call.entity_params,
            search_vars: self.search_vars,
            mutable_type_fields: self.mutable_type_fields,
            tup: call.tup,
            post_overrides: call.post_overrides,
            separate_pre_post: call.separate_pre_post,
            allow_inequalities: self.allow_inequalities,
            collector,
            equalities,
            inequalities_le_zero,
            invertibles,
            fixed_locals: BTreeMap::new(),
            missing_acc,
        };
        lower_constraint_formula(call.expr, &env, &mut acc, self.control, 0)
    }

    pub(crate) fn specialize_value_expr(
        &self,
        module_name: &str,
        entity_params: &[(String, ResolvedType)],
        expr: &TypedExpr,
        tup: &BTreeMap<String, String>,
        env: &PolyLowerEnv<'_>,
        missing_acc: &mut BTreeSet<SlotKey>,
    ) -> Result<TypedExpr, SolveLowerOutcome> {
        let empty_post = BTreeMap::new();
        let mut dummy_eq = Vec::new();
        let mut dummy_ineq = Vec::new();
        let mut acc = FormulaLowerAcc {
            ir: self.ir,
            snap_id: self.snap_id,
            snap: self.snap,
            module_name,
            domain: self.domain,
            label_prefix: "val",
            locs: Vec::new(),
            entity_params,
            search_vars: self.search_vars,
            mutable_type_fields: self.mutable_type_fields,
            tup,
            post_overrides: &empty_post,
            separate_pre_post: false,
            allow_inequalities: self.allow_inequalities,
            collector: None,
            equalities: &mut dummy_eq,
            inequalities_le_zero: &mut dummy_ineq,
            invertibles: None,
            fixed_locals: BTreeMap::new(),
            missing_acc,
        };
        specialize_fixed_value_expr(expr, env, &mut acc, self.control, 0)
    }

    pub(crate) fn lower_fixed_view_diffs(
        &self,
        call: FixedViewLowerCall<'_>,
        mut collector: Option<&mut SymbolicSlotCollector>,
        out_eqs: &mut Vec<LoweredConstraint>,
        missing_acc: &mut BTreeSet<SlotKey>,
    ) -> Result<(), SolveLowerOutcome> {
        let FixedViewLowerCall {
            view: vw,
            view_tuples,
            arg_vars,
            post_overrides,
        } = call;
        let empty_post = BTreeMap::new();
        for (ti, tup) in view_tuples.iter().enumerate() {
            let pre_env = build_tuple_poly_env_with_collector(
                TupleEnvArgs {
                    ir: self.ir,
                    snap_id: self.snap_id,
                    snap: self.snap,
                    domain: self.domain,
                    tup,
                    arg_vars,
                    post_overrides: &empty_post,
                    separate_pre_post: false,
                },
                collector.as_deref_mut(),
            );
            let post_env = build_tuple_poly_env_with_collector(
                TupleEnvArgs {
                    ir: self.ir,
                    snap_id: self.snap_id,
                    snap: self.snap,
                    domain: self.domain,
                    tup,
                    arg_vars,
                    post_overrides,
                    separate_pre_post: false,
                },
                collector.as_deref_mut(),
            );
            let spec_body = self.specialize_value_expr(
                &vw.module,
                &vw.params,
                &vw.body,
                tup,
                &pre_env,
                missing_acc,
            )?;
            let p_post = expr_to_poly(&spec_body, &post_env, 0).map_err(|e| {
                poly_err_to_solve_outcome(
                    &e,
                    Some(self.snap_id),
                    Some(format!("fixed view `{}`: {}", vw.qname, e.message())),
                    Vec::new(),
                )
            })?;
            let p_pre = expr_to_poly(&spec_body, &pre_env, 0).map_err(|e| {
                poly_err_to_solve_outcome(
                    &e,
                    Some(self.snap_id),
                    Some(format!("fixed view `{}`: {}", vw.qname, e.message())),
                    Vec::new(),
                )
            })?;
            let diff = PolyExpr::diff(p_post, p_pre);
            collect_poly_missing(self.snap_id, &diff, missing_acc);
            out_eqs.push(LoweredConstraint {
                label: format!("fix_view_{}_t{ti}", vw.qname),
                poly: diff,
                strict: false,
                locations: Vec::new(),
            });
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::shigure_bridge::CompileCtx;
    use crate::{SolveRequest, compile_and_run_solve};
    use archsig_common::control::Control;
    use archsig_ir::{SourceFreshness, Verdict};
    use archsig_lang::check::check_bundle;
    use archsig_lang::parser::{
        archmap::parse_archmap_file, law::parse_law_file, schema::parse_schema_file,
        workspace::parse_workspace_file,
    };
    use archsig_lang::span::SourceFile;

    #[test]
    fn chained_field_access_when_guard_and_unknown_view_fail_closed() {
        let ws = "workspace T {\n  root \".\";\n  schemas [\"a.atoms\"];\n  laws [\"a.law\"];\n  maps [\"a.archmap\"];\n}\n"
            .to_owned();
        let sch = r#"
schema S version 1 {
  entity Parent "pa" { active: Bool "active"; }
  entity Child "ch" { parent: Ref<Parent> "parent"; k: Q "k"; }
}
"#
        .to_owned();
        let law = r#"
law L using S {
  invariant required req(c: Child) when c.parent.active { c.k == 10 }
  change chg(p: Parent, a: Bool) {
    allow p.active = a;
    goal p.active' == true;
  }
}
"#
        .to_owned();
        let map = r#"
archmap M using S {
  origin o0 observed via runtime_observation @ "s.rs:1";
  snapshot s1 by o0 {
    subject p1: Parent { active = false; }
    subject ch1: Child { parent = @s1/p1; k = 99; }
  }
}
"#
        .to_owned();
        let f0 = SourceFile::new(0, "archsig.workspace".to_owned(), ws);
        let f1 = SourceFile::new(1, "a.atoms".to_owned(), sch);
        let f2 = SourceFile::new(2, "a.law".to_owned(), law);
        let f3 = SourceFile::new(3, "a.archmap".to_owned(), map);
        let checked = check_bundle(
            vec![f0.clone(), f1.clone(), f2.clone(), f3.clone()],
            &parse_workspace_file(&f0).unwrap(),
            &[parse_schema_file(&f1).unwrap()],
            &[parse_law_file(&f2).unwrap()],
            &[parse_archmap_file(&f3).unwrap()],
            None,
        )
        .unwrap();
        let ir = archsig_ir::lower_bundle(&checked, None).unwrap();
        let inv = &ir.constraint_system.invariants["L.req"];
        let when_expr = inv.when_expr.as_ref().expect("when_expr");
        let mutable_type_fields = BTreeSet::from([("S.Parent".to_owned(), "active".to_owned())]);
        let ctx = MutableScanCtx {
            ir: &ir,
            module_name: "L",
            using_schemas: &["S".to_owned()],
            entity_params: &inv.entity_params,
            search_vars: &[],
            mutable_type_fields: &mutable_type_fields,
        };
        assert!(
            expr_touches_mutable_or_search(when_expr, &ctx),
            "chained `c.parent.active` in `when` guard must be detected as mutable"
        );

        let unknown_view = TypedExpr {
            ty: ResolvedType::Bool,
            kind: TypedExprKind::ViewCall {
                view_qname: "L.nonexistent_view".to_owned(),
                args: Vec::new(),
            },
        };
        assert!(
            expr_touches_mutable_or_search(&unknown_view, &ctx),
            "unknown ViewCall must fail closed"
        );

        let cctx = CompileCtx {
            ir: &ir,
            state_dir: None,
            control: &Control::unlimited(),
            no_cache: true,
            no_fsync: false,
            source_freshness: SourceFreshness::Fresh,
        };
        let (env, _) = compile_and_run_solve(
            &cctx,
            &SolveRequest {
                change: "L.chg".to_owned(),
                snapshot: Some("s1".to_owned()),
                targets: vec!["L.req".to_owned()],
                ..SolveRequest::default()
            },
        )
        .unwrap();
        assert_ne!(
            env.verdict,
            Verdict::Established,
            "mutable chained `when` guard must not vacate `req(ch1)` with k=99 as Established: {env:?}"
        );

        let shadowed_match = TypedExpr {
            ty: ResolvedType::Bool,
            kind: TypedExprKind::Match {
                scrutinee: Box::new(TypedExpr {
                    ty: ResolvedType::Bool,
                    kind: TypedExprKind::Bool(true),
                }),
                arms: vec![archsig_ir::TypedMatchArm {
                    pattern: archsig_ir::TypedPattern {
                        ty: ResolvedType::Bool,
                        kind: archsig_ir::TypedPatternKind::Var("p".to_owned()),
                    },
                    body: TypedExpr {
                        ty: ResolvedType::Bool,
                        kind: TypedExprKind::Var("p".to_owned()),
                    },
                }],
            },
        };
        let search_vars = vec!["p".to_owned()];
        let empty_mut = BTreeSet::new();
        let mctx = MutableScanCtx {
            ir: &ir,
            module_name: "L",
            using_schemas: &["S".to_owned()],
            entity_params: &[],
            search_vars: &search_vars,
            mutable_type_fields: &empty_mut,
        };
        assert!(
            !expr_touches_mutable_or_search(&shadowed_match, &mctx),
            "Match pattern binder `p` must shadow outer search_var `p`"
        );
    }

    #[test]
    fn issue7069_p1_hundred_flat_and_conjuncts_decide_established_and_refuted() {
        let mut fields_decl = String::new();
        let mut assigns = String::new();
        let mut inv_conjuncts = Vec::new();
        let mut goal_conjuncts = Vec::new();
        for i in 0..100 {
            fields_decl.push_str(&format!("    x{i}: Z \"x{i}\";\n"));
            assigns.push_str(&format!("      x{i} = {i};\n"));
            inv_conjuncts.push(format!("e.x{i} == {i}"));
            if i == 0 {
                goal_conjuncts.push("e.x0' == 0".to_owned());
            } else {
                goal_conjuncts.push(format!("e.x{i} == {i}"));
            }
        }
        let schema = format!("schema S version 1 {{\n  entity E \"e\" {{\n{fields_decl}  }}\n}}\n");
        let law = format!(
            "law L using S {{\n  invariant required all_eq(e: E) {{\n    {}\n  }}\n  change adj_ok(e: E, k: Z) {{\n    allow e.x0 = e.x0 + k;\n    goal {};\n  }}\n  change adj_unsat(e: E, k: Z) {{\n    allow e.x0 = e.x0 + 2 * k;\n    goal e.x0' == 1 and {};\n  }}\n}}\n",
            inv_conjuncts.join(" and "),
            goal_conjuncts.join(" and "),
            inv_conjuncts[1..].join(" and "),
        );
        let map = format!(
            "archmap M using S {{\n  origin o1 specification via human_adopted note \"spec\";\n  snapshot v1 by o1 {{\n    subject e1: E {{\n{assigns}    }}\n  }}\n}}\n"
        );
        let ws_src = "workspace T {\n  root \".\";\n  schemas [\"a.atoms\"];\n  laws [\"a.law\"];\n  maps [\"a.archmap\"];\n}\n";
        let f_ws = archsig_lang::span::SourceFile::new(
            0,
            "archsig.workspace".to_owned(),
            ws_src.to_owned(),
        );
        let f_sc = archsig_lang::span::SourceFile::new(1, "a.atoms".to_owned(), schema);
        let f_lw = archsig_lang::span::SourceFile::new(2, "a.law".to_owned(), law);
        let f_mp = archsig_lang::span::SourceFile::new(3, "a.archmap".to_owned(), map);
        let p_ws = archsig_lang::parser::workspace::parse_workspace_file(&f_ws).unwrap();
        let p_sc = archsig_lang::parser::schema::parse_schema_file(&f_sc).unwrap();
        let p_lw = archsig_lang::parser::law::parse_law_file(&f_lw).unwrap();
        let p_mp = archsig_lang::parser::archmap::parse_archmap_file(&f_mp).unwrap();
        let checked = archsig_lang::check::check_bundle(
            vec![f_ws, f_sc, f_lw, f_mp],
            &p_ws,
            &[p_sc],
            &[p_lw],
            &[p_mp],
            None,
        )
        .expect("check IR with 100 flat `and` clauses");
        let ir = archsig_ir::lower_bundle(&checked, None).unwrap();
        let ctrl = Control::unlimited();
        let ctx = crate::shigure_bridge::CompileCtx {
            ir: &ir,
            state_dir: None,
            control: &ctrl,
            no_cache: true,
            no_fsync: true,
            source_freshness: archsig_ir::SourceFreshness::Unchecked,
        };
        let req_ok = crate::solve::SolveRequest {
            change: "L.adj_ok".to_owned(),
            snapshot: Some("v1".to_owned()),
            targets: Vec::new(),
            law_module: None,
            bindings: BTreeMap::new(),
            mode: crate::solve::SolveMode::Standard {
                diagnose: false,
                rational_relax: false,
                max_candidates: None,
            },
            ..crate::solve::SolveRequest::default()
        };
        let (env_ok, _) = crate::solve::compile_and_run_solve(&ctx, &req_ok).unwrap();
        assert_eq!(
            env_ok.verdict,
            archsig_ir::Verdict::Established,
            "100 flat `and` clauses in invariant+goal must decide Established: {env_ok:?}"
        );

        let req_unsat = crate::solve::SolveRequest {
            change: "L.adj_unsat".to_owned(),
            snapshot: Some("v1".to_owned()),
            targets: Vec::new(),
            law_module: None,
            bindings: BTreeMap::new(),
            mode: crate::solve::SolveMode::Standard {
                diagnose: false,
                rational_relax: false,
                max_candidates: None,
            },
            ..crate::solve::SolveRequest::default()
        };
        let (env_unsat, _) = crate::solve::compile_and_run_solve(&ctx, &req_unsat).unwrap();
        assert_eq!(
            env_unsat.verdict,
            archsig_ir::Verdict::Refuted,
            "100 flat `and` clauses with unsat parity must decide Refuted: {env_unsat:?}"
        );
    }
}
