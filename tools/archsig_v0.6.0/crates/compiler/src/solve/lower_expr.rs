//! `solve` 用 IR 式・ガード・制約式低下ヘルパー。

use crate::poly_lower::{
    PolyLowerEnv, PolyLowerError, build_view_sub_env, expr_to_poly, int_to_scalar,
    provenance_to_source_ref, scalar_from_typed_ir_value,
};
use crate::solve::lower::{LoweredConstraint, SolveLowerOutcome};
pub(crate) use crate::solve::lower_scan::{MutableScanCtx, expr_touches_mutable_or_search};
use archsig_common::control::{Checkpoint, Control, Signal};
use archsig_eval::{
    EvalCtx, EvalError, EvalTrace, EvalVal, SlotKey, enumerate_domain_values, eval_expr,
};
use archsig_ir::{
    BinaryOp, FieldState, IrSnapshot, IrValue, ProvenanceRef, ResourceLimitInfo, SourceLocation,
    TypedExpr, TypedExprKind, TypedQuantDomain, UndeterminedCode, UnifiedIr,
};
use archsig_lang::ast::expr::QuantKind;
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use num_bigint::BigInt;
use std::collections::{BTreeMap, BTreeSet};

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
    pub(crate) equalities: &'a mut Vec<LoweredConstraint>,
    pub(crate) inequalities_le_zero: &'a mut Vec<LoweredConstraint>,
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
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            limit_info: None,
            detail: "constraint lowering recursion limit exceeded".to_owned(),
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
                locations: acc.locs.clone(),
            });
            None
        }
        TypedExprKind::Binary {
            op: BinaryOp::And,
            lhs,
            rhs,
        } => {
            if let Some(stop) = lower_constraint_formula(lhs, env, acc, control, depth + 1) {
                return Some(stop);
            }
            lower_constraint_formula(rhs, env, acc, control, depth + 1)
        }
        TypedExprKind::Binary { op, lhs, rhs } => lower_binary_constraint(*op, lhs, rhs, env, acc),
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
        TypedExprKind::Let { name, value, body } => match expr_to_poly(value, env, 0) {
            Ok(vp) => {
                let mut sub = env.clone();
                sub.var_polys.insert(name.clone(), vp);
                lower_constraint_formula(body, &sub, acc, control, depth + 1)
            }
            Err(e) => Some(poly_err_to_solve_outcome(
                &e,
                Some(acc.snap_id),
                None,
                acc.locs.clone(),
            )),
        },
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
                Ok(sub) => lower_constraint_formula(&view.body, &sub, acc, control, depth + 1),
                Err(e) => Some(poly_err_to_solve_outcome(
                    &e,
                    Some(acc.snap_id),
                    None,
                    acc.locs.clone(),
                )),
            }
        }
        _ => {
            if !expr_touches_mutable_or_search(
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
                match eval_fixed_when(
                    acc.ir,
                    acc.snap_id,
                    acc.module_name,
                    acc.snap,
                    expr,
                    acc.tup,
                    control,
                ) {
                    WhenEvalResult::True => return None,
                    WhenEvalResult::False => {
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
                            locations: acc.locs.clone(),
                        });
                        return None;
                    }
                    WhenEvalResult::Missing { slots, .. } => {
                        acc.missing_acc.extend(slots);
                        return None;
                    }
                    WhenEvalResult::Interrupted(signal, detail) => {
                        return Some(SolveLowerOutcome::Interrupted { signal, detail });
                    }
                    WhenEvalResult::Undetermined {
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
                    WhenEvalResult::Invalid(msg) => {
                        return Some(SolveLowerOutcome::Undetermined {
                            code: UndeterminedCode::ApplicabilityConditionNotMet,
                            limit_info: None,
                            detail: msg,
                            missing_slots: BTreeSet::new(),
                            locations: acc.locs.clone(),
                        });
                    }
                }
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
) -> Option<SolveLowerOutcome> {
    match op {
        BinaryOp::Eq => match (expr_to_poly(lhs, env, 0), expr_to_poly(rhs, env, 0)) {
            (Ok(lp), Ok(rp)) => {
                let p = PolyExpr::diff(lp, rp);
                collect_poly_missing(acc.snap_id, &p, acc.missing_acc);
                acc.equalities.push(LoweredConstraint {
                    label: format!("{}_{}", acc.label_prefix, acc.equalities.len()),
                    poly: p,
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
        BinaryOp::LtEq | BinaryOp::GtEq => {
            if matches!(acc.domain, CoeffDomain::Z) {
                return Some(SolveLowerOutcome::Undetermined {
                    code: UndeterminedCode::IntegerInequalityOutOfScope,
                    limit_info: None,
                    detail:
                        "integer linear/polynomial inequalities (`<=`, `>=`) are out of Z SNF scope"
                            .to_owned(),
                    missing_slots: BTreeSet::new(),
                    locations: acc.locs.clone(),
                });
            }
            if !matches!(acc.domain, CoeffDomain::Q) {
                return Some(SolveLowerOutcome::Undetermined {
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    limit_info: None,
                    detail: format!("order inequality requires Q domain, found {}", acc.domain),
                    missing_slots: BTreeSet::new(),
                    locations: acc.locs.clone(),
                });
            }
            match (expr_to_poly(lhs, env, 0), expr_to_poly(rhs, env, 0)) {
                (Ok(lp), Ok(rp)) => {
                    let le_zero = if matches!(op, BinaryOp::LtEq) {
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
        BinaryOp::Lt | BinaryOp::Gt => {
            if matches!(acc.domain, CoeffDomain::Z) {
                return Some(SolveLowerOutcome::Undetermined {
                    code: UndeterminedCode::IntegerInequalityOutOfScope,
                    limit_info: None,
                    detail: "integer strict inequalities (`<`, `>`) are out of Z SNF scope"
                        .to_owned(),
                    missing_slots: BTreeSet::new(),
                    locations: acc.locs.clone(),
                });
            }
            Some(SolveLowerOutcome::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                limit_info: None,
                detail:
                    "strict inequalities (`<`, `>`) are outside closed halfspace/algebraic scope"
                        .to_owned(),
                missing_slots: BTreeSet::new(),
                locations: acc.locs.clone(),
            })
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
                                    if let Some(p) = field_state_to_poly_for_env(
                                        &subject,
                                        fname,
                                        fstate,
                                        &subj.provenance,
                                        acc.domain,
                                        None,
                                    ) {
                                        sub.field_vars.insert((var.to_string(), fname.clone()), p);
                                    }
                                    if let Some(ov) = post_ov {
                                        sub.post_field_vars
                                            .insert((var.to_string(), fname.clone()), ov.clone());
                                    }
                                } else if let Some(p) = field_state_to_poly_for_env(
                                    &subject,
                                    fname,
                                    fstate,
                                    &subj.provenance,
                                    acc.domain,
                                    post_ov,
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
                    return Some(stop);
                }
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
                    return Some(SolveLowerOutcome::Undetermined {
                        code: UndeterminedCode::RationalChangeQuantification,
                        limit_info: None,
                        detail: format!("unsupported quantified element type for `{var}`"),
                        missing_slots: BTreeSet::new(),
                        locations: acc.locs.clone(),
                    });
                }
                if let Some(stop) = lower_constraint_formula(body, &sub, acc, control, depth + 1) {
                    return Some(stop);
                }
            }
            None
        }
    }
}

fn eval_ground_collection(
    ir: &UnifiedIr,
    snap_id: &str,
    module_name: &str,
    snap: &IrSnapshot,
    col_expr: &TypedExpr,
    control: &Control,
) -> Result<Vec<IrValue>, SolveLowerOutcome> {
    let ctx = EvalCtx {
        ir,
        snapshot_id: snap_id,
        overlay: None,
        post_overlay: None,
        module_name,
        using_schemas: &snap.using_schemas,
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
    pub(crate) module_name: &'a str,
    pub(crate) snap: &'a IrSnapshot,
    pub(crate) domain: &'a CoeffDomain,
    pub(crate) tup: &'a BTreeMap<String, String>,
    pub(crate) arg_vars: &'a BTreeMap<String, PolyExpr>,
    pub(crate) post_overrides: &'a BTreeMap<(String, String), PolyExpr>,
    pub(crate) separate_pre_post: bool,
}

pub(crate) fn build_tuple_poly_env<'a>(args: TupleEnvArgs<'a>) -> PolyLowerEnv<'a> {
    let mut field_vars = BTreeMap::new();
    let mut post_field_vars = BTreeMap::new();
    for (pname, sid) in args.tup {
        let Some(subj) = args.snap.subjects.get(sid) else {
            continue;
        };
        for (fname, fstate) in &subj.fields {
            let pre_pe = field_state_to_poly_for_env(
                sid,
                fname,
                fstate,
                &subj.provenance,
                args.domain,
                None,
            );
            let post_pe = field_state_to_poly_for_env(
                sid,
                fname,
                fstate,
                &subj.provenance,
                args.domain,
                args.post_overrides.get(&(sid.clone(), fname.clone())),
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
        module_name: args.module_name,
        domain: args.domain.clone(),
        var_polys: BTreeMap::new(),
        entity_params: args.tup.keys().cloned().collect(),
        field_vars,
        post_field_vars,
        arg_vars: args.arg_vars.clone(),
    }
}

fn field_state_to_poly_for_env(
    sid: &str,
    fname: &str,
    fstate: &FieldState,
    subj_prov: &ProvenanceRef,
    domain: &CoeffDomain,
    post_override: Option<&PolyExpr>,
) -> Option<PolyExpr> {
    if let Some(ov) = post_override {
        return Some(ov.clone());
    }
    match fstate {
        FieldState::Known { value, ty, .. } => {
            scalar_from_typed_ir_value(value, ty, domain).map(PolyExpr::constant)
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

pub(crate) fn eval_fixed_when(
    ir: &UnifiedIr,
    snap_id: &str,
    module_name: &str,
    snap: &IrSnapshot,
    wexpr: &TypedExpr,
    tup: &BTreeMap<String, String>,
    control: &Control,
) -> WhenEvalResult {
    let ctx = EvalCtx {
        ir,
        snapshot_id: snap_id,
        overlay: None,
        post_overlay: None,
        module_name,
        using_schemas: &snap.using_schemas,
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

pub(crate) fn entity_or_arrow_qname(ty: &ResolvedType) -> Option<&str> {
    match ty {
        ResolvedType::Entity(q)
        | ResolvedType::Ref(q)
        | ResolvedType::Owned { target: q, .. }
        | ResolvedType::Arrow(q) => Some(q.as_str()),
        _ => None,
    }
}
