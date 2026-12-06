//! `solve` 用 IR 式・ガード・制約式低下ヘルパー。

use crate::poly_lower::{
    PolyLowerEnv, PolyLowerError, expr_to_poly, int_to_scalar, provenance_to_source_ref,
    resolve_view, resolve_view_declref, scalar_from_typed_ir_value,
};
use crate::solve_lower::{LoweredConstraint, SolveLowerOutcome};
use archsig_common::control::{Checkpoint, Control, Signal};
use archsig_eval::{
    EvalCtx, EvalError, EvalTrace, EvalVal, SlotKey, enumerate_domain_values, eval_expr,
    verify_eval::resolve_quant_type,
};
use archsig_ir::{
    FieldState, IrRat, IrSnapshot, IrValue, ProvenanceRef, SourceLocation, UndeterminedCode,
    UnifiedIr,
};
use archsig_lang::ast::expr::{BinaryOp, Expr, ExprKind, QuantDomain, QuantKind};
use archsig_lang::ast::types::{PrimitiveType, RatOrIntLit, TypeExpr, TypeExprKind};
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
    pub(crate) equalities: &'a mut Vec<LoweredConstraint>,
    pub(crate) inequalities_le_zero: &'a mut Vec<LoweredConstraint>,
    pub(crate) missing_acc: &'a mut BTreeSet<SlotKey>,
}

pub(crate) fn lower_constraint_formula(
    expr: &Expr,
    env: &PolyLowerEnv<'_>,
    acc: &mut FormulaLowerAcc<'_>,
    control: &Control,
    depth: usize,
) -> Option<SolveLowerOutcome> {
    if depth > 64 {
        return Some(SolveLowerOutcome::Undetermined {
            code: UndeterminedCode::ApplicabilityConditionNotMet,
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
        ExprKind::Bool(true) => None,
        ExprKind::Bool(false) => {
            let one = int_to_scalar(&BigInt::from(1), acc.domain)
                .unwrap_or_else(|_| ScalarLit::int(BigInt::from(1)));
            acc.equalities.push(LoweredConstraint {
                label: format!("{}_{}", acc.label_prefix, acc.equalities.len()),
                poly: PolyExpr::constant(one),
                locations: acc.locs.clone(),
            });
            None
        }
        ExprKind::Binary {
            op: BinaryOp::And,
            lhs,
            rhs,
        } => {
            if let Some(stop) = lower_constraint_formula(lhs, env, acc, control, depth + 1) {
                return Some(stop);
            }
            lower_constraint_formula(rhs, env, acc, control, depth + 1)
        }
        ExprKind::Binary { op, lhs, rhs } => lower_binary_constraint(*op, lhs, rhs, env, acc),
        ExprKind::Quant {
            kind,
            var,
            domain,
            body,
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
        ExprKind::Let { name, value, body } => match expr_to_poly(value, env, 0) {
            Ok(vp) => {
                let mut sub = env.clone();
                sub.var_polys.insert(name.clone(), vp);
                lower_constraint_formula(body, &sub, acc, control, depth + 1)
            }
            Err(e) => Some(SolveLowerOutcome::Undetermined {
                code: map_poly_lower_code(&e),
                detail: e.message(),
                missing_slots: BTreeSet::new(),
                locations: acc.locs.clone(),
            }),
        },
        ExprKind::Annotated { expr: inner, .. } => {
            lower_constraint_formula(inner, env, acc, control, depth)
        }
        _ => {
            if !expr_touches_mutable_or_search(
                expr,
                &MutableScanCtx {
                    ir: acc.ir,
                    module_name: acc.module_name,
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
                        let one = int_to_scalar(&BigInt::from(1), acc.domain)
                            .unwrap_or_else(|_| ScalarLit::int(BigInt::from(1)));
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
                    WhenEvalResult::Invalid(_) => {}
                }
            }
            Some(SolveLowerOutcome::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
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
    lhs: &Expr,
    rhs: &Expr,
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
            (Err(e), _) | (_, Err(e)) => Some(SolveLowerOutcome::Undetermined {
                code: map_poly_lower_code(&e),
                detail: e.message(),
                missing_slots: BTreeSet::new(),
                locations: acc.locs.clone(),
            }),
        },
        BinaryOp::LtEq | BinaryOp::GtEq => {
            if matches!(acc.domain, CoeffDomain::Z) {
                return Some(SolveLowerOutcome::Undetermined {
                    code: UndeterminedCode::IntegerInequalityOutOfScope,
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
                (Err(e), _) | (_, Err(e)) => Some(SolveLowerOutcome::Undetermined {
                    code: map_poly_lower_code(&e),
                    detail: e.message(),
                    missing_slots: BTreeSet::new(),
                    locations: acc.locs.clone(),
                }),
            }
        }
        BinaryOp::Lt | BinaryOp::Gt => {
            if matches!(acc.domain, CoeffDomain::Z) {
                return Some(SolveLowerOutcome::Undetermined {
                    code: UndeterminedCode::IntegerInequalityOutOfScope,
                    detail: "integer strict inequalities (`<`, `>`) are out of Z SNF scope"
                        .to_owned(),
                    missing_slots: BTreeSet::new(),
                    locations: acc.locs.clone(),
                });
            }
            Some(SolveLowerOutcome::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                detail:
                    "strict inequalities (`<`, `>`) are outside closed halfspace/algebraic scope"
                        .to_owned(),
                missing_slots: BTreeSet::new(),
                locations: acc.locs.clone(),
            })
        }
        _ => Some(SolveLowerOutcome::Undetermined {
            code: UndeterminedCode::ApplicabilityConditionNotMet,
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
    domain: &'a QuantDomain,
    body: &'a Expr,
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
            detail: "existential quantifier inside solve constraint is out of scope".to_owned(),
            missing_slots: BTreeSet::new(),
            locations: acc.locs.clone(),
        });
    }
    match domain {
        QuantDomain::Type(ty_ast) => {
            if matches!(
                ty_ast.kind,
                TypeExprKind::Primitive(PrimitiveType::Q | PrimitiveType::Z)
            ) {
                return Some(SolveLowerOutcome::Undetermined {
                    code: UndeterminedCode::RationalChangeQuantification,
                    detail: format!("unexpanded infinite quantifier over `{var}` is out of scope"),
                    missing_slots: BTreeSet::new(),
                    locations: acc.locs.clone(),
                });
            }
            let Ok(rty) = resolve_quant_type(ty_ast, &acc.snap.using_schemas, acc.ir) else {
                return Some(SolveLowerOutcome::Undetermined {
                    code: UndeterminedCode::RationalChangeQuantification,
                    detail: format!("cannot finitely expand quantifier `{var}`"),
                    missing_slots: BTreeSet::new(),
                    locations: acc.locs.clone(),
                });
            };
            let Ok(vals) = enumerate_domain_values(acc.ir, acc.snap_id, &rty, Some(control)) else {
                return Some(SolveLowerOutcome::Undetermined {
                    code: UndeterminedCode::RationalChangeQuantification,
                    detail: format!("non-finite quantifier domain for `{var}`"),
                    missing_slots: BTreeSet::new(),
                    locations: acc.locs.clone(),
                });
            };
            for v in vals {
                let mut sub = env.clone();
                match v {
                    IrValue::SubjectRef { subject, .. } => {
                        if let Some(subj) = acc.snap.subjects.get(&subject) {
                            sub.entity_params.insert(var.to_string());
                            for (fname, fstate) in &subj.fields {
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
                            }
                        }
                    }
                    other => {
                        if let Some(lit) = scalar_from_typed_ir_value(&other, &rty, acc.domain) {
                            sub.var_polys
                                .insert(var.to_string(), PolyExpr::constant(lit));
                        } else {
                            return Some(SolveLowerOutcome::Undetermined {
                                code: UndeterminedCode::RationalChangeQuantification,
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
        QuantDomain::Collection(col_expr) => {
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
            for v in vals {
                let mut sub = env.clone();
                if let IrValue::Int(n) = &v
                    && let Ok(sc) = int_to_scalar(n, acc.domain)
                {
                    sub.var_polys
                        .insert(var.to_string(), PolyExpr::constant(sc));
                } else if let IrValue::Rat(r) = &v
                    && matches!(acc.domain, CoeffDomain::Q)
                    && let Some(sc) = ScalarLit::rat(r.num.clone(), r.den.clone())
                {
                    sub.var_polys
                        .insert(var.to_string(), PolyExpr::constant(sc));
                } else {
                    return Some(SolveLowerOutcome::Undetermined {
                        code: UndeterminedCode::RationalChangeQuantification,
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
    col_expr: &Expr,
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
    };
    let env = BTreeMap::new();
    let mut trace = EvalTrace::default();
    match eval_expr(&ctx, col_expr, &env, &mut trace, 0) {
        Ok(EvalVal::Known(IrValue::List(xs) | IrValue::Set(xs))) => Ok(xs),
        Ok(EvalVal::Unknown { missing_slots }) => Err(SolveLowerOutcome::Undetermined {
            code: UndeterminedCode::UnobservedDependency,
            detail: "quantifier collection depends on missing slot(s)".to_owned(),
            missing_slots,
            locations: trace.to_locations(),
        }),
        Err(EvalError::Interrupted { signal, detail }) => {
            Err(SolveLowerOutcome::Interrupted { signal, detail })
        }
        _ => Err(SolveLowerOutcome::Undetermined {
            code: UndeterminedCode::RationalChangeQuantification,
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
        FieldState::Known {
            value,
            ty,
            provenance,
        } => {
            if matches!(value, IrValue::Missing) {
                Some(PolyExpr::unobserved(
                    format!("{sid}.{fname}"),
                    Some(provenance_to_source_ref(provenance)),
                ))
            } else {
                scalar_from_typed_ir_value(value, ty, domain).map(PolyExpr::constant)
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
    Invalid(String),
    Interrupted(Signal, String),
}

pub(crate) fn eval_fixed_when(
    ir: &UnifiedIr,
    snap_id: &str,
    module_name: &str,
    snap: &IrSnapshot,
    wexpr: &Expr,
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
        Err(e) => WhenEvalResult::Invalid(e.to_string()),
    }
}

pub(crate) struct MutableScanCtx<'a> {
    pub(crate) ir: &'a UnifiedIr,
    pub(crate) module_name: &'a str,
    pub(crate) entity_params: &'a [(String, ResolvedType)],
    pub(crate) search_vars: &'a [String],
    pub(crate) mutable_type_fields: &'a BTreeSet<(String, String)>,
}

pub(crate) fn expr_touches_mutable_or_search(expr: &Expr, ctx: &MutableScanCtx<'_>) -> bool {
    let mut param_types = BTreeMap::new();
    for (pname, pty) in ctx.entity_params {
        if let Some(tq) = entity_or_arrow_qname(pty) {
            param_types.insert(pname.as_str(), tq);
        }
    }
    let search_set: BTreeSet<&str> = ctx.search_vars.iter().map(String::as_str).collect();
    scan_expr_mutable(
        expr,
        ctx.ir,
        ctx.module_name,
        &param_types,
        &search_set,
        ctx.mutable_type_fields,
        0,
    )
}

fn scan_expr_mutable(
    expr: &Expr,
    ir: &UnifiedIr,
    module_name: &str,
    param_types: &BTreeMap<&str, &str>,
    search_set: &BTreeSet<&str>,
    mutable_type_fields: &BTreeSet<(String, String)>,
    depth: usize,
) -> bool {
    if depth > 64 {
        return true;
    }
    match &expr.kind {
        ExprKind::Var(name) => {
            if search_set.contains(name.as_str()) {
                return true;
            }
            if let Some(v) = resolve_view(ir, module_name, name, None) {
                let empty_pt = BTreeMap::new();
                let empty_sv = BTreeSet::new();
                return scan_expr_mutable(
                    &v.raw_ast.body,
                    ir,
                    &v.module,
                    &empty_pt,
                    &empty_sv,
                    mutable_type_fields,
                    depth + 1,
                );
            }
            false
        }
        ExprKind::QualDecl(dref) => {
            if let Some(v) = resolve_view_declref(ir, module_name, dref) {
                let empty_pt = BTreeMap::new();
                let empty_sv = BTreeSet::new();
                return scan_expr_mutable(
                    &v.raw_ast.body,
                    ir,
                    &v.module,
                    &empty_pt,
                    &empty_sv,
                    mutable_type_fields,
                    depth + 1,
                );
            }
            false
        }
        ExprKind::FieldAccess { target, field, .. } => {
            let mut cur = target.as_ref();
            while let ExprKind::Annotated { expr: inner, .. } = &cur.kind {
                cur = inner;
            }
            if let ExprKind::Var(pname) = &cur.kind
                && let Some(tq) = param_types.get(pname.as_str())
                && mutable_type_fields.contains(&((*tq).to_owned(), field.clone()))
            {
                return true;
            }
            scan_expr_mutable(
                cur,
                ir,
                module_name,
                param_types,
                search_set,
                mutable_type_fields,
                depth,
            )
        }
        ExprKind::Some(a)
        | ExprKind::Count(a)
        | ExprKind::Sum(a)
        | ExprKind::Rem { expr: a, .. }
        | ExprKind::Annotated { expr: a, .. }
        | ExprKind::TupleIndex { target: a, .. }
        | ExprKind::Unary { expr: a, .. }
        | ExprKind::Pow { base: a, .. }
        | ExprKind::OwnedAll { owner: a, .. } => scan_expr_mutable(
            a,
            ir,
            module_name,
            param_types,
            search_set,
            mutable_type_fields,
            depth,
        ),
        ExprKind::Let {
            name,
            value: a,
            body: b,
        } => {
            if scan_expr_mutable(
                a,
                ir,
                module_name,
                param_types,
                search_set,
                mutable_type_fields,
                depth,
            ) {
                return true;
            }
            let mut sub_pt = param_types.clone();
            if let ExprKind::Var(orig) = &a.kind
                && let Some(&tq) = param_types.get(orig.as_str())
            {
                sub_pt.insert(name.as_str(), tq);
            }
            let mut sub_sv = search_set.clone();
            sub_sv.remove(name.as_str());
            scan_expr_mutable(
                b,
                ir,
                module_name,
                &sub_pt,
                &sub_sv,
                mutable_type_fields,
                depth,
            )
        }
        ExprKind::Binary { lhs: a, rhs: b, .. }
        | ExprKind::Index {
            target: a,
            index: b,
        } => {
            scan_expr_mutable(
                a,
                ir,
                module_name,
                param_types,
                search_set,
                mutable_type_fields,
                depth,
            ) || scan_expr_mutable(
                b,
                ir,
                module_name,
                param_types,
                search_set,
                mutable_type_fields,
                depth,
            )
        }
        ExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            scan_expr_mutable(
                cond,
                ir,
                module_name,
                param_types,
                search_set,
                mutable_type_fields,
                depth,
            ) || scan_expr_mutable(
                then_branch,
                ir,
                module_name,
                param_types,
                search_set,
                mutable_type_fields,
                depth,
            ) || scan_expr_mutable(
                else_branch,
                ir,
                module_name,
                param_types,
                search_set,
                mutable_type_fields,
                depth,
            )
        }
        ExprKind::Tuple(xs) | ExprKind::ListLit(xs) | ExprKind::SetLit(xs) => xs.iter().any(|x| {
            scan_expr_mutable(
                x,
                ir,
                module_name,
                param_types,
                search_set,
                mutable_type_fields,
                depth,
            )
        }),
        ExprKind::Call { callee, args } => {
            if args.iter().any(|a| {
                scan_expr_mutable(
                    a,
                    ir,
                    module_name,
                    param_types,
                    search_set,
                    mutable_type_fields,
                    depth,
                )
            }) {
                return true;
            }
            let view_opt = match &callee.kind {
                ExprKind::Var(name) => resolve_view(ir, module_name, name, None),
                ExprKind::QualDecl(dref) => resolve_view_declref(ir, module_name, dref),
                _ => None,
            };
            if let Some(v) = view_opt {
                let mut sub_pt = BTreeMap::new();
                for ((vp, vty), arg) in v.params.iter().zip(args) {
                    if let Some(tq) = entity_or_arrow_qname(vty) {
                        sub_pt.insert(vp.as_str(), tq);
                    } else if let ExprKind::Var(orig) = &arg.kind
                        && let Some(&tq) = param_types.get(orig.as_str())
                    {
                        sub_pt.insert(vp.as_str(), tq);
                    }
                }
                let empty_sv = BTreeSet::new();
                return scan_expr_mutable(
                    &v.raw_ast.body,
                    ir,
                    &v.module,
                    &sub_pt,
                    &empty_sv,
                    mutable_type_fields,
                    depth + 1,
                );
            }
            scan_expr_mutable(
                callee,
                ir,
                module_name,
                param_types,
                search_set,
                mutable_type_fields,
                depth,
            )
        }
        ExprKind::Match { scrutinee, arms } => {
            scan_expr_mutable(
                scrutinee,
                ir,
                module_name,
                param_types,
                search_set,
                mutable_type_fields,
                depth,
            ) || arms.iter().any(|a| {
                scan_expr_mutable(
                    &a.body,
                    ir,
                    module_name,
                    param_types,
                    search_set,
                    mutable_type_fields,
                    depth,
                )
            })
        }
        ExprKind::Quant {
            var, domain, body, ..
        } => {
            let d_hit = match domain {
                QuantDomain::Collection(e) => scan_expr_mutable(
                    e,
                    ir,
                    module_name,
                    param_types,
                    search_set,
                    mutable_type_fields,
                    depth,
                ),
                QuantDomain::Type(_) => false,
            };
            if d_hit {
                return true;
            }
            let mut next_pt = param_types.clone();
            let mut next_sv = search_set.clone();
            next_sv.remove(var.as_str());
            if let QuantDomain::Type(ty_expr) = domain
                && let Some(tq) = quant_domain_entity_qname(ir, ty_expr)
            {
                next_pt.insert(var.as_str(), tq);
            } else {
                next_pt.remove(var.as_str());
            }
            scan_expr_mutable(
                body,
                ir,
                module_name,
                &next_pt,
                &next_sv,
                mutable_type_fields,
                depth,
            )
        }
        _ => false,
    }
}

fn quant_domain_entity_qname<'a>(ir: &'a UnifiedIr, ty_expr: &TypeExpr) -> Option<&'a str> {
    let raw = match &ty_expr.kind {
        TypeExprKind::Named(tr)
        | TypeExprKind::Ref(tr)
        | TypeExprKind::Owned { target: tr, .. } => tr.joined(),
        _ => return None,
    };
    let suffix = format!(".{raw}");
    ir.object_model
        .entities
        .keys()
        .chain(ir.object_model.arrows.keys())
        .find(|q| q.as_str() == raw || q.ends_with(&suffix))
        .map(String::as_str)
}

pub(crate) fn collect_poly_missing(snap_id: &str, poly: &PolyExpr, out: &mut BTreeSet<SlotKey>) {
    let mut raw = BTreeSet::new();
    poly.collect_unobserved(&mut raw);
    for s in raw {
        if let Some((sid, fld)) = s.split_once('.') {
            out.insert((snap_id.to_owned(), sid.to_owned(), fld.to_owned()));
        }
    }
}

pub(crate) fn map_poly_lower_code(e: &PolyLowerError) -> UndeterminedCode {
    match e {
        PolyLowerError::UnsupportedCoeffDomain(_) => UndeterminedCode::UnsupportedCoeffRing,
        PolyLowerError::Unobserved(_) => UndeterminedCode::UnobservedDependency,
        PolyLowerError::NonPolynomial(_)
        | PolyLowerError::EqualityExpected(_)
        | PolyLowerError::Nonlinear(_) => UndeterminedCode::ApplicabilityConditionNotMet,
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

pub(crate) fn lower_rat_or_int(r: &RatOrIntLit) -> IrRat {
    match r {
        RatOrIntLit::Int(n) => IrRat::new(n.clone(), BigInt::from(1)),
        RatOrIntLit::Rat { num, den } => IrRat::new(num.clone(), den.clone()),
    }
}
