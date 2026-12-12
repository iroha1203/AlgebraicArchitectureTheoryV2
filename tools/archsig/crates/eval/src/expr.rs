//! `UnifiedIr` 上の強 Kleene 三値式評価器（`TypedExpr` / `IrView` / `when` ガード対応）。

use crate::error::{EvalError, EvalResult};
use crate::value_ops::{
    EvalTrace, EvalVal, SlotKey, eval_binary_eager_with_limit, eval_pow, eval_rem,
    eval_sum_typed_with_limit, eval_unary, match_pattern, normalize_value_for_type, values_equal,
};
use archsig_common::control::{Checkpoint, Control};
use archsig_ir::{
    BinaryOp, FieldState, IrRat, IrValue, IrView, OverlayFieldState, ProvenanceRef, QuantKind,
    SnapshotOverlay, TypedExpr, TypedExprKind, TypedMatchArm, TypedQuantDomain, UndeterminedCode,
    UnifiedIr, format_resolved_type,
};
use archsig_lang::check::schema::ResolvedType;
use num_bigint::BigInt;
use num_integer::Integer;
use std::collections::{BTreeMap, BTreeSet};

const MAX_VIEW_DEPTH: usize = 64;
const MAX_EVAL_EXPR_DEPTH: usize = 512;
const MAX_EVAL_STEPS: usize = 200_000;
const MAX_VIEW_MEMO_ENTRIES: usize = 16_384;

type ViewMemoKey = (
    usize,
    String,
    Option<usize>,
    Option<usize>,
    Option<usize>,
    String,
    Vec<EvalVal>,
);

#[derive(Default)]
struct EvalSessionState {
    steps: usize,
    quant_iters: usize,
    view_memo: BTreeMap<ViewMemoKey, (EvalVal, BTreeSet<ProvenanceRef>)>,
}

impl EvalSessionState {
    fn clear(&mut self) {
        self.steps = 0;
        self.quant_iters = 0;
        self.view_memo.clear();
    }
}

thread_local! {
    static EVAL_EXPR_DEPTH: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static EVAL_SESSION: std::cell::RefCell<EvalSessionState> =
        std::cell::RefCell::new(EvalSessionState::default());
}

struct EvalDepthGuard;

impl EvalDepthGuard {
    fn enter() -> EvalResult<Self> {
        let cur = EVAL_EXPR_DEPTH.with(|c| c.get());
        if cur == 0 {
            EVAL_SESSION.with(|s| s.borrow_mut().clear());
        }
        if cur >= MAX_EVAL_EXPR_DEPTH {
            return Err(EvalError::resource_limit(
                archsig_ir::ResourceLimitInfo::new(
                    "max_eval_expr_depth",
                    MAX_EVAL_EXPR_DEPTH as u64,
                    cur.saturating_add(1) as u64,
                ),
                format!(
                    "expression evaluation nesting depth exceeds maximum ({MAX_EVAL_EXPR_DEPTH})"
                ),
            ));
        }
        let steps = EVAL_SESSION.with(|s| {
            let mut st = s.borrow_mut();
            st.steps = st.steps.saturating_add(1);
            st.steps
        });
        if steps > MAX_EVAL_STEPS {
            return Err(EvalError::resource_limit(
                archsig_ir::ResourceLimitInfo::new(
                    "max_eval_steps",
                    MAX_EVAL_STEPS as u64,
                    steps as u64,
                ),
                format!(
                    "expression evaluation step count ({steps}) exceeds maximum ({MAX_EVAL_STEPS})"
                ),
            ));
        }
        EVAL_EXPR_DEPTH.with(|c| c.set(cur + 1));
        Ok(Self)
    }
}

impl Drop for EvalDepthGuard {
    fn drop(&mut self) {
        let next = EVAL_EXPR_DEPTH.with(|c| {
            let v = c.get().saturating_sub(1);
            c.set(v);
            v
        });
        if next == 0 {
            EVAL_SESSION.with(|s| s.borrow_mut().clear());
        }
    }
}

/// 式評価の読み取り専用コンテキスト。
pub struct EvalCtx<'a> {
    pub ir: &'a UnifiedIr,
    pub snapshot_id: &'a str,
    pub overlay: Option<&'a SnapshotOverlay>,
    pub post_overlay: Option<&'a SnapshotOverlay>,
    pub control: Option<&'a Control>,
    pub excluded_subjects: Option<&'a BTreeSet<String>>,
}

impl<'a> EvalCtx<'a> {
    pub fn check_ctrl(&self) -> EvalResult<()> {
        if let Some(ctl) = self.control {
            ctl.checkpoint(Checkpoint::Expression)
                .map_err(|sig| EvalError::interrupted(sig, "evaluation cancelled"))?;
        }
        Ok(())
    }
}

/// ガード付き式の評価結果（`when` 不成立時は `NotApplicable`、未観測時は `UnknownGuard` として分離する）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GuardedEval {
    NotApplicable,
    UnknownGuard { missing_slots: BTreeSet<SlotKey> },
    Evaluated(EvalVal),
}

fn restore_binding(env: &mut BTreeMap<String, EvalVal>, key: &str, prev: Option<EvalVal>) {
    match prev {
        Some(v) => {
            env.insert(key.to_owned(), v);
        }
        None => {
            env.remove(key);
        }
    }
}

/// 強 Kleene 三値論理に従って `when` ガードと本体 `body` を評価し、適用外およびガード未観測を分離する（可変環境再利用版）。
pub fn eval_guarded_formula_classified_mut(
    ctx: &EvalCtx<'_>,
    when_expr: Option<&TypedExpr>,
    body: &TypedExpr,
    env: &mut BTreeMap<String, EvalVal>,
    trace: &mut EvalTrace,
) -> EvalResult<GuardedEval> {
    let Some(w) = when_expr else {
        return eval_expr_mut(ctx, body, env, trace, 0).map(GuardedEval::Evaluated);
    };
    let wv = eval_expr_mut(ctx, w, env, trace, 0)?;
    match wv {
        EvalVal::Known(IrValue::Bool(false)) => Ok(GuardedEval::NotApplicable),
        EvalVal::Known(IrValue::Bool(true)) => {
            eval_expr_mut(ctx, body, env, trace, 0).map(GuardedEval::Evaluated)
        }
        EvalVal::Unknown { missing_slots } => Ok(GuardedEval::UnknownGuard { missing_slots }),
        _ => Err(EvalError::invalid("`when` guard must evaluate to Bool")),
    }
}

/// 強 Kleene 三値論理に従って `when` ガードと本体 `body` を評価し、適用外およびガード未観測を分離する。
pub fn eval_guarded_formula_classified(
    ctx: &EvalCtx<'_>,
    when_expr: Option<&TypedExpr>,
    body: &TypedExpr,
    env: &BTreeMap<String, EvalVal>,
    trace: &mut EvalTrace,
) -> EvalResult<GuardedEval> {
    let mut local_env = env.clone();
    eval_guarded_formula_classified_mut(ctx, when_expr, body, &mut local_env, trace)
}

/// 強 Kleene 三値論理に従って `when` ガードと本体 `body` を評価する。
pub fn eval_guarded_formula(
    ctx: &EvalCtx<'_>,
    when_expr: Option<&TypedExpr>,
    body: &TypedExpr,
    env: &BTreeMap<String, EvalVal>,
    trace: &mut EvalTrace,
) -> EvalResult<EvalVal> {
    match eval_guarded_formula_classified(ctx, when_expr, body, env, trace)? {
        GuardedEval::NotApplicable => Ok(EvalVal::Known(IrValue::Bool(true))),
        GuardedEval::UnknownGuard { missing_slots } => Ok(EvalVal::Unknown { missing_slots }),
        GuardedEval::Evaluated(v) => Ok(v),
    }
}

/// `TypedExpr` を型・未観測分離の下で評価する。
pub fn eval_expr(
    ctx: &EvalCtx<'_>,
    expr: &TypedExpr,
    env: &BTreeMap<String, EvalVal>,
    trace: &mut EvalTrace,
    depth: usize,
) -> EvalResult<EvalVal> {
    let mut local_env = env.clone();
    eval_expr_mut(ctx, expr, &mut local_env, trace, depth)
}

/// `TypedExpr` を可変環境の in-place 保存／復元で評価する。
pub fn eval_expr_mut(
    ctx: &EvalCtx<'_>,
    expr: &TypedExpr,
    env: &mut BTreeMap<String, EvalVal>,
    trace: &mut EvalTrace,
    depth: usize,
) -> EvalResult<EvalVal> {
    let _depth_guard = EvalDepthGuard::enter()?;
    ctx.check_ctrl()?;
    archsig_common::maybe_grow_stack(|| eval_expr_mut_inner(ctx, expr, env, trace, depth))
}

fn eval_expr_mut_inner(
    ctx: &EvalCtx<'_>,
    expr: &TypedExpr,
    env: &mut BTreeMap<String, EvalVal>,
    trace: &mut EvalTrace,
    depth: usize,
) -> EvalResult<EvalVal> {
    match &expr.kind {
        TypedExprKind::Unit => Ok(EvalVal::Known(IrValue::Unit)),
        TypedExprKind::Bool(b) => Ok(EvalVal::Known(IrValue::Bool(*b))),
        TypedExprKind::String(s) => Ok(EvalVal::Known(IrValue::Str(s.clone()))),
        TypedExprKind::Int(n) => match &expr.ty {
            ResolvedType::Q => Ok(EvalVal::Known(IrValue::Rat(IrRat::from_int(n.clone())))),
            ResolvedType::Fp(p) => {
                let m = BigInt::from(p.clone());
                Ok(EvalVal::Known(IrValue::Fp {
                    value: n.mod_floor(&m),
                    modulus: p.clone(),
                }))
            }
            _ => Ok(EvalVal::Known(IrValue::Int(n.clone()))),
        },
        TypedExprKind::Rat { num, den } => Ok(EvalVal::Known(IrValue::Rat(
            IrRat::try_new(num.clone(), den.clone())
                .ok_or_else(|| EvalError::invalid("zero denominator in rational"))?,
        ))),
        TypedExprKind::Fp { value, modulus } => {
            let m = BigInt::from(modulus.clone());
            Ok(EvalVal::Known(IrValue::Fp {
                value: value.mod_floor(&m),
                modulus: modulus.clone(),
            }))
        }
        TypedExprKind::None => Ok(EvalVal::Known(IrValue::None)),
        TypedExprKind::Some(inner) => match eval_expr_mut(ctx, inner, env, trace, depth)? {
            EvalVal::Unknown { missing_slots } => Ok(EvalVal::Unknown { missing_slots }),
            EvalVal::Known(v) => Ok(EvalVal::Known(IrValue::Some(Box::new(v)))),
        },
        TypedExprKind::Var(name) => env
            .get(name)
            .cloned()
            .ok_or_else(|| EvalError::invalid(format!("unbound variable `{name}`"))),
        TypedExprKind::ViewCall { view_qname, args } => {
            let Some(view) = ctx.ir.visibility_cover.views.get(view_qname) else {
                return Err(EvalError::invalid(format!(
                    "unknown resolved view `{view_qname}`"
                )));
            };
            let mut evaluated_args = Vec::with_capacity(args.len());
            for a in args {
                evaluated_args.push(eval_expr_mut(ctx, a, env, trace, depth)?);
            }
            eval_view_call(ctx, view, &evaluated_args, trace, depth)
        }
        TypedExprKind::Ctor {
            ctor_qname, args, ..
        } => {
            let mut missing = BTreeSet::new();
            let mut ir_args = Vec::with_capacity(args.len());
            for a in args {
                match eval_expr_mut(ctx, a, env, trace, depth)? {
                    EvalVal::Unknown { missing_slots } => missing.extend(missing_slots),
                    v => {
                        if let Some(iv) = v.into_ir_value() {
                            ir_args.push(normalize_value_for_type(&iv, &a.ty));
                        }
                    }
                }
            }
            if !missing.is_empty() {
                return Ok(EvalVal::Unknown {
                    missing_slots: missing,
                });
            }
            Ok(EvalVal::Known(IrValue::Ctor {
                path: ctor_qname.clone(),
                args: ir_args,
            }))
        }
        TypedExprKind::FnCall { callee, args } => {
            let fn_val = eval_expr_mut(ctx, callee, env, trace, depth)?;
            let mut missing = BTreeSet::new();
            let mut eval_args = Vec::with_capacity(args.len());
            for a in args {
                match eval_expr_mut(ctx, a, env, trace, depth)? {
                    EvalVal::Known(v) => eval_args.push(EvalVal::Known(v)),
                    EvalVal::Unknown { missing_slots } => {
                        missing.extend(missing_slots);
                    }
                }
            }
            match fn_val {
                EvalVal::Unknown { missing_slots } => {
                    missing.extend(missing_slots);
                    Ok(EvalVal::Unknown {
                        missing_slots: missing,
                    })
                }
                EvalVal::Known(IrValue::Fn {
                    params,
                    body: Some(body_expr),
                    ..
                }) => {
                    if !missing.is_empty() {
                        return Ok(EvalVal::Unknown {
                            missing_slots: missing,
                        });
                    }
                    if depth >= MAX_VIEW_DEPTH {
                        return Err(EvalError::resource_limit(
                            archsig_ir::ResourceLimitInfo::new(
                                "max_view_depth",
                                MAX_VIEW_DEPTH as u64,
                                depth.saturating_add(1) as u64,
                            ),
                            format!(
                                "function call recursion depth exceeds maximum ({MAX_VIEW_DEPTH})"
                            ),
                        ));
                    }
                    if params.len() != eval_args.len() {
                        return Err(EvalError::invalid(format!(
                            "fn expects {} args, got {}",
                            params.len(),
                            eval_args.len()
                        )));
                    }
                    let (param_tys, ret_ty) = match &callee.ty {
                        ResolvedType::Fn {
                            params: ptys,
                            ret: rty,
                        } => (Some(ptys.as_slice()), Some(rty.as_ref())),
                        _ => (None, None),
                    };
                    let mut fn_env = BTreeMap::new();
                    for (idx, (pname, aval)) in params.iter().zip(eval_args.into_iter()).enumerate()
                    {
                        let coerced = match (aval, param_tys.and_then(|ts| ts.get(idx))) {
                            (EvalVal::Known(iv), Some(pty)) => {
                                EvalVal::Known(normalize_value_for_type(&iv, pty))
                            }
                            (v, _) => v,
                        };
                        fn_env.insert(pname.clone(), coerced);
                    }
                    let res = eval_expr_mut(ctx, &body_expr.0, &mut fn_env, trace, depth + 1)?;
                    Ok(match (res, ret_ty) {
                        (EvalVal::Known(iv), Some(rty)) => {
                            EvalVal::Known(normalize_value_for_type(&iv, rty))
                        }
                        (v, _) => v,
                    })
                }
                EvalVal::Known(IrValue::Fn { body: None, .. }) => Err(EvalError::undetermined(
                    UndeterminedCode::ApplicabilityConditionNotMet,
                    "fn literal loaded from serialized handle overlay does not retain executable typed body",
                )),
                EvalVal::Known(_) => Err(EvalError::invalid("fn call target is not a function")),
            }
        }
        TypedExprKind::Tuple(xs) => eval_seq(ctx, xs, env, trace, depth, IrValue::Tuple),
        TypedExprKind::ListLit(xs) => eval_seq(ctx, xs, env, trace, depth, IrValue::List),
        TypedExprKind::SetLit(xs) => eval_seq(ctx, xs, env, trace, depth, |mut ys| {
            ys.sort();
            ys.dedup();
            IrValue::Set(ys)
        }),
        TypedExprKind::ListComp {
            elem,
            var,
            iter,
            filter,
            ..
        } => eval_comp(
            ctx,
            &CompParts {
                elem,
                var,
                iter,
                filter: filter.as_deref(),
                is_set: false,
            },
            env,
            trace,
            depth,
        ),
        TypedExprKind::SetComp {
            elem,
            var,
            iter,
            filter,
            ..
        } => eval_comp(
            ctx,
            &CompParts {
                elem,
                var,
                iter,
                filter: filter.as_deref(),
                is_set: true,
            },
            env,
            trace,
            depth,
        ),
        TypedExprKind::OwnedAll {
            target_qname,
            owner,
        } => eval_owned_all(ctx, target_qname, owner, env, trace, depth),
        TypedExprKind::Count(inner) => match eval_expr_mut(ctx, inner, env, trace, depth)? {
            EvalVal::Unknown { missing_slots } => Ok(EvalVal::Unknown { missing_slots }),
            EvalVal::Known(IrValue::List(xs) | IrValue::Set(xs)) => {
                Ok(EvalVal::Known(IrValue::Int((xs.len() as u64).into())))
            }
            _ => Err(EvalError::invalid("`count` requires List or Set")),
        },
        TypedExprKind::Sum(inner) => {
            let v = eval_expr_mut(ctx, inner, env, trace, depth)?;
            eval_sum_typed_with_limit(v, Some(&expr.ty), ctx.ir.limits.max_bigint_bits)
        }
        TypedExprKind::Rem {
            expr: inner,
            modulus,
        } => {
            let v = eval_expr_mut(ctx, inner, env, trace, depth)?;
            eval_rem(v, modulus)
        }
        TypedExprKind::FieldAccess {
            target,
            field,
            primed,
            ..
        } => eval_field_access(ctx, target, field, *primed, env, trace, depth),
        TypedExprKind::TupleIndex { target, index } => {
            match eval_expr_mut(ctx, target, env, trace, depth)? {
                EvalVal::Unknown { missing_slots } => Ok(EvalVal::Unknown { missing_slots }),
                EvalVal::Known(IrValue::Tuple(items)) => items
                    .get(*index)
                    .cloned()
                    .map(EvalVal::Known)
                    .ok_or_else(|| EvalError::invalid("tuple index out of bounds")),
                _ => Err(EvalError::invalid("tuple index on non-tuple")),
            }
        }
        TypedExprKind::Index { target, index } => eval_index(ctx, target, index, env, trace, depth),
        TypedExprKind::Pow { base, exp } => {
            let v = eval_expr_mut(ctx, base, env, trace, depth)?;
            eval_pow(v, *exp, ctx.ir.limits.max_bigint_bits, ctx.control)
        }
        TypedExprKind::Unary { op, expr: inner } => {
            let v = eval_expr_mut(ctx, inner, env, trace, depth)?;
            eval_unary(*op, v)
        }
        TypedExprKind::Binary { op, lhs, rhs } => {
            eval_binary_node(ctx, *op, lhs, rhs, env, trace, depth)
        }
        TypedExprKind::Let { name, value, body } => {
            let bound = eval_expr_mut(ctx, value, env, trace, depth)?;
            let prev = env.insert(name.clone(), bound);
            let res = eval_expr_mut(ctx, body, env, trace, depth);
            restore_binding(env, name, prev);
            res
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => eval_if(ctx, cond, then_branch, else_branch, env, trace, depth),
        TypedExprKind::Match { scrutinee, arms } => {
            eval_match(ctx, scrutinee, arms, env, trace, depth)
        }
        TypedExprKind::Quant {
            kind,
            var,
            domain,
            body,
            ..
        } => eval_quant(ctx, (*kind, var, domain, body), env, trace, depth),
    }
}

fn eval_seq(
    ctx: &EvalCtx<'_>,
    xs: &[TypedExpr],
    env: &mut BTreeMap<String, EvalVal>,
    trace: &mut EvalTrace,
    depth: usize,
    wrap: impl FnOnce(Vec<IrValue>) -> IrValue,
) -> EvalResult<EvalVal> {
    let mut vals = Vec::with_capacity(xs.len());
    let mut missing = BTreeSet::new();
    for x in xs {
        match eval_expr_mut(ctx, x, env, trace, depth)? {
            EvalVal::Unknown { missing_slots } => missing.extend(missing_slots),
            v => {
                if let Some(iv) = v.into_ir_value() {
                    vals.push(normalize_value_for_type(&iv, &x.ty));
                }
            }
        }
    }
    if !missing.is_empty() {
        return Ok(EvalVal::Unknown {
            missing_slots: missing,
        });
    }
    Ok(EvalVal::Known(wrap(vals)))
}

struct CompParts<'a> {
    elem: &'a TypedExpr,
    var: &'a str,
    iter: &'a TypedExpr,
    filter: Option<&'a TypedExpr>,
    is_set: bool,
}

fn eval_comp(
    ctx: &EvalCtx<'_>,
    parts: &CompParts<'_>,
    env: &mut BTreeMap<String, EvalVal>,
    trace: &mut EvalTrace,
    depth: usize,
) -> EvalResult<EvalVal> {
    let iter_val = eval_expr_mut(ctx, parts.iter, env, trace, depth)?;
    let items = match iter_val {
        EvalVal::Unknown { missing_slots } => return Ok(EvalVal::Unknown { missing_slots }),
        EvalVal::Known(IrValue::List(xs) | IrValue::Set(xs)) => xs,
        _ => {
            return Err(EvalError::invalid(
                "comprehension source must be List or Set",
            ));
        }
    };
    let mut out = Vec::new();
    let mut missing = BTreeSet::new();
    let prev = env.get(parts.var).cloned();
    let res = (|| -> EvalResult<()> {
        for item in items {
            ctx.check_ctrl()?;
            env.insert(parts.var.to_owned(), EvalVal::Known(item));
            if let Some(f) = parts.filter {
                match eval_expr_mut(ctx, f, env, trace, depth)? {
                    EvalVal::Known(IrValue::Bool(true)) => {}
                    EvalVal::Known(IrValue::Bool(false)) => continue,
                    EvalVal::Unknown { missing_slots } => {
                        missing.extend(missing_slots);
                        continue;
                    }
                    _ => return Err(EvalError::invalid("comprehension filter must be Bool")),
                }
            }
            match eval_expr_mut(ctx, parts.elem, env, trace, depth)? {
                EvalVal::Unknown { missing_slots } => missing.extend(missing_slots),
                v => {
                    if let Some(iv) = v.into_ir_value() {
                        out.push(normalize_value_for_type(&iv, &parts.elem.ty));
                    }
                }
            }
        }
        Ok(())
    })();
    restore_binding(env, parts.var, prev);
    res?;
    if !missing.is_empty() {
        return Ok(EvalVal::Unknown {
            missing_slots: missing,
        });
    }
    if parts.is_set {
        out.sort();
        out.dedup();
        Ok(EvalVal::Known(IrValue::Set(out)))
    } else {
        Ok(EvalVal::Known(IrValue::List(out)))
    }
}

fn eval_owned_all(
    ctx: &EvalCtx<'_>,
    target_ty: &str,
    owner: &TypedExpr,
    env: &mut BTreeMap<String, EvalVal>,
    trace: &mut EvalTrace,
    depth: usize,
) -> EvalResult<EvalVal> {
    let owner_val = eval_expr_mut(ctx, owner, env, trace, depth)?;
    let (snap_id, owner_id) = match owner_val {
        EvalVal::Unknown { missing_slots } => return Ok(EvalVal::Unknown { missing_slots }),
        EvalVal::Known(IrValue::SubjectRef { snapshot, subject }) => (snapshot, subject),
        _ => {
            return Err(EvalError::invalid(
                "`owned<T>(owner)` requires entity subject",
            ));
        }
    };
    let snap = ctx
        .ir
        .object_model
        .snapshots
        .get(&snap_id)
        .ok_or_else(|| EvalError::usage(format!("unknown snapshot `{snap_id}`")))?;
    let Some(owner_subj) = snap.subjects.get(&owner_id) else {
        return Ok(EvalVal::Known(IrValue::Set(Vec::new())));
    };
    let mut matched = Vec::new();
    for sid in &owner_subj.children {
        if ctx.excluded_subjects.is_some_and(|ex| ex.contains(sid)) {
            continue;
        }
        if let Some(subj) = snap.subjects.get(sid)
            && subj.type_qname == target_ty
        {
            trace.record(&subj.provenance);
            matched.push(IrValue::SubjectRef {
                snapshot: snap_id.clone(),
                subject: sid.clone(),
            });
        }
    }
    Ok(EvalVal::Known(IrValue::Set(matched)))
}

fn eval_field_access(
    ctx: &EvalCtx<'_>,
    target: &TypedExpr,
    field: &str,
    post: bool,
    env: &mut BTreeMap<String, EvalVal>,
    trace: &mut EvalTrace,
    depth: usize,
) -> EvalResult<EvalVal> {
    let tv = eval_expr_mut(ctx, target, env, trace, depth)?;
    let (snap_id, subj_id) = match tv {
        EvalVal::Unknown { missing_slots } => return Ok(EvalVal::Unknown { missing_slots }),
        EvalVal::Known(IrValue::SubjectRef { snapshot, subject }) => (snapshot, subject),
        _ => return Err(EvalError::invalid("field access target must be a subject")),
    };
    let active_overlay = if post {
        ctx.post_overlay.or(ctx.overlay)
    } else {
        ctx.overlay
    };
    match SnapshotOverlay::lookup_field_opt(active_overlay, ctx.ir, &snap_id, &subj_id, field) {
        OverlayFieldState::SnapshotMissing => {
            Err(EvalError::usage(format!("unknown snapshot `{snap_id}`")))
        }
        OverlayFieldState::SubjectMissing => Err(EvalError::usage(format!(
            "unknown subject `{subj_id}` in `{snap_id}`"
        ))),
        OverlayFieldState::FieldMissing => Err(EvalError::invalid(format!(
            "subject `{subj_id}` has no field `{field}`"
        ))),
        OverlayFieldState::OverrideKnown(v) => {
            if let Some(prov) = active_overlay.and_then(|ov| ov.provenance(&subj_id, field)) {
                trace.record(prov);
            }
            let resolved = v.resolve_self_snap(&snap_id);
            let subj = &ctx.ir.object_model.snapshots[&snap_id].subjects[&subj_id];
            let norm = match subj.fields.get(field) {
                Some(FieldState::Known { ty, .. } | FieldState::Missing { ty }) => {
                    normalize_value_for_type(&resolved, ty)
                }
                None => resolved.into_owned(),
            };
            Ok(EvalVal::Known(norm))
        }
        OverlayFieldState::OverrideMissing => {
            if let Some(prov) = active_overlay.and_then(|ov| ov.provenance(&subj_id, field)) {
                trace.record(prov);
            }
            let mut missing_slots = BTreeSet::new();
            missing_slots.insert(SlotKey::new(snap_id, subj_id, field));
            Ok(EvalVal::Unknown { missing_slots })
        }
        OverlayFieldState::BaselineKnown(value) => {
            let resolved = value.resolve_self_snap(&snap_id);
            let subj = &ctx.ir.object_model.snapshots[&snap_id].subjects[&subj_id];
            if let Some(FieldState::Known { ty, provenance, .. }) = subj.fields.get(field) {
                trace.record(provenance);
                Ok(EvalVal::Known(normalize_value_for_type(&resolved, ty)))
            } else {
                Ok(EvalVal::Known(resolved.into_owned()))
            }
        }
        OverlayFieldState::BaselineMissing => {
            let subj = &ctx.ir.object_model.snapshots[&snap_id].subjects[&subj_id];
            trace.record(&subj.provenance);
            let mut missing_slots = BTreeSet::new();
            missing_slots.insert(SlotKey::new(snap_id, subj_id, field));
            Ok(EvalVal::Unknown { missing_slots })
        }
    }
}

pub fn eval_view_call(
    ctx: &EvalCtx<'_>,
    view: &IrView,
    args: &[EvalVal],
    trace: &mut EvalTrace,
    depth: usize,
) -> EvalResult<EvalVal> {
    if depth >= MAX_VIEW_DEPTH {
        return Err(EvalError::resource_limit(
            archsig_ir::ResourceLimitInfo::new(
                "max_view_depth",
                MAX_VIEW_DEPTH as u64,
                depth.saturating_add(1) as u64,
            ),
            format!(
                "view recursion limit exceeded ({MAX_VIEW_DEPTH}) at `{}`",
                view.qname
            ),
        ));
    }
    if view.params.len() != args.len() {
        return Err(EvalError::invalid(format!(
            "view `{}` expects {} args, got {}",
            view.qname,
            view.params.len(),
            args.len()
        )));
    }
    let mut sub_env = BTreeMap::new();
    let mut coerced_args = Vec::with_capacity(args.len());
    for ((pname, pty), val) in view.params.iter().zip(args.iter()) {
        let coerced = match val {
            EvalVal::Known(iv) => EvalVal::Known(normalize_value_for_type(iv, pty)),
            EvalVal::Unknown { .. } => val.clone(),
        };
        coerced_args.push(coerced.clone());
        sub_env.insert(pname.clone(), coerced);
    }
    let memo_key: Option<ViewMemoKey> = if EVAL_EXPR_DEPTH.with(|c| c.get()) > 0 {
        Some((
            ctx.ir as *const UnifiedIr as usize,
            ctx.snapshot_id.to_owned(),
            ctx.overlay.map(|p| p as *const SnapshotOverlay as usize),
            ctx.post_overlay
                .map(|p| p as *const SnapshotOverlay as usize),
            ctx.excluded_subjects
                .map(|p| p as *const BTreeSet<String> as usize),
            view.qname.clone(),
            coerced_args,
        ))
    } else {
        None
    };
    if let Some(key) = &memo_key
        && let Some((cached_val, cached_provs)) =
            EVAL_SESSION.with(|s| s.borrow().view_memo.get(key).cloned())
    {
        trace.accessed_provenances.extend(cached_provs);
        return Ok(cached_val);
    }
    let sub_ctx = EvalCtx {
        ir: ctx.ir,
        snapshot_id: ctx.snapshot_id,
        overlay: ctx.overlay,
        post_overlay: ctx.post_overlay,
        control: ctx.control,
        excluded_subjects: ctx.excluded_subjects,
    };
    let mut local_trace = EvalTrace::default();
    let out = eval_expr_mut(
        &sub_ctx,
        &view.body,
        &mut sub_env,
        &mut local_trace,
        depth + 1,
    )?;
    let normalized = match out {
        EvalVal::Known(iv) => EvalVal::Known(normalize_value_for_type(&iv, &view.ret_ty)),
        EvalVal::Unknown { missing_slots } => EvalVal::Unknown { missing_slots },
    };
    trace
        .accessed_provenances
        .extend(local_trace.accessed_provenances.iter().cloned());
    if let Some(key) = memo_key {
        EVAL_SESSION.with(|s| {
            let mut st = s.borrow_mut();
            if st.view_memo.len() < MAX_VIEW_MEMO_ENTRIES {
                st.view_memo
                    .insert(key, (normalized.clone(), local_trace.accessed_provenances));
            }
        });
    }
    Ok(normalized)
}

fn eval_index(
    ctx: &EvalCtx<'_>,
    target: &TypedExpr,
    index: &TypedExpr,
    env: &mut BTreeMap<String, EvalVal>,
    trace: &mut EvalTrace,
    depth: usize,
) -> EvalResult<EvalVal> {
    let tv = eval_expr_mut(ctx, target, env, trace, depth)?;
    let iv = eval_expr_mut(ctx, index, env, trace, depth)?;
    let mut missing = tv.missing_slots();
    missing.extend(iv.missing_slots());
    if !missing.is_empty() {
        return Ok(EvalVal::Unknown {
            missing_slots: missing,
        });
    }
    match (tv.into_ir_value(), iv.into_ir_value()) {
        (Some(IrValue::List(xs)), Some(IrValue::Int(idx))) => {
            let Ok(i) = usize::try_from(idx) else {
                return Err(EvalError::undetermined(
                    UndeterminedCode::ApplicabilityConditionNotMet,
                    "negative or huge list index",
                ));
            };
            xs.get(i).cloned().map(EvalVal::Known).ok_or_else(|| {
                EvalError::undetermined(
                    UndeterminedCode::ApplicabilityConditionNotMet,
                    "list index out of bounds",
                )
            })
        }
        (Some(IrValue::Map(ps)), Some(key)) => {
            if let Some((_, val)) = ps.iter().find(|(k, _)| values_equal(k, &key)) {
                return Ok(EvalVal::Known(val.clone()));
            }
            if let TypedExprKind::FieldAccess {
                target: subj_expr,
                field,
                ..
            } = &target.kind
                && let Ok(EvalVal::Known(IrValue::SubjectRef { snapshot, subject })) =
                    eval_expr_mut(ctx, subj_expr, env, trace, depth)
                && let Some(subj) = ctx
                    .ir
                    .object_model
                    .snapshots
                    .get(&snapshot)
                    .and_then(|s| s.subjects.get(&subject))
                && let Some(mkeys) = subj.missing_map_keys.get(field)
            {
                let key_s = crate::value_ops::format_ir_value(&key);
                let unquoted = key_s.trim_matches('"');
                let subj_key = match &key {
                    IrValue::SubjectRef { subject: ks, .. } => Some(ks.as_str()),
                    _ => None,
                };
                if mkeys.contains(unquoted)
                    || mkeys.contains(&key_s)
                    || subj_key.is_some_and(|ks| mkeys.contains(ks))
                {
                    let slot_k = subj_key.unwrap_or(unquoted);
                    let mut ms = BTreeSet::new();
                    ms.insert(SlotKey::with_map_key(
                        snapshot,
                        subject,
                        field.clone(),
                        slot_k,
                    ));
                    return Ok(EvalVal::Unknown { missing_slots: ms });
                }
            }
            Err(EvalError::undetermined(
                UndeterminedCode::ApplicabilityConditionNotMet,
                "map key not present",
            ))
        }
        _ => Err(EvalError::invalid("invalid index target or key")),
    }
}

fn eval_binary_node(
    ctx: &EvalCtx<'_>,
    op: BinaryOp,
    lhs: &TypedExpr,
    rhs: &TypedExpr,
    env: &mut BTreeMap<String, EvalVal>,
    trace: &mut EvalTrace,
    depth: usize,
) -> EvalResult<EvalVal> {
    match op {
        BinaryOp::And => {
            let lv = eval_expr_mut(ctx, lhs, env, trace, depth)?;
            if matches!(lv, EvalVal::Known(IrValue::Bool(false))) {
                return Ok(EvalVal::Known(IrValue::Bool(false)));
            }
            let rv = eval_expr_mut(ctx, rhs, env, trace, depth)?;
            if matches!(rv, EvalVal::Known(IrValue::Bool(false))) {
                return Ok(EvalVal::Known(IrValue::Bool(false)));
            }
            if matches!(lv, EvalVal::Known(IrValue::Bool(true)))
                && matches!(rv, EvalVal::Known(IrValue::Bool(true)))
            {
                return Ok(EvalVal::Known(IrValue::Bool(true)));
            }
            let mut missing = lv.missing_slots();
            missing.extend(rv.missing_slots());
            Ok(EvalVal::Unknown {
                missing_slots: missing,
            })
        }
        BinaryOp::Or => {
            let lv = eval_expr_mut(ctx, lhs, env, trace, depth)?;
            if matches!(lv, EvalVal::Known(IrValue::Bool(true))) {
                return Ok(EvalVal::Known(IrValue::Bool(true)));
            }
            let rv = eval_expr_mut(ctx, rhs, env, trace, depth)?;
            if matches!(rv, EvalVal::Known(IrValue::Bool(true))) {
                return Ok(EvalVal::Known(IrValue::Bool(true)));
            }
            if matches!(lv, EvalVal::Known(IrValue::Bool(false)))
                && matches!(rv, EvalVal::Known(IrValue::Bool(false)))
            {
                return Ok(EvalVal::Known(IrValue::Bool(false)));
            }
            let mut missing = lv.missing_slots();
            missing.extend(rv.missing_slots());
            Ok(EvalVal::Unknown {
                missing_slots: missing,
            })
        }
        BinaryOp::Implies => {
            let lv = eval_expr_mut(ctx, lhs, env, trace, depth)?;
            if matches!(lv, EvalVal::Known(IrValue::Bool(false))) {
                return Ok(EvalVal::Known(IrValue::Bool(true)));
            }
            let rv = eval_expr_mut(ctx, rhs, env, trace, depth)?;
            if matches!(rv, EvalVal::Known(IrValue::Bool(true))) {
                return Ok(EvalVal::Known(IrValue::Bool(true)));
            }
            if matches!(lv, EvalVal::Known(IrValue::Bool(true)))
                && matches!(rv, EvalVal::Known(IrValue::Bool(false)))
            {
                return Ok(EvalVal::Known(IrValue::Bool(false)));
            }
            let mut missing = lv.missing_slots();
            missing.extend(rv.missing_slots());
            Ok(EvalVal::Unknown {
                missing_slots: missing,
            })
        }
        _ => {
            let lv = eval_expr_mut(ctx, lhs, env, trace, depth)?;
            let rv = eval_expr_mut(ctx, rhs, env, trace, depth)?;
            eval_binary_eager_with_limit(op, lv, rv, ctx.ir.limits.max_bigint_bits)
        }
    }
}

fn eval_if(
    ctx: &EvalCtx<'_>,
    cond: &TypedExpr,
    then_b: &TypedExpr,
    else_b: &TypedExpr,
    env: &mut BTreeMap<String, EvalVal>,
    trace: &mut EvalTrace,
    depth: usize,
) -> EvalResult<EvalVal> {
    match eval_expr_mut(ctx, cond, env, trace, depth)? {
        EvalVal::Known(IrValue::Bool(true)) => eval_expr_mut(ctx, then_b, env, trace, depth),
        EvalVal::Known(IrValue::Bool(false)) => eval_expr_mut(ctx, else_b, env, trace, depth),
        EvalVal::Unknown { mut missing_slots } => {
            let mut eval_branch = |branch: &TypedExpr| -> EvalResult<(Option<EvalVal>, EvalTrace)> {
                let mut btrace = EvalTrace::default();
                let mut benv = env.clone();
                match eval_expr_mut(ctx, branch, &mut benv, &mut btrace, depth) {
                    Ok(v) => Ok((Some(v), btrace)),
                    Err(e @ EvalError::Interrupted { .. }) => Err(e),
                    Err(EvalError::Undetermined {
                        code,
                        missing_slots: ms,
                        ..
                    }) if code != UndeterminedCode::ResourceLimitExceeded => {
                        missing_slots.extend(ms);
                        Ok((None, EvalTrace::default()))
                    }
                    Err(e) => Err(e),
                }
            };
            let (tv_opt, t_trace) = eval_branch(then_b)?;
            let (ev_opt, e_trace) = eval_branch(else_b)?;
            if let (Some(tv), Some(ev)) = (&tv_opt, &ev_opt)
                && let (Some(ti), Some(ei)) =
                    (tv.clone().into_ir_value(), ev.clone().into_ir_value())
                && values_equal(&ti, &ei)
            {
                trace
                    .accessed_provenances
                    .extend(t_trace.accessed_provenances);
                trace
                    .accessed_provenances
                    .extend(e_trace.accessed_provenances);
                return Ok(EvalVal::Known(ti));
            }
            if let Some(tv) = tv_opt {
                missing_slots.extend(tv.missing_slots());
                trace
                    .accessed_provenances
                    .extend(t_trace.accessed_provenances);
            }
            if let Some(ev) = ev_opt {
                missing_slots.extend(ev.missing_slots());
                trace
                    .accessed_provenances
                    .extend(e_trace.accessed_provenances);
            }
            Ok(EvalVal::Unknown { missing_slots })
        }
        _ => Err(EvalError::invalid("`if` condition must be Bool")),
    }
}

fn eval_match(
    ctx: &EvalCtx<'_>,
    scrutinee: &TypedExpr,
    arms: &[TypedMatchArm],
    env: &mut BTreeMap<String, EvalVal>,
    trace: &mut EvalTrace,
    depth: usize,
) -> EvalResult<EvalVal> {
    let sv = eval_expr_mut(ctx, scrutinee, env, trace, depth)?;
    let Some(sval) = sv.clone().into_ir_value() else {
        return Ok(sv);
    };
    for arm in arms {
        let mut arm_binds = BTreeMap::new();
        if match_pattern(&arm.pattern, &sval, &mut arm_binds) {
            if arm_binds.is_empty() {
                return eval_expr_mut(ctx, &arm.body, env, trace, depth);
            }
            let mut saved = Vec::with_capacity(arm_binds.len());
            for (k, v) in arm_binds {
                let prev = env.insert(k.clone(), v);
                saved.push((k, prev));
            }
            let res = eval_expr_mut(ctx, &arm.body, env, trace, depth);
            for (k, prev) in saved.into_iter().rev() {
                restore_binding(env, &k, prev);
            }
            return res;
        }
    }
    Err(EvalError::invalid("non-exhaustive match at runtime"))
}

fn eval_quant(
    ctx: &EvalCtx<'_>,
    q: (QuantKind, &str, &TypedQuantDomain, &TypedExpr),
    env: &mut BTreeMap<String, EvalVal>,
    trace: &mut EvalTrace,
    depth: usize,
) -> EvalResult<EvalVal> {
    let (kind, var, domain, body) = q;
    let elements: Vec<IrValue> = match domain {
        TypedQuantDomain::Collection(col_expr) => {
            match eval_expr_mut(ctx, col_expr, env, trace, depth)? {
                EvalVal::Unknown { missing_slots } => {
                    return Ok(EvalVal::Unknown { missing_slots });
                }
                EvalVal::Known(IrValue::List(xs) | IrValue::Set(xs)) => xs,
                _ => return Err(EvalError::invalid("quantifier domain must be List or Set")),
            }
        }
        TypedQuantDomain::Type(rty) => crate::verify_eval::enumerate_domain_values_filtered(
            ctx.ir,
            ctx.snapshot_id,
            rty,
            ctx.control,
            ctx.excluded_subjects,
        )?,
    };

    let limit = ctx.ir.limits.max_enum_points;
    if elements.len() > limit {
        return Err(EvalError::resource_limit(
            archsig_ir::ResourceLimitInfo::new(
                "max_enum_points",
                limit as u64,
                elements.len() as u64,
            ),
            format!(
                "quantifier domain {} exceeds max_enum_points={limit}",
                elements.len()
            ),
        ));
    }

    let mut missing = BTreeSet::new();
    let mut short_circuit: Option<bool> = None;
    let prev = env.get(var).cloned();
    let res = (|| -> EvalResult<()> {
        for el in elements {
            ctx.check_ctrl()?;
            let q_iters = EVAL_SESSION.with(|s| {
                let mut st = s.borrow_mut();
                st.quant_iters = st.quant_iters.saturating_add(1);
                st.quant_iters
            });
            if q_iters > limit {
                return Err(EvalError::resource_limit(
                    archsig_ir::ResourceLimitInfo::new(
                        "max_enum_points",
                        limit as u64,
                        q_iters as u64,
                    ),
                    format!(
                        "cumulative quantifier iterations ({q_iters}) exceeds max_enum_points={limit}"
                    ),
                ));
            }
            env.insert(var.to_owned(), EvalVal::Known(el));
            let bv = eval_expr_mut(ctx, body, env, trace, depth)?;
            match (kind, bv) {
                (QuantKind::Forall, EvalVal::Known(IrValue::Bool(false))) => {
                    short_circuit = Some(false);
                    return Ok(());
                }
                (QuantKind::Exists, EvalVal::Known(IrValue::Bool(true))) => {
                    short_circuit = Some(true);
                    return Ok(());
                }
                (_, EvalVal::Known(IrValue::Bool(_))) => {}
                (_, EvalVal::Unknown { missing_slots }) => missing.extend(missing_slots),
                _ => return Err(EvalError::invalid("quantifier body must return Bool")),
            }
        }
        Ok(())
    })();
    restore_binding(env, var, prev);
    res?;
    if let Some(b) = short_circuit {
        return Ok(EvalVal::Known(IrValue::Bool(b)));
    }

    if !missing.is_empty() {
        return Ok(EvalVal::Unknown {
            missing_slots: missing,
        });
    }
    Ok(EvalVal::Known(IrValue::Bool(kind == QuantKind::Forall)))
}

pub fn slot_key_to_ir_type(ir: &UnifiedIr, key: &SlotKey) -> String {
    let Some(subj) = ir
        .object_model
        .snapshots
        .get(&key.snapshot)
        .and_then(|s| s.subjects.get(&key.subject))
    else {
        return "Unknown".to_owned();
    };
    let field_ty = subj
        .fields
        .get(&key.field)
        .map(|fs| match fs {
            FieldState::Known { ty, .. } | FieldState::Missing { ty } => ty,
        })
        .and_then(|base_ty| match (&key.map_key, base_ty) {
            (Some(_), ResolvedType::Map(_, val_ty)) => Some(val_ty.as_ref()),
            (Some(_), _) => None,
            (None, ty) => Some(ty),
        });
    field_ty
        .map(format_resolved_type)
        .unwrap_or_else(|| "Unknown".to_owned())
}
