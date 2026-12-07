//! `UnifiedIr` 上の強 Kleene 三値式評価器（`Expr` / `IrView` / `when` ガード対応）。

use crate::error::{EvalError, EvalResult};
use crate::overlay::SnapshotOverlay;
use crate::value_ops::{
    EvalTrace, EvalVal, SlotKey, canonical_ctor_path, eval_binary_eager, eval_pow, eval_rem,
    eval_sum, eval_unary, match_pattern, normalize_value_for_type, values_equal,
};
use archsig_common::control::{Checkpoint, Control};
use archsig_ir::{FieldState, IrRat, IrValue, IrView, UnifiedIr};
use archsig_lang::ast::expr::{BinaryOp, Expr, ExprKind, QuantDomain, QuantKind};
use archsig_lang::ast::types::{DeclRef, PrimitiveType, TypeExprKind};
use num_bigint::BigInt;
use num_integer::Integer;
use std::collections::{BTreeMap, BTreeSet};

const MAX_VIEW_DEPTH: usize = 64;

/// 式評価の読み取り専用コンテキスト。
pub struct EvalCtx<'a> {
    pub ir: &'a UnifiedIr,
    pub snapshot_id: &'a str,
    pub overlay: Option<&'a SnapshotOverlay>,
    pub post_overlay: Option<&'a SnapshotOverlay>,
    pub module_name: &'a str,
    pub using_schemas: &'a [String],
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

    pub fn resolve_view(&self, name: &str, module_opt: Option<&str>) -> Option<&'a IrView> {
        if let Some(m) = module_opt {
            let target_mod = self.ir.visibility_cover.views.keys().find_map(|vq| {
                let (vm, vn) = vq.split_once('.')?;
                if vm == m && vn == name {
                    Some(vq.as_str())
                } else {
                    None
                }
            });
            return target_mod.and_then(|q| self.ir.visibility_cover.views.get(q));
        }
        let local = format!("{}.{name}", self.module_name);
        if let Some(v) = self.ir.visibility_cover.views.get(&local) {
            return Some(v);
        }
        self.ir
            .visibility_cover
            .views
            .values()
            .find(|v| v.name == name)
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
    when_expr: Option<&Expr>,
    body: &Expr,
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
    when_expr: Option<&Expr>,
    body: &Expr,
    env: &BTreeMap<String, EvalVal>,
    trace: &mut EvalTrace,
) -> EvalResult<GuardedEval> {
    let mut local_env = env.clone();
    eval_guarded_formula_classified_mut(ctx, when_expr, body, &mut local_env, trace)
}

/// 強 Kleene 三値論理に従って `when` ガードと本体 `body` を評価する。
pub fn eval_guarded_formula(
    ctx: &EvalCtx<'_>,
    when_expr: Option<&Expr>,
    body: &Expr,
    env: &BTreeMap<String, EvalVal>,
    trace: &mut EvalTrace,
) -> EvalResult<EvalVal> {
    match eval_guarded_formula_classified(ctx, when_expr, body, env, trace)? {
        GuardedEval::NotApplicable => Ok(EvalVal::Known(IrValue::Bool(true))),
        GuardedEval::UnknownGuard { missing_slots } => Ok(EvalVal::Unknown { missing_slots }),
        GuardedEval::Evaluated(v) => Ok(v),
    }
}

/// `Expr` を型・未観測分離の下で評価する。
pub fn eval_expr(
    ctx: &EvalCtx<'_>,
    expr: &Expr,
    env: &BTreeMap<String, EvalVal>,
    trace: &mut EvalTrace,
    depth: usize,
) -> EvalResult<EvalVal> {
    let mut local_env = env.clone();
    eval_expr_mut(ctx, expr, &mut local_env, trace, depth)
}

/// `Expr` を可変環境の in-place 保存／復元で評価する（反復ごとの `env.clone()` を抑止）。
pub fn eval_expr_mut(
    ctx: &EvalCtx<'_>,
    expr: &Expr,
    env: &mut BTreeMap<String, EvalVal>,
    trace: &mut EvalTrace,
    depth: usize,
) -> EvalResult<EvalVal> {
    ctx.check_ctrl()?;
    match &expr.kind {
        ExprKind::Unit => Ok(EvalVal::Known(IrValue::Unit)),
        ExprKind::Bool(b) => Ok(EvalVal::Known(IrValue::Bool(*b))),
        ExprKind::String(s) => Ok(EvalVal::Known(IrValue::Str(s.clone()))),
        ExprKind::Int(n) => Ok(EvalVal::LitInt(n.clone())),
        ExprKind::Rat { num, den } => Ok(EvalVal::Known(IrValue::Rat(IrRat::new(
            num.clone(),
            den.clone(),
        )))),
        ExprKind::Fp(fp) => {
            let m = BigInt::from(fp.modulus.clone());
            Ok(EvalVal::Known(IrValue::Fp {
                value: fp.value.mod_floor(&m),
                modulus: fp.modulus.clone(),
            }))
        }
        ExprKind::None => Ok(EvalVal::Known(IrValue::None)),
        ExprKind::Some(inner) => match eval_expr_mut(ctx, inner, env, trace, depth)? {
            EvalVal::Unknown { missing_slots } => Ok(EvalVal::Unknown { missing_slots }),
            EvalVal::LitInt(n) => Ok(EvalVal::Known(IrValue::Some(Box::new(IrValue::Int(n))))),
            EvalVal::Known(v) => Ok(EvalVal::Known(IrValue::Some(Box::new(v)))),
        },
        ExprKind::Var(name) => {
            if let Some(v) = env.get(name) {
                return Ok(v.clone());
            }
            if let Some(view) = ctx.resolve_view(name, None) {
                return eval_view_call(ctx, view, &[], trace, depth);
            }
            Err(EvalError::invalid(format!("unbound variable `{name}`")))
        }
        ExprKind::Ctor(tr) => Ok(EvalVal::Known(IrValue::Ctor {
            path: canonical_ctor_path(&tr.joined(), ctx.using_schemas, ctx.ir),
            args: Vec::new(),
        })),
        ExprKind::QualDecl(dref) => eval_qual_decl_call(ctx, dref, &[], trace, depth),
        ExprKind::Annotated { expr: inner, ty } => {
            if let (ExprKind::Some(sub), TypeExprKind::Option(inner_ty)) = (&inner.kind, &ty.kind) {
                return match eval_expr_mut(ctx, sub, env, trace, depth)? {
                    EvalVal::Unknown { missing_slots } => Ok(EvalVal::Unknown { missing_slots }),
                    sv => {
                        let norm = apply_type_annotation(sv, &inner_ty.kind);
                        match norm.into_ir_value() {
                            Some(iv) => Ok(EvalVal::Known(IrValue::Some(Box::new(iv)))),
                            None => Ok(EvalVal::Unknown {
                                missing_slots: BTreeSet::new(),
                            }),
                        }
                    }
                };
            }
            let v = eval_expr_mut(ctx, inner, env, trace, depth)?;
            Ok(apply_type_annotation(v, &ty.kind))
        }
        ExprKind::Tuple(xs) => eval_seq(ctx, xs, env, trace, depth, IrValue::Tuple),
        ExprKind::ListLit(xs) => eval_seq(ctx, xs, env, trace, depth, IrValue::List),
        ExprKind::SetLit(xs) => eval_seq(ctx, xs, env, trace, depth, |mut ys| {
            ys.sort();
            ys.dedup();
            IrValue::Set(ys)
        }),
        ExprKind::ListComp {
            elem,
            var,
            iter,
            filter,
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
        ExprKind::SetComp {
            elem,
            var,
            iter,
            filter,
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
        ExprKind::OwnedAll { target, owner } => {
            eval_owned_all(ctx, &target.joined(), owner, env, trace, depth)
        }
        ExprKind::Count(inner) => match eval_expr_mut(ctx, inner, env, trace, depth)? {
            EvalVal::Unknown { missing_slots } => Ok(EvalVal::Unknown { missing_slots }),
            EvalVal::Known(IrValue::List(xs) | IrValue::Set(xs)) => {
                Ok(EvalVal::Known(IrValue::Int((xs.len() as u64).into())))
            }
            _ => Err(EvalError::invalid("`count` requires List or Set")),
        },
        ExprKind::Sum(inner) => {
            let v = eval_expr_mut(ctx, inner, env, trace, depth)?;
            eval_sum(v)
        }
        ExprKind::Rem {
            expr: inner,
            modulus,
        } => {
            let v = eval_expr_mut(ctx, inner, env, trace, depth)?;
            eval_rem(v, modulus)
        }
        ExprKind::FieldAccess {
            target,
            field,
            primed,
        } => eval_field_access(ctx, target, field, *primed, env, trace, depth),
        ExprKind::TupleIndex { target, index } => {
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
        ExprKind::Call { callee, args } => eval_call(ctx, callee, args, env, trace, depth),
        ExprKind::Index { target, index } => eval_index(ctx, target, index, env, trace, depth),
        ExprKind::Pow { base, exp } => {
            let v = eval_expr_mut(ctx, base, env, trace, depth)?;
            eval_pow(v, *exp)
        }
        ExprKind::Unary { op, expr: inner } => {
            let v = eval_expr_mut(ctx, inner, env, trace, depth)?;
            eval_unary(*op, v)
        }
        ExprKind::Binary { op, lhs, rhs } => {
            eval_binary_node(ctx, *op, lhs, rhs, env, trace, depth)
        }
        ExprKind::Let { name, value, body } => {
            let bound = eval_expr_mut(ctx, value, env, trace, depth)?;
            let prev = env.insert(name.clone(), bound);
            let res = eval_expr_mut(ctx, body, env, trace, depth);
            restore_binding(env, name, prev);
            res
        }
        ExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => eval_if(ctx, cond, then_branch, else_branch, env, trace, depth),
        ExprKind::Match { scrutinee, arms } => eval_match(ctx, scrutinee, arms, env, trace, depth),
        ExprKind::Quant {
            kind,
            var,
            domain,
            body,
        } => eval_quant(ctx, (*kind, var, domain, body), env, trace, depth),
    }
}

fn eval_seq(
    ctx: &EvalCtx<'_>,
    xs: &[Expr],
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
                    vals.push(iv);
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
    elem: &'a Expr,
    var: &'a str,
    iter: &'a Expr,
    filter: Option<&'a Expr>,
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
                        out.push(iv);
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
    owner: &Expr,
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
        if let Some(subj) = snap.subjects.get(sid) {
            let same_ty = subj.type_qname == target_ty
                || subj
                    .type_qname
                    .strip_suffix(target_ty)
                    .is_some_and(|prefix| prefix.ends_with('.'));
            if same_ty {
                trace.record(&subj.provenance);
                matched.push(IrValue::SubjectRef {
                    snapshot: snap_id.clone(),
                    subject: sid.clone(),
                });
            }
        }
    }
    Ok(EvalVal::Known(IrValue::Set(matched)))
}

fn apply_type_annotation(v: EvalVal, kind: &TypeExprKind) -> EvalVal {
    match (v, kind) {
        (EvalVal::LitInt(n), TypeExprKind::Primitive(PrimitiveType::Q)) => {
            EvalVal::Known(IrValue::Rat(IrRat::new(n, 1.into())))
        }
        (EvalVal::LitInt(n), TypeExprKind::Primitive(PrimitiveType::Z)) => {
            EvalVal::Known(IrValue::Int(n))
        }
        (EvalVal::LitInt(n), TypeExprKind::Primitive(PrimitiveType::Fp(p))) => {
            let m = BigInt::from(p.clone());
            EvalVal::Known(IrValue::Fp {
                value: n.mod_floor(&m),
                modulus: p.clone(),
            })
        }
        (other, _) => other,
    }
}

fn eval_field_access(
    ctx: &EvalCtx<'_>,
    target: &Expr,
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
    let snap = ctx
        .ir
        .object_model
        .snapshots
        .get(&snap_id)
        .ok_or_else(|| EvalError::usage(format!("unknown snapshot `{snap_id}`")))?;
    let subj = snap
        .subjects
        .get(&subj_id)
        .ok_or_else(|| EvalError::usage(format!("unknown subject `{subj_id}` in `{snap_id}`")))?;

    let active_overlay = if post {
        ctx.post_overlay.or(ctx.overlay)
    } else {
        ctx.overlay
    };
    if let Some(ov) = active_overlay
        && (ov.snapshot_id.is_none() || ov.snapshot_id.as_deref() == Some(snap_id.as_str()))
        && let Some(val) = ov.overrides.get(&(subj_id.clone(), field.to_owned()))
    {
        if let Some(prov) = ov
            .override_provenance
            .get(&(subj_id.clone(), field.to_owned()))
        {
            trace.record(prov);
        }
        return match val {
            IrValue::Missing => {
                let mut missing_slots = BTreeSet::new();
                missing_slots.insert((snap_id, subj_id, field.to_owned()));
                Ok(EvalVal::Unknown { missing_slots })
            }
            v => {
                let fty = match subj.fields.get(field) {
                    Some(FieldState::Known { ty, .. } | FieldState::Missing { ty }) => Some(ty),
                    None => None,
                };
                let norm = match fty {
                    Some(t) => normalize_value_for_type(v, t),
                    None => v.clone(),
                };
                Ok(EvalVal::Known(norm))
            }
        };
    }

    match subj.fields.get(field) {
        Some(FieldState::Known {
            value,
            ty,
            provenance,
        }) => {
            trace.record(provenance);
            match value {
                IrValue::Missing => {
                    let mut missing_slots = BTreeSet::new();
                    missing_slots.insert((snap_id, subj_id, field.to_owned()));
                    Ok(EvalVal::Unknown { missing_slots })
                }
                v => Ok(EvalVal::Known(normalize_value_for_type(v, ty))),
            }
        }
        Some(FieldState::Missing { .. }) => {
            trace.record(&subj.provenance);
            let mut missing_slots = BTreeSet::new();
            missing_slots.insert((snap_id, subj_id, field.to_owned()));
            Ok(EvalVal::Unknown { missing_slots })
        }
        None => Err(EvalError::invalid(format!(
            "subject `{subj_id}` has no field `{field}`"
        ))),
    }
}

fn eval_call(
    ctx: &EvalCtx<'_>,
    callee: &Expr,
    args: &[Expr],
    env: &mut BTreeMap<String, EvalVal>,
    trace: &mut EvalTrace,
    depth: usize,
) -> EvalResult<EvalVal> {
    let mut evaluated_args = Vec::with_capacity(args.len());
    for a in args {
        evaluated_args.push(eval_expr_mut(ctx, a, env, trace, depth)?);
    }
    match &callee.kind {
        ExprKind::Var(name) => {
            if let Some(view) = ctx.resolve_view(name, None) {
                return eval_view_call(ctx, view, &evaluated_args, trace, depth);
            }
            Err(EvalError::invalid(format!("unknown callee `{name}`")))
        }
        ExprKind::QualDecl(dref) => eval_qual_decl_call(ctx, dref, &evaluated_args, trace, depth),
        ExprKind::Ctor(tr) => {
            let mut missing = BTreeSet::new();
            let mut ir_args = Vec::with_capacity(evaluated_args.len());
            for av in evaluated_args {
                match av {
                    EvalVal::Unknown { missing_slots } => missing.extend(missing_slots),
                    v => {
                        if let Some(iv) = v.into_ir_value() {
                            ir_args.push(iv);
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
                path: canonical_ctor_path(&tr.joined(), ctx.using_schemas, ctx.ir),
                args: ir_args,
            }))
        }
        _ => Err(EvalError::invalid("unsupported call target in evaluator")),
    }
}

fn eval_qual_decl_call(
    ctx: &EvalCtx<'_>,
    dref: &DeclRef,
    args: &[EvalVal],
    trace: &mut EvalTrace,
    depth: usize,
) -> EvalResult<EvalVal> {
    let Some(view) = ctx.resolve_view(&dref.name, dref.module.as_deref()) else {
        return Err(EvalError::invalid(format!(
            "unknown qualified view `{}`",
            dref.joined()
        )));
    };
    eval_view_call(ctx, view, args, trace, depth)
}

pub fn eval_view_call(
    ctx: &EvalCtx<'_>,
    view: &IrView,
    args: &[EvalVal],
    trace: &mut EvalTrace,
    depth: usize,
) -> EvalResult<EvalVal> {
    if depth >= MAX_VIEW_DEPTH {
        return Err(EvalError::invalid(format!(
            "view recursion limit exceeded at `{}`",
            view.qname
        )));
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
    for ((pname, pty), val) in view.params.iter().zip(args.iter()) {
        let coerced = match (val, pty) {
            (EvalVal::LitInt(n), archsig_lang::check::schema::ResolvedType::Q) => {
                EvalVal::Known(IrValue::Rat(IrRat::new(n.clone(), 1.into())))
            }
            _ => val.clone(),
        };
        sub_env.insert(pname.clone(), coerced);
    }
    let sub_ctx = EvalCtx {
        ir: ctx.ir,
        snapshot_id: ctx.snapshot_id,
        overlay: ctx.overlay,
        post_overlay: ctx.post_overlay,
        module_name: &view.module,
        using_schemas: ctx.using_schemas,
        control: ctx.control,
        excluded_subjects: ctx.excluded_subjects,
    };
    let out = eval_expr_mut(&sub_ctx, &view.raw_ast.body, &mut sub_env, trace, depth + 1)?;
    match (&out, &view.ret_ty) {
        (EvalVal::LitInt(n), archsig_lang::check::schema::ResolvedType::Q) => Ok(EvalVal::Known(
            IrValue::Rat(IrRat::new(n.clone(), 1.into())),
        )),
        _ => Ok(out),
    }
}

fn eval_index(
    ctx: &EvalCtx<'_>,
    target: &Expr,
    index: &Expr,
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
                return Err(EvalError::invalid("negative or huge list index"));
            };
            xs.get(i)
                .cloned()
                .map(EvalVal::Known)
                .ok_or_else(|| EvalError::invalid("list index out of bounds"))
        }
        (Some(IrValue::Map(ps)), Some(key)) => {
            if let Some((_, val)) = ps.iter().find(|(k, _)| values_equal(k, &key)) {
                return Ok(EvalVal::Known(val.clone()));
            }
            if let ExprKind::FieldAccess {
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
                if mkeys.contains(unquoted) || mkeys.contains(&key_s) {
                    let mut ms = BTreeSet::new();
                    ms.insert((snapshot, subject, format!("{field}[{unquoted}]")));
                    return Ok(EvalVal::Unknown { missing_slots: ms });
                }
            }
            Err(EvalError::invalid("map key not present"))
        }
        _ => Err(EvalError::invalid("invalid index target or key")),
    }
}

fn eval_binary_node(
    ctx: &EvalCtx<'_>,
    op: BinaryOp,
    lhs: &Expr,
    rhs: &Expr,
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
            eval_binary_eager(op, lv, rv)
        }
    }
}

fn eval_if(
    ctx: &EvalCtx<'_>,
    cond: &Expr,
    then_b: &Expr,
    else_b: &Expr,
    env: &mut BTreeMap<String, EvalVal>,
    trace: &mut EvalTrace,
    depth: usize,
) -> EvalResult<EvalVal> {
    match eval_expr_mut(ctx, cond, env, trace, depth)? {
        EvalVal::Known(IrValue::Bool(true)) => eval_expr_mut(ctx, then_b, env, trace, depth),
        EvalVal::Known(IrValue::Bool(false)) => eval_expr_mut(ctx, else_b, env, trace, depth),
        EvalVal::Unknown { mut missing_slots } => {
            let tv = eval_expr_mut(ctx, then_b, env, trace, depth)?;
            let ev = eval_expr_mut(ctx, else_b, env, trace, depth)?;
            if let (Some(ti), Some(ei)) = (tv.clone().into_ir_value(), ev.clone().into_ir_value())
                && values_equal(&ti, &ei)
            {
                return Ok(EvalVal::Known(ti));
            }
            missing_slots.extend(tv.missing_slots());
            missing_slots.extend(ev.missing_slots());
            Ok(EvalVal::Unknown { missing_slots })
        }
        _ => Err(EvalError::invalid("`if` condition must be Bool")),
    }
}

fn eval_match(
    ctx: &EvalCtx<'_>,
    scrutinee: &Expr,
    arms: &[archsig_lang::ast::expr::MatchArm],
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
    q: (QuantKind, &str, &QuantDomain, &Expr),
    env: &mut BTreeMap<String, EvalVal>,
    trace: &mut EvalTrace,
    depth: usize,
) -> EvalResult<EvalVal> {
    let (kind, var, domain, body) = q;
    let elements: Vec<IrValue> = match domain {
        QuantDomain::Collection(col_expr) => {
            match eval_expr_mut(ctx, col_expr, env, trace, depth)? {
                EvalVal::Unknown { missing_slots } => {
                    return Ok(EvalVal::Unknown { missing_slots });
                }
                EvalVal::Known(IrValue::List(xs) | IrValue::Set(xs)) => xs,
                _ => return Err(EvalError::invalid("quantifier domain must be List or Set")),
            }
        }
        QuantDomain::Type(ty_expr) => {
            let rty = crate::verify_eval::resolve_quant_type(ty_expr, ctx.using_schemas, ctx.ir)?;
            crate::verify_eval::enumerate_domain_values_filtered(
                ctx.ir,
                ctx.snapshot_id,
                &rty,
                ctx.control,
                ctx.excluded_subjects,
            )?
        }
    };

    let limit = ctx.ir.limits.max_enum_points;
    if elements.len() > limit {
        return Err(EvalError::Undetermined {
            code: archsig_ir::UndeterminedCode::ResourceLimitExceeded,
            detail: format!(
                "quantifier domain {} exceeds max_enum_points={limit}",
                elements.len()
            ),
            missing_slots: BTreeSet::new(),
        });
    }

    let mut missing = BTreeSet::new();
    let mut short_circuit: Option<bool> = None;
    let prev = env.get(var).cloned();
    let res = (|| -> EvalResult<()> {
        for el in elements {
            ctx.check_ctrl()?;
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
    ir.object_model
        .snapshots
        .get(&key.0)
        .and_then(|s| s.subjects.get(&key.1))
        .and_then(|subj| subj.fields.get(&key.2))
        .map(|fs| match fs {
            FieldState::Known { ty, .. } | FieldState::Missing { ty } => {
                archsig_lang::digest::format_resolved_type(ty)
            }
        })
        .unwrap_or_else(|| "Unknown".to_owned())
}
