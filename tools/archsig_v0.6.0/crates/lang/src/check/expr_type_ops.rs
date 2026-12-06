//! `Expr` 型検査の演算子・呼出・インデックス・コンストラクタ補助。

use crate::ast::expr::{BinaryOp, Expr, ExprKind};
use crate::ast::types::TypeRef;
use crate::check::expr_type::{ExprCheckEnv, ViewSig, check_expr, is_int_literal};
use crate::check::pattern::resolve_ctor_short_name;
use crate::check::schema::{ResolvedType, resolve_type_ref_in_schemas, span_err};
use crate::error::LangResult;
use crate::span::{SourceFile, Span};

pub(crate) fn check_ctor_value(
    tr: &TypeRef,
    args: &[Expr],
    expected: Option<&ResolvedType>,
    span: Span,
    env: &mut ExprCheckEnv<'_>,
    files: &[SourceFile],
) -> LangResult<ResolvedType> {
    let (data_q, ctor_name) = match tr.segments.as_slice() {
        [cname] => {
            if let Some(ResolvedType::Data(dq)) = expected {
                (dq.clone(), cname.clone())
            } else {
                let mut matches = Vec::new();
                for s in env.using_schemas {
                    for d in env.catalog.data_types.values() {
                        if &d.schema == s && d.ctors.iter().any(|c| &c.name == cname) {
                            matches.push(d.qname.clone());
                        }
                    }
                }
                match matches.len() {
                    1 => (matches.into_iter().next().unwrap(), cname.clone()),
                    0 => {
                        return Err(span_err(
                            files,
                            span,
                            "unknown_constructor",
                            format!("unknown constructor `{cname}`"),
                        ));
                    }
                    _ => {
                        return Err(span_err(
                            files,
                            span,
                            "ambiguous_constructor",
                            format!("constructor `{cname}` is ambiguous: {}", matches.join(", ")),
                        ));
                    }
                }
            }
        }
        [dname, cname] => {
            let d_tr = TypeRef {
                segments: vec![dname.clone()],
                span: tr.span,
            };
            let dq = resolve_type_ref_in_schemas(&d_tr, env.using_schemas, env.catalog, files)?;
            (dq, cname.clone())
        }
        [sname, dname, cname] => {
            let d_tr = TypeRef {
                segments: vec![sname.clone(), dname.clone()],
                span: tr.span,
            };
            let dq = resolve_type_ref_in_schemas(&d_tr, env.using_schemas, env.catalog, files)?;
            (dq, cname.clone())
        }
        _ => {
            return Err(span_err(
                files,
                span,
                "invalid_constructor",
                format!("invalid constructor reference `{}`", tr.joined()),
            ));
        }
    };
    let Some(data) = env.catalog.data_types.get(&data_q) else {
        return Err(span_err(
            files,
            span,
            "unknown_type",
            format!("`{data_q}` is not a `data` type"),
        ));
    };
    let short = resolve_ctor_short_name(
        &TypeRef {
            segments: vec![ctor_name],
            span: tr.span,
        },
        &data_q,
        env.using_schemas,
        span,
        files,
    )?;
    let Some(ctor) = data.ctors.iter().find(|c| c.name == short) else {
        return Err(span_err(
            files,
            span,
            "unknown_constructor",
            format!("data `{data_q}` has no constructor `{short}`"),
        ));
    };
    if ctor.args.len() != args.len() {
        return Err(span_err(
            files,
            span,
            "constructor_arity_mismatch",
            format!(
                "constructor `{}` expects {} arguments, got {}",
                ctor.qname,
                ctor.args.len(),
                args.len()
            ),
        ));
    }
    for (arg_expr, exp_ty) in args.iter().zip(&ctor.args) {
        let act = check_expr(arg_expr, Some(exp_ty), env, files)?;
        if &act != exp_ty {
            return Err(span_err(
                files,
                arg_expr.span,
                "type_mismatch",
                format!("constructor argument expects `{exp_ty:?}`, got `{act:?}`"),
            ));
        }
    }
    Ok(ResolvedType::Data(data_q))
}

pub(crate) fn check_call(
    callee: &Expr,
    args: &[Expr],
    expected: Option<&ResolvedType>,
    span: Span,
    env: &mut ExprCheckEnv<'_>,
    files: &[SourceFile],
) -> LangResult<ResolvedType> {
    match &callee.kind {
        ExprKind::Ctor(tr) => check_ctor_value(tr, args, expected, span, env, files),
        ExprKind::QualDecl(dref) => {
            if !env.allow_views {
                return Err(span_err(
                    files,
                    span,
                    "law_ref_in_archmap_forbidden",
                    format!("ArchMap cannot call Law view `{}`", dref.joined()),
                ));
            }
            let sig = resolve_view_sig(&dref.module, &dref.name, env, span, files)?;
            check_call_args(&sig.qname, &sig.params, args, span, env, files)?;
            Ok(sig.ret)
        }
        ExprKind::Var(name) => {
            if let Some(ty) = env.vars.get(name).cloned() {
                let ResolvedType::Fn { params, ret } = ty else {
                    return Err(span_err(
                        files,
                        span,
                        "not_callable",
                        format!("variable `{name}` has type `{ty:?}`, which is not callable"),
                    ));
                };
                check_call_args(name, &params, args, span, env, files)?;
                return Ok(*ret);
            }
            if env.allow_views {
                let sig = resolve_view_sig(&None, name, env, span, files)?;
                check_call_args(&sig.qname, &sig.params, args, span, env, files)?;
                return Ok(sig.ret);
            }
            Err(span_err(
                files,
                span,
                "unknown_identifier",
                format!("unknown function `{name}`"),
            ))
        }
        _ => {
            let cty = check_expr(callee, None, env, files)?;
            let ResolvedType::Fn { params, ret } = cty else {
                return Err(span_err(
                    files,
                    span,
                    "not_callable",
                    format!("expression of type `{cty:?}` is not callable"),
                ));
            };
            check_call_args("fn", &params, args, span, env, files)?;
            Ok(*ret)
        }
    }
}

fn check_call_args(
    fn_name: &str,
    params: &[ResolvedType],
    args: &[Expr],
    span: Span,
    env: &mut ExprCheckEnv<'_>,
    files: &[SourceFile],
) -> LangResult<()> {
    if params.len() != args.len() {
        return Err(span_err(
            files,
            span,
            "arity_mismatch",
            format!(
                "`{fn_name}` expects {} arguments, got {}",
                params.len(),
                args.len()
            ),
        ));
    }
    for (arg_e, p_ty) in args.iter().zip(params.iter()) {
        let a_ty = check_expr(arg_e, Some(p_ty), env, files)?;
        if &a_ty != p_ty {
            return Err(span_err(
                files,
                arg_e.span,
                "type_mismatch",
                format!("argument to `{fn_name}` expects `{p_ty:?}`, got `{a_ty:?}`"),
            ));
        }
    }
    Ok(())
}

pub(crate) fn resolve_view_sig(
    module: &Option<String>,
    name: &str,
    env: &ExprCheckEnv<'_>,
    span: Span,
    files: &[SourceFile],
) -> LangResult<ViewSig> {
    if let Some(m) = module {
        let target = env.view_aliases.get(m).map(String::as_str).unwrap_or(m);
        let q = format!("{target}.{name}");
        env.views
            .get(&q)
            .cloned()
            .ok_or_else(|| span_err(files, span, "unknown_view", format!("unknown view `{q}`")))
    } else {
        env.views.get(name).cloned().ok_or_else(|| {
            span_err(
                files,
                span,
                "unknown_view",
                format!("unknown view or identifier `{name}`"),
            )
        })
    }
}

pub(crate) fn check_index(
    target: &Expr,
    index: &Expr,
    span: Span,
    env: &mut ExprCheckEnv<'_>,
    files: &[SourceFile],
) -> LangResult<ResolvedType> {
    let t_ty = check_expr(target, None, env, files)?;
    match t_ty {
        ResolvedType::List(elem) => {
            let i_ty = check_expr(index, Some(&ResolvedType::Z), env, files)?;
            if i_ty != ResolvedType::Z {
                return Err(span_err(
                    files,
                    index.span,
                    "type_mismatch",
                    format!("`List` index must have type `Z`, found `{i_ty:?}`"),
                ));
            }
            Ok(*elem)
        }
        ResolvedType::Map(k, v) => {
            let i_ty = check_expr(index, Some(&k), env, files)?;
            if i_ty != *k {
                return Err(span_err(
                    files,
                    index.span,
                    "type_mismatch",
                    format!("`Map` index expects `{k:?}`, found `{i_ty:?}`"),
                ));
            }
            Ok(*v)
        }
        _ => Err(span_err(
            files,
            span,
            "type_mismatch",
            format!("cannot index value of type `{t_ty:?}`"),
        )),
    }
}

pub(crate) fn check_binary(
    op: BinaryOp,
    lhs: &Expr,
    rhs: &Expr,
    expected: Option<&ResolvedType>,
    span: Span,
    env: &mut ExprCheckEnv<'_>,
    files: &[SourceFile],
) -> LangResult<ResolvedType> {
    match op {
        BinaryOp::Implies | BinaryOp::Or | BinaryOp::And => {
            let lt = check_expr(lhs, Some(&ResolvedType::Bool), env, files)?;
            let rt = check_expr(rhs, Some(&ResolvedType::Bool), env, files)?;
            if lt != ResolvedType::Bool || rt != ResolvedType::Bool {
                return Err(span_err(
                    files,
                    span,
                    "type_mismatch",
                    format!("logical operator expects `Bool`, found `{lt:?}` and `{rt:?}`"),
                ));
            }
            Ok(ResolvedType::Bool)
        }
        BinaryOp::In => {
            let rt = check_expr(rhs, None, env, files)?;
            let expected_elem = match &rt {
                ResolvedType::Set(t) | ResolvedType::List(t) => t.as_ref().clone(),
                ResolvedType::Map(k, _) => k.as_ref().clone(),
                _ => {
                    return Err(span_err(
                        files,
                        rhs.span,
                        "type_mismatch",
                        format!(
                            "`in` right-hand side must be `Set`, `List`, or `Map`, found `{rt:?}`"
                        ),
                    ));
                }
            };
            let lt = check_expr(lhs, Some(&expected_elem), env, files)?;
            if lt != expected_elem {
                return Err(span_err(
                    files,
                    lhs.span,
                    "type_mismatch",
                    format!("`in` left-hand side `{lt:?}` does not match `{expected_elem:?}`"),
                ));
            }
            Ok(ResolvedType::Bool)
        }
        BinaryOp::Eq
        | BinaryOp::NotEq
        | BinaryOp::Lt
        | BinaryOp::LtEq
        | BinaryOp::Gt
        | BinaryOp::GtEq => {
            let (lt, rt) = check_pair_with_q_literal_inference(lhs, rhs, None, env, files)?;
            if lt != rt {
                return Err(span_err(
                    files,
                    span,
                    "coeff_domain_mismatch",
                    format!("cannot compare `{lt:?}` and `{rt:?}` without matching types"),
                ));
            }
            let is_order = matches!(
                op,
                BinaryOp::Lt | BinaryOp::LtEq | BinaryOp::Gt | BinaryOp::GtEq
            );
            if is_order {
                match &lt {
                    ResolvedType::Z | ResolvedType::Q => Ok(ResolvedType::Bool),
                    _ => Err(span_err(
                        files,
                        span,
                        "type_mismatch",
                        format!("ordering comparison is only valid for `Z` or `Q`, found `{lt:?}`"),
                    )),
                }
            } else {
                if lt.contains_fn() {
                    return Err(span_err(
                        files,
                        span,
                        "type_mismatch",
                        "cannot compare function values for equality",
                    ));
                }
                Ok(ResolvedType::Bool)
            }
        }
        BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul => {
            let arith_exp = match expected {
                Some(t @ (ResolvedType::Z | ResolvedType::Q | ResolvedType::Fp(_))) => Some(t),
                _ => None,
            };
            let (lt, rt) = check_pair_with_q_literal_inference(lhs, rhs, arith_exp, env, files)?;
            if lt != rt {
                return Err(span_err(
                    files,
                    span,
                    "coeff_domain_mismatch",
                    format!("arithmetic cannot mix `{lt:?}` and `{rt:?}`"),
                ));
            }
            match &lt {
                ResolvedType::Z | ResolvedType::Q | ResolvedType::Fp(_) => Ok(lt),
                _ => Err(span_err(
                    files,
                    span,
                    "type_mismatch",
                    format!("arithmetic requires `Z`, `Q`, or `Fp(p)`, found `{lt:?}`"),
                )),
            }
        }
    }
}

fn check_pair_with_q_literal_inference(
    lhs: &Expr,
    rhs: &Expr,
    expected: Option<&ResolvedType>,
    env: &mut ExprCheckEnv<'_>,
    files: &[SourceFile],
) -> LangResult<(ResolvedType, ResolvedType)> {
    if is_int_literal(lhs) && !is_int_literal(rhs) {
        let rt = check_expr(rhs, expected, env, files)?;
        let lt = check_expr(lhs, Some(&rt), env, files)?;
        Ok((lt, rt))
    } else {
        let lt = check_expr(lhs, expected, env, files)?;
        let rt = check_expr(rhs, Some(&lt), env, files)?;
        Ok((lt, rt))
    }
}
