//! `Expr` 型検査：コンストラクタ値・関数/View 呼出検査。

use super::{ExprCheckEnv, ViewSig, check_expr, types_ref_compatible};
use crate::ast::expr::{Expr, ExprKind};
use crate::ast::types::TypeRef;
use crate::check::pattern::resolve_ctor_short_name;
use crate::check::schema::{ResolvedType, resolve_type_ref_in_schemas, span_err};
use crate::digest::format_resolved_type as fmt_ty;
use crate::error::LangResult;
use crate::span::{SourceFile, Span};
use crate::typed::{TypedExpr, TypedExprKind};

pub(crate) fn check_ctor_value(
    tr: &TypeRef,
    args: &[Expr],
    expected: Option<&ResolvedType>,
    span: Span,
    env: &mut ExprCheckEnv<'_>,
    files: &[SourceFile],
) -> LangResult<TypedExpr> {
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
    let mut typed_args = Vec::with_capacity(args.len());
    for (arg_expr, exp_ty) in args.iter().zip(&ctor.args) {
        let act = check_expr(arg_expr, Some(exp_ty), env, files)?;
        if &act.ty != exp_ty {
            return Err(span_err(
                files,
                arg_expr.span,
                "type_mismatch",
                format!(
                    "constructor argument expects `{}`, got `{}`",
                    fmt_ty(exp_ty),
                    fmt_ty(&act.ty)
                ),
            ));
        }
        typed_args.push(act);
    }
    Ok(TypedExpr {
        kind: TypedExprKind::Ctor {
            data_qname: data_q.clone(),
            ctor_qname: ctor.qname.clone(),
            ctor_short: ctor.name.clone(),
            args: typed_args,
        },
        ty: ResolvedType::Data(data_q),
    })
}

pub(crate) fn check_call(
    callee: &Expr,
    args: &[Expr],
    expected: Option<&ResolvedType>,
    span: Span,
    env: &mut ExprCheckEnv<'_>,
    files: &[SourceFile],
) -> LangResult<TypedExpr> {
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
            let (typed_args, subst) = check_call_args(
                &sig.qname,
                Some(&sig.param_names),
                &sig.params,
                args,
                span,
                env,
                files,
            )?;
            Ok(TypedExpr {
                kind: TypedExprKind::ViewCall {
                    view_qname: sig.qname,
                    args: typed_args,
                },
                ty: sig.ret.map_owners(&mut |o| subst.get(o).cloned()),
            })
        }
        ExprKind::Var(name) => {
            if let Some(ty) = env.vars.get(name).cloned() {
                let ResolvedType::Fn { params, ret } = ty.clone() else {
                    return Err(span_err(
                        files,
                        span,
                        "not_callable",
                        format!(
                            "variable `{name}` has type `{}`, which is not callable",
                            fmt_ty(&ty)
                        ),
                    ));
                };
                let (typed_args, _) = check_call_args(name, None, &params, args, span, env, files)?;
                return Ok(TypedExpr {
                    kind: TypedExprKind::FnCall {
                        callee: Box::new(TypedExpr {
                            kind: TypedExprKind::Var(name.clone()),
                            ty,
                        }),
                        args: typed_args,
                    },
                    ty: *ret,
                });
            }
            if env.allow_views {
                let sig = resolve_view_sig(&None, name, env, span, files)?;
                let (typed_args, subst) = check_call_args(
                    &sig.qname,
                    Some(&sig.param_names),
                    &sig.params,
                    args,
                    span,
                    env,
                    files,
                )?;
                return Ok(TypedExpr {
                    kind: TypedExprKind::ViewCall {
                        view_qname: sig.qname,
                        args: typed_args,
                    },
                    ty: sig.ret.map_owners(&mut |o| subst.get(o).cloned()),
                });
            }
            Err(span_err(
                files,
                span,
                "unknown_identifier",
                format!("unknown function `{name}`"),
            ))
        }
        _ => {
            let typed_callee = check_expr(callee, None, env, files)?;
            let ResolvedType::Fn { params, ret } = typed_callee.ty.clone() else {
                return Err(span_err(
                    files,
                    span,
                    "not_callable",
                    format!(
                        "expression of type `{}` is not callable",
                        fmt_ty(&typed_callee.ty)
                    ),
                ));
            };
            let (typed_args, _) = check_call_args("fn", None, &params, args, span, env, files)?;
            Ok(TypedExpr {
                kind: TypedExprKind::FnCall {
                    callee: Box::new(typed_callee),
                    args: typed_args,
                },
                ty: *ret,
            })
        }
    }
}

fn check_call_args(
    fn_name: &str,
    param_names: Option<&[String]>,
    params: &[ResolvedType],
    args: &[Expr],
    span: Span,
    env: &mut ExprCheckEnv<'_>,
    files: &[SourceFile],
) -> LangResult<(Vec<TypedExpr>, std::collections::HashMap<String, String>)> {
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
    let mut typed_args = Vec::with_capacity(args.len());
    let mut owner_subst = std::collections::HashMap::new();
    for (idx, (arg_e, p_ty)) in args.iter().zip(params.iter()).enumerate() {
        let eff_p_ty = p_ty.map_owners(&mut |o| owner_subst.get(o).cloned());
        let typed_a = check_expr(arg_e, Some(&eff_p_ty), env, files)?;
        if !types_ref_compatible(&typed_a.ty, &eff_p_ty) {
            return Err(span_err(
                files,
                arg_e.span,
                "type_mismatch",
                format!(
                    "argument to `{fn_name}` expects `{}`, got `{}`",
                    fmt_ty(&eff_p_ty),
                    fmt_ty(&typed_a.ty)
                ),
            ));
        }
        if let Some(pnames) = param_names
            && let Some(pname) = pnames.get(idx)
            && matches!(
                eff_p_ty,
                ResolvedType::Entity(_) | ResolvedType::Ref(_) | ResolvedType::Owned { .. }
            )
        {
            let actual_owner = match &arg_e.kind {
                ExprKind::Var(actual_var) => actual_var.clone(),
                _ => env.fresh_anon_owner(),
            };
            owner_subst.insert(pname.clone(), actual_owner);
        }
        typed_args.push(typed_a);
    }
    Ok((typed_args, owner_subst))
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
