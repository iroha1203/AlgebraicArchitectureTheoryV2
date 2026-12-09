//! `Expr` 型検査の演算子・呼出・インデックス・コンストラクタ補助。

use crate::ast::expr::{BinaryOp, Expr, ExprKind};
use crate::ast::types::TypeRef;
use crate::check::expr_type::{ExprCheckEnv, ViewSig, check_expr, is_int_literal};
use crate::check::pattern::resolve_ctor_short_name;
use crate::check::schema::{
    CheckedSchemaCatalog, ResolvedType, resolve_type_ref_in_schemas, span_err,
};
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
                ty: substitute_owner_map(&sig.ret, &subst),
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
                    ty: substitute_owner_map(&sig.ret, &subst),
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
        let eff_p_ty = substitute_owner_map(p_ty, &owner_subst);
        let typed_a = check_expr(arg_e, Some(&eff_p_ty), env, files)?;
        if typed_a.ty != eff_p_ty {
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

fn substitute_owner_map(
    ty: &ResolvedType,
    subst: &std::collections::HashMap<String, String>,
) -> ResolvedType {
    if subst.is_empty() {
        return ty.clone();
    }
    match ty {
        ResolvedType::Owned { target, owner } => ResolvedType::Owned {
            target: target.clone(),
            owner: subst.get(owner).cloned().unwrap_or_else(|| owner.clone()),
        },
        ResolvedType::List(t) => ResolvedType::List(Box::new(substitute_owner_map(t, subst))),
        ResolvedType::Set(t) => ResolvedType::Set(Box::new(substitute_owner_map(t, subst))),
        ResolvedType::Option(t) => ResolvedType::Option(Box::new(substitute_owner_map(t, subst))),
        ResolvedType::Map(k, v) => ResolvedType::Map(
            Box::new(substitute_owner_map(k, subst)),
            Box::new(substitute_owner_map(v, subst)),
        ),
        ResolvedType::Tuple(ts) => {
            ResolvedType::Tuple(ts.iter().map(|t| substitute_owner_map(t, subst)).collect())
        }
        ResolvedType::Fn { params, ret } => ResolvedType::Fn {
            params: params
                .iter()
                .map(|p| substitute_owner_map(p, subst))
                .collect(),
            ret: Box::new(substitute_owner_map(ret, subst)),
        },
        _ => ty.clone(),
    }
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
) -> LangResult<TypedExpr> {
    let typed_target = check_expr(target, None, env, files)?;
    match typed_target.ty.clone() {
        ResolvedType::List(elem) => {
            let typed_index = check_expr(index, Some(&ResolvedType::Z), env, files)?;
            if typed_index.ty != ResolvedType::Z {
                return Err(span_err(
                    files,
                    index.span,
                    "type_mismatch",
                    format!(
                        "`List` index must have type `Z`, found `{}`",
                        fmt_ty(&typed_index.ty)
                    ),
                ));
            }
            Ok(TypedExpr {
                kind: TypedExprKind::Index {
                    target: Box::new(typed_target),
                    index: Box::new(typed_index),
                },
                ty: *elem,
            })
        }
        ResolvedType::Map(k, v) => {
            let typed_index = check_expr(index, Some(&k), env, files)?;
            if typed_index.ty != *k {
                return Err(span_err(
                    files,
                    index.span,
                    "type_mismatch",
                    format!(
                        "`Map` index expects `{}`, found `{}`",
                        fmt_ty(&k),
                        fmt_ty(&typed_index.ty)
                    ),
                ));
            }
            Ok(TypedExpr {
                kind: TypedExprKind::Index {
                    target: Box::new(typed_target),
                    index: Box::new(typed_index),
                },
                ty: *v,
            })
        }
        other => Err(span_err(
            files,
            span,
            "type_mismatch",
            format!("cannot index value of type `{}`", fmt_ty(&other)),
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
) -> LangResult<TypedExpr> {
    match op {
        BinaryOp::Implies | BinaryOp::Or | BinaryOp::And => {
            let typed_lhs = check_expr(lhs, Some(&ResolvedType::Bool), env, files)?;
            let typed_rhs = check_expr(rhs, Some(&ResolvedType::Bool), env, files)?;
            if typed_lhs.ty != ResolvedType::Bool || typed_rhs.ty != ResolvedType::Bool {
                return Err(span_err(
                    files,
                    span,
                    "type_mismatch",
                    format!(
                        "logical operator expects `Bool`, found `{}` and `{}`",
                        fmt_ty(&typed_lhs.ty),
                        fmt_ty(&typed_rhs.ty)
                    ),
                ));
            }
            Ok(TypedExpr {
                kind: TypedExprKind::Binary {
                    op,
                    lhs: Box::new(typed_lhs),
                    rhs: Box::new(typed_rhs),
                },
                ty: ResolvedType::Bool,
            })
        }
        BinaryOp::In => {
            let typed_rhs = check_expr(rhs, None, env, files)?;
            let expected_elem = match &typed_rhs.ty {
                ResolvedType::Set(t) | ResolvedType::List(t) => t.as_ref().clone(),
                ResolvedType::Map(k, _) => k.as_ref().clone(),
                other => {
                    return Err(span_err(
                        files,
                        rhs.span,
                        "type_mismatch",
                        format!(
                            "`in` right-hand side must be `Set`, `List`, or `Map`, found `{}`",
                            fmt_ty(other)
                        ),
                    ));
                }
            };
            let typed_lhs = check_expr(lhs, Some(&expected_elem), env, files)?;
            if typed_lhs.ty != expected_elem {
                return Err(span_err(
                    files,
                    lhs.span,
                    "type_mismatch",
                    format!(
                        "`in` left-hand side `{}` does not match `{}`",
                        fmt_ty(&typed_lhs.ty),
                        fmt_ty(&expected_elem)
                    ),
                ));
            }
            Ok(TypedExpr {
                kind: TypedExprKind::Binary {
                    op,
                    lhs: Box::new(typed_lhs),
                    rhs: Box::new(typed_rhs),
                },
                ty: ResolvedType::Bool,
            })
        }
        BinaryOp::Eq
        | BinaryOp::NotEq
        | BinaryOp::Lt
        | BinaryOp::LtEq
        | BinaryOp::Gt
        | BinaryOp::GtEq => {
            let (typed_lhs, typed_rhs) =
                check_pair_with_q_literal_inference(lhs, rhs, None, env, files)?;
            if typed_lhs.ty != typed_rhs.ty {
                return Err(span_err(
                    files,
                    span,
                    "coeff_domain_mismatch",
                    format!(
                        "cannot compare `{}` and `{}` without matching types",
                        fmt_ty(&typed_lhs.ty),
                        fmt_ty(&typed_rhs.ty)
                    ),
                ));
            }
            let is_order = matches!(
                op,
                BinaryOp::Lt | BinaryOp::LtEq | BinaryOp::Gt | BinaryOp::GtEq
            );
            if is_order {
                match &typed_lhs.ty {
                    ResolvedType::Z | ResolvedType::Q => Ok(TypedExpr {
                        kind: TypedExprKind::Binary {
                            op,
                            lhs: Box::new(typed_lhs),
                            rhs: Box::new(typed_rhs),
                        },
                        ty: ResolvedType::Bool,
                    }),
                    other => Err(span_err(
                        files,
                        span,
                        "type_mismatch",
                        format!(
                            "ordering comparison is only valid for `Z` or `Q`, found `{}`",
                            fmt_ty(other)
                        ),
                    )),
                }
            } else {
                if typed_lhs.ty.contains_fn() {
                    return Err(span_err(
                        files,
                        span,
                        "type_mismatch",
                        "cannot compare function values for equality",
                    ));
                }
                Ok(TypedExpr {
                    kind: TypedExprKind::Binary {
                        op,
                        lhs: Box::new(typed_lhs),
                        rhs: Box::new(typed_rhs),
                    },
                    ty: ResolvedType::Bool,
                })
            }
        }
        BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul => {
            let arith_exp = match expected {
                Some(t @ (ResolvedType::Z | ResolvedType::Q | ResolvedType::Fp(_))) => Some(t),
                _ => None,
            };
            let (typed_lhs, typed_rhs) =
                check_pair_with_q_literal_inference(lhs, rhs, arith_exp, env, files)?;
            if typed_lhs.ty != typed_rhs.ty {
                return Err(span_err(
                    files,
                    span,
                    "coeff_domain_mismatch",
                    format!(
                        "arithmetic cannot mix `{}` and `{}`",
                        fmt_ty(&typed_lhs.ty),
                        fmt_ty(&typed_rhs.ty)
                    ),
                ));
            }
            match &typed_lhs.ty {
                ResolvedType::Z | ResolvedType::Q | ResolvedType::Fp(_) => {
                    let ty = typed_lhs.ty.clone();
                    Ok(TypedExpr {
                        kind: TypedExprKind::Binary {
                            op,
                            lhs: Box::new(typed_lhs),
                            rhs: Box::new(typed_rhs),
                        },
                        ty,
                    })
                }
                other => Err(span_err(
                    files,
                    span,
                    "type_mismatch",
                    format!(
                        "arithmetic requires `Z`, `Q`, or `Fp(p)`, found `{}`",
                        fmt_ty(other)
                    ),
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
) -> LangResult<(TypedExpr, TypedExpr)> {
    if is_int_literal(lhs) && !is_int_literal(rhs) {
        let rt = check_expr(rhs, expected, env, files)?;
        let lt = check_expr(lhs, Some(&rt.ty), env, files)?;
        Ok((lt, rt))
    } else {
        let lt = check_expr(lhs, expected, env, files)?;
        let rt = check_expr(rhs, Some(&lt.ty), env, files)?;
        Ok((lt, rt))
    }
}

pub fn resolve_field_access_with_var(
    target_ty: &ResolvedType,
    target_var: Option<&str>,
    field: &str,
    span: Span,
    catalog: &CheckedSchemaCatalog,
    files: &[SourceFile],
) -> LangResult<ResolvedType> {
    Ok(resolve_field_access_with_owner(target_ty, target_var, field, span, catalog, files)?.1)
}

pub fn resolve_field_access_with_owner(
    target_ty: &ResolvedType,
    target_var: Option<&str>,
    field: &str,
    span: Span,
    catalog: &CheckedSchemaCatalog,
    files: &[SourceFile],
) -> LangResult<(String, ResolvedType)> {
    let self_subst = target_var.unwrap_or("#unknown_owner").to_owned();
    let isolated_parent = || match target_var {
        Some(v) if v.starts_with('#') => v.to_owned(),
        Some(v) => format!("#owner_of_{v}"),
        None => "#unknown_owner".to_owned(),
    };
    let (type_q, parent_owner_subst) = match target_ty {
        ResolvedType::Entity(q) | ResolvedType::Ref(q) => (q.as_str(), isolated_parent()),
        ResolvedType::Owned { target, owner } => (target.as_str(), owner.clone()),
        ResolvedType::Arrow(q) => (q.as_str(), isolated_parent()),
        _ => {
            return Err(span_err(
                files,
                span,
                "invalid_field_access",
                format!(
                    "cannot access field `.{field}` on type `{}`",
                    fmt_ty(target_ty)
                ),
            ));
        }
    };
    if let Some(ent) = catalog.entities.get(type_q) {
        if field == "from" || field == "to" {
            return Err(span_err(
                files,
                span,
                "invalid_field_access",
                format!(
                    "`.{field}` endpoint access is only allowed on `arrow` types, not `{type_q}`"
                ),
            ));
        }
        let Some(f) = ent.fields.iter().find(|f| f.name == field) else {
            return Err(span_err(
                files,
                span,
                "unknown_field",
                format!("entity `{type_q}` has no field `{field}`"),
            ));
        };
        let mut subst = vec![("self", self_subst.as_str())];
        if let Some((param_name, _)) = &ent.owned_by {
            subst.push((param_name.as_str(), parent_owner_subst.as_str()));
        }
        return Ok((type_q.to_owned(), rebind_owner_pairs(&f.ty, &subst)));
    }
    if let Some(arr) = catalog.arrows.get(type_q) {
        if field == "from" || field == "to" {
            let ep_q = if field == "from" {
                &arr.from_entity
            } else {
                &arr.to_entity
            };
            if ep_q == &arr.owned_by.1 {
                return Ok((type_q.to_owned(), ResolvedType::Ref(ep_q.clone())));
            }
            return Ok((
                type_q.to_owned(),
                ResolvedType::Owned {
                    target: ep_q.clone(),
                    owner: parent_owner_subst,
                },
            ));
        }
        let Some(f) = arr.fields.iter().find(|f| f.name == field) else {
            return Err(span_err(
                files,
                span,
                "unknown_field",
                format!("arrow `{type_q}` has no field `{field}`"),
            ));
        };
        let subst = [
            ("self", self_subst.as_str()),
            (arr.owned_by.0.as_str(), parent_owner_subst.as_str()),
        ];
        return Ok((type_q.to_owned(), rebind_owner_pairs(&f.ty, &subst)));
    }
    Err(span_err(
        files,
        span,
        "invalid_field_access",
        format!("`{type_q}` is not an entity or arrow"),
    ))
}

pub(crate) fn escape_bound_owners(
    ty: &ResolvedType,
    names: &[&str],
    env: &mut ExprCheckEnv<'_>,
) -> ResolvedType {
    if names.is_empty() {
        return ty.clone();
    }
    let mut repls = Vec::with_capacity(names.len() * 2);
    for &k in names {
        repls.push((k.to_owned(), env.fresh_anon_owner()));
        repls.push((format!("#owner_of_{k}"), env.fresh_anon_owner()));
    }
    let pair_refs: Vec<(&str, &str)> = repls
        .iter()
        .map(|(from, to)| (from.as_str(), to.as_str()))
        .collect();
    rebind_owner_pairs(ty, &pair_refs)
}

pub(crate) fn rebind_owner_pairs(ty: &ResolvedType, pairs: &[(&str, &str)]) -> ResolvedType {
    match ty {
        ResolvedType::Owned { target, owner } => {
            if let Some((_, new_owner)) = pairs.iter().find(|(from, _)| *from == owner.as_str()) {
                ResolvedType::Owned {
                    target: target.clone(),
                    owner: (*new_owner).to_owned(),
                }
            } else {
                ty.clone()
            }
        }
        ResolvedType::List(t) => ResolvedType::List(Box::new(rebind_owner_pairs(t, pairs))),
        ResolvedType::Set(t) => ResolvedType::Set(Box::new(rebind_owner_pairs(t, pairs))),
        ResolvedType::Option(t) => ResolvedType::Option(Box::new(rebind_owner_pairs(t, pairs))),
        ResolvedType::Map(k, v) => ResolvedType::Map(
            Box::new(rebind_owner_pairs(k, pairs)),
            Box::new(rebind_owner_pairs(v, pairs)),
        ),
        ResolvedType::Tuple(ts) => {
            ResolvedType::Tuple(ts.iter().map(|t| rebind_owner_pairs(t, pairs)).collect())
        }
        ResolvedType::Fn { params, ret } => ResolvedType::Fn {
            params: params
                .iter()
                .map(|p| rebind_owner_pairs(p, pairs))
                .collect(),
            ret: Box::new(rebind_owner_pairs(ret, pairs)),
        },
        _ => ty.clone(),
    }
}
