//! 純粋式（`Expr`）の双方向型検査（`definitions.md §1.3, §2`・`law.md §3, §4`）。

mod call;
mod ops;

use crate::ast::expr::{Expr, ExprKind, QuantDomain, UnaryOp};
use crate::check::pattern::{check_match_exhaustiveness_and_reachability, check_pattern};
use crate::check::schema::{
    CheckedSchemaCatalog, ResolvedType, resolve_type_in_schemas, resolve_type_ref_in_schemas,
    span_err,
};
use crate::digest::format_resolved_type as fmt_ty;
use crate::error::LangResult;
use crate::span::{SourceFile, Span};
use crate::typed::{TypedExpr, TypedExprKind, TypedMatchArm, TypedQuantDomain};
use archsig_common::prime::is_prime;
use call::{check_call, check_ctor_value, resolve_view_sig};
use num_bigint::BigInt;
use ops::{check_binary, check_index};
use std::collections::HashMap;

#[derive(Clone, Debug)]
pub struct ViewSig {
    pub qname: String,
    pub param_names: Vec<String>,
    pub params: Vec<ResolvedType>,
    pub ret: ResolvedType,
}

pub struct ExprCheckEnv<'a> {
    pub using_schemas: &'a [String],
    pub catalog: &'a CheckedSchemaCatalog,
    pub vars: HashMap<String, ResolvedType>,
    pub bound_owners: HashMap<String, String>,
    pub views: &'a HashMap<String, ViewSig>,
    pub view_aliases: &'a HashMap<String, String>,
    pub allow_prime: bool,
    pub allow_views: bool,
    pub next_anon_owner: usize,
    pub depth: usize,
}

impl<'a> ExprCheckEnv<'a> {
    pub fn fresh_anon_owner(&mut self) -> String {
        let id = self.next_anon_owner;
        self.next_anon_owner += 1;
        format!("#anon_{id}")
    }

    pub fn bind_var(
        &mut self,
        name: &str,
        ty: ResolvedType,
        span: Span,
        files: &[SourceFile],
    ) -> LangResult<()> {
        if self.vars.contains_key(name) {
            return Err(span_err(
                files,
                span,
                "variable_shadowing_forbidden",
                format!("variable `{name}` shadows an existing variable in scope"),
            ));
        }
        if let ResolvedType::Entity(eq) = &ty {
            self.bound_owners.insert(name.to_owned(), eq.clone());
        }
        self.vars.insert(name.to_owned(), ty);
        Ok(())
    }

    pub fn unbind_var(&mut self, name: &str) {
        self.vars.remove(name);
        self.bound_owners.remove(name);
    }
}

pub fn is_int_literal(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Int(_) => true,
        ExprKind::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => is_int_literal(inner),
        _ => false,
    }
}

pub(crate) fn types_ref_compatible(a: &ResolvedType, b: &ResolvedType) -> bool {
    if a == b {
        return true;
    }
    match (a, b) {
        (ResolvedType::Option(a1), ResolvedType::Option(b1))
        | (ResolvedType::List(a1), ResolvedType::List(b1))
        | (ResolvedType::Set(a1), ResolvedType::Set(b1)) => types_ref_compatible(a1, b1),
        (ResolvedType::Map(ak, av), ResolvedType::Map(bk, bv)) => {
            types_ref_compatible(ak, bk) && types_ref_compatible(av, bv)
        }
        (ResolvedType::Tuple(as_), ResolvedType::Tuple(bs_)) => {
            as_.len() == bs_.len()
                && as_
                    .iter()
                    .zip(bs_.iter())
                    .all(|(x, y)| types_ref_compatible(x, y))
        }
        // 異なる所有者に属する `Owned<E, o1>` と `Owned<E, o2>` の混同は引き続き禁止する。
        (ResolvedType::Owned { .. }, ResolvedType::Owned { .. }) => false,
        _ => a.target_qname().is_some() && a.target_qname() == b.target_qname(),
    }
}

/// 関数・`view` 実引数から仮引数への有向な参照互換性検査。
///
/// `Owned<E, owner>` → `Ref<E>` / `Entity(E)` / `Arrow(E)` の widening は許可するが、
/// 所有者未検証の `Ref<E>` / `Entity(E)` / 別所有者 `Owned` から `Owned<E, owner>` への narrowing は禁止する。
/// 複合型（`Option` / `List` / `Set` / `Map` / `Tuple`）についても要素ごとに有向検査を再帰適用する。
pub(crate) fn is_ref_assignable(actual: &ResolvedType, expected: &ResolvedType) -> bool {
    if actual == expected {
        return true;
    }
    match (actual, expected) {
        (ResolvedType::Option(a1), ResolvedType::Option(e1))
        | (ResolvedType::List(a1), ResolvedType::List(e1))
        | (ResolvedType::Set(a1), ResolvedType::Set(e1)) => is_ref_assignable(a1, e1),
        (ResolvedType::Map(ak, av), ResolvedType::Map(ek, ev)) => {
            is_ref_assignable(ak, ek) && is_ref_assignable(av, ev)
        }
        (ResolvedType::Tuple(as_), ResolvedType::Tuple(es_)) => {
            as_.len() == es_.len()
                && as_
                    .iter()
                    .zip(es_.iter())
                    .all(|(x, y)| is_ref_assignable(x, y))
        }
        (_, ResolvedType::Owned { .. }) => false,
        _ => actual.target_qname().is_some() && actual.target_qname() == expected.target_qname(),
    }
}

pub fn check_expr(
    expr: &Expr,
    expected: Option<&ResolvedType>,
    env: &mut ExprCheckEnv<'_>,
    files: &[SourceFile],
) -> LangResult<TypedExpr> {
    if env.depth >= crate::parser::MAX_NESTING_DEPTH {
        return Err(span_err(
            files,
            expr.span,
            "nesting_depth_exceeded",
            format!(
                "expression nesting depth exceeds maximum allowed ({})",
                crate::parser::MAX_NESTING_DEPTH
            ),
        ));
    }
    env.depth += 1;
    let res = archsig_common::maybe_grow_stack(|| check_expr_inner(expr, expected, env, files));
    env.depth -= 1;
    res
}

fn check_expr_inner(
    expr: &Expr,
    expected: Option<&ResolvedType>,
    env: &mut ExprCheckEnv<'_>,
    files: &[SourceFile],
) -> LangResult<TypedExpr> {
    match &expr.kind {
        ExprKind::Unit => Ok(TypedExpr {
            kind: TypedExprKind::Unit,
            ty: ResolvedType::Unit,
        }),
        ExprKind::Bool(b) => Ok(TypedExpr {
            kind: TypedExprKind::Bool(*b),
            ty: ResolvedType::Bool,
        }),
        ExprKind::String(s) => Ok(TypedExpr {
            kind: TypedExprKind::String(s.clone()),
            ty: ResolvedType::Text,
        }),
        ExprKind::Int(n) => {
            if matches!(expected, Some(ResolvedType::Q)) {
                Ok(TypedExpr {
                    kind: TypedExprKind::Rat {
                        num: n.clone(),
                        den: BigInt::from(1),
                    },
                    ty: ResolvedType::Q,
                })
            } else {
                Ok(TypedExpr {
                    kind: TypedExprKind::Int(n.clone()),
                    ty: ResolvedType::Z,
                })
            }
        }
        ExprKind::Rat { num, den } => Ok(TypedExpr {
            kind: TypedExprKind::Rat {
                num: num.clone(),
                den: den.clone(),
            },
            ty: ResolvedType::Q,
        }),
        ExprKind::Fp(fp) => {
            if !is_prime(&fp.modulus) {
                return Err(span_err(
                    files,
                    expr.span,
                    "non_prime_modulus",
                    format!("`Fp({})` requires a prime modulus >= 2", fp.modulus),
                ));
            }
            Ok(TypedExpr {
                kind: TypedExprKind::Fp {
                    value: fp.value.clone(),
                    modulus: fp.modulus.clone(),
                },
                ty: ResolvedType::Fp(fp.modulus.clone()),
            })
        }
        ExprKind::None => match expected {
            Some(ty @ ResolvedType::Option(_)) => Ok(TypedExpr {
                kind: TypedExprKind::None,
                ty: ty.clone(),
            }),
            _ => Err(span_err(
                files,
                expr.span,
                "ambiguous_none",
                "cannot infer type of `none`; annotate as `(none : Option<T>)`",
            )),
        },
        ExprKind::Some(inner) => {
            let inner_exp = match expected {
                Some(ResolvedType::Option(t)) => Some(t.as_ref()),
                _ => None,
            };
            let typed_inner = check_expr(inner, inner_exp, env, files)?;
            let ty = ResolvedType::Option(Box::new(typed_inner.ty.clone()));
            Ok(TypedExpr {
                kind: TypedExprKind::Some(Box::new(typed_inner)),
                ty,
            })
        }
        ExprKind::Var(name) => env
            .vars
            .get(name)
            .cloned()
            .map(|ty| TypedExpr {
                kind: TypedExprKind::Var(name.clone()),
                ty,
            })
            .ok_or_else(|| {
                span_err(
                    files,
                    expr.span,
                    "unknown_identifier",
                    format!("unknown identifier `{name}`"),
                )
            }),
        ExprKind::Ctor(tr) => check_ctor_value(tr, &[], expected, expr.span, env, files),
        ExprKind::QualDecl(dref) => {
            if !env.allow_views {
                return Err(span_err(
                    files,
                    expr.span,
                    "law_ref_in_archmap_forbidden",
                    format!(
                        "ArchMap expressions cannot reference Law declaration `{}`",
                        dref.joined()
                    ),
                ));
            }
            let sig = resolve_view_sig(&dref.module, &dref.name, env, expr.span, files)?;
            if !sig.params.is_empty() {
                return Err(span_err(
                    files,
                    expr.span,
                    "missing_call_arguments",
                    format!(
                        "view `{}` requires {} arguments",
                        sig.qname,
                        sig.params.len()
                    ),
                ));
            }
            Ok(TypedExpr {
                kind: TypedExprKind::ViewCall {
                    view_qname: sig.qname,
                    args: Vec::new(),
                },
                ty: sig.ret,
            })
        }
        ExprKind::Annotated { expr: inner, ty } => {
            let resolved = resolve_type_in_schemas(
                ty,
                env.using_schemas,
                env.catalog,
                &env.bound_owners,
                true,
                files,
            )?;
            let typed_inner = check_expr(inner, Some(&resolved), env, files)?;
            if typed_inner.ty != resolved {
                return Err(span_err(
                    files,
                    expr.span,
                    "type_mismatch",
                    format!(
                        "type annotation expects `{}`, got `{}`",
                        fmt_ty(&resolved),
                        fmt_ty(&typed_inner.ty)
                    ),
                ));
            }
            Ok(typed_inner)
        }
        ExprKind::Tuple(items) => {
            let exp_items = match expected {
                Some(ResolvedType::Tuple(ts)) if ts.len() == items.len() => Some(ts.as_slice()),
                _ => None,
            };
            let mut typed_items = Vec::with_capacity(items.len());
            let mut item_tys = Vec::with_capacity(items.len());
            for (idx, it) in items.iter().enumerate() {
                let e = exp_items.and_then(|s| s.get(idx));
                let typed_it = check_expr(it, e, env, files)?;
                item_tys.push(typed_it.ty.clone());
                typed_items.push(typed_it);
            }
            Ok(TypedExpr {
                kind: TypedExprKind::Tuple(typed_items),
                ty: ResolvedType::Tuple(item_tys),
            })
        }
        ExprKind::ListLit(items) => check_seq_lit(items, expected, false, expr.span, env, files),
        ExprKind::SetLit(items) => check_seq_lit(items, expected, true, expr.span, env, files),
        ExprKind::ListComp {
            elem,
            var,
            iter,
            filter,
        } => check_comp(elem, var, iter, filter.as_deref(), false, env, files),
        ExprKind::SetComp {
            elem,
            var,
            iter,
            filter,
        } => check_comp(elem, var, iter, filter.as_deref(), true, env, files),
        ExprKind::OwnedAll { target, owner } => {
            let target_q =
                resolve_type_ref_in_schemas(target, env.using_schemas, env.catalog, files)?;
            let expected_root = if let Some(ent) = env.catalog.entities.get(&target_q) {
                ent.owned_by.as_ref().map(|(_, o)| o.clone())
            } else {
                env.catalog
                    .arrows
                    .get(&target_q)
                    .map(|arr| arr.owned_by.1.clone())
            };
            let Some(root_q) = expected_root else {
                return Err(span_err(
                    files,
                    expr.span,
                    "invalid_owned_target",
                    format!("`owned<{target_q}>` requires an `owned by` entity or arrow"),
                ));
            };
            let typed_owner = check_expr(owner, None, env, files)?;
            let matches_root = matches!(
                &typed_owner.ty,
                ResolvedType::Entity(q) | ResolvedType::Ref(q) if q == &root_q
            );
            if !matches_root {
                return Err(span_err(
                    files,
                    owner.span,
                    "owner_type_mismatch",
                    format!(
                        "`owned<{target_q}>(...)` expects owner `{root_q}`, got `{}`",
                        fmt_ty(&typed_owner.ty)
                    ),
                ));
            }
            let owner_var = match &owner.kind {
                ExprKind::Var(v) => v.clone(),
                _ => env.fresh_anon_owner(),
            };
            Ok(TypedExpr {
                kind: TypedExprKind::OwnedAll {
                    target_qname: target_q.clone(),
                    owner: Box::new(typed_owner),
                },
                ty: ResolvedType::Set(Box::new(ResolvedType::Owned {
                    target: target_q,
                    owner: owner_var,
                })),
            })
        }
        ExprKind::Count(inner) => {
            let typed_inner = check_expr(inner, None, env, files)?;
            match &typed_inner.ty {
                ResolvedType::Set(_) | ResolvedType::List(_) => Ok(TypedExpr {
                    kind: TypedExprKind::Count(Box::new(typed_inner)),
                    ty: ResolvedType::Z,
                }),
                other => Err(span_err(
                    files,
                    expr.span,
                    "type_mismatch",
                    format!(
                        "`count(...)` expects `Set<T>` or `List<T>`, found `{}`",
                        fmt_ty(other)
                    ),
                )),
            }
        }
        ExprKind::Sum(inner) => {
            let exp_col = match expected {
                Some(t @ (ResolvedType::Z | ResolvedType::Q | ResolvedType::Fp(_))) => {
                    Some(t.clone())
                }
                _ => None,
            };
            let typed_inner = check_expr(inner, None, env, files)?;
            let elem_ty = match &typed_inner.ty {
                ResolvedType::Set(t) | ResolvedType::List(t) => t.as_ref().clone(),
                other => {
                    return Err(span_err(
                        files,
                        expr.span,
                        "type_mismatch",
                        format!(
                            "`sum(...)` expects `Set<T>` or `List<T>`, found `{}`",
                            fmt_ty(other)
                        ),
                    ));
                }
            };
            match &elem_ty {
                ResolvedType::Z | ResolvedType::Q | ResolvedType::Fp(_) => {
                    if let Some(exp) = exp_col
                        && exp != elem_ty
                    {
                        return Err(span_err(
                            files,
                            expr.span,
                            "type_mismatch",
                            format!(
                                "`sum(...)` has type `{}`, expected `{}`",
                                fmt_ty(&elem_ty),
                                fmt_ty(&exp)
                            ),
                        ));
                    }
                    Ok(TypedExpr {
                        kind: TypedExprKind::Sum(Box::new(typed_inner)),
                        ty: elem_ty,
                    })
                }
                _ => Err(span_err(
                    files,
                    expr.span,
                    "type_mismatch",
                    format!(
                        "`sum(...)` element type must be `Z`, `Q`, or `Fp(p)`, found `{}`",
                        fmt_ty(&elem_ty)
                    ),
                )),
            }
        }
        ExprKind::Rem {
            expr: inner,
            modulus,
        } => {
            let typed_inner = check_expr(inner, Some(&ResolvedType::Z), env, files)?;
            if typed_inner.ty != ResolvedType::Z {
                return Err(span_err(
                    files,
                    expr.span,
                    "type_mismatch",
                    format!(
                        "`rem(e, m)` requires `e : Z`, found `{}`",
                        fmt_ty(&typed_inner.ty)
                    ),
                ));
            }
            Ok(TypedExpr {
                kind: TypedExprKind::Rem {
                    expr: Box::new(typed_inner),
                    modulus: modulus.clone(),
                },
                ty: ResolvedType::Z,
            })
        }
        ExprKind::FieldAccess {
            target,
            field,
            primed,
        } => {
            if *primed && !env.allow_prime {
                return Err(span_err(
                    files,
                    expr.span,
                    "primed_field_forbidden",
                    format!(
                        "post-state `.{field}'` is only allowed in `change` `goal`/`invertible`"
                    ),
                ));
            }
            let typed_target = check_expr(target, None, env, files)?;
            let owned_anon;
            let target_var = match &target.kind {
                ExprKind::Var(v) => Some(v.as_str()),
                _ => {
                    owned_anon = env.fresh_anon_owner();
                    Some(owned_anon.as_str())
                }
            };
            let (owner_type_qname, field_ty) = resolve_field_access_with_owner(
                &typed_target.ty,
                target_var,
                field,
                expr.span,
                env.catalog,
                files,
            )?;
            Ok(TypedExpr {
                kind: TypedExprKind::FieldAccess {
                    target: Box::new(typed_target),
                    owner_type_qname,
                    field: field.clone(),
                    primed: *primed,
                },
                ty: field_ty,
            })
        }
        ExprKind::TupleIndex { target, index } => {
            let typed_target = check_expr(target, None, env, files)?;
            let elem_ty = match &typed_target.ty {
                ResolvedType::Tuple(ts) => ts.get(*index).cloned().ok_or_else(|| {
                    span_err(
                        files,
                        expr.span,
                        "tuple_index_out_of_bounds",
                        format!("tuple index `.{index}` out of bounds (len {})", ts.len()),
                    )
                })?,
                other => {
                    return Err(span_err(
                        files,
                        expr.span,
                        "type_mismatch",
                        format!(
                            "tuple projection `.{index}` requires tuple, found `{}`",
                            fmt_ty(other)
                        ),
                    ));
                }
            };
            Ok(TypedExpr {
                kind: TypedExprKind::TupleIndex {
                    target: Box::new(typed_target),
                    index: *index,
                },
                ty: elem_ty,
            })
        }
        ExprKind::Call { callee, args } => {
            check_call(callee, args, expected, expr.span, env, files)
        }
        ExprKind::Index { target, index } => check_index(target, index, expr.span, env, files),
        ExprKind::Pow { base, exp } => {
            let exp_num = match expected {
                Some(t @ (ResolvedType::Z | ResolvedType::Q | ResolvedType::Fp(_))) => Some(t),
                _ => None,
            };
            let typed_base = check_expr(base, exp_num, env, files)?;
            match &typed_base.ty {
                ResolvedType::Z | ResolvedType::Q | ResolvedType::Fp(_) => {
                    let ty = typed_base.ty.clone();
                    Ok(TypedExpr {
                        kind: TypedExprKind::Pow {
                            base: Box::new(typed_base),
                            exp: *exp,
                        },
                        ty,
                    })
                }
                other => Err(span_err(
                    files,
                    expr.span,
                    "type_mismatch",
                    format!(
                        "exponentiation `^` requires numeric type (`Z`/`Q`/`Fp`), found `{}`",
                        fmt_ty(other)
                    ),
                )),
            }
        }
        ExprKind::Unary { op, expr: inner } => match op {
            UnaryOp::Not => {
                let typed_inner = check_expr(inner, Some(&ResolvedType::Bool), env, files)?;
                if typed_inner.ty != ResolvedType::Bool {
                    return Err(span_err(
                        files,
                        expr.span,
                        "type_mismatch",
                        format!("`not` expects `Bool`, found `{}`", fmt_ty(&typed_inner.ty)),
                    ));
                }
                Ok(TypedExpr {
                    kind: TypedExprKind::Unary {
                        op: *op,
                        expr: Box::new(typed_inner),
                    },
                    ty: ResolvedType::Bool,
                })
            }
            UnaryOp::Neg => {
                let exp_num = match expected {
                    Some(t @ (ResolvedType::Z | ResolvedType::Q | ResolvedType::Fp(_))) => Some(t),
                    _ => None,
                };
                let typed_inner = check_expr(inner, exp_num, env, files)?;
                match &typed_inner.ty {
                    ResolvedType::Z | ResolvedType::Q | ResolvedType::Fp(_) => {
                        let ty = typed_inner.ty.clone();
                        Ok(TypedExpr {
                            kind: TypedExprKind::Unary {
                                op: *op,
                                expr: Box::new(typed_inner),
                            },
                            ty,
                        })
                    }
                    other => Err(span_err(
                        files,
                        expr.span,
                        "type_mismatch",
                        format!(
                            "unary `-` expects `Z`, `Q`, or `Fp(p)`, found `{}`",
                            fmt_ty(other)
                        ),
                    )),
                }
            }
        },
        ExprKind::Binary { op, lhs, rhs } => {
            check_binary(*op, lhs, rhs, expected, expr.span, env, files)
        }
        ExprKind::Let { name, value, body } => {
            let typed_val = check_expr(value, None, env, files)?;
            env.bind_var(name, typed_val.ty.clone(), expr.span, files)?;
            let res = check_expr(body, expected, env, files);
            env.unbind_var(name);
            let typed_body = res?;
            let ty = escape_bound_owners(&typed_body.ty, &[name.as_str()], env);
            Ok(TypedExpr {
                kind: TypedExprKind::Let {
                    name: name.clone(),
                    value: Box::new(typed_val),
                    body: Box::new(typed_body),
                },
                ty,
            })
        }
        ExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let typed_cond = check_expr(cond, Some(&ResolvedType::Bool), env, files)?;
            if typed_cond.ty != ResolvedType::Bool {
                return Err(span_err(
                    files,
                    cond.span,
                    "type_mismatch",
                    format!(
                        "`if` condition must be `Bool`, found `{}`",
                        fmt_ty(&typed_cond.ty)
                    ),
                ));
            }
            let typed_then = check_expr(then_branch, expected, env, files)?;
            let typed_else = check_expr(else_branch, Some(&typed_then.ty), env, files)?;
            if typed_then.ty != typed_else.ty {
                return Err(span_err(
                    files,
                    expr.span,
                    "type_mismatch",
                    format!(
                        "`if` branches have incompatible types `{}` vs `{}`",
                        fmt_ty(&typed_then.ty),
                        fmt_ty(&typed_else.ty)
                    ),
                ));
            }
            let ty = typed_then.ty.clone();
            Ok(TypedExpr {
                kind: TypedExprKind::If {
                    cond: Box::new(typed_cond),
                    then_branch: Box::new(typed_then),
                    else_branch: Box::new(typed_else),
                },
                ty,
            })
        }
        ExprKind::Match { scrutinee, arms } => {
            let typed_scrutinee = check_expr(scrutinee, None, env, files)?;
            let scr_ty = typed_scrutinee.ty.clone();
            let mut result_ty: Option<ResolvedType> = expected.cloned();
            let mut arm_checks = Vec::with_capacity(arms.len());
            for arm in arms {
                let mut arm_vars = HashMap::new();
                let typed_pat = check_pattern(
                    &arm.pattern,
                    &scr_ty,
                    env.using_schemas,
                    env.catalog,
                    &env.vars,
                    &mut arm_vars,
                    files,
                )?;
                arm_checks.push((typed_pat, arm_vars));
            }
            check_match_exhaustiveness_and_reachability(
                &scr_ty,
                arms,
                env.catalog,
                expr.span,
                files,
            )?;
            let mut typed_arms = Vec::with_capacity(arms.len());
            for (arm, (typed_pat, arm_vars)) in arms.iter().zip(arm_checks) {
                let bound_names: Vec<String> = arm_vars.keys().cloned().collect();
                for (k, v) in arm_vars {
                    env.bind_var(&k, v, arm.pattern.span, files)?;
                }
                let typed_body_res = check_expr(&arm.body, result_ty.as_ref(), env, files);
                for k in &bound_names {
                    env.unbind_var(k);
                }
                let typed_body = typed_body_res?;
                let name_refs: Vec<&str> = bound_names.iter().map(String::as_str).collect();
                let bty = escape_bound_owners(&typed_body.ty, &name_refs, env);
                if let Some(prev) = &result_ty {
                    if *prev != bty {
                        return Err(span_err(
                            files,
                            arm.span,
                            "type_mismatch",
                            format!(
                                "`match` arm type `{}` differs from `{}`",
                                fmt_ty(&bty),
                                fmt_ty(prev)
                            ),
                        ));
                    }
                } else {
                    result_ty = Some(bty);
                }
                typed_arms.push(TypedMatchArm {
                    pattern: typed_pat,
                    body: typed_body,
                });
            }
            Ok(TypedExpr {
                kind: TypedExprKind::Match {
                    scrutinee: Box::new(typed_scrutinee),
                    arms: typed_arms,
                },
                ty: result_ty.expect("match always has >= 1 arm"),
            })
        }
        ExprKind::Quant {
            kind,
            var,
            domain,
            body,
        } => {
            let (var_ty, typed_domain) = match domain {
                QuantDomain::Collection(col) => {
                    let typed_col = check_expr(col, None, env, files)?;
                    let elem_ty = match &typed_col.ty {
                        ResolvedType::Set(t) | ResolvedType::List(t) => t.as_ref().clone(),
                        other => {
                            return Err(span_err(
                                files,
                                col.span,
                                "type_mismatch",
                                format!(
                                    "quantifier domain must be `Set<T>` or `List<T>`, found `{}`",
                                    fmt_ty(other)
                                ),
                            ));
                        }
                    };
                    (elem_ty, TypedQuantDomain::Collection(Box::new(typed_col)))
                }
                QuantDomain::Type(te) => {
                    let elem_ty = resolve_type_in_schemas(
                        te,
                        env.using_schemas,
                        env.catalog,
                        &env.bound_owners,
                        true,
                        files,
                    )?;
                    (elem_ty.clone(), TypedQuantDomain::Type(elem_ty))
                }
            };
            env.bind_var(var, var_ty.clone(), expr.span, files)?;
            let typed_body_res = check_expr(body, Some(&ResolvedType::Bool), env, files);
            env.unbind_var(var);
            let typed_body = typed_body_res?;
            if typed_body.ty != ResolvedType::Bool {
                return Err(span_err(
                    files,
                    body.span,
                    "type_mismatch",
                    format!(
                        "quantifier body must be `Bool`, found `{}`",
                        fmt_ty(&typed_body.ty)
                    ),
                ));
            }
            Ok(TypedExpr {
                kind: TypedExprKind::Quant {
                    kind: *kind,
                    var: var.clone(),
                    var_ty,
                    domain: typed_domain,
                    body: Box::new(typed_body),
                },
                ty: ResolvedType::Bool,
            })
        }
    }
}

fn check_seq_lit(
    items: &[Expr],
    expected: Option<&ResolvedType>,
    is_set: bool,
    span: Span,
    env: &mut ExprCheckEnv<'_>,
    files: &[SourceFile],
) -> LangResult<TypedExpr> {
    let inner_exp = match (is_set, expected) {
        (true, Some(ResolvedType::Set(t))) => Some(t.as_ref()),
        (false, Some(ResolvedType::List(t))) => Some(t.as_ref()),
        _ => None,
    };
    if items.is_empty() {
        let Some(t) = inner_exp else {
            return Err(span_err(
                files,
                span,
                "ambiguous_empty_collection",
                if is_set {
                    "cannot infer type of `{}`; annotate as `({} : Set<T>)`"
                } else {
                    "cannot infer type of `[]`; annotate as `([] : List<T>)`"
                },
            ));
        };
        if is_set && t.contains_fn() {
            return Err(span_err(
                files,
                span,
                "set_fn_forbidden",
                "`Set<T>` element type cannot contain `Fn<...>`",
            ));
        }
        return Ok(if is_set {
            TypedExpr {
                kind: TypedExprKind::SetLit(Vec::new()),
                ty: ResolvedType::Set(Box::new(t.clone())),
            }
        } else {
            TypedExpr {
                kind: TypedExprKind::ListLit(Vec::new()),
                ty: ResolvedType::List(Box::new(t.clone())),
            }
        });
    }
    let mut elem_ty: Option<ResolvedType> = None;
    let mut typed_items = Vec::with_capacity(items.len());
    for it in items {
        let actual = check_expr(it, elem_ty.as_ref().or(inner_exp), env, files)?;
        if let Some(prev) = &elem_ty {
            if *prev != actual.ty {
                return Err(span_err(
                    files,
                    it.span,
                    "type_mismatch",
                    format!(
                        "collection element type `{}` differs from `{}`",
                        fmt_ty(&actual.ty),
                        fmt_ty(prev)
                    ),
                ));
            }
        } else {
            elem_ty = Some(actual.ty.clone());
        }
        typed_items.push(actual);
    }
    let t = elem_ty.unwrap();
    if is_set && t.contains_fn() {
        return Err(span_err(
            files,
            span,
            "set_fn_forbidden",
            "`Set<T>` element type cannot contain `Fn<...>`",
        ));
    }
    Ok(if is_set {
        TypedExpr {
            kind: TypedExprKind::SetLit(typed_items),
            ty: ResolvedType::Set(Box::new(t)),
        }
    } else {
        TypedExpr {
            kind: TypedExprKind::ListLit(typed_items),
            ty: ResolvedType::List(Box::new(t)),
        }
    })
}

fn check_comp(
    elem: &Expr,
    var: &str,
    iter: &Expr,
    filter: Option<&Expr>,
    is_set: bool,
    env: &mut ExprCheckEnv<'_>,
    files: &[SourceFile],
) -> LangResult<TypedExpr> {
    let span = elem.span;
    let typed_iter = check_expr(iter, None, env, files)?;
    let var_ty = match &typed_iter.ty {
        ResolvedType::Set(t) | ResolvedType::List(t) => t.as_ref().clone(),
        other => {
            return Err(span_err(
                files,
                iter.span,
                "type_mismatch",
                format!(
                    "comprehension source must be `Set<T>` or `List<T>`, found `{}`",
                    fmt_ty(other)
                ),
            ));
        }
    };
    env.bind_var(var, var_ty.clone(), span, files)?;
    let typed_filter_res = if let Some(f) = filter {
        let ftyped = check_expr(f, Some(&ResolvedType::Bool), env, files);
        match ftyped {
            Ok(ft) if ft.ty == ResolvedType::Bool => Ok(Some(Box::new(ft))),
            Ok(other) => Err(span_err(
                files,
                f.span,
                "type_mismatch",
                format!(
                    "comprehension `where` filter must be `Bool`, found `{}`",
                    fmt_ty(&other.ty)
                ),
            )),
            Err(e) => Err(e),
        }
    } else {
        Ok(None)
    };
    let elem_and_filter =
        typed_filter_res.and_then(|tf| check_expr(elem, None, env, files).map(|te| (tf, te)));
    env.unbind_var(var);
    let (typed_filter, typed_elem) = elem_and_filter?;
    let elem_ty = escape_bound_owners(&typed_elem.ty, &[var], env);
    if is_set && elem_ty.contains_fn() {
        return Err(span_err(
            files,
            span,
            "set_fn_forbidden",
            "`Set<T>` element type cannot contain `Fn<...>`",
        ));
    }
    let ty = if is_set {
        ResolvedType::Set(Box::new(elem_ty))
    } else {
        ResolvedType::List(Box::new(elem_ty))
    };
    let kind = if is_set {
        TypedExprKind::SetComp {
            elem: Box::new(typed_elem),
            var: var.to_owned(),
            var_ty,
            iter: Box::new(typed_iter),
            filter: typed_filter,
        }
    } else {
        TypedExprKind::ListComp {
            elem: Box::new(typed_elem),
            var: var.to_owned(),
            var_ty,
            iter: Box::new(typed_iter),
            filter: typed_filter,
        }
    };
    Ok(TypedExpr { kind, ty })
}

pub(crate) fn resolve_field_access_with_owner(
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
    let member_ty = catalog.resolve_member_type(
        type_q,
        field,
        Some((self_subst.as_str(), parent_owner_subst.as_str())),
        span,
        files,
    )?;
    Ok((type_q.to_owned(), member_ty))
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
    ty.rebind_owners(&pair_refs)
}

#[cfg(test)]
mod depth_tests {
    use super::*;
    use crate::error::LangExitKind;
    use crate::parser::schema::parse_schema_file;

    #[test]
    fn synthetic_deep_check_expr_rejects_with_span() {
        let sf = SourceFile::new(
            0,
            "synthetic.law",
            "schema S version 1 { entity E \"e\" { x: Bool \"x\"; } }".to_owned(),
        );
        let sch = parse_schema_file(&sf).unwrap();
        let files = vec![sf];
        let catalog = crate::check::schema::check_schema_files(&[sch], &files).unwrap();
        let sp = Span::new(0, 0, 1);
        let mut expr = Expr {
            kind: ExprKind::Bool(true),
            span: sp,
        };
        for _ in 0..200 {
            expr = Expr {
                kind: ExprKind::Unary {
                    op: UnaryOp::Not,
                    expr: Box::new(expr),
                },
                span: sp,
            };
        }
        let views = HashMap::new();
        let aliases = HashMap::new();
        let using_schemas = vec!["S".to_owned()];
        let mut env = ExprCheckEnv {
            using_schemas: &using_schemas,
            catalog: &catalog,
            vars: HashMap::new(),
            bound_owners: HashMap::new(),
            views: &views,
            view_aliases: &aliases,
            allow_prime: false,
            allow_views: false,
            next_anon_owner: 0,
            depth: 0,
        };
        let err = check_expr(&expr, Some(&ResolvedType::Bool), &mut env, &files).unwrap_err();
        assert_eq!(err.code, "nesting_depth_exceeded");
        assert_eq!(err.exit, LangExitKind::Invalid);
        assert!(err.span.is_some());
        assert!(err.line.is_some());
        assert!(err.col.is_some());
    }
}
