//! 純粋式（`Expr`）の双方向型検査（`definitions.md §1.3, §2`・`law.md §3, §4`）。

use crate::ast::expr::{Expr, ExprKind, QuantDomain, UnaryOp};
use crate::check::expr_type_ops::{
    check_binary, check_call, check_ctor_value, check_index, resolve_view_sig,
};
use crate::check::pattern::{check_match_exhaustiveness_and_reachability, check_pattern};
use crate::check::schema::{
    CheckedSchemaCatalog, ResolvedType, resolve_type_in_schemas, resolve_type_ref_in_schemas,
    span_err,
};
use crate::error::LangResult;
use crate::span::{SourceFile, Span};
use archsig_common::prime::is_prime;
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

pub fn check_expr(
    expr: &Expr,
    expected: Option<&ResolvedType>,
    env: &mut ExprCheckEnv<'_>,
    files: &[SourceFile],
) -> LangResult<ResolvedType> {
    match &expr.kind {
        ExprKind::Unit => Ok(ResolvedType::Unit),
        ExprKind::Bool(_) => Ok(ResolvedType::Bool),
        ExprKind::String(_) => Ok(ResolvedType::Text),
        ExprKind::Int(_) => {
            if matches!(expected, Some(ResolvedType::Q)) {
                Ok(ResolvedType::Q)
            } else {
                Ok(ResolvedType::Z)
            }
        }
        ExprKind::Rat { .. } => Ok(ResolvedType::Q),
        ExprKind::Fp(fp) => {
            if !is_prime(&fp.modulus) {
                return Err(span_err(
                    files,
                    expr.span,
                    "non_prime_modulus",
                    format!("`Fp({})` requires a prime modulus >= 2", fp.modulus),
                ));
            }
            Ok(ResolvedType::Fp(fp.modulus.clone()))
        }
        ExprKind::None => match expected {
            Some(ty @ ResolvedType::Option(_)) => Ok(ty.clone()),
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
            let t = check_expr(inner, inner_exp, env, files)?;
            Ok(ResolvedType::Option(Box::new(t)))
        }
        ExprKind::Var(name) => env.vars.get(name).cloned().ok_or_else(|| {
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
            Ok(sig.ret)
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
            let actual = check_expr(inner, Some(&resolved), env, files)?;
            if actual != resolved {
                return Err(span_err(
                    files,
                    expr.span,
                    "type_mismatch",
                    format!("type annotation expects `{resolved:?}`, got `{actual:?}`"),
                ));
            }
            Ok(resolved)
        }
        ExprKind::Tuple(items) => {
            let exp_items = match expected {
                Some(ResolvedType::Tuple(ts)) if ts.len() == items.len() => Some(ts.as_slice()),
                _ => None,
            };
            let mut out = Vec::with_capacity(items.len());
            for (idx, it) in items.iter().enumerate() {
                let e = exp_items.and_then(|s| s.get(idx));
                out.push(check_expr(it, e, env, files)?);
            }
            Ok(ResolvedType::Tuple(out))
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
            let owner_ty = check_expr(owner, None, env, files)?;
            let matches_root = matches!(
                &owner_ty,
                ResolvedType::Entity(q) | ResolvedType::Ref(q) if q == &root_q
            );
            if !matches_root {
                return Err(span_err(
                    files,
                    owner.span,
                    "owner_type_mismatch",
                    format!(
                        "`owned<{target_q}>(...)` expects owner `{root_q}`, got `{owner_ty:?}`"
                    ),
                ));
            }
            let owner_var = match &owner.kind {
                ExprKind::Var(v) => v.clone(),
                _ => env.fresh_anon_owner(),
            };
            Ok(ResolvedType::Set(Box::new(ResolvedType::Owned {
                target: target_q,
                owner: owner_var,
            })))
        }
        ExprKind::Count(inner) => {
            let ty = check_expr(inner, None, env, files)?;
            match ty {
                ResolvedType::Set(_) | ResolvedType::List(_) => Ok(ResolvedType::Z),
                _ => Err(span_err(
                    files,
                    expr.span,
                    "type_mismatch",
                    format!("`count(...)` expects `Set<T>` or `List<T>`, found `{ty:?}`"),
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
            let ty = check_expr(inner, None, env, files)?;
            let elem_ty = match ty {
                ResolvedType::Set(t) | ResolvedType::List(t) => *t,
                _ => {
                    return Err(span_err(
                        files,
                        expr.span,
                        "type_mismatch",
                        format!("`sum(...)` expects `Set<T>` or `List<T>`, found `{ty:?}`"),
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
                            format!("`sum(...)` has type `{elem_ty:?}`, expected `{exp:?}`"),
                        ));
                    }
                    Ok(elem_ty)
                }
                _ => Err(span_err(
                    files,
                    expr.span,
                    "type_mismatch",
                    format!(
                        "`sum(...)` element type must be `Z`, `Q`, or `Fp(p)`, found `{elem_ty:?}`"
                    ),
                )),
            }
        }
        ExprKind::Rem { expr: inner, .. } => {
            let ty = check_expr(inner, Some(&ResolvedType::Z), env, files)?;
            if ty != ResolvedType::Z {
                return Err(span_err(
                    files,
                    expr.span,
                    "type_mismatch",
                    format!("`rem(e, m)` requires `e : Z`, found `{ty:?}`"),
                ));
            }
            Ok(ResolvedType::Z)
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
            let target_ty = check_expr(target, None, env, files)?;
            let owned_anon;
            let target_var = match &target.kind {
                ExprKind::Var(v) => Some(v.as_str()),
                _ => {
                    owned_anon = env.fresh_anon_owner();
                    Some(owned_anon.as_str())
                }
            };
            resolve_field_access_with_var(
                &target_ty,
                target_var,
                field,
                expr.span,
                env.catalog,
                files,
            )
        }
        ExprKind::TupleIndex { target, index } => {
            let ty = check_expr(target, None, env, files)?;
            match ty {
                ResolvedType::Tuple(ts) => ts.get(*index).cloned().ok_or_else(|| {
                    span_err(
                        files,
                        expr.span,
                        "tuple_index_out_of_bounds",
                        format!("tuple index `.{index}` out of bounds (len {})", ts.len()),
                    )
                }),
                _ => Err(span_err(
                    files,
                    expr.span,
                    "type_mismatch",
                    format!("tuple projection `.{index}` requires tuple, found `{ty:?}`"),
                )),
            }
        }
        ExprKind::Call { callee, args } => {
            check_call(callee, args, expected, expr.span, env, files)
        }
        ExprKind::Index { target, index } => check_index(target, index, expr.span, env, files),
        ExprKind::Pow { base, .. } => {
            let exp_num = match expected {
                Some(t @ (ResolvedType::Z | ResolvedType::Q | ResolvedType::Fp(_))) => Some(t),
                _ => None,
            };
            let ty = check_expr(base, exp_num, env, files)?;
            match ty {
                ResolvedType::Z | ResolvedType::Q | ResolvedType::Fp(_) => Ok(ty),
                _ => Err(span_err(
                    files,
                    expr.span,
                    "type_mismatch",
                    format!(
                        "exponentiation `^` requires numeric type (`Z`/`Q`/`Fp`), found `{ty:?}`"
                    ),
                )),
            }
        }
        ExprKind::Unary { op, expr: inner } => match op {
            UnaryOp::Not => {
                let ty = check_expr(inner, Some(&ResolvedType::Bool), env, files)?;
                if ty != ResolvedType::Bool {
                    return Err(span_err(
                        files,
                        expr.span,
                        "type_mismatch",
                        format!("`not` expects `Bool`, found `{ty:?}`"),
                    ));
                }
                Ok(ResolvedType::Bool)
            }
            UnaryOp::Neg => {
                let exp_num = match expected {
                    Some(t @ (ResolvedType::Z | ResolvedType::Q | ResolvedType::Fp(_))) => Some(t),
                    _ => None,
                };
                let ty = check_expr(inner, exp_num, env, files)?;
                match ty {
                    ResolvedType::Z | ResolvedType::Q | ResolvedType::Fp(_) => Ok(ty),
                    _ => Err(span_err(
                        files,
                        expr.span,
                        "type_mismatch",
                        format!("unary `-` expects `Z`, `Q`, or `Fp(p)`, found `{ty:?}`"),
                    )),
                }
            }
        },
        ExprKind::Binary { op, lhs, rhs } => {
            check_binary(*op, lhs, rhs, expected, expr.span, env, files)
        }
        ExprKind::Let { name, value, body } => {
            let val_ty = check_expr(value, None, env, files)?;
            env.bind_var(name, val_ty, expr.span, files)?;
            let res = check_expr(body, expected, env, files);
            env.unbind_var(name);
            Ok(escape_bound_owners(&res?, &[name.as_str()], env))
        }
        ExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let cond_ty = check_expr(cond, Some(&ResolvedType::Bool), env, files)?;
            if cond_ty != ResolvedType::Bool {
                return Err(span_err(
                    files,
                    cond.span,
                    "type_mismatch",
                    format!("`if` condition must be `Bool`, found `{cond_ty:?}`"),
                ));
            }
            let t_ty = check_expr(then_branch, expected, env, files)?;
            let e_ty = check_expr(else_branch, Some(&t_ty), env, files)?;
            if t_ty != e_ty {
                return Err(span_err(
                    files,
                    expr.span,
                    "type_mismatch",
                    format!("`if` branches have incompatible types `{t_ty:?}` vs `{e_ty:?}`"),
                ));
            }
            Ok(t_ty)
        }
        ExprKind::Match { scrutinee, arms } => {
            let scr_ty = check_expr(scrutinee, None, env, files)?;
            let mut result_ty: Option<ResolvedType> = expected.cloned();
            let mut arm_bindings = Vec::with_capacity(arms.len());
            for arm in arms {
                let mut arm_vars = HashMap::new();
                check_pattern(
                    &arm.pattern,
                    &scr_ty,
                    env.using_schemas,
                    env.catalog,
                    &env.vars,
                    &mut arm_vars,
                    files,
                )?;
                arm_bindings.push(arm_vars);
            }
            check_match_exhaustiveness_and_reachability(
                &scr_ty,
                arms,
                env.catalog,
                expr.span,
                files,
            )?;
            for (arm, arm_vars) in arms.iter().zip(arm_bindings) {
                let bound_names: Vec<String> = arm_vars.keys().cloned().collect();
                for (k, v) in arm_vars {
                    env.bind_var(&k, v, arm.pattern.span, files)?;
                }
                let body_ty = check_expr(&arm.body, result_ty.as_ref(), env, files);
                for k in &bound_names {
                    env.unbind_var(k);
                }
                let name_refs: Vec<&str> = bound_names.iter().map(String::as_str).collect();
                let bty = escape_bound_owners(&body_ty?, &name_refs, env);
                if let Some(prev) = &result_ty {
                    if *prev != bty {
                        return Err(span_err(
                            files,
                            arm.span,
                            "type_mismatch",
                            format!("`match` arm type `{bty:?}` differs from `{prev:?}`"),
                        ));
                    }
                } else {
                    result_ty = Some(bty);
                }
            }
            Ok(result_ty.expect("match always has >= 1 arm"))
        }
        ExprKind::Quant {
            var, domain, body, ..
        } => {
            let elem_ty = match domain {
                QuantDomain::Collection(col) => {
                    let cty = check_expr(col, None, env, files)?;
                    match cty {
                        ResolvedType::Set(t) | ResolvedType::List(t) => *t,
                        _ => {
                            return Err(span_err(
                                files,
                                col.span,
                                "type_mismatch",
                                format!(
                                    "quantifier domain must be `Set<T>` or `List<T>`, found `{cty:?}`"
                                ),
                            ));
                        }
                    }
                }
                QuantDomain::Type(te) => resolve_type_in_schemas(
                    te,
                    env.using_schemas,
                    env.catalog,
                    &env.bound_owners,
                    true,
                    files,
                )?,
            };
            env.bind_var(var, elem_ty, expr.span, files)?;
            let bty = check_expr(body, Some(&ResolvedType::Bool), env, files);
            env.unbind_var(var);
            let bty = bty?;
            if bty != ResolvedType::Bool {
                return Err(span_err(
                    files,
                    body.span,
                    "type_mismatch",
                    format!("quantifier body must be `Bool`, found `{bty:?}`"),
                ));
            }
            Ok(ResolvedType::Bool)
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
) -> LangResult<ResolvedType> {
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
            ResolvedType::Set(Box::new(t.clone()))
        } else {
            ResolvedType::List(Box::new(t.clone()))
        });
    }
    let mut elem_ty: Option<ResolvedType> = inner_exp.cloned();
    for it in items {
        let actual = check_expr(it, elem_ty.as_ref(), env, files)?;
        if let Some(prev) = &elem_ty {
            if *prev != actual {
                return Err(span_err(
                    files,
                    it.span,
                    "type_mismatch",
                    format!("collection element type `{actual:?}` differs from `{prev:?}`"),
                ));
            }
        } else {
            elem_ty = Some(actual);
        }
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
        ResolvedType::Set(Box::new(t))
    } else {
        ResolvedType::List(Box::new(t))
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
) -> LangResult<ResolvedType> {
    let span = elem.span;
    let iter_ty = check_expr(iter, None, env, files)?;
    let var_ty = match iter_ty {
        ResolvedType::Set(t) | ResolvedType::List(t) => *t,
        _ => {
            return Err(span_err(
                files,
                iter.span,
                "type_mismatch",
                format!("comprehension source must be `Set<T>` or `List<T>`, found `{iter_ty:?}`"),
            ));
        }
    };
    env.bind_var(var, var_ty, span, files)?;
    let filter_res = if let Some(f) = filter {
        let fty = check_expr(f, Some(&ResolvedType::Bool), env, files);
        match fty {
            Ok(ResolvedType::Bool) => Ok(()),
            Ok(other) => Err(span_err(
                files,
                f.span,
                "type_mismatch",
                format!("comprehension `where` filter must be `Bool`, found `{other:?}`"),
            )),
            Err(e) => Err(e),
        }
    } else {
        Ok(())
    };
    let elem_res = filter_res.and_then(|()| check_expr(elem, None, env, files));
    env.unbind_var(var);
    let elem_ty = escape_bound_owners(&elem_res?, &[var], env);
    if is_set && elem_ty.contains_fn() {
        return Err(span_err(
            files,
            span,
            "set_fn_forbidden",
            "`Set<T>` element type cannot contain `Fn<...>`",
        ));
    }
    Ok(if is_set {
        ResolvedType::Set(Box::new(elem_ty))
    } else {
        ResolvedType::List(Box::new(elem_ty))
    })
}

pub fn resolve_field_access(
    target_ty: &ResolvedType,
    field: &str,
    span: Span,
    catalog: &CheckedSchemaCatalog,
    files: &[SourceFile],
) -> LangResult<ResolvedType> {
    resolve_field_access_with_var(target_ty, None, field, span, catalog, files)
}

pub fn resolve_field_access_with_var(
    target_ty: &ResolvedType,
    target_var: Option<&str>,
    field: &str,
    span: Span,
    catalog: &CheckedSchemaCatalog,
    files: &[SourceFile],
) -> LangResult<ResolvedType> {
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
                format!("cannot access field `.{field}` on type `{target_ty:?}`"),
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
        return Ok(rebind_owner_pairs(&f.ty, &subst));
    }
    if let Some(arr) = catalog.arrows.get(type_q) {
        if field == "from" || field == "to" {
            let ep_q = if field == "from" {
                &arr.from_entity
            } else {
                &arr.to_entity
            };
            if ep_q == &arr.owned_by.1 {
                return Ok(ResolvedType::Ref(ep_q.clone()));
            }
            return Ok(ResolvedType::Owned {
                target: ep_q.clone(),
                owner: parent_owner_subst,
            });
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
        return Ok(rebind_owner_pairs(&f.ty, &subst));
    }
    Err(span_err(
        files,
        span,
        "invalid_field_access",
        format!("`{type_q}` is not an entity or arrow"),
    ))
}

fn escape_bound_owners(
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
