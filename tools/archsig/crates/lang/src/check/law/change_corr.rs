//! `*.law` `change`・`correspondence` 宣言検査。

use super::{
    LawDeclKind, ModuleScope, check_bool_expr, check_nonneg_cost, check_op_ref, check_param_field,
    make_expr_env, resolve_decl_ref, resolve_params,
};
use crate::ast::law::{ChangeClause, ChangeDecl, CorrClause, CorrespondenceDecl, FixTarget};
use crate::check::expr_type::check_expr;
use crate::check::schema::{CheckedSchemaCatalog, ResolvedType, span_err};
use crate::digest::format_resolved_type as fmt_ty;
use crate::error::LangResult;
use crate::span::SourceFile;
use crate::typed::{
    CheckedChange, CheckedChangeClause, CheckedCorrClause, CheckedCorrespondence, CheckedSymRule,
    CheckedWordStep,
};
use std::collections::HashSet;

pub(crate) fn check_change_decl(
    ch: &ChangeDecl,
    mod_name: &str,
    using_schemas: &[String],
    schemas: &CheckedSchemaCatalog,
    scope: &ModuleScope,
    files: &[SourceFile],
) -> LangResult<CheckedChange> {
    let params = resolve_params(&ch.params, using_schemas, schemas, files)?;
    let default_cost = ch
        .default_cost
        .as_ref()
        .map(|cost| check_nonneg_cost(cost, ch.span, files))
        .transpose()?;
    let mut base_env = make_expr_env(&params, using_schemas, schemas, scope, false);
    let when_expr = ch
        .when_expr
        .as_ref()
        .map(|w| check_bool_expr(w, &mut base_env, "`change` `when` guard", files))
        .transpose()?;

    let mut fixed_fields: HashSet<(String, String)> = HashSet::new();
    let mut allowed_fields: HashSet<(String, String)> = HashSet::new();
    let mut checked_clauses = Vec::with_capacity(ch.clauses.len());

    for clause in &ch.clauses {
        match clause {
            ChangeClause::Fix { target, span } => match target {
                FixTarget::Decl(dref) => {
                    let (decl_qname, kind) = resolve_decl_ref(dref, scope, *span, files)?;
                    if !matches!(kind, LawDeclKind::Invariant | LawDeclKind::View) {
                        return Err(span_err(
                            files,
                            *span,
                            "invalid_fix_target",
                            format!(
                                "`fix {}` must target an `invariant` or `view`",
                                dref.joined()
                            ),
                        ));
                    }
                    checked_clauses.push(CheckedChangeClause::FixDecl(decl_qname));
                }
                FixTarget::Field { target, field } => {
                    let (owner_type_qname, _) =
                        check_param_field(target, field, *span, &base_env, schemas, files)?;
                    let key = (target.clone(), field.clone());
                    if allowed_fields.contains(&key) {
                        return Err(span_err(
                            files,
                            *span,
                            "conclusion_injection",
                            format!("field `{target}.{field}` cannot be both `fix` and `allow`"),
                        ));
                    }
                    fixed_fields.insert(key);
                    checked_clauses.push(CheckedChangeClause::FixField {
                        target: target.clone(),
                        owner_type_qname,
                        field: field.clone(),
                    });
                }
            },
            ChangeClause::Allow {
                target,
                field,
                value,
                cost,
                span,
            } => {
                let (owner_type_qname, fty) =
                    check_param_field(target, field, *span, &base_env, schemas, files)?;
                let key = (target.clone(), field.clone());
                if fixed_fields.contains(&key) {
                    return Err(span_err(
                        files,
                        *span,
                        "conclusion_injection",
                        format!("field `{target}.{field}` is fixed and cannot appear in `allow`"),
                    ));
                }
                allowed_fields.insert(key);
                let checked_cost = cost
                    .as_ref()
                    .map(|c| check_nonneg_cost(c, *span, files))
                    .transpose()?;
                let typed_val = check_expr(value, Some(&fty), &mut base_env, files)?;
                if typed_val.ty != fty {
                    return Err(span_err(
                        files,
                        value.span,
                        "type_mismatch",
                        format!(
                            "`allow {target}.{field}` expects `{}`, got `{}`",
                            fmt_ty(&fty),
                            fmt_ty(&typed_val.ty)
                        ),
                    ));
                }
                checked_clauses.push(CheckedChangeClause::Allow {
                    target: target.clone(),
                    owner_type_qname,
                    field: field.clone(),
                    value: typed_val,
                    cost: checked_cost,
                });
            }
            ChangeClause::ObserveCost { expr, cost, span } => {
                let typed_expr = check_expr(expr, None, &mut base_env, files)?;
                let checked_cost = check_nonneg_cost(cost, *span, files)?;
                checked_clauses.push(CheckedChangeClause::ObserveCost {
                    expr: typed_expr,
                    cost: checked_cost,
                });
            }
            ChangeClause::Goal { expr, .. } => {
                let mut goal_env = make_expr_env(&params, using_schemas, schemas, scope, true);
                let typed_goal = check_bool_expr(expr, &mut goal_env, "`change` `goal`", files)?;
                checked_clauses.push(CheckedChangeClause::Goal(typed_goal));
            }
            ChangeClause::Invertible { expr, span } => {
                let mut inv_env = make_expr_env(&params, using_schemas, schemas, scope, true);
                let typed_inv = check_expr(expr, None, &mut inv_env, files)?;
                if !matches!(
                    typed_inv.ty,
                    ResolvedType::Z | ResolvedType::Q | ResolvedType::Fp(_)
                ) {
                    return Err(span_err(
                        files,
                        *span,
                        "invertible_non_ring_type",
                        format!(
                            "`invertible` expression must have ring type `Z`, `Q`, or `Fp(p)`, found `{}`",
                            fmt_ty(&typed_inv.ty)
                        ),
                    ));
                }
                checked_clauses.push(CheckedChangeClause::Invertible(typed_inv));
            }
        }
    }
    Ok(CheckedChange {
        qname: format!("{mod_name}.{}", ch.name),
        short_name: ch.name.clone(),
        params,
        default_cost,
        when_expr,
        clauses: checked_clauses,
    })
}

pub(crate) fn check_correspondence_decl(
    corr: &CorrespondenceDecl,
    mod_name: &str,
    using_schemas: &[String],
    schemas: &CheckedSchemaCatalog,
    scope: &ModuleScope,
    files: &[SourceFile],
) -> LangResult<CheckedCorrespondence> {
    let left_checked = resolve_params(&corr.left_params, using_schemas, schemas, files)?;
    let mut combined_ast_params = corr.left_params.clone();
    combined_ast_params.extend(corr.right_params.iter().cloned());
    let params = resolve_params(&combined_ast_params, using_schemas, schemas, files)?;
    let right_checked = params[left_checked.len()..].to_vec();
    let mut env = make_expr_env(&params, using_schemas, schemas, scope, false);

    let mut symmetries = HashSet::new();
    for clause in &corr.clauses {
        if let CorrClause::Symmetry { name, .. } = clause {
            symmetries.insert(name.clone());
        }
    }

    let mut checked_clauses = Vec::with_capacity(corr.clauses.len());
    for clause in &corr.clauses {
        match clause {
            CorrClause::Map { left, right, span } => {
                let lty_res = check_expr(left, None, &mut env, files);
                let typed_right = match &lty_res {
                    Ok(lt) => check_expr(right, Some(&lt.ty), &mut env, files)?,
                    Err(_) => check_expr(right, None, &mut env, files)?,
                };
                let typed_left = match lty_res {
                    Ok(lt) => lt,
                    Err(_) => check_expr(left, Some(&typed_right.ty), &mut env, files)?,
                };
                if typed_left.ty != typed_right.ty {
                    return Err(span_err(
                        files,
                        *span,
                        "type_mismatch",
                        format!(
                            "`correspondence` `map` types differ: `{}` vs `{}`",
                            fmt_ty(&typed_left.ty),
                            fmt_ty(&typed_right.ty)
                        ),
                    ));
                }
                checked_clauses.push(CheckedCorrClause::Map {
                    left: typed_left,
                    right: typed_right,
                });
            }
            CorrClause::Lift {
                target,
                field,
                expr,
                span,
            } => {
                let (owner_type_qname, fty) =
                    check_param_field(target, field, *span, &env, schemas, files)?;
                let typed_expr = check_expr(expr, Some(&fty), &mut env, files)?;
                if typed_expr.ty != fty {
                    return Err(span_err(
                        files,
                        expr.span,
                        "type_mismatch",
                        format!(
                            "`lift {target}.{field}` expects `{}`, got `{}`",
                            fmt_ty(&fty),
                            fmt_ty(&typed_expr.ty)
                        ),
                    ));
                }
                checked_clauses.push(CheckedCorrClause::Lift {
                    target: target.clone(),
                    owner_type_qname,
                    field: field.clone(),
                    expr: typed_expr,
                });
            }
            CorrClause::Domain { expr, .. } => {
                let typed_dom =
                    check_bool_expr(expr, &mut env, "`correspondence` `domain`", files)?;
                checked_clauses.push(CheckedCorrClause::Domain(typed_dom));
            }
            CorrClause::Preserve { target, span } => {
                let (target_qname, kind) = resolve_decl_ref(target, scope, *span, files)?;
                if !matches!(kind, LawDeclKind::Invariant | LawDeclKind::View) {
                    return Err(span_err(
                        files,
                        *span,
                        "invalid_preserve_target",
                        format!(
                            "`preserve {}` must target an `invariant` or `view`",
                            target.joined()
                        ),
                    ));
                }
                checked_clauses.push(CheckedCorrClause::Preserve(target_qname));
            }
            CorrClause::Translate {
                from_op,
                to_ops,
                span,
            } => {
                let (resolved_from, _) = check_op_ref(from_op, scope, *span, files)?;
                let mut resolved_tos = Vec::with_capacity(to_ops.len());
                for to in to_ops {
                    let (resolved_to, _) = check_op_ref(to, scope, *span, files)?;
                    resolved_tos.push(resolved_to);
                }
                checked_clauses.push(CheckedCorrClause::Translate {
                    from_op: resolved_from,
                    to_ops: resolved_tos,
                });
            }
            CorrClause::CheckWord {
                name,
                params: wparams,
                steps,
                span: _,
            } => {
                let (checked_wparams, checked_steps) = check_word_steps(
                    &combined_ast_params,
                    wparams,
                    steps,
                    using_schemas,
                    schemas,
                    scope,
                    files,
                )?;
                checked_clauses.push(CheckedCorrClause::CheckWord {
                    name: name.clone(),
                    params: checked_wparams,
                    steps: checked_steps,
                });
            }
            CorrClause::LiftWord {
                name,
                params: wparams,
                steps,
                max_length,
                span: _,
            } => {
                let (checked_wparams, checked_steps) = check_word_steps(
                    &combined_ast_params,
                    wparams,
                    steps,
                    using_schemas,
                    schemas,
                    scope,
                    files,
                )?;
                checked_clauses.push(CheckedCorrClause::LiftWord {
                    name: name.clone(),
                    params: checked_wparams,
                    steps: checked_steps,
                    max_length: *max_length,
                });
            }
            CorrClause::Symmetry { name, rules, .. } => {
                checked_clauses.push(CheckedCorrClause::Symmetry {
                    name: name.clone(),
                    rules: rules
                        .iter()
                        .map(|r| CheckedSymRule {
                            lhs: r.lhs.clone(),
                            rhs: r.rhs.clone(),
                        })
                        .collect(),
                });
            }
            CorrClause::Transition { name, span } => {
                let resolved_name = if symmetries.contains(name) {
                    name.clone()
                } else {
                    match check_op_ref(name, scope, *span, files) {
                        Ok((op_qname, _)) => op_qname,
                        Err(e) => {
                            if e.code == "ambiguous_operation" {
                                return Err(e);
                            }
                            return Err(span_err(
                                files,
                                *span,
                                "unknown_transition",
                                format!("unknown symmetry/operation `{name}` in `transition`"),
                            ));
                        }
                    }
                };
                checked_clauses.push(CheckedCorrClause::Transition {
                    name: resolved_name,
                });
            }
            CorrClause::AllowSymmetry { names, span } => {
                for n in names {
                    if !symmetries.contains(n) {
                        return Err(span_err(
                            files,
                            *span,
                            "unknown_symmetry",
                            format!("unknown symmetry `{n}` in `allow_symmetry`"),
                        ));
                    }
                }
                checked_clauses.push(CheckedCorrClause::AllowSymmetry {
                    names: names.clone(),
                });
            }
        }
    }
    Ok(CheckedCorrespondence {
        qname: format!("{mod_name}.{}", corr.name),
        short_name: corr.name.clone(),
        left_params: left_checked,
        right_params: right_checked,
        clauses: checked_clauses,
    })
}

type CheckedWordData = (Vec<(String, ResolvedType)>, Vec<CheckedWordStep>);

fn check_word_steps(
    combined_ast_params: &[crate::ast::types::Param],
    wparams: &[crate::ast::types::Param],
    steps: &[crate::ast::law::WordStep],
    using_schemas: &[String],
    schemas: &CheckedSchemaCatalog,
    scope: &ModuleScope,
    files: &[SourceFile],
) -> LangResult<CheckedWordData> {
    let mut combined = combined_ast_params.to_vec();
    combined.extend(wparams.iter().cloned());
    let resolved = resolve_params(&combined, using_schemas, schemas, files)?;
    let checked_wparams: Vec<(String, ResolvedType)> = resolved[combined_ast_params.len()..]
        .iter()
        .map(|p| (p.name.clone(), p.ty.clone()))
        .collect();
    let mut w_env = make_expr_env(&resolved, using_schemas, schemas, scope, false);
    let mut checked_steps = Vec::with_capacity(steps.len());
    for step in steps {
        let (op_qname, ptys) = check_op_ref(&step.op, scope, step.span, files)?;
        if ptys.len() != step.args.len() {
            return Err(span_err(
                files,
                step.span,
                "arity_mismatch",
                format!(
                    "operation `{}` expects {} args, got {}",
                    step.op,
                    ptys.len(),
                    step.args.len()
                ),
            ));
        }
        let mut typed_args = Vec::with_capacity(step.args.len());
        for (arg, exp) in step.args.iter().zip(ptys.iter()) {
            let act = check_expr(arg, Some(exp), &mut w_env, files)?;
            if &act.ty != exp {
                return Err(span_err(
                    files,
                    arg.span,
                    "type_mismatch",
                    format!(
                        "word step `{}` arg expects `{}`, got `{}`",
                        step.op,
                        fmt_ty(exp),
                        fmt_ty(&act.ty)
                    ),
                ));
            }
            typed_args.push(act);
        }
        checked_steps.push(CheckedWordStep {
            op: op_qname,
            args: typed_args,
        });
    }
    Ok((checked_wparams, checked_steps))
}
