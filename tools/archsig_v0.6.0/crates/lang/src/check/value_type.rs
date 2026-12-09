//! Observation DSL 値式（`ValueExpr`）の型検査（`inputs.md §2.1`）。

use crate::ast::archmap::{ValueExpr, ValueExprKind};
use crate::check::expr_type::{ExprCheckEnv, check_expr};
use crate::check::pattern::resolve_ctor_short_name;
use crate::check::schema::{CheckedSchemaCatalog, ResolvedType, span_err};
use crate::digest::format_resolved_type as fmt_ty;
use crate::error::LangResult;
use crate::span::{SourceFile, Span};
use archsig_common::prime::is_prime;
use num_bigint::BigInt;
use std::collections::{BTreeMap, HashMap, HashSet};

pub struct ValueTypeCtx<'a> {
    pub using_schemas: &'a [String],
    pub catalog: &'a CheckedSchemaCatalog,
    /// 現スナップショット内 subject_id -> 完全修飾型名（Entity / Arrow）
    pub snapshot_subjects: &'a BTreeMap<String, String>,
    /// 別スナップショット内 (snapshot_id, subject_id) -> 完全修飾型名
    pub all_snapshot_subjects: &'a HashMap<(String, String), String>,
    /// 解釈分岐（`branch`）のパラメータ束縛
    pub branch_params: &'a HashMap<String, ResolvedType>,
    /// 自スナップショット参照（`subject -> (owner_subject_id)`）
    pub subject_owners: &'a BTreeMap<String, Option<String>>,
    /// 全スナップショット横断の所有者（`(snapshot_id, subject_id) -> owner_subject_id`）
    pub all_snapshot_owners: &'a HashMap<(String, String), Option<String>>,
    /// 所有者期待値検証用: 代入対象エンティティ/アローの期待所有者 subject ID
    pub expected_owner_subject: Option<&'a str>,
}

pub fn check_value_expr(
    val: &ValueExpr,
    expected: &ResolvedType,
    ctx: &ValueTypeCtx<'_>,
    files: &[SourceFile],
) -> LangResult<()> {
    check_value_expr_depth(val, expected, ctx, files, 0)
}

fn check_value_expr_depth(
    val: &ValueExpr,
    expected: &ResolvedType,
    ctx: &ValueTypeCtx<'_>,
    files: &[SourceFile],
    depth: usize,
) -> LangResult<()> {
    if depth >= crate::parser::MAX_NESTING_DEPTH {
        return Err(span_err(
            files,
            val.span,
            "nesting_depth_exceeded",
            format!(
                "value expression nesting depth exceeds maximum allowed ({})",
                crate::parser::MAX_NESTING_DEPTH
            ),
        ));
    }
    archsig_common::maybe_grow_stack(|| {
        check_value_expr_depth_inner(val, expected, ctx, files, depth)
    })
}

fn check_value_expr_depth_inner(
    val: &ValueExpr,
    expected: &ResolvedType,
    ctx: &ValueTypeCtx<'_>,
    files: &[SourceFile],
    depth: usize,
) -> LangResult<()> {
    match (&val.kind, expected) {
        (ValueExprKind::Missing, _) => Ok(()),
        (ValueExprKind::Unit, ResolvedType::Unit) => Ok(()),
        (ValueExprKind::Bool(_), ResolvedType::Bool) => Ok(()),
        (ValueExprKind::String(_), ResolvedType::Text) => Ok(()),
        (ValueExprKind::Int(_), ResolvedType::Z | ResolvedType::Q) => Ok(()),
        (ValueExprKind::Rat { .. }, ResolvedType::Q) => Ok(()),
        (ValueExprKind::Fp(fp), ResolvedType::Fp(exp_m)) => {
            if !is_prime(&fp.modulus) {
                return Err(span_err(
                    files,
                    val.span,
                    "non_prime_modulus",
                    format!("`Fp({})` requires a prime modulus >= 2", fp.modulus),
                ));
            }
            if &fp.modulus != exp_m {
                return Err(span_err(
                    files,
                    val.span,
                    "coeff_domain_mismatch",
                    format!("expected `Fp({exp_m})`, found `Fp({})`", fp.modulus),
                ));
            }
            Ok(())
        }
        (ValueExprKind::None, ResolvedType::Option(_)) => Ok(()),
        (ValueExprKind::Some(inner), ResolvedType::Option(t)) => {
            check_value_expr_depth(inner, t, ctx, files, depth + 1)
        }
        (ValueExprKind::Annotated { expr, ty }, exp) => {
            let mut bound_owners = HashMap::new();
            let mut concrete_subjects = HashSet::new();
            for (sid, ty_q) in ctx.snapshot_subjects {
                if !ctx.branch_params.contains_key(sid)
                    && ctx.subject_owners.get(sid).is_some_and(Option::is_none)
                    && ctx
                        .catalog
                        .entities
                        .get(ty_q)
                        .is_some_and(|e| e.owned_by.is_none())
                {
                    bound_owners.insert(sid.clone(), ty_q.clone());
                    concrete_subjects.insert(sid.as_str());
                }
            }
            for (pname, pty) in ctx.branch_params {
                if let ResolvedType::Entity(q) | ResolvedType::Ref(q) = pty
                    && ctx
                        .catalog
                        .entities
                        .get(q)
                        .is_some_and(|e| e.owned_by.is_none())
                {
                    bound_owners.insert(pname.clone(), q.clone());
                }
            }
            let self_owner = ctx.expected_owner_subject.and_then(|sid| {
                if !ctx.branch_params.contains_key(sid)
                    && ctx.subject_owners.get(sid).is_some_and(Option::is_none)
                {
                    ctx.snapshot_subjects
                        .get(sid)
                        .filter(|q| {
                            ctx.catalog
                                .entities
                                .get(*q)
                                .is_some_and(|e| e.owned_by.is_none())
                        })
                        .map(|q| (sid, q.as_str()))
                } else {
                    None
                }
            });
            let resolved = crate::check::type_resolve::resolve_type_in_value_scope(
                ty,
                ctx.using_schemas,
                ctx.catalog,
                &bound_owners,
                self_owner,
                true,
                files,
            )?;
            if !value_annotation_matches(&resolved, exp, &concrete_subjects) {
                return Err(span_err(
                    files,
                    val.span,
                    "type_mismatch",
                    format!(
                        "annotation `{}` does not match expected `{}`",
                        fmt_ty(&resolved),
                        fmt_ty(exp)
                    ),
                ));
            }
            check_value_expr_depth(expr, exp, ctx, files, depth + 1)
        }
        (ValueExprKind::Tuple(items), ResolvedType::Tuple(ts)) if items.len() == ts.len() => {
            for (v, t) in items.iter().zip(ts.iter()) {
                check_value_expr_depth(v, t, ctx, files, depth + 1)?;
            }
            Ok(())
        }
        (ValueExprKind::List(items), ResolvedType::List(t))
        | (ValueExprKind::Set(items), ResolvedType::Set(t)) => {
            for v in items {
                check_value_expr_depth(v, t, ctx, files, depth + 1)?;
            }
            Ok(())
        }
        (ValueExprKind::Map(entries), ResolvedType::Map(k_ty, v_ty)) => {
            for (k, v) in entries {
                check_value_expr_depth(k, k_ty, ctx, files, depth + 1)?;
                check_value_expr_depth(v, v_ty, ctx, files, depth + 1)?;
            }
            Ok(())
        }
        (ValueExprKind::Ident(name), exp) => {
            if let Some(pty) = ctx.branch_params.get(name) {
                if pty == exp {
                    return Ok(());
                }
                return Err(span_err(
                    files,
                    val.span,
                    "type_mismatch",
                    format!(
                        "branch parameter `{name}` has type `{}`, expected `{}`",
                        fmt_ty(pty),
                        fmt_ty(exp)
                    ),
                ));
            }
            let Some(subj_type) = ctx.snapshot_subjects.get(name) else {
                return Err(span_err(
                    files,
                    val.span,
                    "unknown_subject",
                    format!("unknown subject or identifier `{name}` in snapshot"),
                ));
            };
            check_subject_ref_compat(name, subj_type, None, exp, val.span, ctx, files)
        }
        (ValueExprKind::SnapRef { snapshot, subject }, exp) => {
            let Some(subj_type) = ctx
                .all_snapshot_subjects
                .get(&(snapshot.clone(), subject.clone()))
            else {
                return Err(span_err(
                    files,
                    val.span,
                    "unknown_snap_ref",
                    format!("unknown snapshot reference `@{snapshot}/{subject}`"),
                ));
            };
            check_subject_ref_compat(
                subject,
                subj_type,
                Some(snapshot.as_str()),
                exp,
                val.span,
                ctx,
                files,
            )
        }
        (ValueExprKind::Ctor { path, args }, ResolvedType::Data(data_q)) => {
            let data = &ctx.catalog.data_types[data_q];
            let short = resolve_ctor_short_name(path, data_q, ctx.using_schemas, val.span, files)?;
            let Some(ctor) = data.ctors.iter().find(|c| c.name == short) else {
                return Err(span_err(
                    files,
                    val.span,
                    "unknown_constructor",
                    format!("data `{data_q}` has no constructor `{short}`"),
                ));
            };
            if ctor.args.len() != args.len() {
                return Err(span_err(
                    files,
                    val.span,
                    "constructor_arity_mismatch",
                    format!(
                        "constructor `{}` expects {} arguments, got {}",
                        ctor.qname,
                        ctor.args.len(),
                        args.len()
                    ),
                ));
            }
            for (av, at) in args.iter().zip(&ctor.args) {
                check_value_expr_depth(av, at, ctx, files, depth + 1)?;
            }
            Ok(())
        }
        (
            ValueExprKind::Fn { params, body },
            ResolvedType::Fn {
                params: exp_ps,
                ret,
            },
        ) => {
            if params.len() != exp_ps.len() {
                return Err(span_err(
                    files,
                    val.span,
                    "arity_mismatch",
                    format!(
                        "`fn` expects {} parameters, got {}",
                        exp_ps.len(),
                        params.len()
                    ),
                ));
            }
            let empty_views = HashMap::new();
            let empty_aliases = HashMap::new();
            let mut vars = HashMap::new();
            let mut bound_owners = HashMap::new();
            for (p, exp_p) in params.iter().zip(exp_ps.iter()) {
                let resolved_p = crate::check::schema::resolve_type_in_schemas(
                    &p.ty,
                    ctx.using_schemas,
                    ctx.catalog,
                    &bound_owners,
                    true,
                    files,
                )?;
                if &resolved_p != exp_p {
                    return Err(span_err(
                        files,
                        p.span,
                        "type_mismatch",
                        format!(
                            "`fn` parameter `{}` has type `{}`, expected `{}`",
                            p.name,
                            fmt_ty(&resolved_p),
                            fmt_ty(exp_p)
                        ),
                    ));
                }
                if let ResolvedType::Entity(eq) = &resolved_p {
                    bound_owners.insert(p.name.clone(), eq.clone());
                }
                vars.insert(p.name.clone(), resolved_p);
            }
            let mut env = ExprCheckEnv {
                using_schemas: ctx.using_schemas,
                catalog: ctx.catalog,
                vars,
                bound_owners,
                views: &empty_views,
                view_aliases: &empty_aliases,
                allow_prime: false,
                allow_views: false,
                next_anon_owner: 0,
                depth: depth + 1,
            };
            let body_typed = check_expr(body, Some(ret), &mut env, files)?;
            if &body_typed.ty != ret.as_ref() {
                return Err(span_err(
                    files,
                    body.span,
                    "type_mismatch",
                    format!(
                        "`fn` body has type `{}`, expected `{}`",
                        fmt_ty(&body_typed.ty),
                        fmt_ty(ret)
                    ),
                ));
            }
            Ok(())
        }
        _ => Err(span_err(
            files,
            val.span,
            "type_mismatch",
            format!(
                "value expression does not match expected type `{}`",
                fmt_ty(expected)
            ),
        )),
    }
}

fn check_subject_ref_compat(
    subj_name: &str,
    subj_type: &str,
    snap_opt: Option<&str>,
    expected: &ResolvedType,
    span: Span,
    ctx: &ValueTypeCtx<'_>,
    files: &[SourceFile],
) -> LangResult<()> {
    match expected {
        ResolvedType::Ref(q) => {
            if subj_type == q {
                Ok(())
            } else {
                Err(span_err(
                    files,
                    span,
                    "type_mismatch",
                    format!("subject `{subj_name}` has type `{subj_type}`, expected `Ref<{q}>`"),
                ))
            }
        }
        ResolvedType::Owned { target, .. } => {
            if subj_type != target {
                return Err(span_err(
                    files,
                    span,
                    "type_mismatch",
                    format!(
                        "subject `{subj_name}` has type `{subj_type}`, expected `Owned<{target}, ...>`"
                    ),
                ));
            }
            let actual_owner = match snap_opt {
                Some(snap_id) => ctx
                    .all_snapshot_owners
                    .get(&(snap_id.to_owned(), subj_name.to_owned()))
                    .and_then(|o| o.as_deref()),
                None => ctx.subject_owners.get(subj_name).and_then(|o| o.as_deref()),
            };
            let Some(actual_owner) = actual_owner else {
                return Err(span_err(
                    files,
                    span,
                    "missing_owner",
                    format!(
                        "subject `{subj_name}` of owned type `{target}` must declare `owned by`"
                    ),
                ));
            };
            if let Some(exp_owner) = ctx.expected_owner_subject
                && actual_owner != exp_owner
            {
                return Err(span_err(
                    files,
                    span,
                    "owner_mismatch",
                    format!(
                        "subject `{subj_name}` is owned by `{actual_owner}`, expected `{exp_owner}`"
                    ),
                ));
            }
            Ok(())
        }
        _ => Err(span_err(
            files,
            span,
            "type_mismatch",
            format!(
                "subject reference `{subj_name}` cannot satisfy `{}`",
                fmt_ty(expected)
            ),
        )),
    }
}

fn value_annotation_matches(
    resolved: &ResolvedType,
    exp: &ResolvedType,
    concrete_subjects: &HashSet<&str>,
) -> bool {
    match (resolved, exp) {
        (
            ResolvedType::Owned {
                target: t1,
                owner: o1,
            },
            ResolvedType::Owned {
                target: t2,
                owner: o2,
            },
        ) => {
            t1 == t2
                && (o1 == o2
                    || (concrete_subjects.contains(o1.as_str())
                        && (o2 == &format!("#subj_self_{o1}")
                            || o2 == &format!("#subj_owner_{o1}"))))
        }
        (ResolvedType::Tuple(a), ResolvedType::Tuple(b)) => {
            a.len() == b.len()
                && a.iter()
                    .zip(b)
                    .all(|(x, y)| value_annotation_matches(x, y, concrete_subjects))
        }
        (ResolvedType::List(a), ResolvedType::List(b))
        | (ResolvedType::Set(a), ResolvedType::Set(b))
        | (ResolvedType::Option(a), ResolvedType::Option(b)) => {
            value_annotation_matches(a, b, concrete_subjects)
        }
        (ResolvedType::Map(k1, v1), ResolvedType::Map(k2, v2)) => {
            value_annotation_matches(k1, k2, concrete_subjects)
                && value_annotation_matches(v1, v2, concrete_subjects)
        }
        (
            ResolvedType::Fn {
                params: p1,
                ret: r1,
            },
            ResolvedType::Fn {
                params: p2,
                ret: r2,
            },
        ) => {
            p1.len() == p2.len()
                && p1
                    .iter()
                    .zip(p2)
                    .all(|(x, y)| value_annotation_matches(x, y, concrete_subjects))
                && value_annotation_matches(r1, r2, concrete_subjects)
        }
        _ => resolved == exp,
    }
}

/// 分数の既約・正分母正規化ヘルパ（`fmt` や値評価で共用）。
pub fn normalize_rat(num: &BigInt, den: &BigInt) -> (BigInt, BigInt) {
    use num_integer::Integer;
    use num_traits::{One, Signed, Zero};
    let mut n = num.clone();
    let mut d = den.clone();
    if d.is_negative() {
        n = -n;
        d = -d;
    }
    if n.is_zero() {
        return (BigInt::zero(), BigInt::one());
    }
    let g = n.gcd(&d);
    (n / &g, d / g)
}
