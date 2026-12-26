//! Observation DSL 値式（`ValueExpr`）の型検査（`inputs.md §2.1`）。

use crate::ast::archmap::{ValueExpr, ValueExprKind};
use crate::ast::types::TypeRef;
use crate::check::archmap::MaterializedSnapshot;
use crate::check::expr_type::{ExprCheckEnv, check_expr};
use crate::check::pattern::resolve_ctor_short_name;
use crate::check::schema::{CheckedData, CheckedSchemaCatalog, ResolvedType, span_err};
use crate::digest::format_resolved_type as fmt_ty;
use crate::error::LangResult;
use crate::span::{SourceFile, Span};
use crate::typed::{CheckedRat, CheckedValue};
use archsig_common::prime::is_prime;
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::Zero;
use std::collections::{BTreeMap, HashMap, HashSet};

/// 他スナップショット内の subject 型・所有者を直接参照するための読み取りインターフェース。
pub trait SnapshotSubjectLookup {
    fn subject_type(&self, snap: &str, subj: &str) -> Option<&str>;
    fn subject_owner(&self, snap: &str, subj: &str) -> Option<&str>;
}

impl SnapshotSubjectLookup for BTreeMap<String, MaterializedSnapshot> {
    fn subject_type(&self, snap: &str, subj: &str) -> Option<&str> {
        self.get(snap)
            .and_then(|s| s.subjects.get(subj))
            .map(|s| s.type_qname.as_str())
    }

    fn subject_owner(&self, snap: &str, subj: &str) -> Option<&str> {
        self.get(snap)
            .and_then(|s| s.subjects.get(subj))
            .and_then(|s| s.owned_by.as_deref())
    }
}

pub struct ValueTypeCtx<'a> {
    pub snapshot_id: Option<&'a str>,
    pub using_schemas: &'a [String],
    pub catalog: &'a CheckedSchemaCatalog,
    /// 現スナップショット内 subject_id -> 完全修飾型名（Entity / Arrow）
    pub snapshot_subjects: &'a BTreeMap<String, String>,
    /// 確定済み他スナップショット群（`@snap/subj` 解決時に直接参照し、横断複製マップを持たない）
    pub all_snapshots: &'a dyn SnapshotSubjectLookup,
    /// 解釈分岐（`branch`）のパラメータ束縛
    pub branch_params: &'a HashMap<String, ResolvedType>,
    /// 自スナップショット参照（`subject -> (owner_subject_id)`）
    pub subject_owners: &'a BTreeMap<String, Option<String>>,
    /// 所有者期待値検証用: 代入対象エンティティ/アローの期待所有者 subject ID
    pub expected_owner_subject: Option<&'a str>,
}

impl<'a> ValueTypeCtx<'a> {
    fn lookup_snapshot_subject_type(&self, snap: &str, subj: &str) -> Option<&str> {
        if self.snapshot_id == Some(snap) {
            return self.snapshot_subjects.get(subj).map(String::as_str);
        }
        self.all_snapshots.subject_type(snap, subj)
    }

    fn lookup_snapshot_subject_owner(&self, snap: &str, subj: &str) -> Option<&str> {
        if self.snapshot_id == Some(snap) {
            return self.subject_owners.get(subj).and_then(|o| o.as_deref());
        }
        self.all_snapshots.subject_owner(snap, subj)
    }
}

pub fn check_value_expr(
    val: &ValueExpr,
    expected: &ResolvedType,
    ctx: &ValueTypeCtx<'_>,
    files: &[SourceFile],
) -> LangResult<Option<CheckedValue>> {
    check_value_expr_depth(val, expected, ctx, files, 0)
}

/// 型注釈なしコンテキスト（`trace` ステップ引数やテスト等）向けに `ValueExpr` を正規化済み `Option<CheckedValue>` へ変換する。
pub fn normalize_untyped_value_expr(
    val: &ValueExpr,
    using_schemas: &[String],
    data_types: &BTreeMap<String, CheckedData>,
    files: &[SourceFile],
) -> LangResult<Option<CheckedValue>> {
    normalize_untyped_value_expr_depth(val, using_schemas, data_types, files, 0)
}

fn check_value_expr_depth(
    val: &ValueExpr,
    expected: &ResolvedType,
    ctx: &ValueTypeCtx<'_>,
    files: &[SourceFile],
    depth: usize,
) -> LangResult<Option<CheckedValue>> {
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

fn eval_checked_seq<'a>(
    items: impl IntoIterator<Item = (&'a ValueExpr, &'a ResolvedType)>,
    ctx: &ValueTypeCtx<'_>,
    files: &[SourceFile],
    depth: usize,
) -> LangResult<Option<Vec<CheckedValue>>> {
    let mut out = Vec::new();
    let mut has_missing = false;
    for (v, t) in items {
        match check_value_expr_depth(v, t, ctx, files, depth + 1)? {
            Some(cv) if !has_missing => out.push(cv),
            Some(_) => {}
            None => has_missing = true,
        }
    }
    Ok((!has_missing).then_some(out))
}

fn check_value_expr_depth_inner(
    val: &ValueExpr,
    expected: &ResolvedType,
    ctx: &ValueTypeCtx<'_>,
    files: &[SourceFile],
    depth: usize,
) -> LangResult<Option<CheckedValue>> {
    match (&val.kind, expected) {
        (ValueExprKind::Missing, _) => Ok(None),
        (ValueExprKind::Unit, ResolvedType::Unit) => Ok(Some(CheckedValue::Unit)),
        (ValueExprKind::Bool(b), ResolvedType::Bool) => Ok(Some(CheckedValue::Bool(*b))),
        (ValueExprKind::String(s), ResolvedType::Text) => Ok(Some(CheckedValue::Str(s.clone()))),
        (ValueExprKind::Int(n), ResolvedType::Z) => Ok(Some(CheckedValue::Int(n.clone()))),
        (ValueExprKind::Int(n), ResolvedType::Q) => {
            Ok(Some(CheckedValue::Rat(CheckedRat::from_int(n.clone()))))
        }
        (ValueExprKind::Rat { num, den }, ResolvedType::Q) => {
            let rat = CheckedRat::try_new(num.clone(), den.clone()).ok_or_else(|| {
                span_err(
                    files,
                    val.span,
                    "zero_denominator",
                    format!("rational literal `{num}/{den}` has zero denominator"),
                )
            })?;
            Ok(Some(CheckedValue::Rat(rat)))
        }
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
            let value = if fp.modulus.is_zero() {
                fp.value.clone()
            } else {
                fp.value.mod_floor(&BigInt::from(fp.modulus.clone()))
            };
            Ok(Some(CheckedValue::Fp {
                value,
                modulus: fp.modulus.clone(),
            }))
        }
        (ValueExprKind::None, ResolvedType::Option(_)) => Ok(Some(CheckedValue::None)),
        (ValueExprKind::Some(inner), ResolvedType::Option(t)) => {
            Ok(check_value_expr_depth(inner, t, ctx, files, depth + 1)?
                .map(|v| CheckedValue::Some(Box::new(v))))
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
        (ValueExprKind::Tuple(items), ResolvedType::Tuple(ts)) if items.len() == ts.len() => Ok(
            eval_checked_seq(items.iter().zip(ts.iter()), ctx, files, depth)?
                .map(CheckedValue::Tuple),
        ),
        (ValueExprKind::List(items), ResolvedType::List(t)) => {
            Ok(
                eval_checked_seq(items.iter().map(|v| (v, t.as_ref())), ctx, files, depth)?
                    .map(CheckedValue::List),
            )
        }
        (ValueExprKind::Set(items), ResolvedType::Set(t)) => {
            Ok(
                eval_checked_seq(items.iter().map(|v| (v, t.as_ref())), ctx, files, depth)?.map(
                    |mut vals| {
                        vals.sort();
                        vals.dedup();
                        CheckedValue::Set(vals)
                    },
                ),
            )
        }
        (ValueExprKind::Map(entries), ResolvedType::Map(k_ty, v_ty)) => {
            let mut pairs = Vec::with_capacity(entries.len());
            let mut has_missing = false;
            for (k, v) in entries {
                let lk = check_value_expr_depth(k, k_ty, ctx, files, depth + 1)?;
                let lv = check_value_expr_depth(v, v_ty, ctx, files, depth + 1)?;
                match (lk, lv) {
                    (Some(lk), Some(lv)) if !has_missing => pairs.push((lk, lv)),
                    (Some(_), Some(_)) => {}
                    _ => has_missing = true,
                }
            }
            if has_missing {
                Ok(None)
            } else {
                pairs.sort();
                Ok(Some(CheckedValue::Map(pairs)))
            }
        }
        (ValueExprKind::Ident(name), exp) => {
            if let Some(pty) = ctx.branch_params.get(name) {
                if pty == exp {
                    return Ok(Some(CheckedValue::Ident(name.clone())));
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
            check_subject_ref_compat(name, subj_type, None, exp, val.span, ctx, files)?;
            if ctx.snapshot_id.is_some() {
                Ok(Some(CheckedValue::SelfSubjectRef(name.clone())))
            } else {
                Ok(Some(CheckedValue::Ident(name.clone())))
            }
        }
        (ValueExprKind::SnapRef { snapshot, subject }, exp) => {
            let Some(subj_type) = ctx.lookup_snapshot_subject_type(snapshot, subject) else {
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
            )?;
            if ctx.snapshot_id == Some(snapshot.as_str()) {
                Ok(Some(CheckedValue::SelfSubjectRef(subject.clone())))
            } else {
                Ok(Some(CheckedValue::SubjectRef {
                    snapshot: snapshot.clone(),
                    subject: subject.clone(),
                }))
            }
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
            Ok(
                eval_checked_seq(args.iter().zip(&ctor.args), ctx, files, depth)?.map(|out| {
                    CheckedValue::Ctor {
                        path: ctor.qname.clone(),
                        args: out,
                    }
                }),
            )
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
            Ok(Some(CheckedValue::Fn {
                params: params.iter().map(|p| p.name.clone()).collect(),
                body_repr: crate::fmt::expr::format_expr(body),
                body: Some(crate::typed::CheckedFnBody(Box::new(body_typed))),
            }))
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

fn normalize_untyped_value_expr_depth(
    val: &ValueExpr,
    using_schemas: &[String],
    data_types: &BTreeMap<String, CheckedData>,
    files: &[SourceFile],
    depth: usize,
) -> LangResult<Option<CheckedValue>> {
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
        normalize_untyped_value_expr_inner(val, using_schemas, data_types, files, depth)
    })
}

fn normalize_untyped_seq(
    items: &[ValueExpr],
    using_schemas: &[String],
    data_types: &BTreeMap<String, CheckedData>,
    files: &[SourceFile],
    depth: usize,
) -> LangResult<Option<Vec<CheckedValue>>> {
    let mut out = Vec::with_capacity(items.len());
    let mut has_missing = false;
    for item in items {
        match normalize_untyped_value_expr_depth(item, using_schemas, data_types, files, depth + 1)?
        {
            Some(v) if !has_missing => out.push(v),
            Some(_) => {}
            None => has_missing = true,
        }
    }
    Ok((!has_missing).then_some(out))
}

fn resolve_untyped_ctor_qname(
    path: &TypeRef,
    using_schemas: &[String],
    data_types: &BTreeMap<String, CheckedData>,
) -> String {
    let segs = &path.segments;
    if segs.len() == 3 {
        let dq = format!("{}.{}", segs[0], segs[1]);
        if let Some(dt) = data_types.get(&dq)
            && let Some(ctor) = dt.ctors.iter().find(|c| c.name == segs[2])
        {
            return ctor.qname.clone();
        }
    } else if segs.len() == 2 {
        let mut found = None;
        for s in using_schemas {
            let dq = format!("{s}.{}", segs[0]);
            if let Some(dt) = data_types.get(&dq)
                && let Some(ctor) = dt.ctors.iter().find(|c| c.name == segs[1])
            {
                if found.is_some() {
                    return path.joined();
                }
                found = Some(ctor.qname.clone());
            }
        }
        if let Some(q) = found {
            return q;
        }
    }
    path.joined()
}

fn normalize_untyped_value_expr_inner(
    val: &ValueExpr,
    using_schemas: &[String],
    data_types: &BTreeMap<String, CheckedData>,
    files: &[SourceFile],
    depth: usize,
) -> LangResult<Option<CheckedValue>> {
    match &val.kind {
        ValueExprKind::Missing => Ok(None),
        ValueExprKind::Unit => Ok(Some(CheckedValue::Unit)),
        ValueExprKind::Bool(b) => Ok(Some(CheckedValue::Bool(*b))),
        ValueExprKind::String(s) => Ok(Some(CheckedValue::Str(s.clone()))),
        ValueExprKind::Int(n) => Ok(Some(CheckedValue::Int(n.clone()))),
        ValueExprKind::Rat { num, den } => {
            let rat = CheckedRat::try_new(num.clone(), den.clone()).ok_or_else(|| {
                span_err(
                    files,
                    val.span,
                    "zero_denominator",
                    format!("rational literal `{num}/{den}` has zero denominator"),
                )
            })?;
            Ok(Some(CheckedValue::Rat(rat)))
        }
        ValueExprKind::Fp(fp) => {
            let value = if fp.modulus.is_zero() {
                fp.value.clone()
            } else {
                fp.value.mod_floor(&BigInt::from(fp.modulus.clone()))
            };
            Ok(Some(CheckedValue::Fp {
                value,
                modulus: fp.modulus.clone(),
            }))
        }
        ValueExprKind::SnapRef { snapshot, subject } => Ok(Some(CheckedValue::SubjectRef {
            snapshot: snapshot.clone(),
            subject: subject.clone(),
        })),
        ValueExprKind::Ident(s) => Ok(Some(CheckedValue::Ident(s.clone()))),
        ValueExprKind::None => Ok(Some(CheckedValue::None)),
        ValueExprKind::Some(inner) => Ok(normalize_untyped_value_expr_depth(
            inner,
            using_schemas,
            data_types,
            files,
            depth + 1,
        )?
        .map(|v| CheckedValue::Some(Box::new(v)))),
        ValueExprKind::Annotated { expr, .. } => {
            normalize_untyped_value_expr_depth(expr, using_schemas, data_types, files, depth + 1)
        }
        ValueExprKind::Tuple(items) => {
            Ok(
                normalize_untyped_seq(items, using_schemas, data_types, files, depth)?
                    .map(CheckedValue::Tuple),
            )
        }
        ValueExprKind::List(items) => {
            Ok(
                normalize_untyped_seq(items, using_schemas, data_types, files, depth)?
                    .map(CheckedValue::List),
            )
        }
        ValueExprKind::Set(items) => {
            Ok(
                normalize_untyped_seq(items, using_schemas, data_types, files, depth)?.map(
                    |mut vals| {
                        vals.sort();
                        vals.dedup();
                        CheckedValue::Set(vals)
                    },
                ),
            )
        }
        ValueExprKind::Map(entries) => {
            let mut pairs = Vec::with_capacity(entries.len());
            let mut has_missing = false;
            for (k, v) in entries {
                let lk = normalize_untyped_value_expr_depth(
                    k,
                    using_schemas,
                    data_types,
                    files,
                    depth + 1,
                )?;
                let lv = normalize_untyped_value_expr_depth(
                    v,
                    using_schemas,
                    data_types,
                    files,
                    depth + 1,
                )?;
                match (lk, lv) {
                    (Some(lk), Some(lv)) if !has_missing => pairs.push((lk, lv)),
                    (Some(_), Some(_)) => {}
                    _ => has_missing = true,
                }
            }
            if has_missing {
                Ok(None)
            } else {
                pairs.sort();
                Ok(Some(CheckedValue::Map(pairs)))
            }
        }
        ValueExprKind::Ctor { path, args } => {
            let qname = resolve_untyped_ctor_qname(path, using_schemas, data_types);
            Ok(
                normalize_untyped_seq(args, using_schemas, data_types, files, depth)?.map(|out| {
                    CheckedValue::Ctor {
                        path: qname,
                        args: out,
                    }
                }),
            )
        }
        ValueExprKind::Fn { params, body } => Ok(Some(CheckedValue::Fn {
            params: params.iter().map(|p| p.name.clone()).collect(),
            body_repr: crate::fmt::expr::format_expr(body),
            body: None,
        })),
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
                Some(snap_id) => ctx.lookup_snapshot_subject_owner(snap_id, subj_name),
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::span::Span;

    #[test]
    fn composite_missing_still_rejects_later_type_mismatch_and_zero_den() {
        let sp = Span::new(0, 0, 1);
        let catalog = CheckedSchemaCatalog {
            schemas: BTreeMap::new(),
            topo_order: Vec::new(),
            entities: BTreeMap::new(),
            arrows: BTreeMap::new(),
            data_types: BTreeMap::new(),
            decl_kinds: HashMap::new(),
            entity_owners: HashMap::new(),
            arrow_owners: HashMap::new(),
        };
        let empty_subs = BTreeMap::new();
        let empty_all_snaps = BTreeMap::new();
        let empty_params = HashMap::new();
        let empty_owners = BTreeMap::new();
        let ctx = ValueTypeCtx {
            snapshot_id: None,
            using_schemas: &[],
            catalog: &catalog,
            snapshot_subjects: &empty_subs,
            all_snapshots: &empty_all_snaps,
            branch_params: &empty_params,
            subject_owners: &empty_owners,
            expected_owner_subject: None,
        };

        let tup = ValueExpr {
            kind: ValueExprKind::Tuple(vec![
                ValueExpr {
                    kind: ValueExprKind::Missing,
                    span: sp,
                },
                ValueExpr {
                    kind: ValueExprKind::String("bad".to_owned()),
                    span: sp,
                },
            ]),
            span: sp,
        };
        let err = check_value_expr(
            &tup,
            &ResolvedType::Tuple(vec![ResolvedType::Z, ResolvedType::Z]),
            &ctx,
            &[],
        )
        .unwrap_err();
        assert_eq!(err.code, "type_mismatch");

        let zero_rat = ValueExpr {
            kind: ValueExprKind::Rat {
                num: BigInt::from(1),
                den: BigInt::from(0),
            },
            span: sp,
        };
        let rat_err = check_value_expr(&zero_rat, &ResolvedType::Q, &ctx, &[]).unwrap_err();
        assert_eq!(rat_err.code, "zero_denominator");
    }
}
