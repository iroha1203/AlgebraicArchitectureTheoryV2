//! 型式解決・所有権検査・再帰 data 正位置/有限性検査・Map キー有限性検査。

use crate::ast::types::{OwnerVar, PrimitiveType, TypeExpr, TypeExprKind, TypeRef};
use crate::check::schema::{
    CheckedArrow, CheckedData, CheckedEntity, CheckedSchema, CheckedSchemaCatalog, span_err,
};
use crate::error::{LangError, LangResult};
use crate::span::{SourceFile, Span};
use archsig_common::control::{Checkpoint, active_lang_control, active_lang_max_bigint_bits};
use archsig_common::prime::is_prime_controlled;
use num_bigint::BigUint;
use std::collections::{BTreeMap, HashMap, HashSet};

/// `Fp(m)` の法 `m` について `max_bigint_bits` 事前検査と `Control` 協調中断付き素数性検査を行う。
pub(crate) fn check_fp_modulus_prime(
    m: &BigUint,
    span: Span,
    files: &[SourceFile],
) -> LangResult<()> {
    let max_bits = active_lang_max_bigint_bits();
    let bits = m.bits();
    if bits > max_bits {
        return Err(LangError::resource_limit_exceeded(
            "max_bigint_bits",
            max_bits,
            bits,
            format!("`Fp(...)` modulus bit length {bits} exceeds max_bigint_bits ({max_bits})"),
        ));
    }
    let control = active_lang_control();
    match is_prime_controlled(m, &control, Checkpoint::PrimeCheck) {
        Ok(true) => Ok(()),
        Ok(false) => Err(span_err(
            files,
            span,
            "non_prime_modulus",
            format!("`Fp({m})` requires a prime modulus >= 2"),
        )),
        Err(sig) => Err(LangError::interrupted(
            sig,
            "interrupted during prime modulus check",
        )),
    }
}

/// 解決済み型（完全修飾名付き）。
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ResolvedType {
    Unit,
    Bool,
    Text,
    Z,
    Q,
    Fp(BigUint),
    Ref(String),
    Owned {
        target: String,
        owner: String,
    },
    Tuple(Vec<ResolvedType>),
    List(Box<ResolvedType>),
    Set(Box<ResolvedType>),
    Option(Box<ResolvedType>),
    Map(Box<ResolvedType>, Box<ResolvedType>),
    Fn {
        params: Vec<ResolvedType>,
        ret: Box<ResolvedType>,
    },
    Data(String),
    Entity(String),
    Arrow(String),
}

impl ResolvedType {
    pub fn contains_fn(&self) -> bool {
        match self {
            ResolvedType::Fn { .. } => true,
            ResolvedType::Tuple(ts) => ts.iter().any(ResolvedType::contains_fn),
            ResolvedType::List(t) | ResolvedType::Set(t) | ResolvedType::Option(t) => {
                t.contains_fn()
            }
            ResolvedType::Map(k, v) => k.contains_fn() || v.contains_fn(),
            _ => false,
        }
    }

    pub fn is_valid_map_key_shape(&self) -> bool {
        match self {
            ResolvedType::Bool
            | ResolvedType::Fp(_)
            | ResolvedType::Data(_)
            | ResolvedType::Ref(_)
            | ResolvedType::Owned { .. } => true,
            ResolvedType::Tuple(ts) => ts.iter().all(ResolvedType::is_valid_map_key_shape),
            _ => false,
        }
    }

    pub fn entity_or_arrow_qname(&self) -> Option<&str> {
        match self {
            ResolvedType::Entity(q) | ResolvedType::Arrow(q) => Some(q.as_str()),
            _ => None,
        }
    }

    pub fn target_qname(&self) -> Option<&str> {
        match self {
            ResolvedType::Entity(q)
            | ResolvedType::Arrow(q)
            | ResolvedType::Ref(q)
            | ResolvedType::Owned { target: q, .. } => Some(q.as_str()),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum TypeDeclKind {
    Entity,
    Arrow,
    Data,
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum OwnerContext<'a> {
    SchemaRoot {
        root_entity: &'a str,
    },
    SchemaOwned {
        param: &'a str,
        root_entity: &'a str,
    },
    SchemaData,
    ValueScope {
        bound_owners: &'a HashMap<String, String>,
        self_owner: Option<(&'a str, &'a str)>,
    },
}

pub(crate) struct ResolveTypeCtx<'a> {
    pub current_schema: Option<&'a str>,
    pub aliases: Option<&'a HashMap<String, String>>,
    pub visible_schemas: &'a HashSet<String>,
    pub decl_kinds: &'a HashMap<String, TypeDeclKind>,
    pub entity_owners: &'a HashMap<String, Option<String>>,
    pub arrow_owners: &'a HashMap<String, String>,
    pub owner_ctx: OwnerContext<'a>,
    pub allow_bare_entity: bool,
    pub finite_data_set: Option<&'a HashMap<String, bool>>,
}

impl<'a> ResolveTypeCtx<'a> {
    pub fn resolve_type_ref(
        &self,
        tr: &TypeRef,
        files: &[SourceFile],
    ) -> LangResult<(String, TypeDeclKind)> {
        match tr.segments.as_slice() {
            [single] => {
                let mut candidates = Vec::new();
                if let Some(cur) = self.current_schema {
                    let local_q = format!("{cur}.{single}");
                    if let Some(&k) = self.decl_kinds.get(&local_q) {
                        candidates.push((local_q, k));
                    }
                }
                for vis in self.visible_schemas {
                    if self.current_schema == Some(vis.as_str()) {
                        continue;
                    }
                    let q = format!("{vis}.{single}");
                    if let Some(&k) = self.decl_kinds.get(&q) {
                        candidates.push((q, k));
                    }
                }
                match candidates.len() {
                    0 => Err(span_err(
                        files,
                        tr.span,
                        "unknown_type",
                        format!("unknown type `{single}` in scope"),
                    )),
                    1 => Ok(candidates.into_iter().next().unwrap()),
                    _ => {
                        let names: Vec<String> = candidates.into_iter().map(|(q, _)| q).collect();
                        Err(span_err(
                            files,
                            tr.span,
                            "ambiguous_type",
                            format!(
                                "type `{single}` is ambiguous across visible schemas: {}",
                                names.join(", ")
                            ),
                        ))
                    }
                }
            }
            [schema_or_alias, item] => {
                let target_schema = self
                    .aliases
                    .and_then(|a| a.get(schema_or_alias))
                    .map(String::as_str)
                    .unwrap_or(schema_or_alias.as_str());
                if self.current_schema != Some(target_schema)
                    && !self.visible_schemas.contains(target_schema)
                {
                    return Err(span_err(
                        files,
                        tr.span,
                        "unknown_schema",
                        format!("schema `{schema_or_alias}` is not visible in scope"),
                    ));
                }
                let qname = format!("{target_schema}.{item}");
                let Some(&kind) = self.decl_kinds.get(&qname) else {
                    return Err(span_err(
                        files,
                        tr.span,
                        "unknown_type",
                        format!("unknown type `{qname}`"),
                    ));
                };
                Ok((qname, kind))
            }
            _ => Err(span_err(
                files,
                tr.span,
                "invalid_type_ref",
                format!("invalid qualified type reference `{}`", tr.joined()),
            )),
        }
    }
}

pub(crate) fn resolve_type_expr(
    te: &TypeExpr,
    ctx: &ResolveTypeCtx<'_>,
    files: &[SourceFile],
) -> LangResult<ResolvedType> {
    resolve_type_expr_depth(te, ctx, files, 0)
}

fn resolve_type_expr_depth(
    te: &TypeExpr,
    ctx: &ResolveTypeCtx<'_>,
    files: &[SourceFile],
    depth: usize,
) -> LangResult<ResolvedType> {
    if depth >= crate::parser::MAX_NESTING_DEPTH {
        return Err(span_err(
            files,
            te.span,
            "nesting_depth_exceeded",
            format!(
                "type nesting depth exceeds maximum allowed ({})",
                crate::parser::MAX_NESTING_DEPTH
            ),
        ));
    }
    archsig_common::maybe_grow_stack(|| resolve_type_expr_depth_inner(te, ctx, files, depth))
}

fn resolve_type_expr_depth_inner(
    te: &TypeExpr,
    ctx: &ResolveTypeCtx<'_>,
    files: &[SourceFile],
    depth: usize,
) -> LangResult<ResolvedType> {
    match &te.kind {
        TypeExprKind::Primitive(p) => match p {
            PrimitiveType::Unit => Ok(ResolvedType::Unit),
            PrimitiveType::Bool => Ok(ResolvedType::Bool),
            PrimitiveType::Text => Ok(ResolvedType::Text),
            PrimitiveType::Z => Ok(ResolvedType::Z),
            PrimitiveType::Q => Ok(ResolvedType::Q),
            PrimitiveType::Fp(m) => {
                check_fp_modulus_prime(m, te.span, files)?;
                Ok(ResolvedType::Fp(m.clone()))
            }
        },
        TypeExprKind::Ref(tr) => {
            let (q, kind) = ctx.resolve_type_ref(tr, files)?;
            if kind == TypeDeclKind::Data {
                return Err(span_err(
                    files,
                    te.span,
                    "invalid_ref_target",
                    format!("`Ref<{q}>` requires an `entity` or `arrow`, not `data`"),
                ));
            }
            Ok(ResolvedType::Ref(q))
        }
        TypeExprKind::Owned { target, owner } => {
            let (q, kind) = ctx.resolve_type_ref(target, files)?;
            let expected_root = match kind {
                TypeDeclKind::Entity => ctx.entity_owners.get(&q).and_then(|o| o.as_ref()),
                TypeDeclKind::Arrow => ctx.arrow_owners.get(&q),
                TypeDeclKind::Data => None,
            };
            let Some(root_q) = expected_root else {
                return Err(span_err(
                    files,
                    te.span,
                    "invalid_owned_target",
                    format!("`{q}` is not an `owned by` entity or arrow"),
                ));
            };
            let owner_name = match (owner, ctx.owner_ctx) {
                (OwnerVar::SelfOwner, OwnerContext::SchemaRoot { root_entity }) => {
                    if root_q != root_entity {
                        return Err(span_err(
                            files,
                            te.span,
                            "invalid_owner_binding",
                            format!("`{q}` is owned by `{root_q}`, not `{root_entity}`"),
                        ));
                    }
                    "self".to_owned()
                }
                (OwnerVar::Ident(id), OwnerContext::SchemaOwned { param, root_entity })
                    if id == param =>
                {
                    if root_q != root_entity {
                        return Err(span_err(
                            files,
                            te.span,
                            "invalid_owner_binding",
                            format!("`{q}` is owned by `{root_q}`, not `{root_entity}`"),
                        ));
                    }
                    id.clone()
                }
                (
                    OwnerVar::SelfOwner,
                    OwnerContext::ValueScope {
                        self_owner: Some((subj_id, root_entity)),
                        ..
                    },
                ) => {
                    if root_q != root_entity {
                        return Err(span_err(
                            files,
                            te.span,
                            "invalid_owner_binding",
                            format!("`{q}` is owned by `{root_q}`, not `{root_entity}`"),
                        ));
                    }
                    format!("#subj_self_{subj_id}")
                }
                (OwnerVar::Ident(id), OwnerContext::ValueScope { bound_owners, .. }) => {
                    let Some(bound_ty) = bound_owners.get(id) else {
                        return Err(span_err(
                            files,
                            te.span,
                            "unknown_owner_var",
                            format!("owner variable `{id}` is not bound in scope"),
                        ));
                    };
                    if bound_ty != root_q {
                        return Err(span_err(
                            files,
                            te.span,
                            "owner_type_mismatch",
                            format!("owner `{id}` has type `{bound_ty}`, expected `{root_q}`"),
                        ));
                    }
                    id.clone()
                }
                _ => {
                    return Err(span_err(
                        files,
                        te.span,
                        "invalid_owner_binding",
                        "invalid owner variable in `Owned<...>`",
                    ));
                }
            };
            Ok(ResolvedType::Owned {
                target: q,
                owner: owner_name,
            })
        }
        TypeExprKind::Tuple(items) => {
            let mut out = Vec::with_capacity(items.len());
            for item in items {
                out.push(resolve_type_expr_depth(item, ctx, files, depth + 1)?);
            }
            Ok(ResolvedType::Tuple(out))
        }
        TypeExprKind::List(inner) => Ok(ResolvedType::List(Box::new(resolve_type_expr_depth(
            inner,
            ctx,
            files,
            depth + 1,
        )?))),
        TypeExprKind::Set(inner) => {
            let resolved = resolve_type_expr_depth(inner, ctx, files, depth + 1)?;
            if resolved.contains_fn() {
                return Err(span_err(
                    files,
                    te.span,
                    "set_fn_forbidden",
                    "`Set<T>` element type cannot contain `Fn<...>`",
                ));
            }
            Ok(ResolvedType::Set(Box::new(resolved)))
        }
        TypeExprKind::Option(inner) => Ok(ResolvedType::Option(Box::new(resolve_type_expr_depth(
            inner,
            ctx,
            files,
            depth + 1,
        )?))),
        TypeExprKind::Map(k, v) => {
            let rk = resolve_type_expr_depth(k, ctx, files, depth + 1)?;
            if !rk.is_valid_map_key_shape() {
                return Err(span_err(
                    files,
                    k.span,
                    "invalid_map_key",
                    "`Map<K, V>` key type must be finite (`Bool`, `Fp(p)`, finite `data`, product) or `Ref`/`Owned`",
                ));
            }
            if let Some(fmap) = ctx.finite_data_set {
                validate_map_key_finite(&rk, fmap, k.span, files)?;
            }
            let rv = resolve_type_expr_depth(v, ctx, files, depth + 1)?;
            Ok(ResolvedType::Map(Box::new(rk), Box::new(rv)))
        }
        TypeExprKind::Fn { params, ret } => {
            let mut rp = Vec::with_capacity(params.len());
            for p_ty in params {
                rp.push(resolve_type_expr_depth(p_ty, ctx, files, depth + 1)?);
            }
            let rr = resolve_type_expr_depth(ret, ctx, files, depth + 1)?;
            Ok(ResolvedType::Fn {
                params: rp,
                ret: Box::new(rr),
            })
        }
        TypeExprKind::Named(tr) => {
            let (q, kind) = ctx.resolve_type_ref(tr, files)?;
            match kind {
                TypeDeclKind::Data => Ok(ResolvedType::Data(q)),
                TypeDeclKind::Entity | TypeDeclKind::Arrow if !ctx.allow_bare_entity => {
                    Err(span_err(
                        files,
                        te.span,
                        "bare_entity_type_forbidden",
                        format!(
                            "referencing `{q}` here must explicitly use `Ref<{q}>` or `Owned<{q}, ...>`"
                        ),
                    ))
                }
                TypeDeclKind::Entity => Ok(ResolvedType::Entity(q)),
                TypeDeclKind::Arrow => Ok(ResolvedType::Arrow(q)),
            }
        }
    }
}

pub(crate) fn check_recursive_data_types(
    all_data: &mut BTreeMap<String, CheckedData>,
    schemas: &mut BTreeMap<String, CheckedSchema>,
    files: &[SourceFile],
) -> LangResult<()> {
    let data_names: Vec<String> = all_data.keys().cloned().collect();
    for dname in &data_names {
        let d = &all_data[dname];
        for ctor in &d.ctors {
            for arg in &ctor.args {
                check_positivity(dname, arg, true, ctor.span, files)?;
                if references_other_data(dname, arg, all_data) {
                    return Err(span_err(
                        files,
                        ctor.span,
                        "mutual_data_recursion_forbidden",
                        format!(
                            "data `{dname}` mutually recurses via constructor `{}`; only positive self-recursion is allowed",
                            ctor.name
                        ),
                    ));
                }
            }
        }
        let has_base_case = d
            .ctors
            .iter()
            .any(|c| c.args.iter().all(|a| !type_mentions_data(a, dname)));
        if !has_base_case {
            return Err(span_err(
                files,
                d.span,
                "uninhabited_recursive_data",
                format!(
                    "recursive data `{dname}` must have at least one non-recursive base constructor"
                ),
            ));
        }
    }

    let mut changed = true;
    while changed {
        changed = false;
        for dname in &data_names {
            let finite = all_data[dname].ctors.iter().all(|c| {
                c.args
                    .iter()
                    .all(|a| !type_mentions_data(a, dname) && is_type_finite(a, all_data))
            });
            if all_data[dname].is_finite != finite {
                all_data.get_mut(dname).unwrap().is_finite = finite;
                changed = true;
            }
        }
    }
    for s in schemas.values_mut() {
        for (k, cd) in &mut s.data_types {
            if let Some(updated) = all_data.get(k) {
                cd.is_finite = updated.is_finite;
            }
        }
    }
    Ok(())
}

pub(crate) fn validate_all_map_keys(
    entities: &BTreeMap<String, CheckedEntity>,
    arrows: &BTreeMap<String, CheckedArrow>,
    all_data: &BTreeMap<String, CheckedData>,
    files: &[SourceFile],
) -> LangResult<()> {
    let fmap: HashMap<String, bool> = all_data
        .iter()
        .map(|(k, d)| (k.clone(), d.is_finite))
        .collect();
    for e in entities.values() {
        for f in &e.fields {
            validate_maps_in_type(&f.ty, &fmap, f.span, files)?;
        }
    }
    for a in arrows.values() {
        for f in &a.fields {
            validate_maps_in_type(&f.ty, &fmap, f.span, files)?;
        }
    }
    for d in all_data.values() {
        for c in &d.ctors {
            for arg in &c.args {
                validate_maps_in_type(arg, &fmap, c.span, files)?;
            }
        }
    }
    Ok(())
}

fn validate_maps_in_type(
    ty: &ResolvedType,
    fmap: &HashMap<String, bool>,
    span: Span,
    files: &[SourceFile],
) -> LangResult<()> {
    match ty {
        ResolvedType::Tuple(ts) => {
            for t in ts {
                validate_maps_in_type(t, fmap, span, files)?;
            }
        }
        ResolvedType::List(t) | ResolvedType::Set(t) | ResolvedType::Option(t) => {
            validate_maps_in_type(t, fmap, span, files)?;
        }
        ResolvedType::Map(k, v) => {
            validate_map_key_finite(k, fmap, span, files)?;
            validate_maps_in_type(v, fmap, span, files)?;
        }
        ResolvedType::Fn { params, ret } => {
            for p in params {
                validate_maps_in_type(p, fmap, span, files)?;
            }
            validate_maps_in_type(ret, fmap, span, files)?;
        }
        _ => {}
    }
    Ok(())
}

fn validate_map_key_finite(
    key: &ResolvedType,
    fmap: &HashMap<String, bool>,
    span: Span,
    files: &[SourceFile],
) -> LangResult<()> {
    match key {
        ResolvedType::Data(q) => {
            if !fmap.get(q).copied().unwrap_or(false) {
                return Err(span_err(
                    files,
                    span,
                    "infinite_map_key_forbidden",
                    format!(
                        "`Map` key type `data {q}` is recursive/infinite; key type must be finite"
                    ),
                ));
            }
        }
        ResolvedType::Tuple(ts) => {
            for t in ts {
                validate_map_key_finite(t, fmap, span, files)?;
            }
        }
        _ => {}
    }
    Ok(())
}

fn is_type_finite(ty: &ResolvedType, all_data: &BTreeMap<String, CheckedData>) -> bool {
    match ty {
        ResolvedType::Unit | ResolvedType::Bool | ResolvedType::Fp(_) => true,
        ResolvedType::Tuple(ts) => ts.iter().all(|t| is_type_finite(t, all_data)),
        ResolvedType::Option(t) => is_type_finite(t, all_data),
        ResolvedType::Data(name) => all_data.get(name).is_some_and(|d| d.is_finite),
        _ => false,
    }
}

fn type_mentions_data(ty: &ResolvedType, target: &str) -> bool {
    match ty {
        ResolvedType::Data(name) => name == target,
        ResolvedType::Tuple(ts) => ts.iter().any(|t| type_mentions_data(t, target)),
        ResolvedType::List(t) | ResolvedType::Set(t) | ResolvedType::Option(t) => {
            type_mentions_data(t, target)
        }
        ResolvedType::Map(k, v) => type_mentions_data(k, target) || type_mentions_data(v, target),
        ResolvedType::Fn { params, ret } => {
            params.iter().any(|p| type_mentions_data(p, target)) || type_mentions_data(ret, target)
        }
        _ => false,
    }
}

fn check_positivity(
    self_name: &str,
    ty: &ResolvedType,
    positive: bool,
    span: Span,
    files: &[SourceFile],
) -> LangResult<()> {
    match ty {
        ResolvedType::Data(name) if name == self_name && !positive => Err(span_err(
            files,
            span,
            "negative_recursion_forbidden",
            format!(
                "negative self-recursion on `data {self_name}` in `Fn` parameter position is forbidden"
            ),
        )),
        ResolvedType::Tuple(ts) => {
            for t in ts {
                check_positivity(self_name, t, positive, span, files)?;
            }
            Ok(())
        }
        ResolvedType::List(t) | ResolvedType::Set(t) | ResolvedType::Option(t) => {
            check_positivity(self_name, t, positive, span, files)
        }
        ResolvedType::Map(k, v) => {
            check_positivity(self_name, k, positive, span, files)?;
            check_positivity(self_name, v, positive, span, files)
        }
        ResolvedType::Fn { params, ret } => {
            for p in params {
                check_positivity(self_name, p, !positive, span, files)?;
            }
            check_positivity(self_name, ret, positive, span, files)
        }
        _ => Ok(()),
    }
}

fn references_other_data(
    self_name: &str,
    ty: &ResolvedType,
    all_data: &BTreeMap<String, CheckedData>,
) -> bool {
    let mut visited = HashSet::new();
    let mut stack = Vec::new();
    collect_data_refs(ty, &mut stack);
    while let Some(other) = stack.pop() {
        if other == self_name || !visited.insert(other.clone()) {
            continue;
        }
        if let Some(od) = all_data.get(&other) {
            for ctor in &od.ctors {
                for a in &ctor.args {
                    if type_mentions_data(a, self_name) {
                        return true;
                    }
                    collect_data_refs(a, &mut stack);
                }
            }
        }
    }
    false
}

fn collect_data_refs(ty: &ResolvedType, out: &mut Vec<String>) {
    match ty {
        ResolvedType::Data(name) => out.push(name.clone()),
        ResolvedType::Tuple(ts) => ts.iter().for_each(|t| collect_data_refs(t, out)),
        ResolvedType::List(t) | ResolvedType::Set(t) | ResolvedType::Option(t) => {
            collect_data_refs(t, out)
        }
        ResolvedType::Map(k, v) => {
            collect_data_refs(k, out);
            collect_data_refs(v, out);
        }
        ResolvedType::Fn { params, ret } => {
            params.iter().for_each(|p| collect_data_refs(p, out));
            collect_data_refs(ret, out);
        }
        _ => {}
    }
}

/// `.law`・`.archmap` 等の非スキーマ文脈で `TypeExpr` を解決する。
pub fn resolve_type_in_schemas(
    te: &TypeExpr,
    using_schemas: &[String],
    catalog: &CheckedSchemaCatalog,
    bound_owners: &HashMap<String, String>,
    allow_bare_entity: bool,
    files: &[SourceFile],
) -> LangResult<ResolvedType> {
    resolve_type_in_value_scope(
        te,
        using_schemas,
        catalog,
        bound_owners,
        None,
        allow_bare_entity,
        files,
    )
}

pub fn resolve_type_in_value_scope(
    te: &TypeExpr,
    using_schemas: &[String],
    catalog: &CheckedSchemaCatalog,
    bound_owners: &HashMap<String, String>,
    self_owner: Option<(&str, &str)>,
    allow_bare_entity: bool,
    files: &[SourceFile],
) -> LangResult<ResolvedType> {
    let mut visible = HashSet::new();
    for s in using_schemas {
        if !catalog.schemas.contains_key(s) {
            return Err(span_err(
                files,
                te.span,
                "unknown_schema",
                format!("unknown schema `{s}` in `using`"),
            ));
        }
        visible.insert(s.clone());
    }
    let finite_map: HashMap<String, bool> = catalog
        .data_types
        .iter()
        .map(|(k, d)| (k.clone(), d.is_finite))
        .collect();
    let ctx = ResolveTypeCtx {
        current_schema: None,
        aliases: None,
        visible_schemas: &visible,
        decl_kinds: &catalog.decl_kinds,
        entity_owners: &catalog.entity_owners,
        arrow_owners: &catalog.arrow_owners,
        owner_ctx: OwnerContext::ValueScope {
            bound_owners,
            self_owner,
        },
        allow_bare_entity,
        finite_data_set: Some(&finite_map),
    };
    resolve_type_expr(te, &ctx, files)
}

impl ResolvedType {
    /// 型式中に現れるすべての所有権識別子 `Owned { owner, .. }` へ `f` を適用する。
    pub(crate) fn map_owners(&self, f: &mut impl FnMut(&str) -> Option<String>) -> Self {
        match self {
            ResolvedType::Owned { target, owner } => ResolvedType::Owned {
                target: target.clone(),
                owner: f(owner).unwrap_or_else(|| owner.clone()),
            },
            ResolvedType::List(t) => ResolvedType::List(Box::new(t.map_owners(f))),
            ResolvedType::Set(t) => ResolvedType::Set(Box::new(t.map_owners(f))),
            ResolvedType::Option(t) => ResolvedType::Option(Box::new(t.map_owners(f))),
            ResolvedType::Map(k, v) => {
                ResolvedType::Map(Box::new(k.map_owners(f)), Box::new(v.map_owners(f)))
            }
            ResolvedType::Tuple(ts) => {
                ResolvedType::Tuple(ts.iter().map(|t| t.map_owners(f)).collect())
            }
            ResolvedType::Fn { params, ret } => ResolvedType::Fn {
                params: params.iter().map(|p| p.map_owners(f)).collect(),
                ret: Box::new(ret.map_owners(f)),
            },
            _ => self.clone(),
        }
    }

    /// `(from, to)` ペア列に従って所有権識別子を置換する。
    pub(crate) fn rebind_owners(&self, pairs: &[(&str, &str)]) -> Self {
        if pairs.is_empty() {
            return self.clone();
        }
        self.map_owners(&mut |owner| {
            pairs
                .iter()
                .find(|(from, _)| *from == owner)
                .map(|(_, new_owner)| (*new_owner).to_owned())
        })
    }
}

/// 修飾型参照を `using_schemas` スコープ内で完全修飾名へ解決する。
pub fn resolve_type_ref_in_schemas(
    tr: &TypeRef,
    using_schemas: &[String],
    catalog: &CheckedSchemaCatalog,
    files: &[SourceFile],
) -> LangResult<String> {
    let mut visible = HashSet::new();
    for s in using_schemas {
        if !catalog.schemas.contains_key(s) {
            return Err(span_err(
                files,
                tr.span,
                "unknown_schema",
                format!("unknown schema `{s}` in `using`"),
            ));
        }
        visible.insert(s.clone());
    }
    let empty_owners = HashMap::new();
    let empty_arrows = HashMap::new();
    let ctx = ResolveTypeCtx {
        current_schema: None,
        aliases: None,
        visible_schemas: &visible,
        decl_kinds: &catalog.decl_kinds,
        entity_owners: &empty_owners,
        arrow_owners: &empty_arrows,
        owner_ctx: OwnerContext::SchemaData,
        allow_bare_entity: true,
        finite_data_set: None,
    };
    Ok(ctx.resolve_type_ref(tr, files)?.0)
}
