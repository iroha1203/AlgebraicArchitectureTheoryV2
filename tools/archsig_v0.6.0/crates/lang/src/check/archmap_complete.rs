//! Observation DSL `complete` 宣言の静的型・所有・由来検証ヘルパ。

use crate::ast::archmap::{CompleteDecl, OriginMode, SourceAnchor};
use crate::check::archmap::{
    CheckedOrigin, MaterializedComplete, check_observed_snapshot_origin, require_origin,
};
use crate::check::archmap_anchor::check_fact_origin_anchor;
use crate::check::schema::{
    CheckedSchemaCatalog, ResolvedType, resolve_type_ref_in_schemas, span_err,
};
use crate::error::LangResult;
use crate::span::{SourceFile, Span};
use std::collections::{BTreeMap, HashSet};

pub(crate) struct CompleteCheckCtx<'a> {
    pub snap_id: &'a str,
    pub snap_mode: OriginMode,
    pub using_schemas: &'a [String],
    pub origins: &'a BTreeMap<String, CheckedOrigin>,
    pub catalog: &'a CheckedSchemaCatalog,
    pub live_types: &'a BTreeMap<String, String>,
    pub anchored_origins: &'a mut HashSet<String>,
    pub files: &'a [SourceFile],
}

pub(crate) fn check_complete_decl(
    comp: &CompleteDecl,
    ctx: &mut CompleteCheckCtx<'_>,
) -> LangResult<MaterializedComplete> {
    let orig = require_origin(&comp.by_origin, ctx.origins, comp.span, ctx.files)?;
    check_observed_snapshot_origin(ctx.snap_mode, orig, comp.span, ctx.files)?;
    let eff_anc: Option<SourceAnchor> = comp.anchor.clone().or_else(|| orig.anchor.clone());
    check_fact_origin_anchor(
        orig,
        eff_anc.as_ref(),
        comp.span,
        ctx.anchored_origins,
        ctx.files,
    )?;

    let type_qname =
        resolve_type_ref_in_schemas(&comp.ty, ctx.using_schemas, ctx.catalog, ctx.files)?;
    let is_arrow = ctx.catalog.arrows.contains_key(&type_qname);
    let is_entity = ctx.catalog.entities.contains_key(&type_qname);
    if !is_arrow && !is_entity {
        return Err(span_err(
            ctx.files,
            comp.span,
            "invalid_complete_type",
            format!(
                "`complete` target `{}` must be an `entity` or `arrow` type",
                comp.ty.joined()
            ),
        ));
    }

    let filter = match (&comp.filter_field, &comp.filter_subject) {
        (Some(field), Some(subj_id)) => {
            let field_ty =
                lookup_decl_field_type(&type_qname, is_arrow, field, comp.span, ctx)?;
            let expected_target = extract_ref_target_type(&field_ty).ok_or_else(|| {
                span_err(
                    ctx.files,
                    comp.span,
                    "invalid_complete_filter",
                    format!(
                        "`complete {} where {field} == {subj_id}` requires `{field}` to be an entity/arrow reference field",
                        comp.ty.joined()
                    ),
                )
            })?;
            let actual_ty = ctx.live_types.get(subj_id).ok_or_else(|| {
                span_err(
                    ctx.files,
                    comp.span,
                    "unknown_subject",
                    format!(
                        "`complete` filter references unknown subject `{subj_id}` in snapshot `{}`",
                        ctx.snap_id
                    ),
                )
            })?;
            if actual_ty != expected_target {
                return Err(span_err(
                    ctx.files,
                    comp.span,
                    "complete_filter_type_mismatch",
                    format!(
                        "`complete` filter `{field} == {subj_id}` expects `{expected_target}`, found `{actual_ty}`"
                    ),
                ));
            }
            Some((field.clone(), subj_id.clone()))
        }
        (None, None) => None,
        _ => {
            return Err(span_err(
                ctx.files,
                comp.span,
                "invalid_complete_filter",
                "incomplete `where` filter on `complete` declaration",
            ));
        }
    };

    Ok(MaterializedComplete {
        type_qname,
        filter,
        origin_id: comp.by_origin.clone(),
        anchor: eff_anc,
        span: comp.span,
    })
}

fn lookup_decl_field_type(
    type_qname: &str,
    is_arrow: bool,
    field: &str,
    span: Span,
    ctx: &CompleteCheckCtx<'_>,
) -> LangResult<ResolvedType> {
    if is_arrow {
        let arr = &ctx.catalog.arrows[type_qname];
        if field == "from" {
            return Ok(ResolvedType::Entity(arr.from_entity.clone()));
        }
        if field == "to" {
            return Ok(ResolvedType::Entity(arr.to_entity.clone()));
        }
        arr.fields
            .iter()
            .find(|f| f.name == field)
            .map(|f| f.ty.clone())
            .ok_or_else(|| {
                span_err(
                    ctx.files,
                    span,
                    "unknown_field",
                    format!("arrow `{type_qname}` has no field `{field}`"),
                )
            })
    } else {
        ctx.catalog.entities[type_qname]
            .fields
            .iter()
            .find(|f| f.name == field)
            .map(|f| f.ty.clone())
            .ok_or_else(|| {
                span_err(
                    ctx.files,
                    span,
                    "unknown_field",
                    format!("entity `{type_qname}` has no field `{field}`"),
                )
            })
    }
}

fn extract_ref_target_type(ty: &ResolvedType) -> Option<&str> {
    match ty {
        ResolvedType::Entity(q)
        | ResolvedType::Ref(q)
        | ResolvedType::Owned { target: q, .. }
        | ResolvedType::Arrow(q) => Some(q.as_str()),
        ResolvedType::Option(inner) => extract_ref_target_type(inner),
        _ => None,
    }
}

pub(crate) fn upsert_materialized_complete(
    completes: &mut Vec<MaterializedComplete>,
    entry: MaterializedComplete,
) {
    completes.retain(|c| !(c.type_qname == entry.type_qname && c.filter == entry.filter));
    completes.push(entry);
}
