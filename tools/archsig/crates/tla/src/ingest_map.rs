//! `tla ingest` の `.archmap` 追記と `archsig.lock` 差分更新ヘルパ。

use crate::ident::sanitize_id;
use crate::mapping::ParsedMapping;
use crate::tlc_log::ParsedTlcLog;
use archsig_ir::{IrError, IrResult};
use archsig_lang::ast::archmap::{
    ArchMapFile, ArchMapItem, FieldAssign, OriginDecl, OriginKind, OriginMode, SnapshotDecl,
    SnapshotItem, SourceAnchor, SubjectDecl, ValueExpr, ValueExprKind,
};
use archsig_lang::ast::types::TypeRef;
use archsig_lang::check::CheckedBundle;
use archsig_lang::check::schema::{CheckedSchemaCatalog, resolve_type_ref_in_schemas};
use archsig_lang::span::Span;
use num_bigint::BigInt;
use std::collections::BTreeSet;

pub(crate) struct AppendSnapshotCtx<'a> {
    pub(crate) mapping: &'a ParsedMapping,
    pub(crate) parsed_log: &'a ParsedTlcLog,
    pub(crate) snap_id: &'a str,
    pub(crate) orig_verdict_id: &'a str,
    pub(crate) orig_trace_id: &'a str,
    pub(crate) mode: OriginMode,
    pub(crate) note: &'a str,
    pub(crate) verdict_anc: Option<SourceAnchor>,
    pub(crate) trace_anc: Option<SourceAnchor>,
    pub(crate) record_entity: Option<&'a str>,
    pub(crate) record_subject: Option<&'a str>,
    pub(crate) pre_bundle: Option<&'a CheckedBundle>,
}

pub(crate) fn append_ingest_snapshot(
    map_ast: &mut ArchMapFile,
    ctx: AppendSnapshotCtx<'_>,
) -> IrResult<(Vec<String>, Option<String>)> {
    let AppendSnapshotCtx {
        mapping,
        parsed_log,
        snap_id,
        orig_verdict_id,
        orig_trace_id,
        mode,
        note,
        verdict_anc,
        trace_anc,
        record_entity,
        record_subject,
        pre_bundle,
    } = ctx;
    let sp = Span::new(0, 0, 0);
    for m in &map_ast.modules {
        if m.items
            .iter()
            .any(|it| matches!(it, ArchMapItem::Snapshot(s) if s.id == snap_id))
        {
            return Err(IrError::invalid(
                "duplicate_snapshot",
                format!("snapshot `{snap_id}` already exists in target ArchMap"),
            ));
        }
    }
    let target_mod = map_ast
        .modules
        .iter_mut()
        .find(|m| {
            m.items
                .iter()
                .any(|it| matches!(it, ArchMapItem::Snapshot(s) if s.id == mapping.snapshot))
        })
        .ok_or_else(|| {
            IrError::invalid(
                "unknown_base_snapshot",
                format!(
                    "source snapshot `{}` from tla-mapping not found in target ArchMap",
                    mapping.snapshot
                ),
            )
        })?;

    let base_origin_id = target_mod
        .items
        .iter()
        .find_map(|it| match it {
            ArchMapItem::Snapshot(s) if s.id == mapping.snapshot => Some(s.by_origin.clone()),
            _ => None,
        })
        .ok_or_else(|| {
            IrError::invalid(
                "unknown_base_snapshot",
                format!(
                    "source snapshot `{}` from tla-mapping not found in target ArchMap",
                    mapping.snapshot
                ),
            )
        })?;
    let base_origin_mode = target_mod
        .items
        .iter()
        .find_map(|it| match it {
            ArchMapItem::Origin(o) if o.id == base_origin_id => Some(o.mode),
            _ => None,
        })
        .ok_or_else(|| {
            IrError::invalid(
                "unknown_base_origin",
                format!(
                    "base snapshot `{}` origin `{base_origin_id}` not found in target ArchMap",
                    mapping.snapshot
                ),
            )
        })?;
    let mode_ok = match base_origin_mode {
        OriginMode::Specification => mode == OriginMode::Specification,
        OriginMode::Observed | OriginMode::Proposed => mode != OriginMode::Specification,
    };
    if !mode_ok {
        return Err(IrError::invalid(
            "origin_mode_mismatch",
            format!(
                "ingested origin mode `{}` cannot extend `{}` snapshot `{}` (`{}`)",
                mode.as_str(),
                base_origin_mode.as_str(),
                mapping.snapshot,
                base_origin_id
            ),
        ));
    }

    for it in &target_mod.items {
        if let ArchMapItem::Origin(o) = it
            && (o.id == orig_verdict_id
                || (parsed_log.outcome.has_trace_state() && o.id == orig_trace_id))
        {
            return Err(IrError::invalid(
                "duplicate_origin",
                format!("origin `{}` already exists in target ArchMap", o.id),
            ));
        }
    }

    let using_schemas = target_mod.using_schemas.clone();
    let mut snap_items = Vec::new();
    let mut ce_subject_ids = Vec::new();
    if parsed_log.outcome.has_trace_state() {
        for sm in &mapping.subjects {
            let ce_sub = pick_non_colliding_ce_subject(
                target_mod,
                &mapping.snapshot,
                &sm.subject,
                &ce_subject_ids,
                record_subject,
            );
            let ce_owned_by = match pre_bundle {
                Some(bundle) => resolve_owner_for_ingest(
                    bundle,
                    &using_schemas,
                    &mapping.snapshot,
                    &sm.entity,
                    Some(&sm.subject),
                    true,
                )?,
                None => resolve_standalone_ce_owner(
                    target_mod,
                    &mapping.snapshot,
                    &sm.subject,
                    &sm.entity,
                    &using_schemas,
                ),
            };
            let subj_vars: Vec<_> = mapping
                .variables
                .iter()
                .filter(|mv| mv.subject == sm.subject)
                .collect();
            let mut assigns = Vec::with_capacity(subj_vars.len());
            for mv in subj_vars {
                let raw_val = parsed_log.final_state.get(&mv.tla_var).ok_or_else(|| {
                    IrError::invalid(
                        "missing_trace_variable",
                        format!(
                            "TLC trace final state missing mapped variable `{}` (`{}`)",
                            mv.tla_var, mv.archsig_field
                        ),
                    )
                })?;
                let val = parse_tla_value_expr(&mv.ty, &mv.variants, raw_val).map_err(|msg| {
                    IrError::invalid(
                        "invalid_trace_value",
                        format!(
                            "cannot map TLC value `{raw_val}` for `{}`: {msg}",
                            mv.archsig_field
                        ),
                    )
                })?;
                assigns.push(FieldAssign {
                    field: mv.short_field.clone(),
                    value: val,
                    by_origin: None,
                    anchor: None,
                    span: sp,
                });
            }
            ce_subject_ids.push(ce_sub.clone());
            snap_items.push(SnapshotItem::Subject(SubjectDecl {
                doc_comments: Vec::new(),
                id: ce_sub,
                ty: parse_type_ref(&sm.entity),
                owned_by: ce_owned_by,
                by_origin: Some(orig_trace_id.to_owned()),
                anchor: None,
                assigns,
                span: sp,
            }));
        }
    }

    let mut rec_subject_id = None;
    if let Some(rec_ent) = record_entity {
        let rec_sub = record_subject
            .map(str::to_owned)
            .unwrap_or_else(|| format!("rec_{}", sanitize_id(snap_id)));
        if ce_subject_ids.iter().any(|c| c == &rec_sub) {
            return Err(IrError::invalid(
                "duplicate_subject_id",
                format!(
                    "--record-subject `{rec_sub}` collides with generated counterexample subject"
                ),
            ));
        }
        ensure_subject_not_in_parent(target_mod, &mapping.snapshot, &rec_sub)?;
        let rec_owned_by = match pre_bundle {
            Some(bundle) => resolve_owner_for_ingest(
                bundle,
                &using_schemas,
                &mapping.snapshot,
                rec_ent,
                Some(&mapping.subject),
                false,
            )?,
            None => None,
        };
        rec_subject_id = Some(rec_sub.clone());
        let metric_assigns = vec![
            int_assign(
                "states_generated",
                BigInt::from(parsed_log.states_generated),
            ),
            int_assign("distinct_states", BigInt::from(parsed_log.distinct_states)),
            int_assign("depth", BigInt::from(parsed_log.depth)),
            int_assign(
                "counterexample_length",
                BigInt::from(parsed_log.counterexample_length),
            ),
            bool_assign("deadlock_found", parsed_log.deadlock),
            bool_assign("type_ok_violated", parsed_log.type_ok_violated),
            int_assign(
                "bounded_variable_count",
                BigInt::from(mapping.bounded_variable_count),
            ),
        ];
        snap_items.push(SnapshotItem::Subject(SubjectDecl {
            doc_comments: Vec::new(),
            id: rec_sub,
            ty: parse_type_ref(rec_ent),
            owned_by: rec_owned_by,
            by_origin: None,
            anchor: None,
            assigns: metric_assigns,
            span: sp,
        }));
    }

    let mut origs = vec![OriginDecl {
        doc_comments: Vec::new(),
        id: orig_verdict_id.to_owned(),
        mode,
        kind: OriginKind::RuntimeObservation,
        anchor: verdict_anc,
        note: Some(note.to_owned()),
        span: sp,
    }];
    if parsed_log.outcome.has_trace_state() {
        origs.push(OriginDecl {
            doc_comments: Vec::new(),
            id: orig_trace_id.to_owned(),
            mode,
            kind: OriginKind::RuntimeObservation,
            anchor: trace_anc,
            note: Some(note.to_owned()),
            span: sp,
        });
    }

    let insert_pos = target_mod
        .items
        .iter()
        .position(|it| !matches!(it, ArchMapItem::Origin(_)))
        .unwrap_or(target_mod.items.len());
    for (idx, orig) in origs.into_iter().enumerate() {
        target_mod
            .items
            .insert(insert_pos + idx, ArchMapItem::Origin(orig));
    }
    target_mod.items.push(ArchMapItem::Snapshot(SnapshotDecl {
        doc_comments: Vec::new(),
        id: snap_id.to_owned(),
        extends: Some(mapping.snapshot.clone()),
        by_origin: orig_verdict_id.to_owned(),
        items: snap_items,
        span: sp,
    }));

    Ok((ce_subject_ids, rec_subject_id))
}

fn subject_exists_in_parent_chain(
    module: &archsig_lang::ast::archmap::ArchMapModule,
    base_snap_id: &str,
    sub_id: &str,
) -> Option<String> {
    let mut cur = Some(base_snap_id.to_owned());
    let mut seen = BTreeSet::new();
    while let Some(sid) = cur {
        if !seen.insert(sid.clone()) {
            break;
        }
        let Some(snap) = module.items.iter().find_map(|it| match it {
            ArchMapItem::Snapshot(s) if s.id == sid => Some(s),
            _ => None,
        }) else {
            break;
        };
        if snap.items.iter().any(|si| match si {
            SnapshotItem::Subject(s) => s.id == sub_id,
            _ => false,
        }) {
            return Some(sid);
        }
        cur = snap.extends.clone();
    }
    None
}

fn pick_non_colliding_ce_subject(
    module: &archsig_lang::ast::archmap::ArchMapModule,
    base_snap_id: &str,
    base_subject: &str,
    already_used: &[String],
    record_subject: Option<&str>,
) -> String {
    let is_taken = |cand: &str| {
        already_used.iter().any(|u| u == cand)
            || record_subject == Some(cand)
            || subject_exists_in_parent_chain(module, base_snap_id, cand).is_some()
    };
    let first = format!("{base_subject}_ce");
    if !is_taken(&first) {
        return first;
    }
    let mut n = 2usize;
    loop {
        let cand = format!("{base_subject}_ce_{n}");
        if !is_taken(&cand) {
            return cand;
        }
        n += 1;
    }
}

fn ensure_subject_not_in_parent(
    module: &archsig_lang::ast::archmap::ArchMapModule,
    base_snap_id: &str,
    sub_id: &str,
) -> IrResult<()> {
    if let Some(sid) = subject_exists_in_parent_chain(module, base_snap_id, sub_id) {
        return Err(IrError::invalid(
            "duplicate_subject_id",
            format!("subject `{sub_id}` already exists in inherited snapshot `{sid}`"),
        ));
    }
    Ok(())
}

fn resolve_entity_qname_in_catalog(
    raw: &str,
    using_schemas: &[String],
    catalog: &CheckedSchemaCatalog,
) -> IrResult<String> {
    let tr = parse_type_ref(raw);
    let resolved = resolve_type_ref_in_schemas(&tr, using_schemas, catalog, &[])?;
    if catalog.entities.contains_key(&resolved) {
        return Ok(resolved);
    }
    Err(IrError::invalid(
        "unknown_entity",
        format!("type `{raw}` resolved to `{resolved}`, which is not a declared entity"),
    ))
}

fn resolve_owner_for_ingest(
    pre_bundle: &CheckedBundle,
    using_schemas: &[String],
    base_snap_id: &str,
    entity_raw: &str,
    preferred_subject: Option<&str>,
    is_counterexample: bool,
) -> IrResult<Option<String>> {
    let entity_qname =
        resolve_entity_qname_in_catalog(entity_raw, using_schemas, &pre_bundle.schemas)?;
    let Some(entity_decl) = pre_bundle.schemas.entities.get(&entity_qname) else {
        return Err(IrError::invalid(
            "unknown_entity",
            format!("entity `{entity_qname}` not found in workspace schemas"),
        ));
    };
    let Some((_, exp_owner_ty)) = &entity_decl.owned_by else {
        return Ok(None);
    };
    let Some(base_snap) = pre_bundle.archmap.snapshots.get(base_snap_id) else {
        return Err(IrError::invalid(
            "unknown_base_snapshot",
            format!("base snapshot `{base_snap_id}` not found in workspace"),
        ));
    };

    if is_counterexample
        && let Some(pref_id) = preferred_subject
        && let Some(pref_subj) = base_snap.subjects.get(pref_id)
        && let Some(owner_id) = &pref_subj.owned_by
        && let Some(owner_subj) = base_snap.subjects.get(owner_id)
        && owner_subj.type_qname == *exp_owner_ty
    {
        return Ok(Some(owner_id.clone()));
    }

    let owners: Vec<String> = base_snap
        .subjects
        .iter()
        .filter(|(_, s)| s.type_qname == *exp_owner_ty)
        .map(|(id, _)| id.clone())
        .collect();
    if owners.len() == 1 {
        return Ok(Some(owners[0].clone()));
    }
    if !is_counterexample
        && owners.len() > 1
        && let Some(pref_id) = preferred_subject
    {
        if owners.iter().any(|o| o == pref_id) {
            return Ok(Some(pref_id.to_owned()));
        }
        if let Some(pref_subj) = base_snap.subjects.get(pref_id)
            && let Some(pref_owner) = &pref_subj.owned_by
            && owners.iter().any(|o| o == pref_owner)
        {
            return Ok(Some(pref_owner.clone()));
        }
    }
    if owners.is_empty() {
        Err(IrError::invalid(
            "missing_owner",
            format!(
                "entity `{entity_qname}` requires `owned by` subject of type `{exp_owner_ty}`, but snapshot `{base_snap_id}` has none"
            ),
        ))
    } else {
        Err(IrError::invalid(
            "ambiguous_owner",
            format!(
                "entity `{entity_qname}` requires `owned by` subject of type `{exp_owner_ty}`, and snapshot `{base_snap_id}` has multiple candidates [{}]",
                owners.join(", ")
            ),
        ))
    }
}

fn type_ref_matches_entity_qname(
    ty: &TypeRef,
    entity_qname: &str,
    using_schemas: &[String],
) -> bool {
    if ty.segments.len() >= 2 {
        ty.segments.join(".") == entity_qname
    } else if let Some(short) = ty.segments.first() {
        using_schemas
            .iter()
            .any(|sc| format!("{sc}.{short}") == entity_qname)
    } else {
        false
    }
}

fn resolve_standalone_ce_owner(
    module: &archsig_lang::ast::archmap::ArchMapModule,
    base_snap_id: &str,
    sub_id: &str,
    entity_qname: &str,
    using_schemas: &[String],
) -> Option<String> {
    let mut cur = Some(base_snap_id.to_owned());
    let mut seen = BTreeSet::new();
    while let Some(sid) = cur {
        if !seen.insert(sid.clone()) {
            break;
        }
        let Some(snap) = module.items.iter().find_map(|it| match it {
            ArchMapItem::Snapshot(s) if s.id == sid => Some(s),
            _ => None,
        }) else {
            break;
        };
        for si in &snap.items {
            if let SnapshotItem::Subject(s) = si
                && s.id == sub_id
                && type_ref_matches_entity_qname(&s.ty, entity_qname, using_schemas)
            {
                return s.owned_by.clone();
            }
        }
        cur = snap.extends.clone();
    }
    None
}

/// TLC レコード形式の `Option<T>`（`[tag |-> "None"]` または `[tag |-> "Some", val |-> ...]`）を分解する。
pub(crate) fn parse_tla_option_record(raw: &str) -> Result<Option<String>, String> {
    let trimmed = raw.trim();
    let inner = trimmed
        .strip_prefix('[')
        .and_then(|s| s.strip_suffix(']'))
        .map(str::trim)
        .ok_or_else(|| format!("expected TLA+ Option record `[tag |-> ...]`, got `{raw}`"))?;
    let mut tag: Option<String> = None;
    let mut val: Option<String> = None;
    let mut field_count = 0usize;
    for part in inner.split(',') {
        let seg = part.trim();
        if seg.is_empty() {
            continue;
        }
        let (k, v) = seg
            .split_once("|->")
            .ok_or_else(|| format!("malformed TLA+ record entry `{seg}` in `{raw}`"))?;
        field_count += 1;
        match k.trim() {
            "tag" => {
                if tag.replace(v.trim().to_owned()).is_some() {
                    return Err(format!("duplicate `tag` field in `{raw}`"));
                }
            }
            "val" => {
                if val.replace(v.trim().to_owned()).is_some() {
                    return Err(format!("duplicate `val` field in `{raw}`"));
                }
            }
            other => {
                return Err(format!(
                    "unexpected Option record field `{other}` in `{raw}`"
                ));
            }
        }
    }
    match (tag.as_deref(), val, field_count) {
        (Some("\"None\""), None, 1) => Ok(None),
        (Some("\"Some\""), Some(v), 2) => Ok(Some(v)),
        _ => Err(format!("invalid TLA+ Option record `{raw}`")),
    }
}

fn parse_tla_value_expr(ty: &str, variants: &[String], raw: &str) -> Result<ValueExpr, String> {
    let sp = Span::new(0, 0, 0);
    let trimmed = raw.trim();
    if let Some(inner_ty) = ty.strip_prefix("Option<").and_then(|s| s.strip_suffix('>')) {
        return match parse_tla_option_record(trimmed)? {
            None => Ok(ValueExpr {
                kind: ValueExprKind::None,
                span: sp,
            }),
            Some(inner_raw) => {
                let inner_val = parse_tla_value_expr(inner_ty, variants, &inner_raw)?;
                Ok(ValueExpr {
                    kind: ValueExprKind::Some(Box::new(inner_val)),
                    span: sp,
                })
            }
        };
    }
    match ty {
        "Z" => {
            let norm = trimmed
                .strip_prefix('(')
                .and_then(|s| s.strip_suffix(')'))
                .map(str::trim)
                .unwrap_or(trimmed);
            let n = norm
                .parse::<BigInt>()
                .map_err(|_| format!("invalid integer `{raw}`"))?;
            Ok(ValueExpr {
                kind: ValueExprKind::Int(n),
                span: sp,
            })
        }
        "Bool" => match trimmed {
            "TRUE" => Ok(ValueExpr {
                kind: ValueExprKind::Bool(true),
                span: sp,
            }),
            "FALSE" => Ok(ValueExpr {
                kind: ValueExprKind::Bool(false),
                span: sp,
            }),
            _ => Err(format!("expected TRUE or FALSE, got `{raw}`")),
        },
        other if !variants.is_empty() => {
            let ctor_name = trimmed
                .strip_prefix('"')
                .and_then(|s| s.strip_suffix('"'))
                .unwrap_or(trimmed)
                .trim();
            if !variants.iter().any(|v| v == ctor_name) {
                return Err(format!(
                    "expected one of {:?} for `{other}`, got `{raw}`",
                    variants
                ));
            }
            let mut segments: Vec<String> = other
                .split('.')
                .filter(|s| !s.is_empty())
                .map(str::to_owned)
                .collect();
            if segments.is_empty() {
                segments.push(other.to_owned());
            }
            segments.push(ctor_name.to_owned());
            Ok(ValueExpr {
                kind: ValueExprKind::Ctor {
                    path: TypeRef { segments, span: sp },
                    args: Vec::new(),
                },
                span: sp,
            })
        }
        other => Err(format!("unsupported mapped type `{other}`")),
    }
}

fn parse_type_ref(raw: &str) -> TypeRef {
    TypeRef {
        segments: raw.split('.').map(str::to_owned).collect(),
        span: Span::new(0, 0, 0),
    }
}

fn int_assign(field: &str, n: BigInt) -> FieldAssign {
    let sp = Span::new(0, 0, 0);
    FieldAssign {
        field: field.to_owned(),
        value: ValueExpr {
            kind: ValueExprKind::Int(n),
            span: sp,
        },
        by_origin: None,
        anchor: None,
        span: sp,
    }
}

fn bool_assign(field: &str, b: bool) -> FieldAssign {
    let sp = Span::new(0, 0, 0);
    FieldAssign {
        field: field.to_owned(),
        value: ValueExpr {
            kind: ValueExprKind::Bool(b),
            span: sp,
        },
        by_origin: None,
        anchor: None,
        span: sp,
    }
}
