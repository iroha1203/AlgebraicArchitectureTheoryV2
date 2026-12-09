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
use archsig_lang::check::{check_bundle, resolve_rel_path, resolve_ws_root};
use archsig_lang::lock::{
    build_full_lock_with_cache, compute_anchor_entry_cached, read_bounded_opt_no_symlink,
    reject_symlink_if_exists, reject_symlink_rel,
};
use archsig_lang::source_cache::SourceFileCache;
use archsig_lang::parser::archmap::parse_archmap_file;
use archsig_lang::parser::law::parse_law_file;
use archsig_lang::parser::lock::parse_lock_file;
use archsig_lang::parser::schema::parse_schema_file;
use archsig_lang::parser::workspace::parse_workspace_file;
use archsig_lang::span::{SourceFile, Span};
use num_bigint::BigInt;
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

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
}

pub(crate) fn append_ingest_snapshot(
    map_ast: &mut ArchMapFile,
    ctx: AppendSnapshotCtx<'_>,
) -> IrResult<(Option<String>, Option<String>)> {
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

    let mut snap_items = Vec::new();
    let mut ce_subject_id = None;
    if parsed_log.outcome.has_trace_state() {
        let ce_sub = format!("{}_ce", mapping.subject);
        ensure_subject_not_in_parent(target_mod, &mapping.snapshot, &ce_sub)?;
        let mut assigns = Vec::with_capacity(mapping.variables.len());
        for mv in &mapping.variables {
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
        ce_subject_id = Some(ce_sub.clone());
        snap_items.push(SnapshotItem::Subject(SubjectDecl {
            id: ce_sub,
            ty: parse_type_ref(&mapping.entity),
            owned_by: None,
            by_origin: Some(orig_trace_id.to_owned()),
            anchor: None,
            assigns,
            span: sp,
        }));
    }

    let mut rec_subject_id = None;
    if let Some(rec_ent) = record_entity {
        let rec_sub = record_subject
            .map(str::to_owned)
            .unwrap_or_else(|| format!("rec_{}", sanitize_id(snap_id)));
        if ce_subject_id.as_deref() == Some(rec_sub.as_str()) {
            return Err(IrError::invalid(
                "duplicate_subject_id",
                format!(
                    "--record-subject `{rec_sub}` collides with generated counterexample subject"
                ),
            ));
        }
        ensure_subject_not_in_parent(target_mod, &mapping.snapshot, &rec_sub)?;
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
            id: rec_sub,
            ty: parse_type_ref(rec_ent),
            owned_by: None,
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

    Ok((ce_subject_id, rec_subject_id))
}

fn ensure_subject_not_in_parent(
    module: &archsig_lang::ast::archmap::ArchMapModule,
    base_snap_id: &str,
    sub_id: &str,
) -> IrResult<()> {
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
            return Err(IrError::invalid(
                "duplicate_subject_id",
                format!("subject `{sub_id}` already exists in inherited snapshot `{sid}`"),
            ));
        }
        cur = snap.extends.clone();
    }
    Ok(())
}

pub(crate) fn validate_and_prepare_lock(
    ws_path_opt: Option<&Path>,
    root_override: Option<&Path>,
    map_path: &Path,
    updated_map_ast: ArchMapFile,
    new_anchors: &[SourceAnchor],
    max_file_bytes: u64,
) -> IrResult<Option<(PathBuf, archsig_lang::ast::lock::LockFile)>> {
    let Some(ws_path) = ws_path_opt else {
        return Ok(None);
    };
    let ws_dir = ws_path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    let ws_src = SourceFile::new(
        0,
        ws_path.display().to_string(),
        read_bounded_opt_no_symlink(ws_path, Some(max_file_bytes))?,
    );
    let ws_ast = parse_workspace_file(&ws_src)?;
    let root_dir = match root_override {
        Some(r) => r.to_path_buf(),
        None => resolve_ws_root(ws_dir, &ws_ast.root)?,
    };

    let mut files = vec![ws_src];
    let mut schema_asts = Vec::with_capacity(ws_ast.schemas.len());
    for rel in &ws_ast.schemas {
        reject_symlink_rel(ws_dir, rel)?;
        let p = resolve_rel_path(ws_dir, rel)?;
        let src = SourceFile::new(
            files.len(),
            p.display().to_string(),
            read_bounded_opt_no_symlink(&p, Some(max_file_bytes))?,
        );
        schema_asts.push(parse_schema_file(&src)?);
        files.push(src);
    }
    let mut law_asts = Vec::with_capacity(ws_ast.laws.len());
    for rel in &ws_ast.laws {
        reject_symlink_rel(ws_dir, rel)?;
        let p = resolve_rel_path(ws_dir, rel)?;
        let src = SourceFile::new(
            files.len(),
            p.display().to_string(),
            read_bounded_opt_no_symlink(&p, Some(max_file_bytes))?,
        );
        law_asts.push(parse_law_file(&src)?);
        files.push(src);
    }

    let canon_target = std::fs::canonicalize(map_path).unwrap_or_else(|_| map_path.to_path_buf());
    let mut map_asts = Vec::with_capacity(ws_ast.maps.len());
    let mut matched = false;
    for rel in &ws_ast.maps {
        reject_symlink_rel(ws_dir, rel)?;
        let p = resolve_rel_path(ws_dir, rel)?;
        let canon_p = std::fs::canonicalize(&p).unwrap_or_else(|_| p.clone());
        if canon_p == canon_target {
            matched = true;
            map_asts.push(updated_map_ast.clone());
        } else {
            let src = SourceFile::new(
                files.len(),
                p.display().to_string(),
                read_bounded_opt_no_symlink(&p, Some(max_file_bytes))?,
            );
            map_asts.push(parse_archmap_file(&src)?);
            files.push(src);
        }
    }
    if !matched {
        return Err(IrError::invalid(
            "unknown_archmap_path",
            format!(
                "map `{}` is not listed in `archsig.workspace`",
                map_path.display()
            ),
        ));
    }

    let lock_path = ws_dir.join("archsig.lock");
    reject_symlink_if_exists(&lock_path)?;
    let lock_ast = if lock_path.exists() {
        let src = SourceFile::new(
            files.len(),
            lock_path.display().to_string(),
            read_bounded_opt_no_symlink(&lock_path, Some(max_file_bytes))?,
        );
        let parsed = parse_lock_file(&src)?;
        files.push(src);
        Some(parsed)
    } else {
        None
    };

    let bundle = check_bundle(
        files,
        &ws_ast,
        &schema_asts,
        &law_asts,
        &map_asts,
        lock_ast.clone(),
    )?;

    let mut source_cache = SourceFileCache::with_max_file_bytes(max_file_bytes);
    if let Some(mut existing) = lock_ast {
        for anc in new_anchors {
            let (fdig, fbytes, lentry) =
                compute_anchor_entry_cached(&root_dir, anc, &mut source_cache)?;
            if let Some(src_entry) = existing.sources.iter_mut().find(|s| s.path == anc.path) {
                if !src_entry.anchors.iter().any(|a| {
                    a.range_label == lentry.range_label && a.excerpt_digest == lentry.excerpt_digest
                }) {
                    if let Some(old) = src_entry
                        .anchors
                        .iter_mut()
                        .find(|a| a.range_label == lentry.range_label)
                    {
                        *old = lentry;
                    } else {
                        src_entry.anchors.push(lentry);
                        src_entry
                            .anchors
                            .sort_by(|a, b| a.range_label.cmp(&b.range_label));
                    }
                    src_entry.digest = fdig;
                    src_entry.bytes = fbytes;
                }
            } else {
                existing
                    .sources
                    .push(archsig_lang::ast::lock::LockSourceEntry {
                        path: anc.path.clone(),
                        digest: fdig,
                        bytes: fbytes,
                        anchors: vec![lentry],
                        span: Span::new(0, 0, 0),
                    });
                existing.sources.sort_by(|a, b| a.path.cmp(&b.path));
            }
        }
        Ok(Some((lock_path, existing)))
    } else {
        let lock = build_full_lock_with_cache(&root_dir, &bundle, &mut source_cache)?;
        Ok(Some((lock_path, lock)))
    }
}

fn parse_tla_value_expr(ty: &str, variants: &[String], raw: &str) -> Result<ValueExpr, String> {
    let sp = Span::new(0, 0, 0);
    let trimmed = raw.trim();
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
