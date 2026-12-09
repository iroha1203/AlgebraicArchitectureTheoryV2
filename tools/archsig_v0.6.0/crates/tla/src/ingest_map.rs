//! `tla ingest` の `.archmap` 追記と `archsig.lock` 差分更新ヘルパ。

use crate::ident::sanitize_id;
use crate::mapping::ParsedMapping;
use crate::tlc_log::ParsedTlcLog;
use archsig_ir::{IrError, IrResult, UnifiedIr};
use archsig_lang::ast::archmap::{
    ArchMapFile, ArchMapItem, FieldAssign, OriginDecl, OriginKind, OriginMode, SnapshotDecl,
    SnapshotItem, SourceAnchor, SubjectDecl, ValueExpr, ValueExprKind,
};
use archsig_lang::ast::law::LawFile;
use archsig_lang::ast::lock::LockFile;
use archsig_lang::ast::schema::SchemaFile;
use archsig_lang::ast::types::TypeRef;
use archsig_lang::ast::workspace::WorkspaceFile;
use archsig_lang::check::schema::{CheckedSchemaCatalog, resolve_type_ref_in_schemas};
use archsig_lang::check::{CheckedBundle, check_bundle, resolve_rel_path, resolve_ws_root};
use archsig_lang::lock::{
    build_full_lock_with_cache, compute_anchor_entry_cached, read_bounded_opt_no_symlink,
    reject_symlink_if_exists, reject_symlink_rel,
};
use archsig_lang::parser::archmap::parse_archmap_file;
use archsig_lang::parser::law::parse_law_file;
use archsig_lang::parser::lock::parse_lock_file;
use archsig_lang::parser::schema::parse_schema_file;
use archsig_lang::parser::workspace::parse_workspace_file;
use archsig_lang::source_cache::SourceFileCache;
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
    pub(crate) pre_bundle: Option<&'a CheckedBundle>,
}

#[derive(Clone, Debug)]
pub(crate) struct LockDriftWarning {
    pub(crate) path: String,
    pub(crate) range_label: String,
    pub(crate) message: String,
}

pub(crate) struct LoadedWorkspaceForIngest {
    ws_ast: WorkspaceFile,
    pub(crate) root_dir: PathBuf,
    lock_path: PathBuf,
    schema_asts: Vec<SchemaFile>,
    law_asts: Vec<LawFile>,
    map_asts: Vec<ArchMapFile>,
    target_map_idx: usize,
    lock_ast: Option<LockFile>,
    files: Vec<SourceFile>,
    pub(crate) pre_bundle: CheckedBundle,
}

pub(crate) struct PreparedWorkspaceIngest {
    pub(crate) lock_path: PathBuf,
    pub(crate) next_lock: LockFile,
    pub(crate) post_ingest_ir: UnifiedIr,
    pub(crate) drift_warnings: Vec<LockDriftWarning>,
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
    let mut ce_subject_id = None;
    if parsed_log.outcome.has_trace_state() {
        let ce_sub = format!("{}_ce", mapping.subject);
        ensure_subject_not_in_parent(target_mod, &mapping.snapshot, &ce_sub)?;
        let ce_owned_by = match pre_bundle {
            Some(bundle) => resolve_owner_for_ingest(
                bundle,
                &using_schemas,
                &mapping.snapshot,
                &mapping.entity,
                Some(&mapping.subject),
                true,
            )?,
            None => resolve_standalone_ce_owner(
                target_mod,
                &mapping.snapshot,
                &mapping.subject,
                &mapping.entity,
                &using_schemas,
            ),
        };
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
            owned_by: ce_owned_by,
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

fn resolve_entity_qname_in_catalog(
    raw: &str,
    using_schemas: &[String],
    catalog: &CheckedSchemaCatalog,
) -> IrResult<String> {
    let tr = parse_type_ref(raw);
    if tr.segments.len() >= 2 {
        let qname = tr.segments.join(".");
        if catalog.entities.contains_key(&qname) {
            return Ok(qname);
        }
        let resolved = resolve_type_ref_in_schemas(&tr, using_schemas, catalog, &[])?;
        if catalog.entities.contains_key(&resolved) {
            return Ok(resolved);
        }
        return Err(IrError::invalid(
            "unknown_entity",
            format!("type `{raw}` resolved to `{resolved}`, which is not a declared entity"),
        ));
    }
    let Some(short) = tr.segments.first() else {
        return Err(IrError::invalid(
            "unknown_entity",
            format!("invalid empty entity reference `{raw}`"),
        ));
    };
    let mut candidates = BTreeSet::new();
    for schema in using_schemas {
        let cand = format!("{schema}.{short}");
        if catalog.entities.contains_key(&cand) {
            candidates.insert(cand);
        }
    }
    match candidates.len() {
        1 => Ok(candidates.into_iter().next().unwrap_or_default()),
        0 => Err(IrError::invalid(
            "unknown_entity",
            format!(
                "entity `{raw}` not found in `using` schemas [{}]",
                using_schemas.join(", ")
            ),
        )),
        _ => {
            let list: Vec<String> = candidates.into_iter().collect();
            Err(IrError::invalid(
                "ambiguous_entity",
                format!(
                    "entity `{raw}` is ambiguous across schemas [{}]; pass qualified name",
                    list.join(", ")
                ),
            ))
        }
    }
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

pub(crate) fn load_workspace_for_ingest(
    ws_path: &Path,
    root_override: Option<&Path>,
    map_path: &Path,
    map_ast: &ArchMapFile,
    max_file_bytes: u64,
) -> IrResult<LoadedWorkspaceForIngest> {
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
    let mut target_map_idx = None;
    for rel in &ws_ast.maps {
        reject_symlink_rel(ws_dir, rel)?;
        let p = resolve_rel_path(ws_dir, rel)?;
        let canon_p = std::fs::canonicalize(&p).unwrap_or_else(|_| p.clone());
        if target_map_idx.is_none() && canon_p == canon_target {
            target_map_idx = Some(map_asts.len());
            map_asts.push(map_ast.clone());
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
    let Some(target_map_idx) = target_map_idx else {
        return Err(IrError::invalid(
            "unknown_archmap_path",
            format!(
                "map `{}` is not listed in `archsig.workspace`",
                map_path.display()
            ),
        ));
    };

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

    let pre_bundle = check_bundle(
        files.clone(),
        &ws_ast,
        &schema_asts,
        &law_asts,
        &map_asts,
        lock_ast.clone(),
    )?;

    Ok(LoadedWorkspaceForIngest {
        ws_ast,
        root_dir,
        lock_path,
        schema_asts,
        law_asts,
        map_asts,
        target_map_idx,
        lock_ast,
        files,
        pre_bundle,
    })
}

pub(crate) fn finalize_workspace_ingest(
    mut loaded: LoadedWorkspaceForIngest,
    updated_map_ast: ArchMapFile,
    new_anchors: &[SourceAnchor],
    max_file_bytes: u64,
) -> IrResult<PreparedWorkspaceIngest> {
    loaded.map_asts[loaded.target_map_idx] = updated_map_ast;
    let mut post_bundle = check_bundle(
        loaded.files,
        &loaded.ws_ast,
        &loaded.schema_asts,
        &loaded.law_asts,
        &loaded.map_asts,
        loaded.lock_ast.clone(),
    )?;

    let mut source_cache = SourceFileCache::with_max_file_bytes(max_file_bytes);
    let mut drift_warnings = Vec::new();
    let next_lock = if let Some(mut existing) = loaded.lock_ast {
        for anc in new_anchors {
            let (fdig, fbytes, lentry) =
                compute_anchor_entry_cached(&loaded.root_dir, anc, &mut source_cache)?;
            if let Some(src_entry) = existing.sources.iter_mut().find(|s| s.path == anc.path) {
                if let Some(old) = src_entry
                    .anchors
                    .iter()
                    .find(|a| a.range_label == lentry.range_label)
                {
                    if old.excerpt_digest != lentry.excerpt_digest {
                        drift_warnings.push(LockDriftWarning {
                            path: anc.path.clone(),
                            range_label: lentry.range_label.clone(),
                            message: format!(
                                "existing locked anchor `{}:{}` has conflicting excerpt_digest; locked digest preserved (run `archsig lock --relocate` or `archsig status`)",
                                anc.path, lentry.range_label
                            ),
                        });
                    }
                } else if src_entry.digest == fdig {
                    src_entry.anchors.push(lentry);
                    src_entry
                        .anchors
                        .sort_by(|a, b| a.range_label.cmp(&b.range_label));
                } else {
                    drift_warnings.push(LockDriftWarning {
                        path: anc.path.clone(),
                        range_label: lentry.range_label.clone(),
                        message: format!(
                            "source file `{}` digest drifted from existing lock entry; preserved existing lock digest instead of overwriting for anchor `{}` (run `archsig lock --relocate` or `archsig status`)",
                            anc.path, lentry.range_label
                        ),
                    });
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
        existing
    } else {
        build_full_lock_with_cache(&loaded.root_dir, &post_bundle, &mut source_cache)?
    };

    post_bundle.lock = Some(next_lock.clone());
    let post_ingest_ir = archsig_ir::lower_bundle_with_cache(
        &post_bundle,
        Some(&loaded.root_dir),
        &mut source_cache,
    )?;

    Ok(PreparedWorkspaceIngest {
        lock_path: loaded.lock_path,
        next_lock,
        post_ingest_ir,
        drift_warnings,
    })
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
