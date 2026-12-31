//! Observation DSL（`*.archmap`）静的検査・スナップショット継承展開（`inputs.md §3`）。

mod anchor;
mod branch;
mod complete;
mod snapshot;

use crate::ast::archmap::{
    ArchMapFile, ArchMapItem, OriginKind, OriginMode, SnapshotDecl, SnapshotItem, SourceAnchor,
};
use crate::check::conclusion_injection::{
    check_conclusion_injection_into, reject_conclusion_injection,
};
use crate::check::dag::topo_sort_dag;
use crate::check::schema::{CheckedSchemaCatalog, ResolvedType, span_err};
use crate::error::{LangError, LangResult};
use crate::span::{SourceFile, Span};
use crate::typed::{CheckedTraceEntry, CheckedValue, TypedExpr};
use anchor::verify_origin_anchor_coverage;
use branch::{ArchMapSharedCtx, check_interpretation, check_trace};
use snapshot::materialize_snapshot;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::sync::Arc;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedOrigin {
    pub id: String,
    pub mode: OriginMode,
    pub kind: OriginKind,
    pub anchor: Option<SourceAnchor>,
    pub note: Option<String>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MaterializedField {
    pub value: Option<CheckedValue>,
    pub origin_id: String,
    pub anchor: Option<SourceAnchor>,
    pub ty: ResolvedType,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MaterializedSubject {
    pub id: String,
    pub type_qname: String,
    pub is_arrow: bool,
    pub owned_by: Option<String>,
    pub origin_id: String,
    pub anchor: Option<SourceAnchor>,
    pub fields: BTreeMap<String, MaterializedField>,
    pub missing_map_keys: BTreeMap<String, BTreeSet<String>>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MaterializedCandidateField {
    pub subject: String,
    pub field: String,
    pub value: Option<CheckedValue>,
    pub origin_id: String,
    pub anchor: Option<SourceAnchor>,
    pub from_snapshot: String,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MaterializedAlias {
    pub lhs: String,
    pub rhs: String,
    pub origin_id: String,
    pub anchor: Option<SourceAnchor>,
    pub from_snapshot: String,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MaterializedComplete {
    pub type_qname: String,
    pub filter: Option<(String, String)>,
    pub origin_id: String,
    pub anchor: Option<SourceAnchor>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MaterializedSnapshot {
    pub id: String,
    pub mode: OriginMode,
    pub extends: Option<String>,
    pub by_origin: String,
    pub using_schemas: Vec<String>,
    pub subjects: BTreeMap<String, Arc<MaterializedSubject>>,
    pub candidates: Vec<MaterializedCandidateField>,
    pub aliases: Vec<MaterializedAlias>,
    pub completes: Vec<MaterializedComplete>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CheckedBranchVal {
    Value(Option<CheckedValue>),
    Expr(TypedExpr),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedBranch {
    pub id: String,
    pub params: Vec<(String, ResolvedType)>,
    pub where_expr: Option<TypedExpr>,
    pub by_origin: String,
    pub anchor: Option<SourceAnchor>,
    pub assigns: Vec<(String, String, CheckedBranchVal, Option<SourceAnchor>, Span)>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedInterpretation {
    pub id: String,
    pub on_snapshot: String,
    pub using_schemas: Vec<String>,
    pub branches: Vec<CheckedBranch>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedTrace {
    pub id: String,
    pub on_types: Vec<String>,
    pub subject: Option<String>,
    pub observing: ResolvedType,
    pub by_origin: String,
    pub anchor: Option<SourceAnchor>,
    pub using_schemas: Vec<String>,
    pub entries: Vec<CheckedTraceEntry>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DefaultSnapshotResolution {
    Unique(String),
    Ambiguous(Vec<String>),
    None,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedArchMap {
    pub origins: BTreeMap<String, CheckedOrigin>,
    pub snapshots: BTreeMap<String, MaterializedSnapshot>,
    pub snapshot_topo: Vec<String>,
    pub default_snapshot: DefaultSnapshotResolution,
    pub interpretations: BTreeMap<String, CheckedInterpretation>,
    pub traces: BTreeMap<String, CheckedTrace>,
}

impl CheckedArchMap {
    /// `--snapshot` 省略時の既定スナップショット解決（分岐 DAG 時は exit `64`）。
    pub fn resolve_snapshot_id(&self, explicit: Option<&str>) -> LangResult<&str> {
        if let Some(id) = explicit {
            return self
                .snapshots
                .get(id)
                .map(|s| s.id.as_str())
                .ok_or_else(|| {
                    LangError::invalid("unknown_snapshot", format!("unknown snapshot `{id}`"))
                });
        }
        match &self.default_snapshot {
            DefaultSnapshotResolution::Unique(id) => Ok(id.as_str()),
            DefaultSnapshotResolution::Ambiguous(maximals) => Err(LangError::usage(
                "ambiguous_default_snapshot",
                format!(
                    "multiple maximal snapshots exist in branching DAG ({}); pass `--snapshot` or set `default_snapshot`",
                    maximals.join(", ")
                ),
            )),
            DefaultSnapshotResolution::None => Err(LangError::usage(
                "missing_snapshot",
                "no snapshots declared in archmap",
            )),
        }
    }
}

fn check_all_archmap_conclusion_injections(
    archmap_files: &[ArchMapFile],
    files: &[SourceFile],
) -> LangResult<()> {
    let mut errs = Vec::new();
    for af in archmap_files {
        for m in &af.modules {
            check_conclusion_injection_into(&m.name, "archmap", m.span, files, &mut errs);
            for item in &m.items {
                match item {
                    ArchMapItem::Origin(o) => {
                        check_conclusion_injection_into(&o.id, "origin", o.span, files, &mut errs);
                    }
                    ArchMapItem::Snapshot(s) => {
                        check_conclusion_injection_into(
                            &s.id, "snapshot", s.span, files, &mut errs,
                        );
                        for si in &s.items {
                            if let SnapshotItem::Subject(subj) = si {
                                check_conclusion_injection_into(
                                    &subj.id, "subject", subj.span, files, &mut errs,
                                );
                            }
                        }
                    }
                    ArchMapItem::Interpretation(it) => {
                        check_conclusion_injection_into(
                            &it.id,
                            "interpretation",
                            it.span,
                            files,
                            &mut errs,
                        );
                        for b in &it.branches {
                            check_conclusion_injection_into(
                                &b.id, "branch", b.span, files, &mut errs,
                            );
                        }
                    }
                    ArchMapItem::Trace(tr) => {
                        check_conclusion_injection_into(&tr.id, "trace", tr.span, files, &mut errs);
                    }
                }
            }
        }
    }
    if let Some(combined) = LangError::combine(errs) {
        return Err(combined);
    }
    Ok(())
}

pub fn check_archmap_files(
    archmap_files: &[ArchMapFile],
    catalog: &CheckedSchemaCatalog,
    workspace_default_snapshot: Option<&str>,
    files: &[SourceFile],
) -> LangResult<CheckedArchMap> {
    check_all_archmap_conclusion_injections(archmap_files, files)?;
    let mut origins = BTreeMap::new();
    let mut raw_snaps: BTreeMap<String, (&SnapshotDecl, Vec<String>)> = BTreeMap::new();
    let mut raw_interps = Vec::new();
    let mut raw_traces = Vec::new();

    for af in archmap_files {
        for m in &af.modules {
            reject_conclusion_injection(&m.name, "archmap", m.span, files)?;
            for s in &m.using_schemas {
                if !catalog.schemas.contains_key(s) {
                    return Err(span_err(
                        files,
                        m.span,
                        "unknown_schema",
                        format!("archmap `{}` references unknown schema `{s}`", m.name),
                    ));
                }
            }
            for item in &m.items {
                match item {
                    ArchMapItem::Origin(o) => {
                        check_origin_decl(o, &mut origins, files)?;
                    }
                    ArchMapItem::Snapshot(s) => {
                        reject_conclusion_injection(&s.id, "snapshot", s.span, files)?;
                        if raw_snaps.contains_key(&s.id) {
                            return Err(span_err(
                                files,
                                s.span,
                                "duplicate_snapshot",
                                format!("duplicate snapshot `{}` across workspace", s.id),
                            ));
                        }
                        raw_snaps.insert(s.id.clone(), (s, m.using_schemas.clone()));
                    }
                    ArchMapItem::Interpretation(it) => {
                        reject_conclusion_injection(&it.id, "interpretation", it.span, files)?;
                        raw_interps.push((it, m.using_schemas.clone()));
                    }
                    ArchMapItem::Trace(tr) => {
                        reject_conclusion_injection(&tr.id, "trace", tr.span, files)?;
                        raw_traces.push((tr, m.using_schemas.clone()));
                    }
                }
            }
        }
    }

    let snapshot_topo = check_snapshot_dag(&raw_snaps, files)?;
    let mut snapshots = BTreeMap::new();
    let mut anchored_origins: HashSet<String> = HashSet::new();

    let env = SnapshotSchemaEnv {
        using_schemas: &[],
        origins: &origins,
        catalog,
        files,
    };
    for snap_id in &snapshot_topo {
        let (decl, using_schemas) = &raw_snaps[snap_id];
        let snap_env = SnapshotSchemaEnv {
            using_schemas,
            ..env
        };
        let mat = materialize_snapshot(decl, &snap_env, &snapshots, &mut anchored_origins)?;
        snapshots.insert(snap_id.clone(), mat);
    }

    let default_snapshot =
        compute_default_snapshot(&snapshots, &raw_snaps, workspace_default_snapshot, files)?;

    let mut shared_ctx = ArchMapSharedCtx {
        origins: &origins,
        snapshots: &snapshots,
        catalog,
        anchored_origins: &mut anchored_origins,
        files,
    };

    let mut interpretations = BTreeMap::new();
    for (it, using_schemas) in raw_interps {
        let checked = check_interpretation(it, &using_schemas, &mut shared_ctx)?;
        if interpretations
            .insert(checked.id.clone(), checked)
            .is_some()
        {
            return Err(span_err(
                files,
                it.span,
                "duplicate_interpretation",
                format!("duplicate interpretation `{}`", it.id),
            ));
        }
    }

    let mut traces = BTreeMap::new();
    for (tr, using_schemas) in raw_traces {
        let checked = check_trace(tr, &using_schemas, &mut shared_ctx)?;
        if traces.insert(checked.id.clone(), checked).is_some() {
            return Err(span_err(
                files,
                tr.span,
                "duplicate_trace",
                format!("duplicate trace `{}`", tr.id),
            ));
        }
    }

    verify_origin_anchor_coverage(&origins, &anchored_origins, files)?;

    Ok(CheckedArchMap {
        origins,
        snapshots,
        snapshot_topo,
        default_snapshot,
        interpretations,
        traces,
    })
}

fn check_origin_decl(
    o: &crate::ast::archmap::OriginDecl,
    origins: &mut BTreeMap<String, CheckedOrigin>,
    files: &[SourceFile],
) -> LangResult<()> {
    reject_conclusion_injection(&o.id, "origin", o.span, files)?;
    if origins.contains_key(&o.id) {
        return Err(span_err(
            files,
            o.span,
            "duplicate_origin",
            format!("duplicate origin `{}`", o.id),
        ));
    }
    origins.insert(
        o.id.clone(),
        CheckedOrigin {
            id: o.id.clone(),
            mode: o.mode,
            kind: o.kind,
            anchor: o.anchor.clone(),
            note: o.note.clone(),
            span: o.span,
        },
    );
    Ok(())
}

fn check_snapshot_dag(
    raw_snaps: &BTreeMap<String, (&SnapshotDecl, Vec<String>)>,
    files: &[SourceFile],
) -> LangResult<Vec<String>> {
    topo_sort_dag(
        raw_snaps.keys().map(String::as_str),
        |id| {
            let (decl, _) = &raw_snaps[id];
            if let Some(parent) = &decl.extends {
                if !raw_snaps.contains_key(parent) {
                    return Err(span_err(
                        files,
                        decl.span,
                        "unknown_snapshot",
                        format!("snapshot `{id}` extends unknown snapshot `{parent}`"),
                    ));
                }
                Ok(vec![parent.as_str()])
            } else {
                Ok(Vec::new())
            }
        },
        |id| {
            span_err(
                files,
                raw_snaps[id].0.span,
                "cyclic_snapshot_extends",
                format!("cyclic `extends` involving snapshot `{id}`"),
            )
        },
    )
}

pub(crate) fn require_origin<'a>(
    id: &str,
    origins: &'a BTreeMap<String, CheckedOrigin>,
    span: Span,
    files: &[SourceFile],
) -> LangResult<&'a CheckedOrigin> {
    origins.get(id).ok_or_else(|| {
        span_err(
            files,
            span,
            "unknown_origin",
            format!("unknown origin `{id}`"),
        )
    })
}

pub(super) fn check_observed_snapshot_origin(
    snap_mode: OriginMode,
    origin: &CheckedOrigin,
    span: Span,
    files: &[SourceFile],
) -> LangResult<()> {
    if snap_mode == OriginMode::Observed && origin.mode != OriginMode::Observed {
        return Err(span_err(
            files,
            span,
            "observed_snapshot_mode_violation",
            format!(
                "`observed` snapshot cannot contain definite fact from `{}` origin `{}`",
                origin.mode.as_str(),
                origin.id
            ),
        ));
    }
    Ok(())
}

#[derive(Clone, Copy)]
pub(super) struct SnapshotSchemaEnv<'a> {
    pub(super) using_schemas: &'a [String],
    pub(super) origins: &'a BTreeMap<String, CheckedOrigin>,
    pub(super) catalog: &'a CheckedSchemaCatalog,
    pub(super) files: &'a [SourceFile],
}

pub(crate) fn compute_default_snapshot(
    snapshots: &BTreeMap<String, MaterializedSnapshot>,
    raw_snaps: &BTreeMap<String, (&SnapshotDecl, Vec<String>)>,
    ws_default: Option<&str>,
    files: &[SourceFile],
) -> LangResult<DefaultSnapshotResolution> {
    if let Some(def) = ws_default {
        if !snapshots.contains_key(def) {
            let mut err = LangError::invalid(
                "unknown_default_snapshot",
                format!("workspace `default_snapshot {def}` does not exist in archmaps"),
            );
            if let Some(ws_f) = files.iter().find(|f| f.path.ends_with(".workspace")) {
                let offset = ws_f.text.find("default_snapshot").unwrap_or(0);
                let lc = ws_f.line_col(offset);
                err = err.with_location(ws_f.path.clone(), lc.line, lc.col);
            }
            return Err(err);
        }
        return Ok(DefaultSnapshotResolution::Unique(def.to_owned()));
    }
    if snapshots.is_empty() {
        return Ok(DefaultSnapshotResolution::None);
    }
    let mut has_children = HashSet::new();
    for (decl, _) in raw_snaps.values() {
        if let Some(p) = &decl.extends {
            has_children.insert(p.clone());
        }
    }
    let maximals: Vec<String> = snapshots
        .keys()
        .filter(|id| !has_children.contains(*id))
        .cloned()
        .collect();
    if maximals.len() == 1 {
        Ok(DefaultSnapshotResolution::Unique(
            maximals.into_iter().next().unwrap(),
        ))
    } else if maximals.is_empty() {
        Ok(DefaultSnapshotResolution::None)
    } else {
        Ok(DefaultSnapshotResolution::Ambiguous(maximals))
    }
}
