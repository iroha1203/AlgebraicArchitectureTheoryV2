//! `EvidenceDoc` 補完・`archsig explain` 用の依存観測事実（欠測・切り捨て明示付き）抽出とバックエンド理由記述。

use crate::classify::collect_typed_expr_refs;
use crate::codes::{BackendKind, FindingKind, ProofScopeKind, Severity, SourceFreshness, Verdict};
use crate::envelope::{CandidateEntry, EvidenceDoc, Finding, MissingSlot, ResponseEnvelope};
use crate::error::{IrError, IrResult};
use crate::finding_codes::{DomainFindingCode, FindingCode};
use crate::ir_digest::format_ir_value_canonical;
use crate::json_wire::{WireJson, WireJsonExt, WireJsonObject};
use crate::model::{FieldState, UnifiedIr};
use crate::provenance::{ProvenanceRef, SourceLocation};
use crate::store::StoredHandle;
use crate::typed::{IrChangeClause, OriginKind, OriginMode, TypedExpr};
use archsig_lang::ast::law::InvariantRole;
use std::collections::{BTreeMap, BTreeSet};

pub const MAX_EVIDENCE_FACTS: usize = 256;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ObservedFactState {
    Observed { value: String },
    Missing { field_type: String },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ObservedFactProvenance {
    pub origin_id: String,
    pub origin_mode: OriginMode,
    pub origin_kind: OriginKind,
    pub path: Option<String>,
    pub line_start: Option<usize>,
    pub line_end: Option<usize>,
}

/// 型付きの観測・欠測事実エントリ（`EvidenceDoc.inputs.observed_facts[]` と `explain` 共通表現）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ObservedFactEntry {
    pub snapshot: String,
    pub subject: String,
    pub field: String,
    pub state: ObservedFactState,
    pub provenance: Option<ObservedFactProvenance>,
}

impl ObservedFactEntry {
    pub fn is_missing(&self) -> bool {
        matches!(self.state, ObservedFactState::Missing { .. })
    }

    pub fn from_ir_slot(
        snap_id: &str,
        subj_id: &str,
        field_name: &str,
        state: &FieldState,
        subj_prov: &ProvenanceRef,
    ) -> Self {
        let (fact_state, prov) = match state {
            FieldState::Known {
                value, provenance, ..
            } => (
                ObservedFactState::Observed {
                    value: format_ir_value_canonical(&value.resolve_self_snap(snap_id)),
                },
                provenance,
            ),
            FieldState::Missing { ty } => (
                ObservedFactState::Missing {
                    field_type: archsig_lang::digest::format_resolved_type(ty),
                },
                subj_prov,
            ),
        };
        Self {
            snapshot: snap_id.to_owned(),
            subject: subj_id.to_owned(),
            field: field_name.to_owned(),
            state: fact_state,
            provenance: Some(ObservedFactProvenance {
                origin_id: prov.origin_id.clone(),
                origin_mode: prov.origin_mode,
                origin_kind: prov.origin_kind,
                path: prov.anchor_path.clone(),
                line_start: prov.line_start,
                line_end: prov.line_end,
            }),
        }
    }

    pub fn to_wire_json(&self) -> WireJson {
        let mut map = WireJsonObject::new();
        map.insert("snapshot".to_owned(), WireJson::Str(self.snapshot.clone()));
        map.insert("subject".to_owned(), WireJson::Str(self.subject.clone()));
        map.insert("field".to_owned(), WireJson::Str(self.field.clone()));
        match &self.state {
            ObservedFactState::Observed { value } => {
                map.insert("state".to_owned(), WireJson::Str("observed".to_owned()));
                map.insert("value".to_owned(), WireJson::Str(value.clone()));
            }
            ObservedFactState::Missing { field_type } => {
                map.insert("state".to_owned(), WireJson::Str("missing".to_owned()));
                map.insert("value".to_owned(), WireJson::Str("missing".to_owned()));
                map.insert("field_type".to_owned(), WireJson::Str(field_type.clone()));
            }
        }
        if let Some(p) = &self.provenance {
            map.insert("origin_id".to_owned(), WireJson::Str(p.origin_id.clone()));
            map.insert(
                "origin_mode".to_owned(),
                WireJson::Str(p.origin_mode.as_str().to_owned()),
            );
            map.insert(
                "origin_kind".to_owned(),
                WireJson::Str(p.origin_kind.as_str().to_owned()),
            );
            if let Some(path) = &p.path {
                map.insert("path".to_owned(), WireJson::Str(path.clone()));
            }
            if let Some(ls) = p.line_start {
                map.insert("line_start".to_owned(), WireJson::Nat(ls as u64));
            }
            if let Some(le) = p.line_end {
                map.insert("line_end".to_owned(), WireJson::Nat(le as u64));
            }
        }
        WireJson::Obj(map)
    }

    pub fn from_wire_json(val: &WireJson, idx: usize) -> IrResult<Self> {
        let obj = val.as_obj("fact").map_err(|e| {
            IrError::invalid(
                "corrupt_evidence_fact",
                format!("evidence fact[{idx}] is not a JSON object: {e}"),
            )
        })?;
        let parsed_mode = match obj.get("origin_mode") {
            Some(v) => {
                let s = v.as_str("origin_mode").map_err(|_| {
                    IrError::invalid(
                        "corrupt_evidence_origin",
                        format!("evidence fact[{idx}] has non-string `origin_mode`"),
                    )
                })?;
                Some(OriginMode::parse(s).ok_or_else(|| {
                    IrError::invalid(
                        "corrupt_evidence_origin",
                        format!("evidence fact[{idx}] has invalid `origin_mode`: `{s}`"),
                    )
                })?)
            }
            None => None,
        };
        let parsed_kind = match obj.get("origin_kind") {
            Some(v) => {
                let s = v.as_str("origin_kind").map_err(|_| {
                    IrError::invalid(
                        "corrupt_evidence_origin",
                        format!("evidence fact[{idx}] has non-string `origin_kind`"),
                    )
                })?;
                Some(OriginKind::parse(s).ok_or_else(|| {
                    IrError::invalid(
                        "corrupt_evidence_origin",
                        format!("evidence fact[{idx}] has invalid `origin_kind`: `{s}`"),
                    )
                })?)
            }
            None => None,
        };

        let snapshot = obj
            .get("snapshot")
            .and_then(|v| v.as_str("snapshot").ok())
            .unwrap_or_default()
            .to_owned();
        let subject = obj
            .get("subject")
            .and_then(|v| v.as_str("subject").ok())
            .unwrap_or_default()
            .to_owned();
        let field = obj
            .get("field")
            .and_then(|v| v.as_str("field").ok())
            .unwrap_or_default()
            .to_owned();
        let state_str = obj
            .get("state")
            .and_then(|v| v.as_str("state").ok())
            .unwrap_or("observed");
        let state = if state_str == "missing" {
            let field_type = obj
                .get("field_type")
                .and_then(|v| v.as_str("field_type").ok())
                .unwrap_or_default()
                .to_owned();
            ObservedFactState::Missing { field_type }
        } else {
            let value = obj
                .get("value")
                .and_then(|v| v.as_str("value").ok())
                .unwrap_or_default()
                .to_owned();
            ObservedFactState::Observed { value }
        };

        let path = obj
            .get("path")
            .and_then(|v| v.as_str("path").ok())
            .map(str::to_owned);
        let ls = obj.get("line_start").and_then(|v| v.as_u64("ls").ok());
        let provenance = if let (Some(p), Some(line_start_u64)) = (&path, ls) {
            let le = obj
                .get("line_end")
                .and_then(|v| v.as_u64("le").ok())
                .unwrap_or(line_start_u64);
            let origin_id = obj
                .get("origin_id")
                .and_then(|v| v.as_str("origin_id").ok())
                .unwrap_or_default()
                .to_owned();
            let origin_mode = parsed_mode.ok_or_else(|| {
                IrError::invalid(
                    "corrupt_evidence_origin",
                    format!(
                        "evidence fact[{idx}] with source anchor `{p}:{line_start_u64}` is missing `origin_mode`"
                    ),
                )
            })?;
            let origin_kind = parsed_kind.ok_or_else(|| {
                IrError::invalid(
                    "corrupt_evidence_origin",
                    format!(
                        "evidence fact[{idx}] with source anchor `{p}:{line_start_u64}` is missing `origin_kind`"
                    ),
                )
            })?;
            Some(ObservedFactProvenance {
                origin_id,
                origin_mode,
                origin_kind,
                path: Some(p.clone()),
                line_start: Some(usize::try_from(line_start_u64).unwrap_or(1)),
                line_end: Some(usize::try_from(le).unwrap_or(1)),
            })
        } else if let (Some(origin_mode), Some(origin_kind)) = (parsed_mode, parsed_kind) {
            Some(ObservedFactProvenance {
                origin_id: obj
                    .get("origin_id")
                    .and_then(|v| v.as_str("origin_id").ok())
                    .unwrap_or_default()
                    .to_owned(),
                origin_mode,
                origin_kind,
                path,
                line_start: ls.map(|n| usize::try_from(n).unwrap_or(1)),
                line_end: obj
                    .get("line_end")
                    .and_then(|v| v.as_u64("le").ok())
                    .map(|n| usize::try_from(n).unwrap_or(1)),
            })
        } else {
            None
        };

        Ok(Self {
            snapshot,
            subject,
            field,
            state,
            provenance,
        })
    }

    pub fn source_location(&self) -> Option<SourceLocation> {
        let p = self.provenance.as_ref()?;
        let path = p.path.as_ref()?;
        let line_start = p.line_start?;
        let line_end = p.line_end.unwrap_or(line_start);
        Some(SourceLocation {
            path: path.clone(),
            line_start,
            line_end,
            origin_id: p.origin_id.clone(),
            origin_mode: p.origin_mode,
            origin_kind: p.origin_kind,
        })
    }
}

/// 型付きの依存観測・欠測事実バンドル。
#[derive(Clone, Debug)]
pub struct TypedObservedFactsBundle {
    pub facts: Vec<ObservedFactEntry>,
    pub truncated: bool,
    pub total: usize,
    pub omitted: usize,
    pub missing_count: usize,
    pub scope: &'static str,
}

/// `EvidenceDoc.inputs` および `archsig explain` へ記録する観測・欠測事実バンドル。
#[derive(Clone, Debug)]
pub struct ObservedFactsBundle {
    pub facts: Vec<WireJson>,
    pub truncated: bool,
    pub total: usize,
    pub omitted: usize,
    pub missing_count: usize,
    pub scope: &'static str,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExplainSyncInfo {
    pub status: &'static str,
    pub error: Option<String>,
}

/// `archsig explain` の型付き 4 段レポート（ライブ IR 時 `WireJson` 再デコード不要）。
#[derive(Clone, Debug)]
pub struct ExplainReport {
    pub stored: StoredHandle,
    pub evidence: EvidenceDoc,
    pub selected_candidates: Vec<CandidateEntry>,
    pub sync: ExplainSyncInfo,
    pub facts: Vec<ObservedFactEntry>,
    pub total_facts: usize,
    pub truncated: bool,
    pub omitted: usize,
    pub missing_count: usize,
    pub scope: String,
    pub locations: Vec<SourceLocation>,
}

#[derive(Default)]
struct DepFilter {
    explicit_slots: BTreeSet<(String, String)>,
    type_fields: BTreeSet<(String, String)>,
    subjects: BTreeSet<String>,
}

impl DepFilter {
    fn is_scoped(&self) -> bool {
        !self.explicit_slots.is_empty() || !self.type_fields.is_empty() || !self.subjects.is_empty()
    }
}

fn collect_target_snapshots(ir: &UnifiedIr, inputs: &WireJson) -> Vec<String> {
    let mut picked = BTreeSet::new();
    if let WireJson::Obj(map) = inputs {
        for key in [
            "snapshot",
            "snapshots",
            "compare_snapshots",
            "base",
            "target",
            "candidate",
        ] {
            if let Some(v) = map.get(key) {
                match v {
                    WireJson::Str(s) if ir.object_model.snapshots.contains_key(s) => {
                        picked.insert(s.clone());
                    }
                    WireJson::Arr(items) => {
                        for item in items {
                            if let WireJson::Str(s) = item
                                && ir.object_model.snapshots.contains_key(s)
                            {
                                picked.insert(s.clone());
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    if picked.is_empty() {
        ir.object_model.snapshots.keys().cloned().collect()
    } else {
        picked.into_iter().collect()
    }
}

fn add_expr_type_fields(
    ir: &UnifiedIr,
    expr: &TypedExpr,
    out: &mut BTreeSet<(String, String)>,
    visited_views: &mut BTreeSet<String>,
) {
    let refs = collect_typed_expr_refs(expr);
    out.extend(refs.type_fields);
    for vq in refs.view_qnames {
        if visited_views.insert(vq.clone())
            && let Some(view) = ir.visibility_cover.views.get(&vq)
        {
            add_expr_type_fields(ir, &view.body, out, visited_views);
        }
    }
}

fn add_invariant_deps(
    ir: &UnifiedIr,
    inv_qname: &str,
    filter: &mut DepFilter,
    visited_views: &mut BTreeSet<String>,
) {
    if let Some(inv) = ir.constraint_system.invariants.get(inv_qname) {
        filter
            .type_fields
            .extend(inv.support_fields.iter().cloned());
        if let Some(w) = &inv.when_expr {
            add_expr_type_fields(ir, w, &mut filter.type_fields, visited_views);
        }
        add_expr_type_fields(ir, &inv.body, &mut filter.type_fields, visited_views);
    }
}

fn parse_slot_pair(raw: &str) -> Option<(String, String)> {
    let lhs = raw.split('=').next().unwrap_or(raw).trim();
    let without_snap = if let Some(rest) = lhs.strip_prefix('@') {
        rest.split_once('/').map(|(_, r)| r).unwrap_or(lhs)
    } else {
        lhs
    };
    let (subj, field) = without_snap.split_once('.')?;
    if subj.is_empty() || field.is_empty() {
        return None;
    }
    Some((subj.trim().to_owned(), field.trim().to_owned()))
}

fn build_dependency_filter(
    ir: &UnifiedIr,
    inputs: &WireJson,
    envelope: Option<&ResponseEnvelope>,
) -> DepFilter {
    let mut filter = DepFilter::default();
    let mut visited_views = BTreeSet::new();

    if let WireJson::Obj(map) = inputs {
        if let Some(WireJson::Str(subj)) = map.get("subject") {
            filter.subjects.insert(subj.clone());
        }
        if let Some(WireJson::Arr(wn)) = map.get("why_not") {
            for item in wn {
                if let WireJson::Str(s) = item
                    && let Some(pair) = parse_slot_pair(s)
                {
                    filter.explicit_slots.insert(pair);
                }
            }
        }
        if let Some(WireJson::Str(ch_qname)) = map.get("change")
            && let Some(ch) = ir.change_model.changes.get(ch_qname)
        {
            filter.type_fields.extend(ch.fixed_fields.iter().cloned());
            filter.type_fields.extend(ch.target_fields.iter().cloned());
            filter
                .type_fields
                .extend(ch.observe_cost_fields.iter().cloned());
            for vq in &ch.referenced_views {
                if visited_views.insert(vq.clone())
                    && let Some(view) = ir.visibility_cover.views.get(vq)
                {
                    add_expr_type_fields(
                        ir,
                        &view.body,
                        &mut filter.type_fields,
                        &mut visited_views,
                    );
                }
            }
            if let Some(w) = &ch.when_expr {
                add_expr_type_fields(ir, w, &mut filter.type_fields, &mut visited_views);
            }
            for e in &ch.goal_exprs {
                add_expr_type_fields(ir, e, &mut filter.type_fields, &mut visited_views);
            }
            for e in &ch.invertible_exprs {
                add_expr_type_fields(ir, e, &mut filter.type_fields, &mut visited_views);
            }
            for cl in &ch.clauses {
                if let IrChangeClause::Allow { value, .. } = cl {
                    add_expr_type_fields(ir, value, &mut filter.type_fields, &mut visited_views);
                }
            }
            for (qname, inv) in &ir.constraint_system.invariants {
                if inv.role == InvariantRole::Required {
                    add_invariant_deps(ir, qname, &mut filter, &mut visited_views);
                }
            }
        }
        for key in ["target", "targets"] {
            if let Some(v) = map.get(key) {
                match v {
                    WireJson::Str(t) => {
                        add_invariant_deps(ir, t, &mut filter, &mut visited_views);
                    }
                    WireJson::Arr(items) => {
                        for item in items {
                            if let WireJson::Str(t) = item {
                                add_invariant_deps(ir, t, &mut filter, &mut visited_views);
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    if let Some(env) = envelope {
        for m in &env.missing_slots {
            filter
                .explicit_slots
                .insert((m.subject.clone(), m.field.clone()));
        }
        for f in &env.findings {
            if let WireJson::Obj(d) = &f.detail {
                if let Some(WireJson::Str(inv_q)) = d.get("invariant") {
                    add_invariant_deps(ir, inv_q, &mut filter, &mut visited_views);
                }
                if let (Some(WireJson::Str(s)), Some(WireJson::Str(fld))) =
                    (d.get("subject"), d.get("field"))
                {
                    filter.explicit_slots.insert((s.clone(), fld.clone()));
                }
                if let Some(WireJson::Obj(bindings)) = d.get("bindings") {
                    for v in bindings.values() {
                        if let WireJson::Str(s) = v {
                            filter.subjects.insert(s.clone());
                        }
                    }
                }
                for key in ["missing_slots", "pinned_unspecified_slots"] {
                    if let Some(WireJson::Arr(arr)) = d.get(key) {
                        for item in arr {
                            if let WireJson::Str(s) = item
                                && let Some(pair) = parse_slot_pair(s)
                            {
                                filter.explicit_slots.insert(pair);
                            }
                        }
                    }
                }
            }
        }
        for cand in &env.candidates {
            if let WireJson::Obj(p) = &cand.payload {
                if let Some(WireJson::Arr(assigns)) = p.get("assignments") {
                    for a in assigns {
                        if let WireJson::Obj(ao) = a
                            && let (Some(WireJson::Str(s)), Some(WireJson::Str(fld))) =
                                (ao.get("subject"), ao.get("field"))
                        {
                            filter.explicit_slots.insert((s.clone(), fld.clone()));
                        }
                    }
                }
                if let Some(WireJson::Arr(scope)) = p.get("scope") {
                    for item in scope {
                        if let WireJson::Str(s) = item
                            && let Some(pair) = parse_slot_pair(s)
                        {
                            filter.explicit_slots.insert(pair);
                        }
                    }
                }
            }
        }
        if env.command == "verify" && filter.type_fields.is_empty() {
            for (qname, inv) in &ir.constraint_system.invariants {
                if inv.role == InvariantRole::Required {
                    add_invariant_deps(ir, qname, &mut filter, &mut visited_views);
                }
            }
        }
    }

    filter
}

/// 計算の依存スロット（既知値・欠測値の両方）を型付きエントリとして優先抽出する。
pub fn collect_typed_observed_facts(
    ir: &UnifiedIr,
    inputs: &WireJson,
    envelope: Option<&ResponseEnvelope>,
) -> TypedObservedFactsBundle {
    let snapshots = collect_target_snapshots(ir, inputs);
    let filter = build_dependency_filter(ir, inputs, envelope);
    let is_scoped = filter.is_scoped();

    let mut priority_entries: Vec<(u8, ObservedFactEntry)> = Vec::new();
    for snap_id in &snapshots {
        let Some(snap) = ir.object_model.snapshots.get(snap_id) else {
            continue;
        };
        for (subj_id, subj) in &snap.subjects {
            for (field_name, state) in &subj.fields {
                let slot_key = (subj_id.clone(), field_name.clone());
                let is_explicit = filter.explicit_slots.contains(&slot_key);
                let is_type_field = filter
                    .type_fields
                    .contains(&(subj.type_qname.clone(), field_name.clone()));
                let is_subject_match =
                    filter.type_fields.is_empty() && filter.subjects.contains(subj_id);
                if is_scoped && !is_explicit && !is_type_field && !is_subject_match {
                    continue;
                }
                let entry = ObservedFactEntry::from_ir_slot(
                    snap_id,
                    subj_id,
                    field_name,
                    state,
                    &subj.provenance,
                );
                let tier = match (is_explicit, entry.is_missing()) {
                    (true, true) => 0,
                    (true, false) => 1,
                    (false, true) => 2,
                    (false, false) => 3,
                };
                priority_entries.push((tier, entry));
            }
        }
    }

    priority_entries.sort_by_key(|(tier, _)| *tier);
    let total = priority_entries.len();
    let missing_count = priority_entries
        .iter()
        .filter(|(_, e)| e.is_missing())
        .count();
    let facts: Vec<ObservedFactEntry> = priority_entries
        .into_iter()
        .take(MAX_EVIDENCE_FACTS)
        .map(|(_, e)| e)
        .collect();
    let truncated = total > facts.len();
    let omitted = total.saturating_sub(facts.len());

    TypedObservedFactsBundle {
        facts,
        truncated,
        total,
        omitted,
        missing_count,
        scope: if is_scoped {
            "dependency_scoped"
        } else {
            "snapshot_wide"
        },
    }
}

/// 計算の依存スロット（既知値・欠測値の両方）を優先抽出し、上限・切り捨て情報つきで `WireJson` として返す。
pub fn collect_observed_facts_for_context(
    ir: &UnifiedIr,
    inputs: &WireJson,
    envelope: Option<&ResponseEnvelope>,
) -> ObservedFactsBundle {
    let typed = collect_typed_observed_facts(ir, inputs, envelope);
    ObservedFactsBundle {
        facts: typed
            .facts
            .iter()
            .map(ObservedFactEntry::to_wire_json)
            .collect(),
        truncated: typed.truncated,
        total: typed.total,
        omitted: typed.omitted,
        missing_count: typed.missing_count,
        scope: typed.scope,
    }
}

/// 後方互換ラッパ（`ResponseEnvelope` なしでの収集）。
pub fn collect_observed_facts_for_inputs(
    ir: &UnifiedIr,
    inputs: &WireJson,
) -> (Vec<WireJson>, bool, usize) {
    let b = collect_observed_facts_for_context(ir, inputs, None);
    (b.facts, b.truncated, b.total)
}

/// `EvidenceDoc.inputs` に `observed_facts` および切り捨て・欠測メタ情報を補完する。
pub fn inject_observed_facts_into_inputs(ir: &UnifiedIr, inputs_doc: WireJson) -> WireJson {
    inject_observed_facts_for_envelope(ir, inputs_doc, None)
}

/// `ResponseEnvelope` の依存情報を用いて `EvidenceDoc.inputs` に観測・欠測事実を補完する。
pub fn inject_observed_facts_for_envelope(
    ir: &UnifiedIr,
    mut inputs_doc: WireJson,
    envelope: Option<&ResponseEnvelope>,
) -> WireJson {
    let bundle = {
        let WireJson::Obj(ref map) = inputs_doc else {
            return inputs_doc;
        };
        if map.contains_key("observed_facts") {
            return inputs_doc;
        }
        collect_observed_facts_for_context(ir, &inputs_doc, envelope)
    };
    if let WireJson::Obj(ref mut map) = inputs_doc {
        map.insert("observed_facts".to_owned(), WireJson::Arr(bundle.facts));
        map.insert(
            "observed_facts_total".to_owned(),
            WireJson::Nat(bundle.total as u64),
        );
        map.insert(
            "observed_facts_truncated".to_owned(),
            WireJson::Bool(bundle.truncated),
        );
        map.insert(
            "observed_facts_omitted".to_owned(),
            WireJson::Nat(bundle.omitted as u64),
        );
        map.insert(
            "observed_facts_missing_count".to_owned(),
            WireJson::Nat(bundle.missing_count as u64),
        );
        map.insert(
            "observed_facts_scope".to_owned(),
            WireJson::Str(bundle.scope.to_owned()),
        );
    }
    inputs_doc
}

/// 全 38 種 `BackendKind` に対する選択理由の説明文を返す。
pub fn backend_reason(backend: BackendKind) -> &'static str {
    match backend {
        BackendKind::BasicEval => {
            "directly evaluate invariants and views over known snapshot values"
        }
        BackendKind::Partial => {
            "evaluate partial observations via three-valued logic, supervaluation, and MUS extraction"
        }
        BackendKind::SafeScheme => {
            "check scheme-wide safety over all operation words (affine stabilization and counterexample search)"
        }
        BackendKind::OpenRepair => {
            "check closed-scope repairability and non-leakage across a fixed public boundary"
        }
        BackendKind::FiniteRepair => {
            "enumerate finite repair assignments and select minimum-cost candidates"
        }
        BackendKind::Snf => {
            "solve integer/rational linear constraint systems exactly via Smith Normal Form (SNF)"
        }
        BackendKind::RationalHalfspace => {
            "solve rational linear equalities and half-space inequalities with Fourier-Motzkin / Farkas witnesses"
        }
        BackendKind::ShigureSolve => {
            "run exact algebraic repair search via polynomial ideals (Groebner / Rabinowitsch)"
        }
        BackendKind::Preservation => {
            "verify preservation of design invariants and conservation laws in the algebraic kernel"
        }
        BackendKind::Interaction => {
            "extract minimal unsatisfiable subsets (MUS) and coordinate-face supports from conflicting constraints"
        }
        BackendKind::IntegerObstruction => {
            "prove integer unsolvability via prime-power residue obstructions and period bounds"
        }
        BackendKind::Lift => {
            "compute square-zero extension and syzygy lift obstructions to diagnose higher-order linearization failures"
        }
        BackendKind::Artin => {
            "detect the minimal Artin order at which nonlinear obstructions appear"
        }
        BackendKind::RepairObs => {
            "compute multi-objective Pareto frontier over observation cost and repair scope"
        }
        BackendKind::MultiLift => {
            "analyze first-order lift obstructions and tangent deficits for future-requirement parameters"
        }
        BackendKind::Assemble => {
            "join multi-team snapshots on shared keys and verify operation naturality and global laws"
        }
        BackendKind::AssembleMap => {
            "compose ArchMap snapshots consistently along inter-team correspondences"
        }
        BackendKind::Localize => {
            "isolate local impact cones and overlap regions of parallel PR changes"
        }
        BackendKind::Diagnose => {
            "diagnose conflicts and inconsistencies when merging multiple change proposals"
        }
        BackendKind::Diagram => {
            "verify diagram commutativity and multi-step composition preservation symbolically"
        }
        BackendKind::Visibility => {
            "compute local visibility, false-agreement counterexamples, and minimal additional exposures across a public boundary"
        }
        BackendKind::Path => {
            "verify transition validity and executable paths along staged migrations"
        }
        BackendKind::Transfer => {
            "verify state transport and invariant preservation across phase/representation changes"
        }
        BackendKind::MigrationPlan => {
            "search and verify staged migration plans (bounded step width and minimal bridges)"
        }
        BackendKind::TreeGroupoid => {
            "verify staged migration consistency over tree-groupoid structures"
        }
        BackendKind::Diagnostics => {
            "compare coarse vs fine reading resolutions or analyze multi-stage diagnostic strata"
        }
        BackendKind::Atlas => "analyze parameter-space atlas coverings and local chart existence",
        BackendKind::Multisource => {
            "triage competing candidate facts, provenance supports, and MUS across multiple sources"
        }
        BackendKind::Occurrence => {
            "verify alias candidates and contextual equivalence via separating contexts"
        }
        BackendKind::Needed => {
            "identify minimal missing observation slots needed to decide an undetermined handle"
        }
        BackendKind::Observe => {
            "evaluate missing-slot completions and discriminatory power under an observation plan"
        }
        BackendKind::Robustness => {
            "verify robustness across interpretation branches (universal, designated, and ring-transfer checks)"
        }
        BackendKind::Chevalley => {
            "compute exact constructible-set images and Chevalley projections over interpretation branches"
        }
        BackendKind::Observations => {
            "select optimal observations and adaptive decision trees to separate interpretation branches"
        }
        BackendKind::HankelRealization => {
            "reconstruct minimal linear realizations and separating words from I/O traces via Hankel matrices"
        }
        BackendKind::CheckFibers => {
            "check observation-fiber separation and hidden differences across a public boundary"
        }
        BackendKind::Revision => {
            "analyze snapshot diffs, invalidation cones, SNF reuse, and regressions"
        }
        BackendKind::TlaBridge => {
            "export bounded TLA+ specifications or ingest TLC execution logs deterministically"
        }
    }
}

/// `certificates` マップの各エントリを 1 行要約文字列マップへ変換する。
pub fn summarize_certificates(certs: &BTreeMap<String, WireJson>) -> WireJson {
    let mut out = WireJsonObject::new();
    for (name, val) in certs {
        out.insert(name.clone(), WireJson::Str(summarize_cert_value(val, 0)));
    }
    WireJson::Obj(out)
}

fn summarize_cert_value(val: &WireJson, depth: usize) -> String {
    const MAX_DEPTH: usize = 2;
    const MAX_INLINE_LEN: usize = 240;
    match val {
        WireJson::Null => "null".to_owned(),
        WireJson::Bool(b) => b.to_string(),
        WireJson::Nat(n) => n.to_string(),
        WireJson::Int(n) => n.to_string(),
        WireJson::Str(s) => {
            if s.len() <= 80 {
                s.clone()
            } else {
                let prefix: String = s.chars().take(77).collect();
                format!("{prefix}...")
            }
        }
        WireJson::Arr(items) => {
            if items.is_empty() {
                return "[]".to_owned();
            }
            if depth < MAX_DEPTH && items.len() <= 8 {
                let parts: Vec<String> = items
                    .iter()
                    .map(|it| summarize_cert_value(it, depth + 1))
                    .collect();
                let joined = format!("[{}]", parts.join(", "));
                if joined.len() <= MAX_INLINE_LEN {
                    return joined;
                }
            }
            if depth < MAX_DEPTH {
                let preview: Vec<String> = items
                    .iter()
                    .take(3)
                    .map(|it| summarize_cert_value(it, depth + 1))
                    .collect();
                let joined = format!(
                    "[{}, ... (+{} more)]",
                    preview.join(", "),
                    items.len().saturating_sub(3)
                );
                if joined.len() <= MAX_INLINE_LEN {
                    return joined;
                }
            }
            format!("array(len={})", items.len())
        }
        WireJson::Obj(o) => {
            if o.is_empty() {
                return "{}".to_owned();
            }
            if depth < MAX_DEPTH && o.len() <= 8 {
                let parts: Vec<String> = o
                    .iter()
                    .map(|(k, v)| format!("{k}={}", summarize_cert_value(v, depth + 1)))
                    .collect();
                let joined = format!("{{{}}}", parts.join(", "));
                if joined.len() <= MAX_INLINE_LEN {
                    return joined;
                }
            }
            let preview: Vec<String> = o
                .iter()
                .take(4)
                .map(|(k, v)| format!("{k}={}", summarize_cert_value(v, depth + 2)))
                .collect();
            let suffix = if o.len() > 4 {
                format!(", ... (+{} more)", o.len() - 4)
            } else {
                String::new()
            };
            format!("{{{}{suffix}}}", preview.join(", "))
        }
    }
}

/// 型付き `ExplainReport` を構築する（ライブ IR 一致時は型付きエントリを直接使用し、`WireJson` 再デコードを行わない）。
pub fn build_explain_report(
    stored: StoredHandle,
    evidence: EvidenceDoc,
    candidate_index: Option<usize>,
    sync: ExplainSyncInfo,
    live_ir: Option<&UnifiedIr>,
) -> IrResult<ExplainReport> {
    let selected_candidates = if let Some(idx) = candidate_index {
        let Some(c) = stored.envelope.candidates.iter().find(|c| c.index == idx) else {
            return Err(IrError::invalid(
                "out_of_range_candidate",
                format!(
                    "candidate #{idx} not present in `{}` ({} candidates)",
                    stored.handle,
                    stored.envelope.candidates.len()
                ),
            ));
        };
        vec![c.clone()]
    } else {
        stored.envelope.candidates.clone()
    };

    let live_bundle = live_ir
        .map(|ir| collect_typed_observed_facts(ir, &evidence.inputs, Some(&stored.envelope)));
    let stored_view = extract_stored_typed_facts(&evidence.inputs)?;

    let (
        mut facts,
        mut total_facts,
        mut truncated,
        mut omitted,
        mut missing_count,
        scope,
        missing_already_accounted,
    ) = match stored_view {
        Some(sv) if !sv.facts.is_empty() || live_bundle.is_none() => (
            sv.facts,
            sv.total,
            sv.truncated,
            sv.omitted,
            sv.missing_count,
            sv.scope,
            sv.missing_already_accounted,
        ),
        _ => match live_bundle {
            Some(b) => (
                b.facts,
                b.total,
                b.truncated,
                b.omitted,
                b.missing_count,
                b.scope.to_owned(),
                true,
            ),
            None => (
                Vec::new(),
                0,
                false,
                0,
                0,
                "snapshot_wide".to_owned(),
                false,
            ),
        },
    };

    if !missing_already_accounted || !truncated {
        merge_missing_slots_into_facts(
            &mut facts,
            &mut total_facts,
            &mut truncated,
            &mut omitted,
            &mut missing_count,
            &stored.envelope.missing_slots,
        );
    }

    let mut seen_locs = BTreeSet::new();
    let mut locations = Vec::new();
    for loc in facts.iter().filter_map(ObservedFactEntry::source_location) {
        let key = (
            loc.path.clone(),
            loc.line_start,
            loc.line_end,
            loc.origin_id.clone(),
        );
        if seen_locs.insert(key) {
            locations.push(loc);
        }
    }
    if locations.is_empty() {
        locations = collect_envelope_locations(&stored.envelope);
    }

    Ok(ExplainReport {
        stored,
        evidence,
        selected_candidates,
        sync,
        facts,
        total_facts,
        truncated,
        omitted,
        missing_count,
        scope,
        locations,
    })
}

impl ExplainReport {
    /// 4 段説明の `ResponseEnvelope` と元の `EvidenceDoc` を返す。
    pub fn into_envelope(self) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
        let stored = self.stored;
        let ev = self.evidence;
        let ps = stored.envelope.proof_scope.as_ref();
        let scope_kind = ps.map_or(ProofScopeKind::ExactAlgebraicModel, |p| p.scope_kind);
        let freshness = ps.map_or(SourceFreshness::Unchecked, |p| p.source_freshness);
        let applicability_satisfied = ps.is_some_and(|p| p.applicability_satisfied);
        let bounded = ps.is_some_and(|p| p.bounded);
        let vacuously_empty = ps.is_some_and(|p| p.vacuously_true_empty_fiber);
        let reeval_verified = ps.is_some_and(|p| p.reevaluation_verified);
        let caveat = ps.map_or_else(String::new, |p| p.caveat.clone());
        let backends = ps.map_or_else(Vec::new, |p| p.backends_used.clone());

        let checks_wire: Vec<WireJson> = ev
            .applicability_checks
            .iter()
            .map(|c| c.to_wire_json())
            .collect();
        let backends_used_wire: Vec<WireJson> = backends
            .iter()
            .map(|b| WireJson::Str(b.as_str().to_owned()))
            .collect();
        let backend_reasons_wire: Vec<WireJson> = backends
            .iter()
            .map(|b| {
                WireJson::obj([
                    ("backend", WireJson::Str(b.as_str().to_owned())),
                    ("reason", WireJson::Str(backend_reason(*b).to_owned())),
                ])
            })
            .collect();
        let cert_keys: Vec<WireJson> = ev
            .certificates
            .keys()
            .map(|k| WireJson::Str(k.clone()))
            .collect();
        let cert_summaries = summarize_certificates(&ev.certificates);

        let fact_count = self.facts.len();
        let facts_wire: Vec<WireJson> = self
            .facts
            .iter()
            .map(ObservedFactEntry::to_wire_json)
            .collect();
        let trunc_suffix = if self.truncated {
            format!(
                ", truncated={fact_count}/{}, omitted={}",
                self.total_facts, self.omitted
            )
        } else {
            String::new()
        };

        let mut facts_detail = WireJsonObject::new();
        facts_detail.insert("handle".to_owned(), WireJson::Str(stored.handle.clone()));
        facts_detail.insert("command".to_owned(), WireJson::Str(stored.command.clone()));
        facts_detail.insert(
            "stored_verdict".to_owned(),
            WireJson::Str(stored.envelope.verdict.as_str().to_owned()),
        );
        facts_detail.insert(
            "ir_digest".to_owned(),
            WireJson::Str(stored.ir_digest.clone()),
        );
        facts_detail.insert(
            "ir_sync".to_owned(),
            WireJson::Str(self.sync.status.to_owned()),
        );
        if let Some(err_msg) = &self.sync.error {
            facts_detail.insert("ir_sync_error".to_owned(), WireJson::Str(err_msg.clone()));
        }
        facts_detail.insert("fact_count".to_owned(), WireJson::Nat(fact_count as u64));
        facts_detail.insert(
            "total_fact_count".to_owned(),
            WireJson::Nat(self.total_facts as u64),
        );
        facts_detail.insert("truncated".to_owned(), WireJson::Bool(self.truncated));
        facts_detail.insert(
            "omitted_count".to_owned(),
            WireJson::Nat(self.omitted as u64),
        );
        facts_detail.insert(
            "missing_fact_count".to_owned(),
            WireJson::Nat(self.missing_count as u64),
        );
        facts_detail.insert("facts_scope".to_owned(), WireJson::Str(self.scope.clone()));
        facts_detail.insert("facts".to_owned(), WireJson::Arr(facts_wire));

        let findings = vec![
            Finding {
                id: "explain.1.observed_facts".to_owned(),
                kind: FindingKind::CandidateSolution,
                severity: Severity::Info,
                code: FindingCode::Domain(DomainFindingCode::ExplainObservedFacts),
                title: format!(
                    "observed and missing facts: {} item(s) (missing={}, scope={}, ir_sync={}, sources={}{trunc_suffix})",
                    fact_count,
                    self.missing_count,
                    self.scope,
                    self.sync.status,
                    self.locations.len()
                ),
                detail: WireJson::Obj(facts_detail),
                locations: self.locations,
            },
            Finding {
                id: "explain.2.applicability".to_owned(),
                kind: FindingKind::CandidateSolution,
                severity: Severity::Info,
                code: FindingCode::Domain(DomainFindingCode::ExplainApplicability),
                title: format!(
                    "applicability checks: satisfied={applicability_satisfied}, checks={}, scope={}, freshness={}",
                    checks_wire.len(),
                    scope_kind.as_str(),
                    freshness.as_str()
                ),
                detail: WireJson::obj([
                    (
                        "applicability_satisfied",
                        WireJson::Bool(applicability_satisfied),
                    ),
                    ("scope_kind", WireJson::Str(scope_kind.as_str().to_owned())),
                    (
                        "source_freshness",
                        WireJson::Str(freshness.as_str().to_owned()),
                    ),
                    ("bounded", WireJson::Bool(bounded)),
                    (
                        "vacuously_true_empty_fiber",
                        WireJson::Bool(vacuously_empty),
                    ),
                    ("checks", WireJson::Arr(checks_wire)),
                ]),
                locations: Vec::new(),
            },
            Finding {
                id: "explain.3.backend_evidence".to_owned(),
                kind: FindingKind::CandidateSolution,
                severity: Severity::Info,
                code: FindingCode::Domain(DomainFindingCode::ExplainBackendAndEvidence),
                title: format!(
                    "backends used: {} / certificates: {}",
                    backends.len(),
                    ev.certificates.len()
                ),
                detail: WireJson::obj([
                    ("backends_used", WireJson::Arr(backends_used_wire)),
                    ("backend_reasons", WireJson::Arr(backend_reasons_wire)),
                    ("certificate_keys", WireJson::Arr(cert_keys)),
                    ("certificate_summaries", cert_summaries),
                    ("caveat", WireJson::Str(caveat)),
                ]),
                locations: Vec::new(),
            },
            Finding {
                id: "explain.4.reevaluation".to_owned(),
                kind: FindingKind::CandidateSolution,
                severity: Severity::Info,
                code: FindingCode::Domain(DomainFindingCode::ExplainReevaluation),
                title: format!(
                    "re-evaluation check: verified={reeval_verified}, verdict={}, candidates={}",
                    stored.envelope.verdict.as_str(),
                    self.selected_candidates.len()
                ),
                detail: WireJson::obj([
                    ("reevaluation_verified", WireJson::Bool(reeval_verified)),
                    ("reevaluation", ev.reevaluation.clone()),
                    (
                        "stored_verdict",
                        WireJson::Str(stored.envelope.verdict.as_str().to_owned()),
                    ),
                    (
                        "candidate_count",
                        WireJson::Nat(self.selected_candidates.len() as u64),
                    ),
                    (
                        "total_candidate_count",
                        WireJson::Nat(stored.envelope.candidates.len() as u64),
                    ),
                    (
                        "findings_count",
                        WireJson::Nat(stored.envelope.findings.len() as u64),
                    ),
                    (
                        "missing_slots_count",
                        WireJson::Nat(stored.envelope.missing_slots.len() as u64),
                    ),
                ]),
                locations: Vec::new(),
            },
        ];

        let mut next_actions = Vec::new();
        if self.sync.status == "drifted" {
            let rerun_cmd = build_drifted_rerun_command(&stored.command, &ev.inputs);
            next_actions.push(crate::NextAction::RunCommand {
                command: rerun_cmd.clone(),
                reason: format!(
                    "workspace IR has drifted since handle `{}` was recorded (stored ir_digest={}); re-run `{rerun_cmd}` on the current workspace",
                    stored.handle, stored.ir_digest
                ),
            });
            next_actions.push(crate::NextAction::RunCommand {
                command: "archsig lock --check".to_owned(),
                reason: "verify source anchor freshness after workspace changes".to_owned(),
            });
        } else if matches!(self.sync.status, "load_error" | "lower_error") {
            next_actions.push(crate::NextAction::RunCommand {
                command: "archsig status".to_owned(),
                reason: format!(
                    "workspace sync failed ({}) while explaining `{}`; resolve workspace errors before re-running `archsig {}`",
                    self.sync.status, stored.handle, stored.command
                ),
            });
        }
        next_actions.extend(stored.envelope.next_actions.clone());

        let summary = format!(
            "explained `{}` ({}, verdict={}, ir_sync={}, verified={reeval_verified}): {}",
            stored.handle,
            stored.command,
            stored.envelope.verdict.as_str(),
            self.sync.status,
            stored.envelope.summary
        );

        let mut env = ResponseEnvelope::noncompute(
            "explain",
            Verdict::Established,
            summary,
            findings,
            stored.envelope.missing_slots.clone(),
            next_actions,
        );
        env.handle = stored.envelope.handle.clone().or(Some(stored.handle));
        env.evidence_ref = stored.envelope.evidence_ref.clone();
        env.proof_scope = stored.envelope.proof_scope.clone();
        env.candidates = self.selected_candidates;
        env.validate(false)?;
        Ok((env, ev))
    }
}

fn build_drifted_rerun_command(command: &str, inputs: &WireJson) -> String {
    let map = match inputs {
        WireJson::Obj(m) => Some(m),
        _ => None,
    };
    let get_str = |k: &str| -> Option<&str> {
        map.and_then(|m| m.get(k)).and_then(|v| match v {
            WireJson::Str(s) if !s.is_empty() => Some(s.as_str()),
            _ => None,
        })
    };
    let get_bool =
        |key: &str| -> bool { map.and_then(|m| m.get(key)) == Some(&WireJson::Bool(true)) };
    let mut parts = vec!["archsig".to_owned(), command.to_owned()];
    match command {
        "verify" => {
            if let Some(v) = get_str("view") {
                parts.push("--eval".to_owned());
                parts.push(v.to_owned());
            }
            if let Some(s) = get_str("snapshot") {
                parts.push("--snapshot".to_owned());
                parts.push(s.to_owned());
            }
            if get_bool("include_optional") {
                parts.push("--include-optional".to_owned());
            }
        }
        "solve" => {
            parts.push("--change".to_owned());
            parts.push(get_str("change").unwrap_or("<ChangeDecl>").to_owned());
            if let Some(s) = get_str("snapshot") {
                parts.push("--snapshot".to_owned());
                parts.push(s.to_owned());
            }
            if get_bool("each_violating") {
                parts.push("--each-violating".to_owned());
            }
        }
        "diff" => {
            if get_str("mode") == Some("impact") {
                parts.push("--impact".to_owned());
            } else if let (Some(b), Some(t)) =
                (get_str("base_snapshot"), get_str("target_snapshot"))
            {
                parts.push(b.to_owned());
                parts.push(t.to_owned());
            } else {
                parts.push("--impact".to_owned());
            }
        }
        "compose" => {
            match get_str("mode") {
                Some("assemble") => parts.push("--assemble".to_owned()),
                Some("merge" | "merge_nonabelian_overlap") => parts.push("--merge".to_owned()),
                Some("visibility") => parts.push("--visibility".to_owned()),
                Some("internal_replace") => parts.push("--internal-replace".to_owned()),
                Some("migrate") => {
                    parts.push("--migrate".to_owned());
                    parts.push(get_str("migration").unwrap_or("<MigrationDecl>").to_owned());
                }
                Some("compare_reading") => parts.push("--compare-reading".to_owned()),
                _ => parts.push("--help".to_owned()),
            }
            if let Some(s) = get_str("snapshot") {
                parts.push("--snapshot".to_owned());
                parts.push(s.to_owned());
            }
        }
        "triage" => {
            if let Some(WireJson::Arr(snaps)) = map.and_then(|m| m.get("compare_snapshots"))
                && !snaps.is_empty()
            {
                parts.push("--compare".to_owned());
                for s in snaps {
                    if let WireJson::Str(sid) = s {
                        parts.push(sid.clone());
                    }
                }
            } else if let Some(s) = get_str("snapshot") {
                parts.push("--snapshot".to_owned());
                parts.push(s.to_owned());
            }
        }
        "plan-obs" => {
            if let Some(interp) = get_str("interpretation") {
                parts.push("--interpretation".to_owned());
                parts.push(interp.to_owned());
            } else if let Some(tr) = get_str("trace") {
                parts.push("--from-trace".to_owned());
                parts.push(tr.to_owned());
            } else if let Some(s) = get_str("snapshot") {
                parts.push("--snapshot".to_owned());
                parts.push(s.to_owned());
            }
        }
        "tla" | "tla-export" => {
            parts = vec!["archsig".to_owned(), "tla".to_owned(), "export".to_owned()];
            parts.push("--law-module".to_owned());
            parts.push(get_str("law_module").unwrap_or("<LawModule>").to_owned());
            parts.push("--out".to_owned());
            parts.push("<OUT_DIR>".to_owned());
        }
        "tla-ingest" => {
            parts = vec!["archsig".to_owned(), "tla".to_owned(), "ingest".to_owned()];
            parts.push("--mapping".to_owned());
            parts.push("<MAPPING_JSON>".to_owned());
            parts.push("--tlc-log".to_owned());
            parts.push("<TLC_LOG>".to_owned());
        }
        _ => {}
    }
    if let Some(WireJson::Obj(lim_map)) = map.and_then(|m| m.get("limit_overrides")) {
        for (k, v) in lim_map {
            if let WireJson::Nat(n) = v {
                parts.push("--limit".to_owned());
                parts.push(format!("{k}={n}"));
            }
        }
    }
    parts.join(" ")
}

struct StoredTypedFactsView {
    facts: Vec<ObservedFactEntry>,
    total: usize,
    truncated: bool,
    omitted: usize,
    missing_count: usize,
    scope: String,
    missing_already_accounted: bool,
}

fn extract_stored_typed_facts(inputs: &WireJson) -> IrResult<Option<StoredTypedFactsView>> {
    let WireJson::Obj(map) = inputs else {
        return Ok(None);
    };
    let Some(WireJson::Arr(items)) = map.get("observed_facts") else {
        return Ok(None);
    };
    let mut facts = Vec::with_capacity(items.len());
    for (idx, item) in items.iter().enumerate() {
        facts.push(ObservedFactEntry::from_wire_json(item, idx)?);
    }
    let total = map
        .get("observed_facts_total")
        .and_then(|v| v.as_u64("observed_facts_total").ok())
        .and_then(|n| usize::try_from(n).ok())
        .unwrap_or(facts.len());
    let truncated = map
        .get("observed_facts_truncated")
        .and_then(|v| match v {
            WireJson::Bool(b) => Some(*b),
            _ => None,
        })
        .unwrap_or(total > facts.len());
    let omitted = map
        .get("observed_facts_omitted")
        .and_then(|v| v.as_u64("observed_facts_omitted").ok())
        .and_then(|n| usize::try_from(n).ok())
        .unwrap_or_else(|| total.saturating_sub(facts.len()));
    let has_missing_meta = map.contains_key("observed_facts_missing_count");
    let missing_count = map
        .get("observed_facts_missing_count")
        .and_then(|v| v.as_u64("observed_facts_missing_count").ok())
        .and_then(|n| usize::try_from(n).ok())
        .unwrap_or_else(|| facts.iter().filter(|f| f.is_missing()).count());
    let scope = map
        .get("observed_facts_scope")
        .and_then(|v| v.as_str("observed_facts_scope").ok())
        .unwrap_or("snapshot_wide")
        .to_owned();
    Ok(Some(StoredTypedFactsView {
        facts,
        total,
        truncated,
        omitted,
        missing_count,
        scope,
        missing_already_accounted: has_missing_meta,
    }))
}

fn merge_missing_slots_into_facts(
    facts: &mut Vec<ObservedFactEntry>,
    total_facts: &mut usize,
    truncated: &mut bool,
    omitted: &mut usize,
    missing_count: &mut usize,
    missing_slots: &[MissingSlot],
) {
    if missing_slots.is_empty() {
        return;
    }
    let mut existing: BTreeSet<(String, String, String)> = facts
        .iter()
        .map(|f| (f.snapshot.clone(), f.subject.clone(), f.field.clone()))
        .collect();
    for m in missing_slots {
        let key = (m.snapshot.clone(), m.subject.clone(), m.field.clone());
        if !existing.insert(key) {
            continue;
        }
        *total_facts += 1;
        *missing_count += 1;
        if facts.len() < MAX_EVIDENCE_FACTS {
            let provenance = m
                .suggested_locations
                .first()
                .map(|loc| ObservedFactProvenance {
                    origin_id: loc.origin_id.clone(),
                    origin_mode: loc.origin_mode,
                    origin_kind: loc.origin_kind,
                    path: Some(loc.path.clone()),
                    line_start: Some(loc.line_start),
                    line_end: Some(loc.line_end),
                });
            facts.push(ObservedFactEntry {
                snapshot: m.snapshot.clone(),
                subject: m.subject.clone(),
                field: m.field.clone(),
                state: ObservedFactState::Missing {
                    field_type: m.field_type.clone(),
                },
                provenance,
            });
        } else {
            *truncated = true;
            *omitted += 1;
        }
    }
}

fn collect_envelope_locations(env: &ResponseEnvelope) -> Vec<SourceLocation> {
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    let locs = env.findings.iter().flat_map(|f| f.locations.iter()).chain(
        env.missing_slots
            .iter()
            .flat_map(|m| m.suggested_locations.iter()),
    );
    for loc in locs {
        let key = (
            loc.path.clone(),
            loc.line_start,
            loc.line_end,
            loc.origin_id.clone(),
        );
        if seen.insert(key) {
            out.push(loc.clone());
        }
    }
    out
}
