//! Observed / SHIGURE 上流出力の抽出および `needed($shigure_id)` の ObservationPlan 生成。

use super::AskEntry;
use archsig_common::canonical::{Json, JsonObject};
use archsig_common::control::Signal;
use archsig_input::archmap::Slot;
use archsig_input::input::CheckedInputs;
use archsig_shigure::bridge::{parse_fp_lit, parse_q_pair, parse_scalar_str, parse_z_lit};
use archsig_shigure::convert::{OverrideValue, ShigureBindings};
use archsig_shigure::ir::result::{ShigureOutcome, SilenceReason, Verdict};
use archsig_shigure::ir::term::ScalarLit;
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn node_lookup(nodes: &[Json]) -> BTreeMap<String, &Json> {
    let mut map = BTreeMap::new();
    for node in nodes {
        if let Json::Obj(fields) = node
            && let Some(Json::Str(id)) = fields.get("id")
        {
            map.insert(id.clone(), node);
        }
    }
    map
}

fn resolve_node_ref<'a>(val: &'a Json, nodes: &'a BTreeMap<String, &'a Json>) -> Option<&'a Json> {
    if let Some(idx) = val.exact_node_reference() {
        return nodes.get(&format!("n{idx}")).copied();
    }
    let Json::Obj(fields) = val else {
        return None;
    };
    let Json::Str(id) = fields.get("node")? else {
        return None;
    };
    nodes.get(id).copied()
}

fn node_field<'a>(node: &'a Json, key: &str) -> Option<&'a Json> {
    let Json::Obj(fields) = node else {
        return None;
    };
    fields.get(key)
}

/// Observed 回答（`result_wire().answers[i]`）からスカラー値を抽出する。
pub(super) fn extract_observed_scalar(
    answer: &Json,
    nodes: &BTreeMap<String, &Json>,
    field_opt: Option<&str>,
    dep_id: &str,
) -> Result<ScalarLit, SilenceReason> {
    let status = node_field(answer, "status").and_then(|j| match j {
        Json::Str(s) => Some(s.as_str()),
        _ => None,
    });
    if status != Some("established") {
        return Err(SilenceReason::UnobservedDependency {
            slots: vec![format!("${dep_id}")],
        });
    }
    let Some(Json::Obj(outputs)) = node_field(answer, "outputs") else {
        return Err(SilenceReason::UnobservedDependency {
            slots: vec![format!("${dep_id}")],
        });
    };

    if let Some(fld) = field_opt
        && let Some(lit) = try_extract_field_from_outputs(outputs, nodes, fld)
    {
        return Ok(lit);
    }

    for key in ["value", "evaluation", "object", "result"] {
        if let Some(ref_val) = outputs.get(key)
            && let Some(node) = resolve_node_ref(ref_val, nodes)
            && let Some(lit) = extract_scalar_from_node(node, nodes, field_opt)
        {
            return Ok(lit);
        }
    }
    for ref_val in outputs.values() {
        if let Some(node) = resolve_node_ref(ref_val, nodes)
            && let Some(lit) = extract_scalar_from_node(node, nodes, field_opt)
        {
            return Ok(lit);
        }
    }

    let slot_label = match field_opt {
        Some(f) => format!("${dep_id}.{f}"),
        None => format!("${dep_id}"),
    };
    Err(SilenceReason::UnobservedDependency {
        slots: vec![slot_label],
    })
}

fn try_extract_field_from_outputs(
    outputs: &JsonObject,
    nodes: &BTreeMap<String, &Json>,
    field: &str,
) -> Option<ScalarLit> {
    if let Some(direct) = outputs.get(field) {
        if let Some(node) = resolve_node_ref(direct, nodes) {
            return extract_scalar_from_node(node, nodes, None);
        }
        return parse_scalar_wire(direct, None);
    }
    for ref_val in outputs.values() {
        if let Some(node) = resolve_node_ref(ref_val, nodes)
            && let Some(lit) = extract_scalar_from_node(node, nodes, Some(field))
        {
            return Some(lit);
        }
    }
    None
}

fn extract_scalar_from_node(
    node: &Json,
    nodes: &BTreeMap<String, &Json>,
    field_opt: Option<&str>,
) -> Option<ScalarLit> {
    let ty = node_field(node, "type");
    let val = node_field(node, "value")?;
    if let Some(fld) = field_opt {
        if let Json::Obj(vobj) = val {
            if let Some(Json::Obj(bindings)) = vobj.get("bindings")
                && let Some(bval) = bindings.get(fld)
            {
                if let Some(bnode) = resolve_node_ref(bval, nodes) {
                    return extract_scalar_from_node(bnode, nodes, None);
                }
                if let Some(lit) = parse_scalar_wire(bval, None) {
                    return Some(lit);
                }
            }
            if let Some(Json::Arr(overrides)) = vobj.get("overrides") {
                for ov in overrides {
                    if let Some(lit) = match_override_field(ov, nodes, fld) {
                        return Some(lit);
                    }
                }
            }
            if let Some(direct) = vobj.get(fld) {
                if let Some(dnode) = resolve_node_ref(direct, nodes) {
                    return extract_scalar_from_node(dnode, nodes, None);
                }
                return parse_scalar_wire(direct, None);
            }
        }
        if let Json::Obj(vobj) = val
            && let Some(inner) = vobj.get("value")
        {
            if let Some(inode) = resolve_node_ref(inner, nodes) {
                return extract_scalar_from_node(inode, nodes, Some(fld));
            }
            if let Some(lit) = parse_scalar_wire(inner, None) {
                return Some(lit);
            }
        }
        return None;
    }

    if let Some(lit) = parse_scalar_wire(val, ty) {
        return Some(lit);
    }
    if let Json::Obj(vobj) = val
        && let Some(inner) = vobj.get("value")
    {
        if let Some(inode) = resolve_node_ref(inner, nodes) {
            return extract_scalar_from_node(inode, nodes, None);
        }
        return parse_scalar_wire(inner, ty);
    }
    None
}

fn match_override_field(
    ov: &Json,
    nodes: &BTreeMap<String, &Json>,
    wanted_field: &str,
) -> Option<ScalarLit> {
    let slot = node_field(ov, "slot")?;
    let Json::Str(fname) = node_field(slot, "field")? else {
        return None;
    };
    let short = fname.rsplit_once('.').map_or(fname.as_str(), |(_, s)| s);
    if fname != wanted_field && short != wanted_field {
        return None;
    }
    let val_ref = node_field(ov, "value")?;
    if let Some(vnode) = resolve_node_ref(val_ref, nodes) {
        return extract_scalar_from_node(vnode, nodes, None);
    }
    parse_scalar_wire(val_ref, None)
}

fn parse_scalar_wire(val: &Json, ty: Option<&Json>) -> Option<ScalarLit> {
    match (ty, val) {
        (Some(Json::Arr(items)), Json::Str(s))
            if items.len() == 2 && matches!(items.first(), Some(Json::Str(k)) if k == "Fp") =>
        {
            let Json::Str(mstr) = &items[1] else {
                return None;
            };
            parse_fp_lit(s, mstr)
        }
        (Some(Json::Str(t)), Json::Str(s)) if t == "Z" => parse_z_lit(s),
        (Some(Json::Str(t)), Json::Arr(pair)) if t == "Q" && pair.len() == 2 => {
            let (Json::Str(n), Json::Str(d)) = (&pair[0], &pair[1]) else {
                return None;
            };
            parse_q_pair(n, d)
        }
        (_, Json::Arr(pair)) if pair.len() == 2 => {
            let (Json::Str(n), Json::Str(d)) = (&pair[0], &pair[1]) else {
                return None;
            };
            parse_q_pair(n, d)
        }
        (None, Json::Str(s)) => parse_scalar_str(s),
        _ => None,
    }
}

pub(super) fn parse_rational_or_int_str(s: &str) -> Option<ScalarLit> {
    parse_scalar_str(s)
}

/// Observed `apply(...)` 等が返す `Architecture` ノードから `overrides` マップを抽出する。
pub(super) fn extract_architecture_overrides(
    answer: &Json,
    nodes: &BTreeMap<String, &Json>,
    dep_id: &str,
) -> Result<BTreeMap<(String, String, String), OverrideValue>, SilenceReason> {
    let status = node_field(answer, "status").and_then(|j| match j {
        Json::Str(s) => Some(s.as_str()),
        _ => None,
    });
    if status != Some("established") {
        return Err(SilenceReason::UnobservedDependency {
            slots: vec![format!("${dep_id}")],
        });
    }
    let Some(Json::Obj(outputs)) = node_field(answer, "outputs") else {
        return Err(SilenceReason::UnobservedDependency {
            slots: vec![format!("${dep_id}")],
        });
    };

    for ref_val in outputs.values() {
        let Some(node) = resolve_node_ref(ref_val, nodes) else {
            continue;
        };
        let is_arch = matches!(
            node_field(node, "type"),
            Some(Json::Str(t)) if t == "Architecture" || t == "architecture"
        );
        if !is_arch {
            continue;
        }
        let Some(Json::Arr(overrides)) =
            node_field(node, "value").and_then(|v| node_field(v, "overrides"))
        else {
            return Ok(BTreeMap::new());
        };
        let mut out = BTreeMap::new();
        for ov in overrides {
            let Some(slot) = node_field(ov, "slot") else {
                continue;
            };
            let Some(Json::Str(field_name)) = node_field(slot, "field") else {
                continue;
            };
            let Some(subj_ref) = node_field(slot, "subject") else {
                continue;
            };
            let Some((snap, subj)) = extract_subject_pair(subj_ref, nodes) else {
                continue;
            };
            let Some(val_ref) = node_field(ov, "value") else {
                continue;
            };
            let Some(ov_val) = extract_override_value(val_ref, nodes) else {
                continue;
            };
            out.insert((snap, subj, field_name.clone()), ov_val);
        }
        return Ok(out);
    }

    Err(SilenceReason::UnobservedDependency {
        slots: vec![format!("architecture:${dep_id}")],
    })
}

fn extract_subject_pair(val: &Json, nodes: &BTreeMap<String, &Json>) -> Option<(String, String)> {
    let resolved = resolve_node_ref(val, nodes).unwrap_or(val);
    let inner = node_field(resolved, "value").unwrap_or(resolved);
    if let Json::Arr(pair) = inner
        && pair.len() == 2
        && let (Json::Str(snap), Json::Str(subj)) = (&pair[0], &pair[1])
    {
        return Some((snap.clone(), subj.clone()));
    }
    None
}

fn extract_override_value(val: &Json, nodes: &BTreeMap<String, &Json>) -> Option<OverrideValue> {
    let node = resolve_node_ref(val, nodes);
    if let Some(n) = node {
        let ty = node_field(n, "type");
        let v = node_field(n, "value")?;
        if let Some(lit) = parse_scalar_wire(v, ty) {
            return Some(OverrideValue::Scalar(lit));
        }
        return match v {
            Json::Bool(b) => Some(OverrideValue::Bool(*b)),
            Json::Str(s) => Some(OverrideValue::Text(s.clone())),
            _ => None,
        };
    }
    if let Some(lit) = parse_scalar_wire(val, None) {
        return Some(OverrideValue::Scalar(lit));
    }
    match val {
        Json::Bool(b) => Some(OverrideValue::Bool(*b)),
        Json::Str(s) => Some(OverrideValue::Text(s.clone())),
        _ => None,
    }
}

/// 上流 SHIGURE 結果から下流向けスカラー値（主に `restored.parameter_assignments`）を取り出す。
pub(super) fn extract_shigure_scalar(
    outcome: &ShigureOutcome,
    field_opt: Option<&str>,
    dep_id: &str,
) -> Result<ScalarLit, SilenceReason> {
    if !matches!(outcome.verdict, Verdict::Established) {
        return Err(SilenceReason::UnobservedDependency {
            slots: vec![format!("${dep_id}")],
        });
    }
    let Some(restored) = &outcome.restored else {
        return Err(SilenceReason::UnobservedDependency {
            slots: vec![format!("${dep_id}")],
        });
    };
    let raw_val = if let Some(fld) = field_opt {
        restored.parameter_assignments.get(fld)
    } else if restored.parameter_assignments.len() == 1 {
        restored.parameter_assignments.values().next()
    } else {
        None
    };
    let Some(s) = raw_val else {
        let label = match field_opt {
            Some(f) => format!("${dep_id}.{f}"),
            None => format!("${dep_id}"),
        };
        return Err(SilenceReason::UnobservedDependency { slots: vec![label] });
    };
    parse_rational_or_int_str(s).ok_or_else(|| SilenceReason::ApplicabilityConditionNotMet {
        condition: "scalar_dependency_value".to_owned(),
        detail: format!("dependency `{dep_id}` value `{s}` is not a scalar literal"),
    })
}

/// `ID=needed($shigure_id)` に対する `ObservationPlan` の要求・回答・ノードを生成する。
pub(super) struct NeededWireEntry {
    pub(super) request: Option<Json>,
    pub(super) summary_answer: Json,
    pub(super) saved_answer: Option<Json>,
    pub(super) saved_node: Option<Json>,
}

#[allow(clippy::too_many_arguments)]
pub(super) fn build_needed_shigure_entry(
    checked: &CheckedInputs,
    id: &str,
    text: &str,
    target_id: &str,
    target_node_id: Option<&str>,
    target_scope: Option<&Json>,
    target_snapshot: Option<&str>,
    target_bindings: Option<&ShigureBindings>,
    target_outcome: Option<&ShigureOutcome>,
    signal: Option<Signal>,
    node_id: &str,
    need_saved: bool,
) -> NeededWireEntry {
    let Some(out) = target_outcome else {
        let mut issue = signal.unwrap_or(Signal::Int).issue();
        if let Json::Obj(ref mut map) = issue {
            map.insert("request".into(), Json::str(id));
            map.insert(
                "message".into(),
                Json::str(format!(
                    "target SHIGURE request `{target_id}` was interrupted before execution"
                )),
            );
        }
        let summary_reason = crate::run::shigure::deliver::summary_issue(&issue);
        let summary_answer = Json::obj([
            ("id", Json::str(id)),
            ("question", Json::str("needed")),
            ("status", Json::str("undetermined")),
            ("outputs", Json::obj([])),
            ("reasons", Json::Arr(vec![summary_reason])),
        ]);
        if !need_saved {
            return NeededWireEntry {
                request: None,
                summary_answer,
                saved_answer: None,
                saved_node: None,
            };
        }
        let saved_answer = Json::obj([
            ("id", Json::str(id)),
            ("status", Json::str("undetermined")),
            ("outputs", Json::obj([])),
            ("reasons", Json::Arr(vec![issue])),
            ("scope", build_needed_shigure_scope(checked, target_scope)),
        ]);
        return NeededWireEntry {
            request: Some(build_needed_shigure_request(id, text, target_id)),
            summary_answer,
            saved_answer: Some(saved_answer),
            saved_node: None,
        };
    };

    let mut resolved_ptrs: BTreeSet<(String, String, String)> = BTreeSet::new();
    let mut blockers: Vec<Json> = Vec::new();
    if let Verdict::Undetermined(reason) = &out.verdict {
        match reason {
            SilenceReason::UnobservedDependency { slots } => {
                let mut unresolved_slots = Vec::new();
                for slot in slots {
                    if slot.starts_with("architecture:$") || slot.starts_with('$') {
                        let rest = slot
                            .strip_prefix("architecture:$")
                            .or_else(|| slot.strip_prefix('$'))
                            .unwrap_or(slot);
                        let upstream_id = rest.split('.').next().unwrap_or(rest);
                        blockers.push(Json::obj([
                            ("code", Json::str("dependency_blocked")),
                            (
                                "message",
                                Json::str(format!(
                                    "blocked by upstream dependency `{upstream_id}`"
                                )),
                            ),
                            ("request", Json::str(target_id)),
                            ("dependencies", Json::Arr(vec![])),
                            ("missing", Json::Arr(vec![])),
                            ("details", Json::obj([("request", Json::str(upstream_id))])),
                        ]));
                    } else if let Some(ptr) = resolve_slot_fact_pointer(
                        checked,
                        target_snapshot,
                        target_bindings,
                        out,
                        slot,
                    ) {
                        resolved_ptrs.insert(ptr);
                    } else {
                        unresolved_slots.push(slot.clone());
                    }
                }
                if !unresolved_slots.is_empty() {
                    blockers.push(crate::run::shigure::deliver::silence_reason_issue(
                        target_id,
                        &SilenceReason::UnobservedDependency {
                            slots: unresolved_slots,
                        },
                    ));
                }
            }
            other => blockers.push(crate::run::shigure::deliver::silence_reason_issue(
                target_id, other,
            )),
        }
    }

    let dependents = target_node_id
        .map(|nid| vec![Json::obj([("node", Json::str(nid))])])
        .unwrap_or_default();
    let requirements: Vec<Json> = resolved_ptrs
        .into_iter()
        .map(|(snapshot, subject, field)| {
            Json::obj([
                (
                    "field",
                    Json::obj([
                        ("snapshot", Json::str(snapshot)),
                        ("subject", Json::str(subject)),
                        ("field", Json::str(field)),
                    ]),
                ),
                ("dependents", Json::Arr(dependents.clone())),
                ("locations", Json::Arr(vec![])),
            ])
        })
        .collect();
    let mut plan_value = Json::obj([
        ("request", Json::str(target_id)),
        ("requirements", Json::Arr(requirements)),
        ("blockers", Json::Arr(blockers)),
    ]);

    let summary_answer = Json::obj([
        ("id", Json::str(id)),
        ("question", Json::str("needed")),
        ("status", Json::str("established")),
        (
            "outputs",
            Json::obj([(
                "plan",
                if need_saved {
                    plan_value.clone()
                } else {
                    std::mem::replace(&mut plan_value, Json::Arr(vec![]))
                },
            )]),
        ),
    ]);
    if !need_saved {
        return NeededWireEntry {
            request: None,
            summary_answer,
            saved_answer: None,
            saved_node: None,
        };
    }

    let saved_node = Json::obj([
        ("id", Json::str(node_id)),
        ("type", Json::str("ObservationPlan")),
        ("state", Json::str("value")),
        ("value", plan_value),
        ("conditions", Json::Arr(vec![])),
        ("reasons", Json::Arr(vec![])),
    ]);
    let saved_answer = Json::obj([
        ("id", Json::str(id)),
        ("status", Json::str("established")),
        (
            "outputs",
            Json::obj([("plan", Json::obj([("node", Json::str(node_id))]))]),
        ),
        ("reasons", Json::Arr(vec![])),
        ("scope", build_needed_shigure_scope(checked, target_scope)),
    ]);

    NeededWireEntry {
        request: Some(build_needed_shigure_request(id, text, target_id)),
        summary_answer,
        saved_answer: Some(saved_answer),
        saved_node: Some(saved_node),
    }
}

fn build_needed_shigure_request(id: &str, text: &str, target_id: &str) -> Json {
    Json::obj([
        ("id", Json::str(id)),
        ("text", Json::str(text)),
        ("kind", Json::str("needed")),
        (
            "head",
            Json::obj([
                ("kind", Json::str("answer")),
                ("id", Json::str(target_id)),
                ("path", Json::Arr(vec![])),
            ]),
        ),
        ("arguments", Json::Arr(vec![])),
        ("defaults", Json::Arr(vec![])),
        ("dependencies", Json::Arr(vec![Json::str(target_id)])),
    ])
}

fn build_needed_shigure_scope(checked: &CheckedInputs, target_scope: Option<&Json>) -> Json {
    target_scope.cloned().unwrap_or_else(|| {
        let snapshot_ids: Vec<Json> = checked
            .archmap()
            .snapshots()
            .iter()
            .map(|s| Json::str(&s.id))
            .collect();
        Json::obj([
            ("readings", Json::Arr(vec![])),
            ("snapshots", Json::Arr(snapshot_ids)),
            ("modes", Json::Arr(vec![Json::str("specification")])),
            ("domain", Json::str("shigure_presentation")),
            ("quantifiers", Json::Arr(vec![])),
            ("assumptions", Json::Arr(vec![])),
        ])
    })
}

fn slot_matches_field(field_name: &str, slot: &str) -> bool {
    let tail = slot.rsplit('.').next().unwrap_or(slot);
    let field_tail = field_name.rsplit('.').next().unwrap_or(field_name);
    field_name == slot || field_name.ends_with(&format!(".{slot}")) || field_tail == tail
}

fn archmap_has_subject(checked: &CheckedInputs, snap_id: &str, subj_id: &str) -> bool {
    checked
        .archmap()
        .snapshots()
        .iter()
        .any(|s| s.id == snap_id && s.subjects.iter().any(|sb| sb.id == subj_id))
}

fn resolve_slot_fact_pointer(
    checked: &CheckedInputs,
    target_snapshot: Option<&str>,
    target_bindings: Option<&ShigureBindings>,
    out: &ShigureOutcome,
    slot: &str,
) -> Option<(String, String, String)> {
    let parts: Vec<&str> = slot.splitn(3, ':').collect();
    if let [snap, subj, field] = parts.as_slice()
        && archmap_has_subject(checked, snap, subj)
    {
        return Some(((*snap).to_owned(), (*subj).to_owned(), (*field).to_owned()));
    }

    let archmap = checked.archmap();
    for origin in &out.provenance.origins {
        let Some(ar) = origin.atom_ref.as_deref() else {
            continue;
        };
        if ar.starts_with("missing_subject:") || ar.starts_with("dep:") || ar.starts_with("param:")
        {
            continue;
        }
        let oparts: Vec<&str> = ar.split(':').collect();
        if oparts.len() >= 3 {
            let (snap_id, subj_id, field_name) = (oparts[0], oparts[1], oparts[2]);
            if let Some(subj) = archmap
                .snapshots()
                .iter()
                .find(|s| s.id == snap_id)
                .and_then(|s| s.subjects.iter().find(|sb| sb.id == subj_id))
                && let Some(fld) = subj.fields.iter().find(|f| {
                    matches!(f.slot, Slot::Missing)
                        && (f.name.as_str() == field_name
                            || slot_matches_field(f.name.as_str(), slot))
                })
            {
                return Some((
                    snap_id.to_owned(),
                    subj_id.to_owned(),
                    fld.name.as_str().to_owned(),
                ));
            }
        }
    }

    if let Some(bindings) = target_bindings {
        for target in bindings.subject_bindings.values() {
            if target_snapshot.is_some_and(|sid| sid != target.snapshot) {
                continue;
            }
            if let Some(subj) = archmap
                .snapshots()
                .iter()
                .find(|s| s.id == target.snapshot)
                .and_then(|s| s.subjects.iter().find(|sb| sb.id == target.subject))
                && let Some(fld) = subj.fields.iter().find(|f| {
                    matches!(f.slot, Slot::Missing) && slot_matches_field(f.name.as_str(), slot)
                })
            {
                return Some((
                    target.snapshot.clone(),
                    target.subject.clone(),
                    fld.name.as_str().to_owned(),
                ));
            }
        }
    }

    for snap in archmap.snapshots() {
        if target_snapshot.is_some_and(|sid| sid != snap.id) {
            continue;
        }
        for subj in &snap.subjects {
            if let Some(fld) = subj.fields.iter().find(|f| {
                matches!(f.slot, Slot::Missing) && slot_matches_field(f.name.as_str(), slot)
            }) {
                return Some((
                    snap.id.clone(),
                    subj.id.clone(),
                    fld.name.as_str().to_owned(),
                ));
            }
        }
    }
    None
}

pub(super) fn scan_dollar_deps(ask: &str) -> Vec<String> {
    let rhs = ask.split_once('=').map_or(ask, |(_, r)| r);
    let mut deps = Vec::new();
    let mut seen = BTreeSet::new();
    let bytes = rhs.as_bytes();
    let mut i = 0;
    let mut in_string = false;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'\\' && in_string {
            i += 2;
            continue;
        }
        if b == b'"' {
            in_string = !in_string;
            i += 1;
            continue;
        }
        if !in_string && b == b'$' {
            let start = i + 1;
            let mut end = start;
            while end < bytes.len() && (bytes[end].is_ascii_alphanumeric() || bytes[end] == b'_') {
                end += 1;
            }
            if end > start {
                let ident = &rhs[start..end];
                if seen.insert(ident.to_owned()) {
                    deps.push(ident.to_owned());
                }
            }
            i = end;
        } else {
            i += 1;
        }
    }
    deps
}

pub(super) fn detect_cycle(entries: &[AskEntry]) -> Option<String> {
    let idx_by_id: BTreeMap<&str, usize> = entries
        .iter()
        .enumerate()
        .map(|(i, e)| (e.id(), i))
        .collect();
    let mut state = vec![0u8; entries.len()];
    fn dfs(
        u: usize,
        entries: &[AskEntry],
        idx_by_id: &BTreeMap<&str, usize>,
        state: &mut [u8],
    ) -> Option<String> {
        state[u] = 1;
        for dep in entries[u].deps() {
            if let Some(&v) = idx_by_id.get(dep.as_str()) {
                if state[v] == 1 {
                    return Some(entries[v].id().to_owned());
                }
                if state[v] == 0
                    && let Some(c) = dfs(v, entries, idx_by_id, state)
                {
                    return Some(c);
                }
            }
        }
        state[u] = 2;
        None
    }
    for i in 0..entries.len() {
        if state[i] == 0
            && let Some(c) = dfs(i, entries, &idx_by_id, &mut state)
        {
            return Some(c);
        }
    }
    None
}

pub(super) fn topological_order(entries: &[AskEntry]) -> Vec<usize> {
    let idx_by_id: BTreeMap<&str, usize> = entries
        .iter()
        .enumerate()
        .map(|(i, e)| (e.id(), i))
        .collect();
    let mut visited = vec![false; entries.len()];
    let mut order = Vec::with_capacity(entries.len());
    fn visit(
        u: usize,
        entries: &[AskEntry],
        idx_by_id: &BTreeMap<&str, usize>,
        visited: &mut [bool],
        order: &mut Vec<usize>,
    ) {
        if visited[u] {
            return;
        }
        visited[u] = true;
        for dep in entries[u].deps() {
            if let Some(&v) = idx_by_id.get(dep.as_str()) {
                visit(v, entries, idx_by_id, visited, order);
            }
        }
        order.push(u);
    }
    for i in 0..entries.len() {
        visit(i, entries, &idx_by_id, &mut visited, &mut order);
    }
    order
}
