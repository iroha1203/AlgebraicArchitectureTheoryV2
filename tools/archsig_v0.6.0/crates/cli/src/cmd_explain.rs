//! `archsig explain <handle>` 実装（観測・欠測事実・適用条件・バックエンド/証跡・再評価検算の 4 段導出説明）。

use crate::args::{ExplainOpts, GlobalOpts};
use crate::cmd_maint::{CmdResult, noncompute_envelope};
use crate::loader::{load_workspace_context, resolve_cli_path};
use archsig_ir::explain_facts::{
    MAX_EVIDENCE_FACTS, ObservedFactsBundle, backend_reason, collect_observed_facts_for_context,
    summarize_certificates,
};
use archsig_ir::provenance::SourceLocation;
use archsig_ir::store::{HandleRef, load_evidence, load_handle};
use archsig_ir::{
    Finding, FindingKind, IrError, IrResult, MissingSlot, OriginKind, OriginMode, ProofScopeKind,
    ResponseEnvelope, Severity, SourceFreshness, Verdict, WireJson, WireJsonExt, WireJsonObject,
};
use std::collections::BTreeSet;
use std::path::Path;

struct WorkspaceSyncOutcome {
    status: &'static str,
    error: Option<String>,
    live_bundle: Option<ObservedFactsBundle>,
}

struct FactsView {
    facts: Vec<WireJson>,
    total: usize,
    truncated: bool,
    omitted: usize,
    missing_count: usize,
    scope: String,
    missing_already_accounted: bool,
}

pub(crate) fn run_explain(
    opts: &ExplainOpts,
    global: &GlobalOpts,
    cwd: &Path,
    _stderr: &mut String,
) -> CmdResult {
    let base_dir = if let Some(wp) = &global.workspace {
        let abs = resolve_cli_path(cwd, wp);
        abs.parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."))
            .to_path_buf()
    } else {
        cwd.to_path_buf()
    };
    let state_dir = base_dir.join(".archsig");
    let href = HandleRef::parse(&opts.handle)?;
    let stored = load_handle(&state_dir, &href.handle)?;
    let ev = load_evidence(&state_dir, &stored.handle)?;
    let cand_idx = opts.candidate.or(href.candidate_index);

    let mut selected_cands = stored.envelope.candidates.clone();
    if let Some(idx) = cand_idx {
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
        selected_cands = vec![c.clone()];
    }

    let sync = inspect_workspace_sync(global, cwd, &stored.ir_digest, &ev.inputs, &stored.envelope);
    let mut facts_view = match extract_stored_facts(&ev.inputs) {
        Some(stored_view) if !stored_view.facts.is_empty() || sync.live_bundle.is_none() => {
            stored_view
        }
        _ => match sync.live_bundle {
            Some(b) => FactsView {
                facts: b.facts,
                total: b.total,
                truncated: b.truncated,
                omitted: b.omitted,
                missing_count: b.missing_count,
                scope: b.scope.to_owned(),
                missing_already_accounted: true,
            },
            None => FactsView {
                facts: Vec::new(),
                total: 0,
                truncated: false,
                omitted: 0,
                missing_count: 0,
                scope: "snapshot_wide".to_owned(),
                missing_already_accounted: false,
            },
        },
    };
    if !facts_view.missing_already_accounted || !facts_view.truncated {
        merge_envelope_missing_slots(&mut facts_view, &stored.envelope.missing_slots);
    }

    let mut locations = collect_fact_locations(&facts_view.facts)?;
    if locations.is_empty() {
        locations = collect_envelope_locations(&stored.envelope);
    }

    let ps = stored.envelope.proof_scope.as_ref();
    let scope_kind = ps.map_or(ProofScopeKind::ExactAlgebraicModel, |p| p.scope_kind);
    let freshness = ps.map_or(SourceFreshness::Unchecked, |p| p.source_freshness);
    let applicability_satisfied = ps.is_some_and(|p| p.applicability_satisfied);
    let bounded = ps.is_some_and(|p| p.bounded);
    let vacuously_empty = ps.is_some_and(|p| p.vacuously_true_empty_fiber);
    let reeval_verified = ps.is_some_and(|p| p.reevaluation_verified);
    let caveat = ps.map_or_else(String::new, |p| p.caveat.clone());
    let backends = ps.map_or_else(Vec::new, |p| p.backends_used.clone());

    // 未実施の適用条件チェックを合成せず、証跡に記録された実検査のみをそのまま出力する。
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

    let trunc_suffix = if facts_view.truncated {
        format!(
            ", truncated={}/{}, omitted={}",
            facts_view.facts.len(),
            facts_view.total,
            facts_view.omitted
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
    facts_detail.insert("ir_sync".to_owned(), WireJson::Str(sync.status.to_owned()));
    if let Some(err_msg) = &sync.error {
        facts_detail.insert("ir_sync_error".to_owned(), WireJson::Str(err_msg.clone()));
    }
    facts_detail.insert(
        "fact_count".to_owned(),
        WireJson::Nat(facts_view.facts.len() as u64),
    );
    facts_detail.insert(
        "total_fact_count".to_owned(),
        WireJson::Nat(facts_view.total as u64),
    );
    facts_detail.insert("truncated".to_owned(), WireJson::Bool(facts_view.truncated));
    facts_detail.insert(
        "omitted_count".to_owned(),
        WireJson::Nat(facts_view.omitted as u64),
    );
    facts_detail.insert(
        "missing_fact_count".to_owned(),
        WireJson::Nat(facts_view.missing_count as u64),
    );
    facts_detail.insert(
        "facts_scope".to_owned(),
        WireJson::Str(facts_view.scope.clone()),
    );
    facts_detail.insert("facts".to_owned(), WireJson::Arr(facts_view.facts));

    let findings = vec![
        Finding {
            id: "explain.1.observed_facts".to_owned(),
            kind: FindingKind::CandidateSolution,
            severity: Severity::Info,
            code: archsig_ir::FindingCode::Domain(
                archsig_ir::DomainFindingCode::ExplainObservedFacts,
            ),
            title: format!(
                "観測・欠測事実と由来: {} 件 (missing={}, scope={}, ir_sync={}, sources={}{trunc_suffix})",
                facts_detail
                    .get("fact_count")
                    .and_then(|v| v.as_u64("fact_count").ok())
                    .unwrap_or(0),
                facts_view.missing_count,
                facts_view.scope,
                sync.status,
                locations.len()
            ),
            detail: WireJson::Obj(facts_detail),
            locations,
        },
        Finding {
            id: "explain.2.applicability".to_owned(),
            kind: FindingKind::CandidateSolution,
            severity: Severity::Info,
            code: archsig_ir::FindingCode::Domain(
                archsig_ir::DomainFindingCode::ExplainApplicability,
            ),
            title: format!(
                "適用条件判定: satisfied={applicability_satisfied}, checks={}, scope={}, freshness={}",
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
            code: archsig_ir::FindingCode::Domain(
                archsig_ir::DomainFindingCode::ExplainBackendAndEvidence,
            ),
            title: format!(
                "使用バックエンド {} 種 / 証跡 {} 件",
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
            code: archsig_ir::FindingCode::Domain(
                archsig_ir::DomainFindingCode::ExplainReevaluation,
            ),
            title: format!(
                "再評価検算: verified={reeval_verified}, verdict={}, candidates={}",
                stored.envelope.verdict.as_str(),
                selected_cands.len()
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
                    WireJson::Nat(selected_cands.len() as u64),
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

    let summary = format!(
        "explained `{}` ({}, verdict={}, ir_sync={}, verified={reeval_verified}): {}",
        stored.handle,
        stored.command,
        stored.envelope.verdict.as_str(),
        sync.status,
        stored.envelope.summary
    );

    let (mut env, _, _) = noncompute_envelope(
        "explain",
        Verdict::Established,
        summary,
        findings,
        stored.envelope.missing_slots.clone(),
        stored.envelope.next_actions.clone(),
    )?;
    env.handle = stored.envelope.handle.clone().or(Some(stored.handle));
    env.evidence_ref = stored.envelope.evidence_ref.clone();
    env.proof_scope = stored.envelope.proof_scope.clone();
    env.candidates = selected_cands;
    env.validate(false)?;
    Ok((env, Some(ev), true))
}

fn inspect_workspace_sync(
    global: &GlobalOpts,
    cwd: &Path,
    stored_digest: &str,
    inputs: &WireJson,
    envelope: &ResponseEnvelope,
) -> WorkspaceSyncOutcome {
    let has_explicit_inputs = global.workspace.is_some()
        || !global.schemas.is_empty()
        || !global.laws.is_empty()
        || !global.maps.is_empty();
    let has_default_ws_file = cwd.join("archsig.workspace").is_file();
    if !has_explicit_inputs && !has_default_ws_file {
        return WorkspaceSyncOutcome {
            status: "offline",
            error: None,
            live_bundle: None,
        };
    }

    let mut discard_stderr = String::new();
    let mut loaded = match load_workspace_context(global, cwd, &mut discard_stderr) {
        Ok(l) => l,
        Err(e) => {
            return WorkspaceSyncOutcome {
                status: "load_error",
                error: Some(e.to_string()),
                live_bundle: None,
            };
        }
    };
    let ir = match loaded.lower_ir() {
        Ok(i) => i,
        Err(e) => {
            return WorkspaceSyncOutcome {
                status: "lower_error",
                error: Some(e.to_string()),
                live_bundle: None,
            };
        }
    };
    if ir.ir_digest == stored_digest {
        let bundle = collect_observed_facts_for_context(&ir, inputs, Some(envelope));
        WorkspaceSyncOutcome {
            status: "matched",
            error: None,
            live_bundle: Some(bundle),
        }
    } else {
        WorkspaceSyncOutcome {
            status: "drifted",
            error: None,
            live_bundle: None,
        }
    }
}

fn extract_stored_facts(inputs: &WireJson) -> Option<FactsView> {
    let WireJson::Obj(map) = inputs else {
        return None;
    };
    let WireJson::Arr(items) = map.get("observed_facts")? else {
        return None;
    };
    let total = map
        .get("observed_facts_total")
        .and_then(|v| v.as_u64("observed_facts_total").ok())
        .and_then(|n| usize::try_from(n).ok())
        .unwrap_or(items.len());
    let truncated = map
        .get("observed_facts_truncated")
        .and_then(|v| match v {
            WireJson::Bool(b) => Some(*b),
            _ => None,
        })
        .unwrap_or(total > items.len());
    let omitted = map
        .get("observed_facts_omitted")
        .and_then(|v| v.as_u64("observed_facts_omitted").ok())
        .and_then(|n| usize::try_from(n).ok())
        .unwrap_or_else(|| total.saturating_sub(items.len()));
    let has_missing_meta = map.contains_key("observed_facts_missing_count");
    let missing_count = map
        .get("observed_facts_missing_count")
        .and_then(|v| v.as_u64("observed_facts_missing_count").ok())
        .and_then(|n| usize::try_from(n).ok())
        .unwrap_or_else(|| {
            items
                .iter()
                .filter(|f| {
                    matches!(
                        f,
                        WireJson::Obj(o)
                            if matches!(o.get("state"), Some(WireJson::Str(s)) if s == "missing")
                    )
                })
                .count()
        });
    let scope = map
        .get("observed_facts_scope")
        .and_then(|v| v.as_str("observed_facts_scope").ok())
        .unwrap_or("snapshot_wide")
        .to_owned();
    Some(FactsView {
        facts: items.clone(),
        total,
        truncated,
        omitted,
        missing_count,
        scope,
        missing_already_accounted: has_missing_meta,
    })
}

fn merge_envelope_missing_slots(view: &mut FactsView, missing_slots: &[MissingSlot]) {
    if missing_slots.is_empty() {
        return;
    }
    let mut existing: BTreeSet<(String, String, String)> = BTreeSet::new();
    for fact in &view.facts {
        if let WireJson::Obj(o) = fact
            && let (Some(WireJson::Str(sn)), Some(WireJson::Str(su)), Some(WireJson::Str(fl))) =
                (o.get("snapshot"), o.get("subject"), o.get("field"))
        {
            existing.insert((sn.clone(), su.clone(), fl.clone()));
        }
    }
    for m in missing_slots {
        let key = (m.snapshot.clone(), m.subject.clone(), m.field.clone());
        if !existing.insert(key) {
            continue;
        }
        view.total += 1;
        view.missing_count += 1;
        if view.facts.len() < MAX_EVIDENCE_FACTS {
            let mut obj = WireJsonObject::new();
            obj.insert("snapshot".to_owned(), WireJson::Str(m.snapshot.clone()));
            obj.insert("subject".to_owned(), WireJson::Str(m.subject.clone()));
            obj.insert("field".to_owned(), WireJson::Str(m.field.clone()));
            obj.insert("state".to_owned(), WireJson::Str("missing".to_owned()));
            obj.insert("value".to_owned(), WireJson::Str("missing".to_owned()));
            obj.insert("field_type".to_owned(), WireJson::Str(m.field_type.clone()));
            if let Some(loc) = m.suggested_locations.first() {
                obj.insert("origin_id".to_owned(), WireJson::Str(loc.origin_id.clone()));
                obj.insert(
                    "origin_mode".to_owned(),
                    WireJson::Str(loc.origin_mode.as_str().to_owned()),
                );
                obj.insert(
                    "origin_kind".to_owned(),
                    WireJson::Str(loc.origin_kind.as_str().to_owned()),
                );
                obj.insert("path".to_owned(), WireJson::Str(loc.path.clone()));
                obj.insert(
                    "line_start".to_owned(),
                    WireJson::Nat(loc.line_start as u64),
                );
                obj.insert("line_end".to_owned(), WireJson::Nat(loc.line_end as u64));
            }
            view.facts.push(WireJson::Obj(obj));
        } else {
            view.truncated = true;
            view.omitted += 1;
        }
    }
}

fn collect_fact_locations(facts: &[WireJson]) -> IrResult<Vec<SourceLocation>> {
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    for (idx, fact) in facts.iter().enumerate() {
        let obj = fact.as_obj("fact").map_err(|e| {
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
                let m = parse_origin_mode(s).ok_or_else(|| {
                    IrError::invalid(
                        "corrupt_evidence_origin",
                        format!("evidence fact[{idx}] has invalid `origin_mode`: `{s}`"),
                    )
                })?;
                Some(m)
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
                let k = parse_origin_kind(s).ok_or_else(|| {
                    IrError::invalid(
                        "corrupt_evidence_origin",
                        format!("evidence fact[{idx}] has invalid `origin_kind`: `{s}`"),
                    )
                })?;
                Some(k)
            }
            None => None,
        };

        let Some(WireJson::Str(path)) = obj.get("path") else {
            continue;
        };
        let Some(ls) = obj.get("line_start").and_then(|v| v.as_u64("ls").ok()) else {
            continue;
        };
        let le = obj
            .get("line_end")
            .and_then(|v| v.as_u64("le").ok())
            .unwrap_or(ls);
        let origin_id = match obj.get("origin_id") {
            Some(WireJson::Str(s)) => s.clone(),
            _ => String::new(),
        };
        let origin_mode = parsed_mode.ok_or_else(|| {
            IrError::invalid(
                "corrupt_evidence_origin",
                format!(
                    "evidence fact[{idx}] with source anchor `{path}:{ls}` is missing `origin_mode`"
                ),
            )
        })?;
        let origin_kind = parsed_kind.ok_or_else(|| {
            IrError::invalid(
                "corrupt_evidence_origin",
                format!(
                    "evidence fact[{idx}] with source anchor `{path}:{ls}` is missing `origin_kind`"
                ),
            )
        })?;
        let loc = SourceLocation {
            path: path.clone(),
            line_start: usize::try_from(ls).unwrap_or(1),
            line_end: usize::try_from(le).unwrap_or(1),
            origin_id,
            origin_mode,
            origin_kind,
        };
        let key = (
            loc.path.clone(),
            loc.line_start,
            loc.line_end,
            loc.origin_id.clone(),
        );
        if seen.insert(key) {
            out.push(loc);
        }
    }
    Ok(out)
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

fn parse_origin_mode(s: &str) -> Option<OriginMode> {
    match s {
        "observed" => Some(OriginMode::Observed),
        "proposed" => Some(OriginMode::Proposed),
        "specification" => Some(OriginMode::Specification),
        _ => None,
    }
}

fn parse_origin_kind(s: &str) -> Option<OriginKind> {
    match s {
        "static_analysis" => Some(OriginKind::StaticAnalysis),
        "runtime_observation" => Some(OriginKind::RuntimeObservation),
        "llm_candidate" => Some(OriginKind::LlmCandidate),
        "human_adopted" => Some(OriginKind::HumanAdopted),
        _ => None,
    }
}
