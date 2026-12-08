//! `archsig explain <handle>` 実装（観測事実・適用条件・バックエンド/証跡・再評価検算の 4 段導出説明）。

use crate::args::{ExplainOpts, GlobalOpts};
use crate::cmd_maint::{CmdResult, noncompute_envelope};
use crate::loader::{load_workspace_context, resolve_cli_path};
use archsig_ir::explain_facts::{
    backend_reason, collect_observed_facts_for_inputs, default_scope_applicability_checks,
    summarize_certificates,
};
use archsig_ir::provenance::SourceLocation;
use archsig_ir::store::{HandleRef, load_evidence, load_handle};
use archsig_ir::{
    Finding, FindingKind, OriginKind, OriginMode, ProofScopeKind, Severity, SourceFreshness,
    Verdict, WireJson, WireJsonExt,
};
use std::collections::BTreeSet;
use std::path::Path;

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
            return Err(archsig_ir::IrError::invalid(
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

    let (ir_sync, live_facts) = inspect_workspace_sync(global, cwd, &stored.ir_digest, &ev.inputs);
    let stored_facts = extract_stored_facts(&ev.inputs);
    let facts = if stored_facts.is_empty() && !live_facts.is_empty() {
        live_facts
    } else {
        stored_facts
    };

    let mut locations = collect_fact_locations(&facts);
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

    let checks = default_scope_applicability_checks(
        ev.applicability_checks.clone(),
        scope_kind,
        &backends,
        applicability_satisfied,
    );
    let checks_wire: Vec<WireJson> = checks.iter().map(|c| c.to_wire_json()).collect();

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

    let findings = vec![
        Finding {
            id: "explain.1.observed_facts".to_owned(),
            kind: FindingKind::CandidateSolution,
            severity: Severity::Info,
            code: "explain_observed_facts".to_owned(),
            title: format!(
                "観測事実と由来: {} 件 (ir_sync={ir_sync}, sources={})",
                facts.len(),
                locations.len()
            ),
            detail: WireJson::obj([
                ("handle", WireJson::Str(stored.handle.clone())),
                ("command", WireJson::Str(stored.command.clone())),
                (
                    "stored_verdict",
                    WireJson::Str(stored.envelope.verdict.as_str().to_owned()),
                ),
                ("ir_digest", WireJson::Str(stored.ir_digest.clone())),
                ("ir_sync", WireJson::Str(ir_sync.to_owned())),
                ("fact_count", WireJson::Nat(facts.len() as u64)),
                ("facts", WireJson::Arr(facts)),
            ]),
            locations,
        },
        Finding {
            id: "explain.2.applicability".to_owned(),
            kind: FindingKind::CandidateSolution,
            severity: Severity::Info,
            code: "explain_applicability".to_owned(),
            title: format!(
                "適用条件判定: satisfied={applicability_satisfied}, scope={}, freshness={}",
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
            code: "explain_backend_and_evidence".to_owned(),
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
            code: "explain_reevaluation".to_owned(),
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
        "explained `{}` ({}, verdict={}, ir_sync={ir_sync}, verified={reeval_verified}): {}",
        stored.handle,
        stored.command,
        stored.envelope.verdict.as_str(),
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
) -> (&'static str, Vec<WireJson>) {
    let has_ws = global.workspace.is_some()
        || !global.schemas.is_empty()
        || !global.laws.is_empty()
        || !global.maps.is_empty()
        || cwd.join("archsig.workspace").is_file();
    if !has_ws {
        return ("offline", Vec::new());
    }
    let mut discard_stderr = String::new();
    let Ok(mut loaded) = load_workspace_context(global, cwd, &mut discard_stderr) else {
        return ("offline", Vec::new());
    };
    let Ok(ir) = loaded.lower_ir() else {
        return ("offline", Vec::new());
    };
    if ir.ir_digest == stored_digest {
        let (facts, _, _) = collect_observed_facts_for_inputs(&ir, inputs);
        ("matched", facts)
    } else {
        ("drifted", Vec::new())
    }
}

fn extract_stored_facts(inputs: &WireJson) -> Vec<WireJson> {
    let WireJson::Obj(map) = inputs else {
        return Vec::new();
    };
    let Some(WireJson::Arr(items)) = map.get("observed_facts") else {
        return Vec::new();
    };
    items.clone()
}

fn collect_fact_locations(facts: &[WireJson]) -> Vec<SourceLocation> {
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    for fact in facts {
        let Ok(obj) = fact.as_obj("fact") else {
            continue;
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
        let origin_mode = obj
            .get("origin_mode")
            .and_then(|v| v.as_str("origin_mode").ok())
            .and_then(parse_origin_mode)
            .unwrap_or(OriginMode::Observed);
        let origin_kind = obj
            .get("origin_kind")
            .and_then(|v| v.as_str("origin_kind").ok())
            .and_then(parse_origin_kind)
            .unwrap_or(OriginKind::StaticAnalysis);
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
    out
}

fn collect_envelope_locations(env: &archsig_ir::ResponseEnvelope) -> Vec<SourceLocation> {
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
