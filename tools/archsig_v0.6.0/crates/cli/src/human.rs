//! 全コマンド共通 `-H` / `--human` 単一レンダラ（`results.md §4`）。

use archsig_ir::{EvidenceDoc, NextAction, ResponseEnvelope, WireJson, WireJsonExt};
use std::fmt::Write;

pub(crate) fn render_human(env: &ResponseEnvelope, full_evidence: Option<&EvidenceDoc>) -> String {
    let mut out = String::new();
    let verdict_tag = env.verdict.as_str().to_ascii_uppercase();
    if let Some(h) = &env.handle {
        let _ = writeln!(
            out,
            "[{verdict_tag}] {} ({h}) — exit {}",
            env.command, env.exit_code
        );
    } else {
        let _ = writeln!(
            out,
            "[{verdict_tag}] {} — exit {}",
            env.command, env.exit_code
        );
    }
    let _ = writeln!(out, "Summary: {}", env.summary);
    if let Some(ik) = env.interrupt_kind {
        let _ = writeln!(out, "Interrupt: {}", ik.as_str());
    }

    if !env.findings.is_empty() {
        let _ = writeln!(out, "\nFindings ({}):", env.findings.len());
        for (i, f) in env.findings.iter().enumerate() {
            let _ = writeln!(
                out,
                "  {}. [{} / {}] {} ({})",
                i + 1,
                f.kind.as_str(),
                f.severity.as_str(),
                f.title,
                f.code
            );
            for loc in &f.locations {
                let _ = writeln!(
                    out,
                    "     at {}:{}-{} [{} / {}]",
                    loc.path,
                    loc.line_start,
                    loc.line_end,
                    loc.origin_mode.as_str(),
                    loc.origin_kind.as_str()
                );
            }
            if let WireJson::Obj(dmap) = &f.detail
                && !dmap.is_empty()
            {
                if let Some(WireJson::Arr(modes)) = dmap.get("modes") {
                    for m in modes {
                        if let WireJson::Obj(mo) = m {
                            let mname = mo.get("mode").map_or("", |v| match v {
                                WireJson::Str(s) => s.as_str(),
                                _ => "",
                            });
                            let mopts = mo.get("options").map_or("", |v| match v {
                                WireJson::Str(s) => s.as_str(),
                                _ => "",
                            });
                            let _ = writeln!(out, "     mode [{mname}]: {mopts}");
                        }
                    }
                } else {
                    let pairs: Vec<String> = dmap
                        .iter()
                        .map(|(k, v)| format!("{k}={}", compact_wire(v)))
                        .collect();
                    let _ = writeln!(out, "     detail: {}", pairs.join(", "));
                }
            }
        }
    }

    if !env.candidates.is_empty() {
        let _ = writeln!(out, "\nCandidates ({}):", env.candidates.len());
        for c in &env.candidates {
            let cost_str = c
                .cost
                .as_deref()
                .map(|x| format!(" (cost={x})"))
                .unwrap_or_default();
            let _ = writeln!(out, "  #{}: [{}] {}{}", c.index, c.kind, c.label, cost_str);
            if let WireJson::Obj(pmap) = &c.payload
                && let Some(WireJson::Arr(assigns)) = pmap.get("assignments")
                && !assigns.is_empty()
            {
                let mut diffs = Vec::with_capacity(assigns.len());
                for a in assigns {
                    if let WireJson::Obj(ao) = a {
                        let s = ao.get("subject").map(compact_wire).unwrap_or_default();
                        let f = ao.get("field").map(compact_wire).unwrap_or_default();
                        let v = ao.get("value").map(compact_wire).unwrap_or_default();
                        if !s.is_empty() && !f.is_empty() {
                            diffs.push(format!("{s}.{f}={v}"));
                        }
                    }
                }
                if !diffs.is_empty() {
                    let _ = writeln!(out, "     changes: {}", diffs.join(", "));
                }
            }
        }
    }

    if !env.missing_slots.is_empty() {
        let _ = writeln!(out, "\nMissing Slots ({}):", env.missing_slots.len());
        for ms in &env.missing_slots {
            let _ = writeln!(
                out,
                "  - @{}/{} . {} ({})",
                ms.snapshot, ms.subject, ms.field, ms.field_type
            );
        }
    }

    if !env.next_actions.is_empty() {
        let _ = writeln!(out, "\nNext Actions ({}):", env.next_actions.len());
        for act in &env.next_actions {
            match act {
                NextAction::RunCommand { command, reason } => {
                    let _ = writeln!(out, "  - [run_command] {command}\n    {reason}");
                }
                NextAction::RecordObservation {
                    snapshot,
                    subject,
                    field,
                    reason,
                    ..
                } => {
                    let _ = writeln!(
                        out,
                        "  - [record_observation] @{snapshot}/{subject}.{field}\n    {reason}"
                    );
                }
                NextAction::RunTla { command, reason } => {
                    let _ = writeln!(out, "  - [run_tla] {command}\n    {reason}");
                }
                NextAction::AdjustLimit {
                    limit_name,
                    current,
                    observed,
                    command,
                } => {
                    let _ = writeln!(
                        out,
                        "  - [adjust_limit] {limit_name} (current={current}, observed={observed}): {command}"
                    );
                }
                NextAction::AskHuman {
                    gate,
                    options,
                    reason,
                } => {
                    let _ = writeln!(
                        out,
                        "  - [ask_human: {}] options=[{}]\n    {reason}",
                        gate.as_str(),
                        options.join(", ")
                    );
                }
            }
        }
    }

    if !env.issues.is_empty() {
        let _ = writeln!(out, "\nIssues ({}):", env.issues.len());
        for iss in &env.issues {
            let loc = match (&iss.path, iss.line, iss.col) {
                (Some(p), Some(l), Some(c)) => format!(" ({p}:{l}:{c})"),
                (Some(p), Some(l), None) => format!(" ({p}:{l})"),
                (Some(p), None, _) => format!(" ({p})"),
                _ => String::new(),
            };
            let _ = writeln!(out, "  - [{}]{loc} {}", iss.code, iss.message);
        }
    }

    if let Some(ps) = &env.proof_scope {
        let backends: Vec<&str> = ps.backends_used.iter().map(|b| b.as_str()).collect();
        let _ = writeln!(
            out,
            "\nScope: {} | backends=[{}] | freshness={} | bounded={} | verified={}",
            ps.scope_kind.as_str(),
            backends.join(", "),
            ps.source_freshness.as_str(),
            ps.bounded,
            ps.reevaluation_verified
        );
    }

    if let (Some(er), Some(h)) = (&env.evidence_ref, &env.handle) {
        let _ = writeln!(
            out,
            "Evidence: {er} (inspect via `archsig show {h} --evidence`)"
        );
    }
    if let Some(ev) = full_evidence {
        let _ = writeln!(
            out,
            "Full Evidence: ir_digest={} | checks={} | certs={}",
            ev.ir_digest,
            ev.applicability_checks.len(),
            ev.certificates.len()
        );
    }

    out.trim_end().to_owned()
}

fn compact_wire(v: &WireJson) -> String {
    match v {
        WireJson::Null => "null".to_owned(),
        WireJson::Bool(b) => b.to_string(),
        WireJson::Int(i) => i.to_string(),
        WireJson::Nat(n) => n.to_string(),
        WireJson::Str(s) => s.clone(),
        WireJson::Arr(_) | WireJson::NodeReferences(_) | WireJson::Obj(_) => {
            v.to_canonical_json_line()
        }
    }
}
