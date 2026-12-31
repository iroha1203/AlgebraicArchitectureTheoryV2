//! `archsig lock` / `archsig status` 向けの診断 Finding・NextAction 組み立てヘルパ。

use crate::codes::{FindingKind, Severity, SourceFreshness};
use crate::envelope::{Finding, NextAction};
use crate::finding_codes::{DomainFindingCode, FindingCode};
use crate::finding_detail::anchor_drift_detail;
use crate::json_wire::WireJson;
use crate::model::IrStatusSummary;
use archsig_lang::ast::lock::LockSchemaEntry;
use archsig_lang::lock::{AnchorStatus, LockCheckReport, RelocateReport};

pub fn lock_report_findings(rep: &LockCheckReport) -> Vec<Finding> {
    let mut out = Vec::new();
    for (i, m) in rep.schema_mismatches.iter().enumerate() {
        out.push(Finding {
            id: format!("lock.schema.{i}"),
            kind: FindingKind::Violation,
            severity: Severity::Blocking,
            code: FindingCode::Domain(DomainFindingCode::SchemaDigestMismatch),
            title: format!("schema digest mismatch: {m}"),
            detail: WireJson::obj([("schema", WireJson::Str(m.clone()))]),
            locations: Vec::new(),
        });
    }
    for (i, anc) in rep.anchors.iter().enumerate() {
        let (code, sev, title) = match &anc.status {
            AnchorStatus::Fresh => continue,
            AnchorStatus::Unlocked => (
                DomainFindingCode::UnlockedAnchor,
                Severity::Warning,
                format!("unlocked anchor `{}:{}`", anc.path, anc.range_label),
            ),
            AnchorStatus::LineShifted {
                new_start_line,
                new_end_line,
                ..
            } => (
                DomainFindingCode::LineShifted,
                Severity::Blocking,
                format!(
                    "anchor `{}:{}` shifted to {new_start_line}-{new_end_line}",
                    anc.path, anc.range_label
                ),
            ),
            AnchorStatus::StaleContent { .. } => (
                DomainFindingCode::StaleContent,
                Severity::Blocking,
                format!("anchor `{}:{}` content drifted", anc.path, anc.range_label),
            ),
            AnchorStatus::MissingFile => (
                DomainFindingCode::MissingFile,
                Severity::Blocking,
                format!("anchored file `{}` missing", anc.path),
            ),
        };
        out.push(Finding {
            id: format!("lock.anchor.{i}"),
            kind: FindingKind::Violation,
            severity: sev,
            code: FindingCode::Domain(code),
            title,
            detail: anchor_drift_detail(&anc.path, &anc.range_label, Some(&anc.origin_id)),
            locations: Vec::new(),
        });
    }
    for (i, path) in rep.source_metadata_mismatches.iter().enumerate() {
        let already_reported = rep
            .anchors
            .iter()
            .any(|a| a.path == *path && !matches!(a.status, AnchorStatus::Fresh));
        if already_reported {
            continue;
        }
        let origin_id = rep
            .anchors
            .iter()
            .find(|a| a.path == *path)
            .map(|a| a.origin_id.as_str())
            .unwrap_or("lock_source");
        out.push(Finding {
            id: format!("lock.source.{i}"),
            kind: FindingKind::Violation,
            severity: Severity::Blocking,
            code: FindingCode::Domain(DomainFindingCode::StaleContent),
            title: format!(
                "source file `{path}` metadata (digest/bytes) drifted in `archsig.lock`"
            ),
            detail: anchor_drift_detail(path, "file", Some(origin_id)),
            locations: Vec::new(),
        });
    }
    for (i, (p, rng)) in rep.stale_lock_only_anchors.iter().enumerate() {
        out.push(Finding {
            id: format!("lock.orphan.{i}"),
            kind: FindingKind::Violation,
            severity: Severity::Blocking,
            code: FindingCode::Domain(DomainFindingCode::OrphanedLockAnchor),
            title: format!("orphaned anchor `{p}:{rng}` in `archsig.lock`"),
            detail: anchor_drift_detail(p, rng, None),
            locations: Vec::new(),
        });
    }
    out
}

pub fn lock_missing_finding() -> Finding {
    Finding {
        id: "lock.missing".to_owned(),
        kind: FindingKind::Violation,
        severity: Severity::Blocking,
        code: FindingCode::Domain(DomainFindingCode::LockMissing),
        title: "`archsig.lock` does not exist".to_owned(),
        detail: WireJson::obj([("lock_present", WireJson::Bool(false))]),
        locations: Vec::new(),
    }
}

pub fn relocate_skipped_findings(rep: &RelocateReport) -> Vec<Finding> {
    rep.skipped
        .iter()
        .enumerate()
        .map(|(i, (p, rng, st))| Finding {
            id: format!("relocate.skip.{i}"),
            kind: FindingKind::Violation,
            severity: Severity::Warning,
            code: FindingCode::Domain(DomainFindingCode::RelocateSkipped),
            title: format!("skipped `{p}:{rng}` ({})", st.human_label()),
            detail: anchor_drift_detail(p, rng, None),
            locations: Vec::new(),
        })
        .collect()
}

pub fn lock_drift_next_actions(rep: &LockCheckReport) -> Vec<NextAction> {
    let mut next_actions = Vec::new();
    let has_unlocked = rep
        .anchors
        .iter()
        .any(|a| matches!(a.status, AnchorStatus::Unlocked));
    let has_shifted = rep
        .anchors
        .iter()
        .any(|a| matches!(a.status, AnchorStatus::LineShifted { .. }));
    let stale_anchors: Vec<String> = rep
        .anchors
        .iter()
        .filter(|a| matches!(a.status, AnchorStatus::StaleContent { .. }))
        .map(|a| format!("{}:{}", a.path, a.range_label))
        .collect();
    let has_stale = !stale_anchors.is_empty();
    let has_missing_file = rep
        .anchors
        .iter()
        .any(|a| matches!(a.status, AnchorStatus::MissingFile));

    if !rep.lock_present || has_unlocked {
        next_actions.push(NextAction::RunCommand {
            command: "archsig lock".to_owned(),
            reason: "create or update `archsig.lock`".to_owned(),
        });
    }
    if has_shifted {
        next_actions.push(NextAction::RunCommand {
            command: "archsig lock --relocate".to_owned(),
            reason: "relocate line-shifted source anchors".to_owned(),
        });
    }
    if has_stale {
        next_actions.push(NextAction::AskHuman {
            gate: crate::codes::HumanGate::ConfirmObservation,
            options: vec![
                "reobserve_drifted_slices".to_owned(),
                "approve_anchored_rehash".to_owned(),
            ],
            reason: format!(
                "source content drifted on {} anchor(s); inspect changes before approving anchored rehash",
                stale_anchors.len()
            ),
        });
        for anchor_spec in &stale_anchors {
            let quoted = quote_shell_arg_posix(anchor_spec);
            next_actions.push(NextAction::RunCommand {
                command: format!("archsig lock --rehash --anchor {quoted}"),
                reason: format!(
                    "rehash `{anchor_spec}` only after verifying observed facts still match the modified source"
                ),
            });
        }
    }
    if !rep.stale_lock_only_anchors.is_empty() {
        let orphan_list: Vec<String> = rep
            .stale_lock_only_anchors
            .iter()
            .map(|(p, rng)| format!("{p}:{rng}"))
            .collect();
        next_actions.push(NextAction::AskHuman {
            gate: crate::codes::HumanGate::ConfirmObservation,
            options: vec!["prune_orphaned_lock_entries".to_owned()],
            reason: format!(
                "orphaned lock entry/entries ({}) no longer exist in `.archmap`; review drift and run `archsig lock --rehash` once confirmed",
                orphan_list.join(", ")
            ),
        });
    }
    if !rep.schema_mismatches.is_empty() {
        let any_source_drift = rep
            .anchors
            .iter()
            .any(|a| !matches!(a.status, AnchorStatus::Fresh | AnchorStatus::Unlocked))
            || !rep.source_metadata_mismatches.is_empty()
            || !rep.stale_lock_only_anchors.is_empty();
        let reason = if any_source_drift {
            format!(
                "schema digest changed for {}; resolve or review drifted source anchors and schema impact before running `archsig lock --rehash`",
                rep.schema_mismatches.join(", ")
            )
        } else {
            format!(
                "schema digest changed for {} (0 drifted source anchors); after reviewing schema impact, run `archsig lock --rehash`",
                rep.schema_mismatches.join(", ")
            )
        };
        next_actions.push(NextAction::AskHuman {
            gate: crate::codes::HumanGate::ConfirmObservation,
            options: vec!["review_schema_change_and_rehash".to_owned()],
            reason,
        });
    }
    if has_missing_file {
        next_actions.push(NextAction::RunCommand {
            command: "archsig lock --check".to_owned(),
            reason: "anchored source file is missing; restore the file or update archmap origins"
                .to_owned(),
        });
    }
    if rep.has_drift_on_locked() {
        next_actions.push(NextAction::RunCommand {
            command: "archsig diff --impact".to_owned(),
            reason: "compute exact affected law declarations".to_owned(),
        });
    }
    next_actions
}

pub fn workspace_status_finding(
    summary: &IrStatusSummary,
    schemas: &[LockSchemaEntry],
    freshness: SourceFreshness,
) -> Finding {
    let schemas_json: Vec<WireJson> = schemas
        .iter()
        .map(|s| {
            WireJson::obj([
                ("name", WireJson::Str(s.name.clone())),
                ("version", WireJson::Nat(s.version)),
                ("digest", WireJson::Str(s.digest.clone())),
            ])
        })
        .collect();
    let decls_json: Vec<WireJson> = summary
        .declarations
        .iter()
        .map(|(kind, qname)| {
            WireJson::obj([
                ("kind", WireJson::Str(kind.as_str().to_owned())),
                ("qname", WireJson::Str(qname.clone())),
            ])
        })
        .collect();
    let snaps_json: Vec<WireJson> = summary
        .snapshots
        .iter()
        .map(|s| WireJson::Str(s.clone()))
        .collect();

    Finding {
        id: "status.summary".to_owned(),
        kind: FindingKind::CandidateSolution,
        severity: Severity::Info,
        code: FindingCode::Domain(DomainFindingCode::WorkspaceStatus),
        title: format!(
            "{} snapshot(s), {} law declaration(s), {} missing slot(s)",
            summary.snapshots.len(),
            decls_json.len(),
            summary.missing_slots.len()
        ),
        detail: WireJson::obj([
            ("ir_digest", WireJson::Str(summary.ir_digest.clone())),
            ("schemas", WireJson::Arr(schemas_json)),
            ("snapshots", WireJson::Arr(snaps_json)),
            ("declarations", WireJson::Arr(decls_json)),
            ("freshness", WireJson::Str(freshness.as_str().to_owned())),
        ]),
        locations: Vec::new(),
    }
}

fn quote_shell_arg_posix(raw: &str) -> String {
    let is_safe_bare = !raw.is_empty()
        && raw.chars().all(|c| {
            c.is_ascii_alphanumeric()
                || matches!(c, '_' | '.' | '/' | ':' | '@' | '%' | '+' | '=' | ',' | '-')
        });
    if is_safe_bare {
        raw.to_owned()
    } else {
        format!("'{}'", raw.replace('\'', "'\\''"))
    }
}
