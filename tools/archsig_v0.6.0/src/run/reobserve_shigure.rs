//! `archsig reobserve` の SHIGURE / 混在ステージ対応（状態変化・差分スロット・AAT 19.3 SNF 再利用）。

use super::unified::{self, ShigureExecRecord, UnifiedStageOutput};
use super::{Io, Outcome, ReobserveArgs, Signals, output};
use archsig_common::canonical::{Json, JsonObject};
use archsig_common::control::Control;
use archsig_input::archmap::{CheckedArchMap, Slot};
use archsig_input::input::CheckedInputs;
use archsig_input::result::{ResultIssue, Status, exit_code};
use archsig_shigure::bridge::{compute_linear_snf_reuse, lower_reading_revision};
use archsig_shigure::ir::result::Verdict;
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn execute(
    io: &mut dyn Io,
    signals: &mut dyn Signals,
    args: &ReobserveArgs,
    control: &Control,
) -> Outcome {
    if args.alignment.is_some() {
        return output::without_result(
            signals,
            Status::Invalid,
            vec![ResultIssue::Usage {
                argument: "--alignment".to_owned(),
                message: "SHIGURE reobserve does not accept `--alignment`; align subjects via `bind.<Name>=@Snapshot/Subject` or `@Snapshot/Subject.field`".to_owned(),
            }],
        );
    }
    let need_saved = args.current.inputs.out.is_some();
    let prev = match unified::execute_stage_captured(&args.previous, signals, control, need_saved) {
        Ok(s) => s,
        Err(outcome) => return stage_error_outcome(outcome, "previous"),
    };
    let mut curr_interrupted_issues: Vec<Json> = Vec::new();
    let curr = if control.stop_reason().is_some() || prev.status == Status::Interrupted {
        None
    } else {
        crate::cli::emit_progress("reobserve: evaluating previous and current SHIGURE stages");
        match unified::execute_stage_captured(&args.current, signals, control, need_saved) {
            Ok(s) => Some(s),
            Err(outcome)
                if outcome.status == Status::Interrupted || control.stop_reason().is_some() =>
            {
                curr_interrupted_issues = stage_error_outcome(outcome, "current")
                    .issues
                    .into_iter()
                    .filter(|iss| !(control.stop_reason().is_some() && is_cancelled_issue(iss)))
                    .collect();
                None
            }
            Err(outcome) => return stage_error_outcome(outcome, "current"),
        }
    };

    let (delta_slots, transitions, snf_reuse, mut status, mut code, curr_issues) = match &curr {
        Some(curr) => {
            let delta = compute_delta_slots(prev.checked.archmap(), curr.checked.archmap());
            let (tr, snf) = if curr.status == Status::Interrupted || control.stop_reason().is_some()
            {
                (Vec::new(), Vec::new())
            } else {
                compute_shigure_diff(&prev, curr, control)
            };
            let (st, cd) = combine_stage_status(&prev, curr);
            (delta, tr, snf, st, cd, curr.issues.clone())
        }
        None => (
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Status::Interrupted,
            prev.exit_code.max(75),
            curr_interrupted_issues,
        ),
    };
    let mut issues = match &curr {
        Some(_) if !matches!(prev.status, Status::Interrupted | Status::Error) => curr_issues,
        _ => {
            let mut merged = prev.issues.clone();
            merged.extend(curr_issues);
            merged
        }
    };
    let frozen = signals.freeze();
    if let Some(sig) = control.stop_reason().or(frozen) {
        status = Status::Interrupted;
        code = exit_code(status, Some(sig), &[]);
        let sig_issue = sig.issue();
        if !issues.iter().any(is_cancelled_issue) {
            issues.push(sig_issue);
        }
    }
    output::sort_issues(&mut issues);
    output::dedup_issues(&mut issues);

    let shigure_report = Json::obj([
        ("transitions", Json::Arr(transitions)),
        ("delta_slots", Json::Arr(delta_slots)),
        ("snf_reuse", Json::Arr(snf_reuse)),
    ]);

    let mut summary = JsonObject::from([
        (
            "format".into(),
            Json::str("archsig.reobservation.summary/1"),
        ),
        ("semantics".into(), Json::str(archsig_input::law::SEMANTICS)),
        ("status".into(), Json::str(status.wire())),
        ("exit_code".into(), Json::Nat(u64::from(code))),
        ("issues".into(), Json::Arr(issues.clone())),
        ("previous".into(), prev.summary.clone()),
        ("shigure".into(), shigure_report.clone()),
    ]);
    if let Some(curr) = &curr {
        summary.insert("current".into(), curr.summary.clone());
    }
    let summary_json = Json::Obj(summary);

    let outcome = Outcome {
        status,
        exit_code: code,
        result: args
            .current
            .inputs
            .out
            .as_ref()
            .map(|p| p.join("result.json")),
        summary: Some(summary_json),
        issues: issues.clone(),
        snippets: Vec::new(),
    };

    let Some(out) = args.current.inputs.out.as_deref() else {
        return outcome;
    };

    let mut files: Vec<(String, &[u8])> = Vec::new();
    let prev_saved = saved_stage(&prev, "previous", &mut files);
    let mut doc_fields = JsonObject::from([
        ("format".into(), Json::str("archsig.reobservation/1")),
        ("semantics".into(), Json::str(archsig_input::law::SEMANTICS)),
        ("status".into(), Json::str(status.wire())),
        ("exit_code".into(), Json::Nat(u64::from(code))),
        ("issues".into(), Json::Arr(issues)),
        ("previous".into(), prev_saved),
        ("shigure".into(), shigure_report),
    ]);
    if let Some(curr) = &curr {
        doc_fields.insert("current".into(), saved_stage(curr, "current", &mut files));
    }
    let document = Json::Obj(doc_fields);
    let copies: Vec<(&str, &[u8])> = files.iter().map(|(k, v)| (k.as_str(), *v)).collect();
    output::publish(io, out, document, &copies, outcome)
}

fn combine_stage_status(prev: &UnifiedStageOutput, curr: &UnifiedStageOutput) -> (Status, u8) {
    if prev.status == Status::Interrupted || curr.status == Status::Interrupted {
        (
            Status::Interrupted,
            curr.exit_code.max(prev.exit_code).max(75),
        )
    } else if prev.status == Status::Error || curr.status == Status::Error {
        (Status::Error, 70)
    } else {
        // 入力・対応が有効な場合、終了状態は現在の回答に従う（execution.md §再観測）。
        (curr.status, curr.exit_code)
    }
}

fn stage_error_outcome(mut outcome: Outcome, stage: &str) -> Outcome {
    for issue in &mut outcome.issues {
        if let Json::Obj(fields) = issue {
            fields.insert("stage".into(), Json::str(stage));
        }
    }
    outcome
}

fn saved_stage<'a>(
    stage: &'a UnifiedStageOutput,
    name: &str,
    files: &mut Vec<(String, &'a [u8])>,
) -> Json {
    let inputs = saved_inputs(&stage.checked, name, files);
    let mut obj = JsonObject::from([
        ("inputs".into(), inputs),
        ("status".into(), Json::str(stage.status.wire())),
        ("exit_code".into(), Json::Nat(u64::from(stage.exit_code))),
        ("requests".into(), Json::Arr(stage.requests.clone())),
        ("answers".into(), Json::Arr(stage.answers.clone())),
        ("nodes".into(), Json::Arr(stage.nodes.clone())),
        ("issues".into(), Json::Arr(stage.issues.clone())),
    ]);
    if !stage.warnings.is_empty() {
        obj.insert("warnings".into(), Json::Arr(stage.warnings.clone()));
    }
    Json::Obj(obj)
}

fn saved_inputs<'a>(
    inputs: &'a CheckedInputs,
    name: &str,
    files: &mut Vec<(String, &'a [u8])>,
) -> Json {
    let sources = inputs.sources();
    let mut identities = inputs.inputs().to_vec();
    for identity in &mut identities {
        let (path, bytes) = match identity.id.as_str() {
            "law" => (format!("inputs/{name}.law"), sources.law().bytes()),
            "archmap" => (
                format!("inputs/{name}.archmap.json"),
                sources.archmap().bytes(),
            ),
            id => {
                let index = id
                    .trim_start_matches("definition")
                    .parse::<usize>()
                    .expect("checked definition ID");
                (
                    format!("inputs/definitions/{name}-{index}.json"),
                    sources.definitions()[index].bytes(),
                )
            }
        };
        identity.path = Some(path.clone());
        files.push((path, bytes));
    }
    Json::Arr(identities.iter().map(|i| i.wire()).collect())
}

fn collect_archmap_slots(
    archmap: &CheckedArchMap,
) -> BTreeMap<(String, String, String), Option<String>> {
    let mut out = BTreeMap::new();
    for snap in archmap.snapshots() {
        for subj in &snap.subjects {
            for field in &subj.fields {
                let val_opt = match &field.slot {
                    Slot::Missing => None,
                    Slot::Known { value, .. } => Some(format!("{value:?}")),
                };
                out.insert(
                    (
                        snap.id.clone(),
                        subj.id.clone(),
                        field.name.as_str().to_owned(),
                    ),
                    val_opt,
                );
            }
        }
    }
    out
}

fn compute_delta_slots(prev: &CheckedArchMap, curr: &CheckedArchMap) -> Vec<Json> {
    let before = collect_archmap_slots(prev);
    let after = collect_archmap_slots(curr);
    let keys: BTreeSet<&(String, String, String)> = before.keys().chain(after.keys()).collect();
    let mut deltas = Vec::new();
    for key in keys {
        let b = before.get(key).cloned().flatten();
        let a = after.get(key).cloned().flatten();
        let change = match (&b, &a) {
            (None, Some(_)) => "observed",
            (Some(_), None) => "missing",
            (Some(x), Some(y)) if x != y => "modified",
            _ => continue,
        };
        deltas.push(Json::obj([
            ("snapshot", Json::str(&key.0)),
            ("subject", Json::str(&key.1)),
            ("field", Json::str(&key.2)),
            ("change", Json::str(change)),
        ]));
    }
    deltas
}

fn verdict_wire(out: Option<&archsig_shigure::ir::result::ShigureOutcome>) -> &'static str {
    match out.map(|o| &o.verdict) {
        Some(Verdict::Established) => "established",
        Some(Verdict::Refuted) => "refuted",
        Some(Verdict::Undetermined(_)) | None => "undetermined",
    }
}

fn compute_shigure_diff(
    prev: &UnifiedStageOutput,
    curr: &UnifiedStageOutput,
    control: &Control,
) -> (Vec<Json>, Vec<Json>) {
    let prev_by_id: BTreeMap<&str, &ShigureExecRecord> = prev
        .shigure_records
        .iter()
        .map(|r| (r.id.as_str(), r))
        .collect();
    let curr_by_id: BTreeMap<&str, &ShigureExecRecord> = curr
        .shigure_records
        .iter()
        .map(|r| (r.id.as_str(), r))
        .collect();
    let all_ids: BTreeSet<&str> = prev_by_id
        .keys()
        .chain(curr_by_id.keys())
        .copied()
        .collect();

    let mut transitions = Vec::new();
    let mut snf_reuse = Vec::new();

    for id in all_ids {
        let p_rec = prev_by_id.get(id).copied();
        let c_rec = curr_by_id.get(id).copied();
        let p_status = p_rec.map_or("absent", |r| verdict_wire(r.outcome.as_ref()));
        let c_status = c_rec.map_or("absent", |r| verdict_wire(r.outcome.as_ref()));
        transitions.push(Json::obj([
            ("id", Json::str(id)),
            ("previous_status", Json::str(p_status)),
            ("current_status", Json::str(c_status)),
            ("changed", Json::Bool(p_status != c_status)),
        ]));

        if let Some(c_rec) = c_rec
            && let Some(rev) = c_rec
                .outcome
                .as_ref()
                .and_then(|o| o.revision.as_ref())
                .and_then(|r| r.snf_reuse.as_ref())
        {
            snf_reuse.push(Json::obj([
                ("id", Json::str(id)),
                ("reading", Json::str(&c_rec.reading_name)),
                ("reused_snf", Json::Bool(rev.reused_snf)),
                ("umv_verified", Json::Bool(rev.umv_verified)),
                ("reeval_verified", Json::Bool(rev.reeval.matched)),
            ]));
            continue;
        }

        if let (Some(p_rec), Some(c_rec)) = (p_rec, c_rec) {
            if let (Some(b_sys), Some(a_sys)) = (&p_rec.linear_system, &c_rec.linear_system)
                && let Some((reused_snf, umv_verified, reeval_verified)) =
                    compute_linear_snf_reuse(b_sys, a_sys)
            {
                snf_reuse.push(Json::obj([
                    ("id", Json::str(id)),
                    ("reading", Json::str(&c_rec.reading_name)),
                    ("reused_snf", Json::Bool(reused_snf)),
                    ("umv_verified", Json::Bool(umv_verified)),
                    ("reeval_verified", Json::Bool(reeval_verified)),
                ]));
                continue;
            }
            if control.stop_reason().is_some() {
                break;
            }
            if p_rec.reading_name == c_rec.reading_name
                && let archsig_shigure::bridge::BridgeOutcome::Lowered(rev_task) =
                    lower_reading_revision(
                        &prev.checked,
                        &curr.checked,
                        &c_rec.reading_name,
                        p_rec.snapshot.as_deref(),
                        c_rec.snapshot.as_deref(),
                        &p_rec.bindings,
                        &c_rec.bindings,
                    )
            {
                let rev_out = archsig_shigure::control::with_active_control(control, || {
                    archsig_shigure::solver::solve_revision_task(&rev_task)
                });
                if control.stop_reason().is_some() {
                    break;
                }
                if let Some(rev) = rev_out.revision.as_ref().and_then(|r| r.snf_reuse.as_ref()) {
                    snf_reuse.push(Json::obj([
                        ("id", Json::str(id)),
                        ("reading", Json::str(&c_rec.reading_name)),
                        ("reused_snf", Json::Bool(rev.reused_snf)),
                        ("umv_verified", Json::Bool(rev.umv_verified)),
                        ("reeval_verified", Json::Bool(rev.reeval.matched)),
                    ]));
                }
            }
        }
    }

    (transitions, snf_reuse)
}

fn is_cancelled_issue(issue: &Json) -> bool {
    matches!(
        issue,
        Json::Obj(fields) if fields.get("code") == Some(&Json::str("cancelled"))
    )
}
