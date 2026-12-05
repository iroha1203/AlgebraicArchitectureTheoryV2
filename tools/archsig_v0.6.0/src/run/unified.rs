//! Observed 問い・SHIGURE 問い・`needed($shigure_id)` の統合実行オーケストレータ（AC2）。

mod extract;

use crate::run::shigure::{
    self, DepRef, ParsedShigureRequest, ResolvedShigurePayload, ResolvedShigureRequest,
    ShigureCliQuery, silenced_outcome,
};
use crate::run::{Io, Outcome, RunArgs, Signals, output, read};
use archsig_common::canonical::{Json, JsonObject};
use archsig_common::control::{Checkpoint, Control};
use archsig_computation::observed::{
    DeliveryFailure, PrepareFailure, evaluate_for_delivery, prepare_observed,
    request::check_request_syntax,
};
use archsig_input::input::{CheckedInputs, InputSources, InputStatus, check_inputs};
use archsig_input::result::{ResultIssue, Signal, Status, exit_code};
use archsig_shigure::bridge::ExtractedLinearSystem;
use archsig_shigure::convert::ShigureBindings;
use archsig_shigure::ir::result::{ShigureOutcome, SilenceReason, Verdict};
use extract::{
    build_needed_shigure_entry, detect_cycle, extract_architecture_overrides,
    extract_observed_scalar, extract_shigure_scalar, node_lookup, scan_dollar_deps,
    topological_order,
};
use std::collections::{BTreeMap, BTreeSet};

pub(super) enum AskEntry {
    Shigure(ParsedShigureRequest),
    NeededShigure {
        id: String,
        text: String,
        target_id: String,
    },
    Observed {
        id: String,
        text: String,
        deps: Vec<String>,
    },
}

impl AskEntry {
    fn id(&self) -> &str {
        match self {
            AskEntry::Shigure(r) => &r.id,
            AskEntry::NeededShigure { id, .. } => id,
            AskEntry::Observed { id, .. } => id,
        }
    }

    fn deps(&self) -> &[String] {
        match self {
            AskEntry::Shigure(r) => &r.dependencies,
            AskEntry::NeededShigure { target_id, .. } => std::slice::from_ref(target_id),
            AskEntry::Observed { deps, .. } => deps,
        }
    }
}

pub(super) struct ShigureExecRecord {
    pub(super) id: String,
    pub(super) reading_name: String,
    pub(super) snapshot: Option<String>,
    pub(super) bindings: ShigureBindings,
    pub(super) outcome: Option<ShigureOutcome>,
    pub(super) linear_system: Option<ExtractedLinearSystem>,
}

pub(super) struct UnifiedStageOutput {
    pub(super) checked: CheckedInputs,
    pub(super) status: Status,
    pub(super) exit_code: u8,
    pub(super) summary: Json,
    pub(super) requests: Vec<Json>,
    pub(super) answers: Vec<Json>,
    pub(super) nodes: Vec<Json>,
    pub(super) issues: Vec<Json>,
    pub(super) warnings: Vec<Json>,
    pub(super) shigure_records: Vec<ShigureExecRecord>,
    pub(super) frozen: Option<archsig_input::result::Signal>,
}

pub(super) fn run_unified_validated(
    io: &mut dyn Io,
    signals: &mut dyn Signals,
    args: &RunArgs,
    control: &Control,
) -> Outcome {
    let stage = match execute_stage_captured(args, signals, control, args.inputs.out.is_some()) {
        Ok(s) => s,
        Err(outcome) => return outcome,
    };

    if stage.status == Status::Interrupted && !summary_has_completed_answer(&stage.summary) {
        return output::notify(
            signals,
            Status::Interrupted,
            75,
            control.stop_reason().or(stage.frozen),
            stage.issues,
        );
    }

    let Some(out) = &args.inputs.out else {
        return Outcome {
            status: stage.status,
            exit_code: stage.exit_code,
            result: None,
            issues: stage.issues,
            summary: Some(stage.summary),
            snippets: Vec::new(),
        };
    };

    shigure::deliver::publish_shigure_document(
        io,
        out,
        &stage.checked,
        stage.status,
        stage.exit_code,
        stage.summary,
        stage.requests,
        stage.answers,
        stage.nodes,
        stage.issues,
        stage.warnings,
    )
}

pub(super) fn execute_stage_captured(
    args: &RunArgs,
    signals: &mut dyn Signals,
    control: &Control,
    need_saved: bool,
) -> Result<UnifiedStageOutput, Outcome> {
    let entries = parse_and_validate_unified(&args.asks, signals, control)?;
    let obs_texts: Vec<&str> = entries
        .iter()
        .filter_map(|e| match e {
            AskEntry::Observed { text, .. } => Some(text.as_str()),
            _ => None,
        })
        .collect();
    if !obs_texts.is_empty()
        && let Err(err) = check_request_syntax(&obs_texts, control)
    {
        return Err(observed_request_failure(signals, err, control));
    }

    let map_path = args.inputs.archmap.as_ref().expect("検査済みrunのArchMap");
    let mut io_issues = Vec::new();
    let definitions: Vec<Vec<u8>> = args
        .inputs
        .atom_definitions
        .iter()
        .filter_map(|p| read(p, &mut io_issues))
        .collect();
    let law_bytes = read(&args.inputs.law, &mut io_issues);
    let map_bytes = read(map_path, &mut io_issues);
    if !io_issues.is_empty() {
        return Err(output::without_result(signals, Status::Error, io_issues));
    }
    let sources = InputSources::from_bytes(
        definitions.clone(),
        law_bytes.clone().expect("読込成功を確認したLaw"),
        map_bytes.clone().expect("読込成功を確認したArchMap"),
    );

    let checked = check_inputs(sources, control).map_err(|failure| {
        let (status, code) = match failure.status() {
            InputStatus::Invalid => (Status::Invalid, 65),
            InputStatus::Unsupported => (Status::Unsupported, 69),
            InputStatus::Interrupted => (Status::Interrupted, 75),
            InputStatus::Error => (Status::Error, 70),
        };
        let mut outcome = output::notify(
            signals,
            status,
            code,
            control.stop_reason(),
            failure.issues().to_vec(),
        );
        crate::run::diagnostics::decorate_outcome_with_sources(&mut outcome, failure.sources());
        outcome
    })?;

    let mut warnings = Vec::new();
    let has_shigure = entries
        .iter()
        .any(|e| matches!(e, AskEntry::Shigure(_) | AskEntry::NeededShigure { .. }));
    if has_shigure && args.reuse.is_some() {
        warnings.push(
            ResultIssue::Usage {
                argument: "--reuse".to_owned(),
                message:
                    "SHIGURE queries do not reuse cached results; recomputing from current inputs"
                        .to_owned(),
            }
            .wire(),
        );
    }

    let obs_indices: Vec<usize> = entries
        .iter()
        .enumerate()
        .filter_map(|(i, e)| matches!(e, AskEntry::Observed { .. }).then_some(i))
        .collect();
    let obs_texts: Vec<&str> = obs_indices
        .iter()
        .map(|&i| match &entries[i] {
            AskEntry::Observed { text, .. } => text.as_str(),
            _ => unreachable!(),
        })
        .collect();

    let mut obs_summary_by_id: BTreeMap<String, Json> = BTreeMap::new();
    let mut obs_req_by_id: BTreeMap<String, Json> = BTreeMap::new();
    let mut obs_ans_by_id: BTreeMap<String, Json> = BTreeMap::new();
    let mut obs_nodes: Vec<Json> = Vec::new();
    let mut top_issues: Vec<Json> = Vec::new();
    let mut obs_has_refuted = false;
    let mut obs_has_undetermined = false;
    let mut obs_has_error = false;
    let mut obs_interrupted = false;

    if !obs_texts.is_empty() {
        let obs_sources = InputSources::from_bytes(
            definitions,
            law_bytes.expect("Law bytes"),
            map_bytes.expect("ArchMap bytes"),
        );
        let prepared = match prepare_observed(obs_sources, &obs_texts, control) {
            Ok(p) => p,
            Err(PrepareFailure::Requests { failure, .. }) => {
                return Err(observed_request_failure(signals, failure, control));
            }
            Err(PrepareFailure::Inputs(failure)) => {
                if failure.status() == InputStatus::Interrupted {
                    return Err(output::notify(
                        signals,
                        Status::Interrupted,
                        75,
                        control.stop_reason(),
                        failure.issues().to_vec(),
                    ));
                }
                return Err(output::without_result(
                    signals,
                    Status::Error,
                    vec![ResultIssue::Internal {
                        operation: "run".to_owned(),
                        message: "observed input preparation failed unexpectedly".to_owned(),
                    }],
                ));
            }
        };
        let eval = match evaluate_for_delivery(prepared, control) {
            Ok(r) => r,
            Err(DeliveryFailure::NotImplemented { partial, .. }) => *partial,
            Err(DeliveryFailure::Prepare(_)) => {
                return Err(output::without_result(
                    signals,
                    Status::Error,
                    vec![ResultIssue::Internal {
                        operation: "run".to_owned(),
                        message: "observed evaluation preparation repeated".to_owned(),
                    }],
                ));
            }
        };
        match eval.status() {
            "partial" => obs_has_undetermined = true,
            "interrupted" => obs_interrupted = true,
            "complete" => {}
            _ => obs_has_error = true,
        }
        if eval.has_refuted_answer() {
            obs_has_refuted = true;
        }
        let sum_wire = eval.summary_wire(eval.status(), 0, &[]);
        if let Json::Obj(sfields) = &sum_wire
            && let Some(Json::Arr(sanswers)) = sfields.get("answers")
        {
            for ans in sanswers {
                if let Json::Obj(af) = ans
                    && let Some(Json::Str(id)) = af.get("id")
                {
                    obs_summary_by_id.insert(id.clone(), ans.clone());
                }
            }
        }
        let res_wire = eval.result_wire();
        if let Json::Obj(ref rfields) = res_wire {
            if let Some(Json::Arr(rissues)) = rfields.get("issues") {
                top_issues.extend(rissues.iter().cloned());
            } else {
                top_issues.extend(eval.issues_wire());
            }
            if let Some(Json::Arr(reqs)) = rfields.get("requests") {
                for r in reqs {
                    if let Json::Obj(rf) = r
                        && let Some(Json::Str(id)) = rf.get("id")
                    {
                        obs_req_by_id.insert(id.clone(), r.clone());
                    }
                }
            }
            if let Some(Json::Arr(anss)) = rfields.get("answers") {
                for a in anss {
                    if let Json::Obj(af) = a
                        && let Some(Json::Str(id)) = af.get("id")
                    {
                        obs_ans_by_id.insert(id.clone(), a.clone());
                    }
                }
            }
            if let Some(Json::Arr(nodes)) = rfields.get("nodes") {
                obs_nodes = nodes.clone();
            }
        }
    }

    let obs_node_map = node_lookup(&obs_nodes);
    let topo_order = topological_order(&entries);
    let mut shig_resolved_by_id: BTreeMap<String, ResolvedShigureRequest> = BTreeMap::new();
    let mut shig_bindings_by_id: BTreeMap<String, ShigureBindings> = BTreeMap::new();
    let mut shig_outcomes_by_id: BTreeMap<String, Option<ShigureOutcome>> = BTreeMap::new();
    let mut shig_linear_by_id: BTreeMap<String, Option<ExtractedLinearSystem>> = BTreeMap::new();
    let mut shig_errors: Vec<(bool, Json)> = Vec::new();
    let mut interrupted_reason: Option<Signal> = None;

    let waves = shigure::parallel::partition_shigure_waves(topo_order.iter().filter_map(|&idx| {
        if let AskEntry::Shigure(req) = &entries[idx] {
            Some((idx, req.id.as_str(), req.dependencies.as_slice()))
        } else {
            None
        }
    }));
    let jobs = crate::cli::active_jobs();

    for wave in waves {
        if interrupted_reason.is_none()
            && let Err(sig) = control.checkpoint(Checkpoint::Work)
        {
            interrupted_reason = Some(sig);
        }
        if interrupted_reason.is_some() {
            for idx in wave {
                let AskEntry::Shigure(req) = &entries[idx] else {
                    continue;
                };
                shig_resolved_by_id.insert(
                    req.id.clone(),
                    placeholder_resolved_request(
                        req.clone(),
                        SilenceReason::ApplicabilityConditionNotMet {
                            condition: "interrupted".to_owned(),
                            detail: "interrupted before evaluation".to_owned(),
                        },
                    ),
                );
                shig_bindings_by_id.insert(req.id.clone(), ShigureBindings::default());
                shig_outcomes_by_id.insert(req.id.clone(), None);
                shig_linear_by_id.insert(req.id.clone(), None);
            }
            continue;
        }

        let mut wave_reqs = Vec::with_capacity(wave.len());
        let mut wave_meta: BTreeMap<String, (ShigureBindings, Option<ExtractedLinearSystem>)> =
            BTreeMap::new();
        for idx in wave {
            let AskEntry::Shigure(req) = &entries[idx] else {
                continue;
            };
            let dep_bindings =
                build_dep_bindings(req, &obs_ans_by_id, &obs_node_map, &shig_outcomes_by_id);
            match dep_bindings {
                Err(silence) => {
                    let mut resolved_req =
                        placeholder_resolved_request(req.clone(), silence.clone());
                    let reading = resolved_req.parsed.task_name.rsplit_once('.').map_or_else(
                        || resolved_req.parsed.task_name.clone(),
                        |(r, _)| r.to_owned(),
                    );
                    resolved_req.reading_name = reading;
                    let outcome = silenced_outcome(silence);
                    shig_resolved_by_id.insert(req.id.clone(), resolved_req);
                    shig_bindings_by_id.insert(req.id.clone(), ShigureBindings::default());
                    shig_outcomes_by_id.insert(req.id.clone(), Some(outcome));
                    shig_linear_by_id.insert(req.id.clone(), None);
                }
                Ok(bindings) => match shigure::resolve::resolve_and_convert_single(
                    &checked,
                    req.clone(),
                    Some(bindings.clone()),
                ) {
                    Ok(resolved_req) => {
                        let lin = resolved_req.payload.extract_linear_system();
                        wave_meta.insert(req.id.clone(), (bindings, lin));
                        wave_reqs.push(resolved_req);
                    }
                    Err(err) => {
                        shig_errors.push(err);
                    }
                },
            }
        }

        let obs_pair_cap = (crate::cli::effective_detail_level()
            == crate::cli::DetailLevel::Concise
            && args.inputs.out.is_none())
        .then_some(shigure::concise::MAX_CONCISE_EXAMPLES);
        let (executed, wave_interrupted) = shigure::parallel::execute_shigure_batch(
            wave_reqs,
            checked.archmap(),
            args.root.as_deref(),
            control,
            jobs,
            obs_pair_cap,
        );
        if wave_interrupted.is_some() {
            interrupted_reason = interrupted_reason.or(wave_interrupted);
        }
        for (resolved_req, maybe_outcome) in executed {
            let id = resolved_req.parsed.id.clone();
            let (bindings, lin) = wave_meta.remove(&id).unwrap_or_default();
            let kept_lin = if maybe_outcome.is_some() { lin } else { None };
            shig_resolved_by_id.insert(id.clone(), resolved_req);
            shig_bindings_by_id.insert(id.clone(), bindings);
            shig_outcomes_by_id.insert(id.clone(), maybe_outcome);
            shig_linear_by_id.insert(id, kept_lin);
        }
    }

    if !shig_errors.is_empty() {
        let code = if shig_errors.iter().any(|(u, _)| *u) {
            64
        } else {
            65
        };
        let issues = shig_errors.into_iter().map(|(_, i)| i).collect();
        return Err(output::notify(
            signals,
            Status::Invalid,
            code,
            control.stop_reason(),
            issues,
        ));
    }

    let frozen = signals.freeze();
    let mut shig_has_undetermined = false;
    let mut shig_has_refuted = false;
    let mut shig_node_id_by_id: BTreeMap<String, String> = BTreeMap::new();
    let mut shig_scope_by_id: BTreeMap<String, Json> = BTreeMap::new();
    let mut extra_nodes: Vec<Json> = Vec::new();
    let mut next_extra_idx: usize = 0;
    type WireTriple = (Option<Json>, Json, Option<Json>);
    let mut wire_by_idx: Vec<Option<WireTriple>> = vec![None; entries.len()];
    let mut record_by_idx: Vec<Option<ShigureExecRecord>> =
        (0..entries.len()).map(|_| None).collect();

    // Pass 1: 依存 DAG のトポロジカル順でノード ID 採番・extra_nodes 追加・scope 継承を行う。
    for &idx in &topo_order {
        match &entries[idx] {
            AskEntry::Observed { .. } => {}
            AskEntry::Shigure(req) => {
                let resolved = shig_resolved_by_id.get(&req.id).expect("resolved shigure");
                let out_opt = shig_outcomes_by_id.get(&req.id).and_then(|o| o.clone());
                if let Some(out) = &out_opt {
                    match out.verdict {
                        Verdict::Undetermined(_) => shig_has_undetermined = true,
                        Verdict::Refuted => shig_has_refuted = true,
                        Verdict::Established => {}
                    }
                }
                let node_id = format!("n{}", obs_nodes.len() + next_extra_idx);
                if out_opt.is_some() {
                    next_extra_idx += 1;
                    shig_node_id_by_id.insert(req.id.clone(), node_id.clone());
                }
                let wire = shigure::deliver::build_shigure_entry_wire(
                    &checked,
                    resolved,
                    out_opt.as_ref(),
                    &node_id,
                    interrupted_reason,
                    frozen,
                    need_saved,
                );
                if need_saved
                    && let Json::Obj(ref fields) = wire.saved_answer
                    && let Some(scope) = fields.get("scope")
                {
                    shig_scope_by_id.insert(req.id.clone(), scope.clone());
                }
                if let Some(n) = wire.saved_node {
                    extra_nodes.push(n);
                }
                wire_by_idx[idx] = Some((
                    need_saved.then_some(wire.request),
                    wire.summary_answer,
                    need_saved.then_some(wire.saved_answer),
                ));
                let lin = shig_linear_by_id.get(&req.id).and_then(|l| l.clone());
                let mut eff_bindings = shig_bindings_by_id
                    .get(&req.id)
                    .cloned()
                    .unwrap_or_default();
                for (k, v) in &req.subject_bindings {
                    eff_bindings.subject_bindings.insert(k.clone(), v.clone());
                }
                record_by_idx[idx] = Some(ShigureExecRecord {
                    id: req.id.clone(),
                    reading_name: resolved.reading_name.clone(),
                    snapshot: req.snapshot.clone(),
                    bindings: eff_bindings,
                    outcome: out_opt,
                    linear_system: lin,
                });
            }
            AskEntry::NeededShigure {
                id,
                text,
                target_id,
            } => {
                let node_id = format!("n{}", obs_nodes.len() + next_extra_idx);
                let target_out = shig_outcomes_by_id.get(target_id).and_then(|o| o.as_ref());
                let target_node_id = shig_node_id_by_id.get(target_id).map(String::as_str);
                let target_scope = shig_scope_by_id.get(target_id);
                let target_snapshot = shig_resolved_by_id
                    .get(target_id)
                    .and_then(|r| r.parsed.snapshot.as_deref());
                let target_bindings = shig_bindings_by_id.get(target_id);
                let wire = build_needed_shigure_entry(
                    &checked,
                    id,
                    text,
                    target_id,
                    target_node_id,
                    target_scope,
                    target_snapshot,
                    target_bindings,
                    target_out,
                    interrupted_reason.or(frozen),
                    &node_id,
                    need_saved,
                );
                if let Some(n) = wire.saved_node {
                    next_extra_idx += 1;
                    extra_nodes.push(n);
                }
                wire_by_idx[idx] = Some((wire.request, wire.summary_answer, wire.saved_answer));
            }
        }
    }

    // Pass 2: requests と answers は CLI `--ask` 指定順をそのまま保持して並べる。
    let mut all_requests = if need_saved {
        Vec::with_capacity(entries.len())
    } else {
        Vec::new()
    };
    let mut all_summary_answers = Vec::with_capacity(entries.len());
    let mut all_saved_answers = if need_saved {
        Vec::with_capacity(entries.len())
    } else {
        Vec::new()
    };
    let mut shigure_records = Vec::new();

    for (idx, entry) in entries.iter().enumerate() {
        match entry {
            AskEntry::Observed { id, .. } => {
                if need_saved && let Some(r) = obs_req_by_id.get(id) {
                    all_requests.push(r.clone());
                }
                if let Some(s) = obs_summary_by_id.get(id) {
                    all_summary_answers.push(s.clone());
                }
                if need_saved && let Some(a) = obs_ans_by_id.get(id) {
                    all_saved_answers.push(a.clone());
                }
            }
            AskEntry::Shigure(_) => {
                if let Some((req_w, sum_w, ans_w)) = wire_by_idx[idx].take() {
                    if let Some(r) = req_w {
                        all_requests.push(r);
                    }
                    all_summary_answers.push(sum_w);
                    if let Some(a) = ans_w {
                        all_saved_answers.push(a);
                    }
                }
                if let Some(rec) = record_by_idx[idx].take() {
                    shigure_records.push(rec);
                }
            }
            AskEntry::NeededShigure { .. } => {
                if let Some((req_w, sum_w, ans_w)) = wire_by_idx[idx].take() {
                    if let Some(r) = req_w {
                        all_requests.push(r);
                    }
                    all_summary_answers.push(sum_w);
                    if let Some(a) = ans_w {
                        all_saved_answers.push(a);
                    }
                }
            }
        }
    }

    let (mut status, mut code) = if interrupted_reason.is_some() || obs_interrupted {
        (
            Status::Interrupted,
            exit_code(Status::Interrupted, interrupted_reason, &[]),
        )
    } else if obs_has_error {
        (Status::Error, 70)
    } else if obs_has_undetermined || shig_has_undetermined {
        (Status::Partial, 2)
    } else if obs_has_refuted || shig_has_refuted {
        (Status::Complete, 1)
    } else {
        (Status::Complete, 0)
    };

    if let Some(sig) = control.stop_reason().or(frozen) {
        status = Status::Interrupted;
        code = exit_code(status, Some(sig), &[]);
        if !top_issues.iter().any(is_cancelled_issue) {
            top_issues.push(sig.issue());
        }
    }
    output::sort_issues(&mut top_issues);
    output::dedup_issues(&mut top_issues);

    let mut summary_fields = JsonObject::from([
        ("format".into(), Json::str("archsig.summary/1")),
        ("status".into(), Json::str(status.wire())),
        ("exit_code".into(), Json::Nat(u64::from(code))),
        ("answers".into(), Json::Arr(all_summary_answers)),
    ]);
    if !top_issues.is_empty() {
        let mut summary_issues: Vec<Json> = top_issues
            .iter()
            .map(shigure::deliver::summary_issue)
            .collect();
        output::dedup_issues(&mut summary_issues);
        summary_fields.insert("issues".into(), Json::Arr(summary_issues));
    }
    if !warnings.is_empty() {
        summary_fields.insert("warnings".into(), Json::Arr(warnings.clone()));
    }
    let summary = Json::Obj(summary_fields);
    let all_nodes = if need_saved {
        let mut nodes = obs_nodes;
        nodes.extend(extra_nodes);
        nodes
    } else {
        Vec::new()
    };

    Ok(UnifiedStageOutput {
        checked,
        status,
        exit_code: code,
        summary,
        requests: all_requests,
        answers: all_saved_answers,
        nodes: all_nodes,
        issues: top_issues,
        warnings,
        shigure_records,
        frozen,
    })
}

fn is_cancelled_issue(issue: &Json) -> bool {
    matches!(issue, Json::Obj(fields) if matches!(fields.get("code"), Some(Json::Str(code)) if code == "cancelled"))
}

fn summary_has_completed_answer(summary: &Json) -> bool {
    let Json::Obj(fields) = summary else {
        return false;
    };
    let Some(Json::Arr(answers)) = fields.get("answers") else {
        return false;
    };
    answers.iter().any(|ans| {
        let Json::Obj(af) = ans else {
            return false;
        };
        match af.get("status") {
            Some(Json::Str(s)) if matches!(s.as_str(), "established" | "refuted") => true,
            Some(Json::Str(s)) if s == "undetermined" => !matches!(
                af.get("reasons"),
                Some(Json::Arr(reasons)) if reasons.iter().any(is_cancelled_issue)
            ),
            _ => false,
        }
    })
}

fn build_dep_bindings(
    req: &ParsedShigureRequest,
    obs_ans_by_id: &BTreeMap<String, Json>,
    obs_node_map: &BTreeMap<String, &Json>,
    shig_outcomes_by_id: &BTreeMap<String, Option<ShigureOutcome>>,
) -> Result<ShigureBindings, SilenceReason> {
    let mut bindings = ShigureBindings::default();
    for (k, target) in &req.subject_bindings {
        bindings.subject_bindings.insert(k.clone(), target.clone());
    }
    if let Some(arch_dep) = &req.architecture_dep {
        let Some(ans) = obs_ans_by_id.get(arch_dep) else {
            return Err(SilenceReason::UnobservedDependency {
                slots: vec![format!("architecture:${arch_dep}")],
            });
        };
        let overrides = extract_architecture_overrides(ans, obs_node_map, arch_dep)?;
        for (k, v) in overrides {
            bindings.archmap_overrides.insert(k, v);
        }
        bindings
            .dep_origins
            .insert("architecture".to_owned(), arch_dep.clone());
    }
    for (param_name, DepRef { request_id, field }) in &req.scalar_dep_bindings {
        let lit = if let Some(ans) = obs_ans_by_id.get(request_id) {
            extract_observed_scalar(ans, obs_node_map, field.as_deref(), request_id)?
        } else if let Some(Some(out)) = shig_outcomes_by_id.get(request_id) {
            extract_shigure_scalar(out, field.as_deref(), request_id)?
        } else {
            return Err(SilenceReason::UnobservedDependency {
                slots: vec![format!("${request_id}")],
            });
        };
        bindings.scalar_bindings.insert(param_name.clone(), lit);
        bindings
            .dep_origins
            .insert(param_name.clone(), request_id.clone());
    }
    Ok(bindings)
}

fn placeholder_resolved_request(
    parsed: ParsedShigureRequest,
    reason: SilenceReason,
) -> ResolvedShigureRequest {
    let resolved_task_name = parsed.task_name.clone();
    let reading_name = resolved_task_name
        .rsplit_once('.')
        .map_or_else(|| resolved_task_name.clone(), |(r, _)| r.to_owned());
    ResolvedShigureRequest {
        parsed,
        resolved_task_name,
        reading_name,
        payload: ResolvedShigurePayload::Silenced(reason),
    }
}

fn parse_and_validate_unified(
    asks: &[String],
    signals: &mut dyn Signals,
    control: &Control,
) -> Result<Vec<AskEntry>, Outcome> {
    let max_errors = archsig_common::diagnostic::DEFAULT_MAX_COLLECTED_ERRORS;
    let mut shigure_ids = BTreeSet::new();
    let mut parsed_shig: BTreeMap<usize, ParsedShigureRequest> = BTreeMap::new();
    let mut needed_candidates: BTreeMap<usize, (String, String)> = BTreeMap::new();
    let mut issues: Vec<Json> = Vec::new();
    let mut seen_ids = BTreeSet::new();

    for (idx, ask) in asks.iter().enumerate() {
        if let Err(sig) = control.checkpoint(Checkpoint::RequestSyntax) {
            return Err(output::notify(
                signals,
                Status::Interrupted,
                75,
                control.stop_reason(),
                vec![sig.issue()],
            ));
        }
        if shigure::parse::is_shigure_ask_str(ask) {
            match shigure::parse::parse_single_ask(ask) {
                Ok(req) => {
                    if !seen_ids.insert(req.id.clone()) && issues.len() < max_errors {
                        issues.push(shigure::deliver::usage_issue(
                            Some(&req.id),
                            &format!("duplicate request id `{}`", req.id),
                        ));
                    } else {
                        shigure_ids.insert(req.id.clone());
                        parsed_shig.insert(idx, req);
                    }
                }
                Err(msg) => {
                    if issues.len() < max_errors {
                        issues.push(shigure::deliver::usage_issue(None, &msg));
                    }
                }
            }
        } else {
            let id = ask.split('=').next().map(str::trim).unwrap_or("");
            if shigure::parse::is_valid_ident(id)
                && !seen_ids.insert(id.to_owned())
                && issues.len() < max_errors
            {
                issues.push(shigure::deliver::usage_issue(
                    Some(id),
                    &format!("duplicate request id `{id}`"),
                ));
            }
            if let Some(pair) = shigure::parse::parse_needed_shigure_target(ask) {
                needed_candidates.insert(idx, pair);
            }
        }
    }

    if !issues.is_empty() {
        return Err(output::notify(
            signals,
            Status::Invalid,
            64,
            control.stop_reason(),
            issues,
        ));
    }

    let mut entries = Vec::with_capacity(asks.len());
    for (idx, ask) in asks.iter().enumerate() {
        if let Some(req) = parsed_shig.remove(&idx) {
            entries.push(AskEntry::Shigure(req));
        } else if let Some((id, target_id)) = needed_candidates.get(&idx)
            && shigure_ids.contains(target_id)
        {
            entries.push(AskEntry::NeededShigure {
                id: id.clone(),
                text: ask.clone(),
                target_id: target_id.clone(),
            });
        } else {
            let id = ask
                .split('=')
                .next()
                .map(str::trim)
                .unwrap_or("")
                .to_owned();
            let deps = scan_dollar_deps(ask);
            for d in &deps {
                if shigure_ids.contains(d) {
                    return Err(output::notify(
                        signals,
                        Status::Invalid,
                        64,
                        control.stop_reason(),
                        vec![shigure::deliver::usage_issue(
                            Some(&id),
                            &format!(
                                "observed request `{id}` cannot depend on SHIGURE request `${d}` except via `needed(${d})`"
                            ),
                        )],
                    ));
                }
            }
            entries.push(AskEntry::Observed {
                id,
                text: ask.clone(),
                deps,
            });
        }
    }

    let all_ids: BTreeSet<&str> = entries.iter().map(AskEntry::id).collect();
    for entry in &entries {
        if let AskEntry::Shigure(req) = entry {
            for dep in &req.dependencies {
                if !all_ids.contains(dep.as_str()) {
                    return Err(output::notify(
                        signals,
                        Status::Invalid,
                        64,
                        control.stop_reason(),
                        vec![shigure::deliver::usage_issue(
                            Some(&req.id),
                            &format!(
                                "unknown dependency `${dep}` referenced in SHIGURE request `{}`",
                                req.id
                            ),
                        )],
                    ));
                }
            }
        }
    }

    if let Some(cycle_id) = detect_cycle(&entries) {
        return Err(output::notify(
            signals,
            Status::Invalid,
            64,
            control.stop_reason(),
            vec![Json::obj([
                ("code", Json::str("cycle")),
                ("request", Json::str(&cycle_id)),
                (
                    "message",
                    Json::str(format!("dependency cycle involving `{cycle_id}`")),
                ),
                ("dependencies", Json::Arr(vec![])),
                ("missing", Json::Arr(vec![])),
                ("details", Json::obj([])),
            ])],
        ));
    }

    let _ = ShigureCliQuery::Diagram;
    Ok(entries)
}

fn observed_request_failure(
    signals: &mut dyn Signals,
    error: archsig_computation::observed::request::ResolveFailure,
    control: &Control,
) -> Outcome {
    use archsig_computation::observed::request::ResolveFailure;
    match error {
        ResolveFailure::Invalid { issues, .. } => output::notify(
            signals,
            Status::Invalid,
            64,
            control.stop_reason(),
            issues.iter().map(|i| i.wire()).collect(),
        ),
        ResolveFailure::Interrupted { reason } => output::notify(
            signals,
            Status::Interrupted,
            75,
            control.stop_reason(),
            vec![reason.issue()],
        ),
        ResolveFailure::NotApplicable {
            request,
            kind,
            architecture_environment,
        } => output::without_result(
            signals,
            Status::Error,
            vec![ResultIssue::Internal {
                operation: "run".to_owned(),
                message: format!(
                    "computation for request `{request}` of kind `{kind}`{} is not implemented",
                    if architecture_environment {
                        " (Architecture environment)"
                    } else {
                        ""
                    }
                ),
            }],
        ),
    }
}
