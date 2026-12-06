//! SHIGURE CLI 問いの宣言名解決と IR 変換。

use super::deliver::{conversion_error_issue, usage_issue};
use super::{
    ParsedShigureRequest, ResolvedShigurePayload, ResolvedShigureRequest, ShigureCliQuery,
};
use crate::run::{Outcome, Signals, output};
use archsig_common::canonical::Json;
use archsig_common::control::{Checkpoint, Control};
use archsig_input::input::CheckedInputs;
use archsig_input::result::Status;
use archsig_shigure::bridge::{
    BridgeOutcome, lower_reading_multisource, lower_reading_revision, lower_reading_task_for_query,
    resolve_reading_change_decl, resolve_reading_revision_scope,
};
use archsig_shigure::convert::{
    ShigureBindings, ShigureConverter, ToShigureArtinTask, ToShigureAtlasTask,
    ToShigureChevalleyTask, ToShigureDiagnosticsTask, ToShigureDiagramTask,
    ToShigureHankelRealizationTask, ToShigureIntObsTask, ToShigureLiftTask,
    ToShigureMigrationPlanTask, ToShigureMultiLiftTask, ToShigureMultisourceTask,
    ToShigureObservationTask, ToShigureOccurrenceTask, ToShigureOpenRepairTask,
    ToShigurePartialTask, ToShigurePathTask, ToShigureRepairObsTask, ToShigureRevisionTask,
    ToShigureRobustnessTask, ToShigureSafeSchemeTask, ToShigureTask, ToShigureTransferTask,
    ToShigureVisibilityTask,
};
use std::collections::BTreeMap;

pub(in crate::run) fn resolve_and_convert(
    checked: &CheckedInputs,
    parsed_requests: Vec<ParsedShigureRequest>,
    signals: &mut dyn Signals,
    control: &Control,
) -> Result<Vec<ResolvedShigureRequest>, Outcome> {
    resolve_and_convert_with_bindings(checked, parsed_requests, &BTreeMap::new(), signals, control)
}

pub(in crate::run) fn resolve_and_convert_with_bindings(
    checked: &CheckedInputs,
    parsed_requests: Vec<ParsedShigureRequest>,
    extra_bindings: &BTreeMap<String, ShigureBindings>,
    signals: &mut dyn Signals,
    control: &Control,
) -> Result<Vec<ResolvedShigureRequest>, Outcome> {
    let max_errors = archsig_common::diagnostic::DEFAULT_MAX_COLLECTED_ERRORS;
    let mut resolved = Vec::with_capacity(parsed_requests.len());
    let mut errors: Vec<(bool, Json)> = Vec::new();

    for req in parsed_requests {
        if let Err(signal) = control.checkpoint(Checkpoint::Resolve) {
            return Err(output::notify(
                signals,
                Status::Interrupted,
                75,
                control.stop_reason(),
                vec![signal.issue()],
            ));
        }

        let extra = extra_bindings.get(&req.id).cloned();
        match resolve_and_convert_single(checked, req, extra) {
            Ok(item) => resolved.push(item),
            Err(err) => {
                if errors.len() < max_errors {
                    errors.push(err);
                }
            }
        }
    }

    if !errors.is_empty() {
        let code = if errors.iter().any(|(is_usage, _)| *is_usage) {
            64
        } else {
            65
        };
        let issues: Vec<_> = errors.into_iter().map(|(_, issue)| issue).collect();
        return Err(output::notify(
            signals,
            Status::Invalid,
            code,
            control.stop_reason(),
            issues,
        ));
    }

    Ok(resolved)
}

pub(in crate::run) fn resolve_and_convert_single(
    checked: &CheckedInputs,
    req: ParsedShigureRequest,
    extra: Option<ShigureBindings>,
) -> Result<ResolvedShigureRequest, (bool, Json)> {
    let shigure_decls = checked.law().shigure();
    let snapshot_ids: Vec<&str> = checked
        .archmap()
        .snapshots()
        .iter()
        .map(|s| s.id.as_str())
        .collect();

    if let Some(sid) = &req.snapshot
        && !snapshot_ids.iter().any(|&s| s == sid)
    {
        let mut issue = usage_issue(
            Some(&req.id),
            &format!(
                "unknown ArchMap snapshot `{sid}` in SHIGURE request `{}`",
                req.id
            ),
        );
        let suggestions =
            archsig_common::diagnostic::suggest_identifiers(sid, snapshot_ids.iter().copied(), 3);
        if let Json::Obj(fields) = &mut issue
            && let Some(Json::Obj(details)) = fields.get_mut("details")
        {
            crate::run::diagnostics::attach_suggestions(details, suggestions);
        }
        return Err((true, issue));
    }

    let mut bindings = extra.unwrap_or_default();
    for (k, v) in &req.subject_bindings {
        bindings.subject_bindings.insert(k.clone(), v.clone());
    }

    let name_res = match req.query {
        ShigureCliQuery::Task(_) => {
            resolve_decl_with_suggestions(&shigure_decls.tasks, "shigure task", &req.task_name)
        }
        ShigureCliQuery::Diagram => resolve_decl_with_suggestions(
            &shigure_decls.diagrams,
            "shigure diagram",
            &req.task_name,
        ),
        ShigureCliQuery::Path => {
            resolve_decl_with_suggestions(&shigure_decls.paths, "shigure path", &req.task_name)
        }
        ShigureCliQuery::Transfer => resolve_decl_with_suggestions(
            &shigure_decls.transfers,
            "shigure transfer",
            &req.task_name,
        ),
        ShigureCliQuery::Robustness => resolve_decl_with_suggestions(
            &shigure_decls.robustness_tasks,
            "shigure robustness",
            &req.task_name,
        ),
        ShigureCliQuery::Chevalley => resolve_decl_with_suggestions(
            &shigure_decls.chevalley_tasks,
            "shigure chevalley",
            &req.task_name,
        ),
        ShigureCliQuery::Observations => resolve_decl_with_suggestions(
            &shigure_decls.observation_tasks,
            "shigure observations",
            &req.task_name,
        ),
        ShigureCliQuery::Lift => {
            resolve_decl_with_suggestions(&shigure_decls.lift_tasks, "shigure lift", &req.task_name)
        }
        ShigureCliQuery::Artin => resolve_decl_with_suggestions(
            &shigure_decls.artin_tasks,
            "shigure artin",
            &req.task_name,
        ),
        ShigureCliQuery::Diagnostics => resolve_decl_with_suggestions(
            &shigure_decls.diagnostics_tasks,
            "shigure diagnostics",
            &req.task_name,
        ),
        ShigureCliQuery::Atlas => resolve_decl_with_suggestions(
            &shigure_decls.atlas_tasks,
            "shigure atlas",
            &req.task_name,
        ),
        ShigureCliQuery::Occurrence => resolve_decl_with_suggestions(
            &shigure_decls.occurrence_tasks,
            "shigure occurrence",
            &req.task_name,
        ),
        ShigureCliQuery::Partial => resolve_decl_with_suggestions(
            &shigure_decls.partial_tasks,
            "shigure partial",
            &req.task_name,
        ),
        ShigureCliQuery::Revision => resolve_decl_with_suggestions(
            &shigure_decls.revision_tasks,
            "shigure revision",
            &req.task_name,
        ),
        ShigureCliQuery::Multisource => resolve_decl_with_suggestions(
            &shigure_decls.multisource_tasks,
            "shigure multisource",
            &req.task_name,
        ),
        ShigureCliQuery::RepairObs => resolve_decl_with_suggestions(
            &shigure_decls.repair_obs_tasks,
            "shigure repair_obs",
            &req.task_name,
        ),
        ShigureCliQuery::MigrationPlan => resolve_decl_with_suggestions(
            &shigure_decls.migration_plan_tasks,
            "shigure migration_plan",
            &req.task_name,
        ),
        ShigureCliQuery::Visibility => resolve_decl_with_suggestions(
            &shigure_decls.visibility_tasks,
            "shigure visibility",
            &req.task_name,
        ),
        ShigureCliQuery::SafeScheme => resolve_decl_with_suggestions(
            &shigure_decls.safe_scheme_tasks,
            "shigure safe_scheme",
            &req.task_name,
        ),
        ShigureCliQuery::MultiLift => resolve_decl_with_suggestions(
            &shigure_decls.multi_lift_tasks,
            "shigure multi_lift",
            &req.task_name,
        ),
        ShigureCliQuery::OpenRepair => resolve_decl_with_suggestions(
            &shigure_decls.open_repair_tasks,
            "shigure open_repair",
            &req.task_name,
        ),
        ShigureCliQuery::HankelRealization => resolve_decl_with_suggestions(
            &shigure_decls.hankel_realization_tasks,
            "shigure hankel_realization",
            &req.task_name,
        ),
        ShigureCliQuery::IntegerObstruction => resolve_decl_with_suggestions(
            &shigure_decls.integer_obstruction_tasks,
            "shigure integer_obstruction",
            &req.task_name,
        ),
    };

    if let Err(decl_err) = name_res {
        if let Some((resolved_name, payload)) =
            try_reading_bridge_fallback(checked, &req, &bindings)?
        {
            let reading_name = resolved_name
                .rsplit_once('.')
                .map_or_else(|| resolved_name.clone(), |(r, _)| r.to_owned());
            return Ok(ResolvedShigureRequest {
                parsed: req,
                resolved_task_name: resolved_name,
                reading_name,
                payload,
            });
        }
        let (msg, suggestions) = decl_err;
        let mut issue = usage_issue(Some(&req.id), &msg);
        if let Json::Obj(fields) = &mut issue
            && let Some(Json::Obj(details)) = fields.get_mut("details")
        {
            crate::run::diagnostics::attach_suggestions(details, suggestions);
        }
        return Err((true, issue));
    }

    let resolved_task_name = name_res.expect("handled Err above");
    let mut converter = ShigureConverter::for_task(&resolved_task_name).with_bindings(bindings);
    if let Some(sid) = &req.snapshot {
        converter = converter.with_snapshot(sid);
    }
    let payload = match req.query {
        ShigureCliQuery::Task(kind) => converter
            .convert(checked)
            .map(|task| ResolvedShigurePayload::Task(task, kind)),
        ShigureCliQuery::Diagram => converter
            .convert_diagram(checked)
            .map(ResolvedShigurePayload::Diagram),
        ShigureCliQuery::Path => converter
            .convert_path(checked)
            .map(|p| ResolvedShigurePayload::Path(Box::new(p))),
        ShigureCliQuery::Transfer => converter
            .convert_transfer(checked)
            .map(ResolvedShigurePayload::Transfer),
        ShigureCliQuery::Robustness => converter
            .convert_robustness(checked)
            .map(|t| ResolvedShigurePayload::Robustness(Box::new(t))),
        ShigureCliQuery::Chevalley => converter
            .convert_chevalley(checked)
            .map(|t| ResolvedShigurePayload::Chevalley(Box::new(t))),
        ShigureCliQuery::Observations => converter
            .convert_observation(checked)
            .map(|t| ResolvedShigurePayload::Observations(Box::new(t))),
        ShigureCliQuery::Lift => converter
            .convert_lift(checked)
            .map(|t| ResolvedShigurePayload::Lift(Box::new(t))),
        ShigureCliQuery::Artin => converter
            .convert_artin(checked)
            .map(|t| ResolvedShigurePayload::Artin(Box::new(t))),
        ShigureCliQuery::Diagnostics => converter
            .convert_diagnostics(checked)
            .map(|t| ResolvedShigurePayload::Diagnostics(Box::new(t))),
        ShigureCliQuery::Atlas => converter
            .convert_atlas(checked)
            .map(|t| ResolvedShigurePayload::Atlas(Box::new(t))),
        ShigureCliQuery::Occurrence => converter
            .convert_occurrence(checked)
            .map(|t| ResolvedShigurePayload::Occurrence(Box::new(t))),
        ShigureCliQuery::Partial => converter
            .convert_partial(checked)
            .map(|t| ResolvedShigurePayload::Partial(Box::new(t))),
        ShigureCliQuery::Revision => converter
            .convert_revision(checked)
            .map(|t| ResolvedShigurePayload::Revision(Box::new(t))),
        ShigureCliQuery::Multisource => converter
            .convert_multisource(checked)
            .map(|t| ResolvedShigurePayload::Multisource(Box::new(t))),
        ShigureCliQuery::RepairObs => converter
            .convert_repair_obs(checked)
            .map(|t| ResolvedShigurePayload::RepairObs(Box::new(t))),
        ShigureCliQuery::MigrationPlan => converter
            .convert_migration_plan(checked)
            .map(|t| ResolvedShigurePayload::MigrationPlan(Box::new(t))),
        ShigureCliQuery::Visibility => converter
            .convert_visibility(checked)
            .map(|t| ResolvedShigurePayload::Visibility(Box::new(t))),
        ShigureCliQuery::SafeScheme => converter
            .convert_safe_scheme(checked)
            .map(|t| ResolvedShigurePayload::SafeScheme(Box::new(t))),
        ShigureCliQuery::MultiLift => converter
            .convert_multi_lift(checked)
            .map(|t| ResolvedShigurePayload::MultiLift(Box::new(t))),
        ShigureCliQuery::OpenRepair => converter
            .convert_open_repair(checked)
            .map(|t| ResolvedShigurePayload::OpenRepair(Box::new(t))),
        ShigureCliQuery::HankelRealization => converter
            .convert_hankel_realization(checked)
            .map(|t| ResolvedShigurePayload::HankelRealization(Box::new(t))),
        ShigureCliQuery::IntegerObstruction => converter
            .convert_integer_obstruction(checked)
            .map(|t| ResolvedShigurePayload::IntegerObstruction(Box::new(t))),
    }
    .map_err(|err| (false, conversion_error_issue(&req.id, &err)))?;

    let reading_name = resolved_task_name
        .rsplit_once('.')
        .map_or_else(|| resolved_task_name.clone(), |(r, _)| r.to_owned());

    Ok(ResolvedShigureRequest {
        parsed: req,
        resolved_task_name,
        reading_name,
        payload,
    })
}

fn try_reading_bridge_fallback(
    checked: &CheckedInputs,
    req: &ParsedShigureRequest,
    bindings: &ShigureBindings,
) -> Result<Option<(String, ResolvedShigurePayload)>, (bool, Json)> {
    match req.query {
        ShigureCliQuery::Task(kind) => {
            let Ok(decl_full) = resolve_reading_change_decl(checked, &req.task_name) else {
                return Ok(None);
            };
            match lower_reading_task_for_query(
                checked,
                &decl_full,
                req.snapshot.as_deref(),
                bindings,
                kind,
            ) {
                BridgeOutcome::Lowered(task) => {
                    Ok(Some((decl_full, ResolvedShigurePayload::Task(task, kind))))
                }
                BridgeOutcome::Unsupported(reason) => {
                    Ok(Some((decl_full, ResolvedShigurePayload::Silenced(reason))))
                }
                BridgeOutcome::Error(err) => Err((false, conversion_error_issue(&req.id, &err))),
            }
        }
        ShigureCliQuery::Revision => {
            let Ok(reading) = resolve_reading_revision_scope(checked, &req.task_name) else {
                return Ok(None);
            };
            let snaps: Vec<&str> = checked
                .archmap()
                .snapshots()
                .iter()
                .map(|s| s.id.as_str())
                .collect();
            let (before_s, after_s) = match req.snapshot.as_deref() {
                Some(s) => (Some(s), Some(s)),
                None if snaps.len() == 2 => (Some(snaps[0]), Some(snaps[1])),
                None => (None, None),
            };
            match lower_reading_revision(
                checked, checked, &reading, before_s, after_s, bindings, bindings,
            ) {
                BridgeOutcome::Lowered(task) => Ok(Some((
                    reading,
                    ResolvedShigurePayload::Revision(Box::new(task)),
                ))),
                BridgeOutcome::Unsupported(reason) => {
                    Ok(Some((reading, ResolvedShigurePayload::Silenced(reason))))
                }
                BridgeOutcome::Error(err) => Err((false, conversion_error_issue(&req.id, &err))),
            }
        }
        ShigureCliQuery::Multisource => {
            let Ok(reading) = resolve_reading_revision_scope(checked, &req.task_name) else {
                return Ok(None);
            };
            match lower_reading_multisource(checked, &reading, req.snapshot.as_deref(), bindings) {
                BridgeOutcome::Lowered(task) => Ok(Some((
                    reading,
                    ResolvedShigurePayload::Multisource(Box::new(task)),
                ))),
                BridgeOutcome::Unsupported(reason) => {
                    Ok(Some((reading, ResolvedShigurePayload::Silenced(reason))))
                }
                BridgeOutcome::Error(err) => Err((false, conversion_error_issue(&req.id, &err))),
            }
        }
        _ => Ok(None),
    }
}

fn resolve_decl_with_suggestions<T>(
    decls: &BTreeMap<String, T>,
    kind_label: &str,
    requested: &str,
) -> Result<String, (String, Vec<String>)> {
    if decls.contains_key(requested) {
        return Ok(requested.to_owned());
    }
    let suffix = format!(".{requested}");
    let matches: Vec<&String> = decls.keys().filter(|k| k.ends_with(&suffix)).collect();
    match matches.as_slice() {
        [only] => Ok((*only).clone()),
        [] => {
            let mut pool: Vec<&str> = decls.keys().map(String::as_str).collect();
            for fq in decls.keys() {
                if let Some((_, short)) = fq.rsplit_once('.') {
                    pool.push(short);
                }
            }
            let suggestions = archsig_common::diagnostic::suggest_identifiers(requested, pool, 3);
            let msg = format!(
                "unknown {kind_label} `{requested}`; declared names: [{}]",
                decls.keys().cloned().collect::<Vec<_>>().join(", ")
            );
            Err((msg, suggestions))
        }
        many => Err((
            format!(
                "ambiguous short {kind_label} name `{requested}`; specify full name among [{}]",
                many.iter()
                    .map(|s| s.as_str())
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            Vec::new(),
        )),
    }
}
