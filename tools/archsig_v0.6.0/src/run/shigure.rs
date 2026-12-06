//! `archsig run` から SHIGURE 計算（`shigure_preservation` / `shigure_solve` / `shigure_interaction` /
//! `shigure_diagram` / `shigure_path` / `shigure_transfer` / `shigure_robustness` /
//! `shigure_chevalley` / `shigure_observations` / `shigure_lift` / `shigure_artin` /
//! `shigure_diagnostics` / `shigure_atlas` / `shigure_occurrence` / `shigure_partial` /
//! `shigure_revision` / `shigure_multisource`）を実行する最小入口。
//!
//! 責務:
//! - 既存の `crates/computation/src/observed/` へ一切触れずに、`archsig-input::input::check_inputs` →
//!   `archsig-shigure::convert::ShigureConverter` → `archsig-shigure` 各計算核を接続する
//! - 実行仕様 §§1・5–7 に従い、`archsig.summary/1`（stdout）と `archsig.result/4`（`--out` 保存時）および終了コードを返す
//! - `Verdict::Undetermined`（判断不能）をエラーではなく正常な `partial` / exit 2 出力として返す

pub(in crate::run) mod concise;
pub(in crate::run) mod deliver;
pub(crate) mod parallel;
pub(crate) mod parse;
pub(in crate::run) mod resolve;

#[cfg(test)]
#[path = "shigure_tests.rs"]
mod tests;

use super::{Io, Outcome, RunArgs, Signals, output, read};
use archsig_common::control::{Checkpoint, Control};
use archsig_input::input::{InputSources, InputStatus, check_inputs};
use archsig_input::result::{ResultIssue, Status};
use archsig_shigure::bridge::{ExtractedLinearSystem, extract_task_linear_system};
use archsig_shigure::convert::SubjectTarget;
use archsig_shigure::ir::artin::CheckedArtinTask;
use archsig_shigure::ir::atlas::CheckedAtlasTask;
use archsig_shigure::ir::change::PointDomain;
use archsig_shigure::ir::diagnostics::CheckedDiagnosticsTask;
use archsig_shigure::ir::diagram::CheckedDiagramTask;
use archsig_shigure::ir::hankel::CheckedHankelTask;
use archsig_shigure::ir::int_obs::CheckedIntObsTask;
use archsig_shigure::ir::lift::CheckedLiftTask;
use archsig_shigure::ir::migration_plan::CheckedMigrationPlanTask;
use archsig_shigure::ir::multi_lift::CheckedMultiLiftTask;
use archsig_shigure::ir::multisource::CheckedMultisourceTask;
use archsig_shigure::ir::observation::CheckedObservationTask;
use archsig_shigure::ir::occurrence::CheckedOccurrenceTask;
use archsig_shigure::ir::open_repair::CheckedOpenRepairTask;
use archsig_shigure::ir::partial::CheckedPartialTask;
use archsig_shigure::ir::path::CheckedPathTask;
use archsig_shigure::ir::provenance::Provenance;
use archsig_shigure::ir::repair_obs::CheckedRepairObsTask;
use archsig_shigure::ir::result::{ShigureOutcome, SilenceReason, Verdict};
use archsig_shigure::ir::revision::CheckedRevisionTask;
use archsig_shigure::ir::robustness::{CheckedChevalleyTask, CheckedRobustnessTask};
use archsig_shigure::ir::safe_scheme::CheckedSafeSchemeTask;
use archsig_shigure::ir::term::CoeffDomain;
use archsig_shigure::ir::transfer::CheckedTransferTask;
use archsig_shigure::ir::validate::CheckedShigureTask;
use archsig_shigure::ir::visibility::CheckedVisibilityTask;
use archsig_shigure::solver::{
    ShigureQueryKind, execute_shigure_task, solve_artin_task, solve_atlas_task,
    solve_chevalley_task, solve_diagnostics_task, solve_diagram_task,
    solve_hankel_realization_task, solve_integer_obstruction_task, solve_lift_task,
    solve_migration_plan_task, solve_multi_lift_task, solve_multisource_task,
    solve_observation_task_with_pair_cap, solve_occurrence_task, solve_open_repair_task,
    solve_partial_task, solve_path_task, solve_repair_obs_task, solve_revision_task,
    solve_robustness_task, solve_safe_scheme_task, solve_transfer_task, solve_visibility_task,
};
use std::collections::BTreeMap;

pub(in crate::run) use parse::{classify_asks, has_shigure_dependencies};

/// `--ask` 群における SHIGURE 問いの分類。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum AskPartition {
    /// SHIGURE 問いが 1 件もない（既存の observed 経路をそのまま使う）。
    None,
    /// 全件が SHIGURE 問い。
    AllShigure,
    /// SHIGURE 問いと既存の observed 問いが混在している。
    Mixed,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::run) enum ShigureCliQuery {
    Task(ShigureQueryKind),
    Diagram,
    Path,
    Transfer,
    Robustness,
    Chevalley,
    Observations,
    Lift,
    Artin,
    Diagnostics,
    Atlas,
    Occurrence,
    Partial,
    Revision,
    Multisource,
    RepairObs,
    MigrationPlan,
    Visibility,
    SafeScheme,
    MultiLift,
    OpenRepair,
    HankelRealization,
    IntegerObstruction,
}

impl ShigureCliQuery {
    pub(in crate::run) fn kind_wire(self) -> &'static str {
        match self {
            ShigureCliQuery::Task(ShigureQueryKind::SemanticPreservation) => "shigure_preservation",
            ShigureCliQuery::Task(ShigureQueryKind::ConditionalSolutionSpace) => "shigure_solve",
            ShigureCliQuery::Task(ShigureQueryKind::InteractionAnalysis) => "shigure_interaction",
            ShigureCliQuery::Diagram => "shigure_diagram",
            ShigureCliQuery::Path => "shigure_path",
            ShigureCliQuery::Transfer => "shigure_transfer",
            ShigureCliQuery::Robustness => "shigure_robustness",
            ShigureCliQuery::Chevalley => "shigure_chevalley",
            ShigureCliQuery::Observations => "shigure_observations",
            ShigureCliQuery::Lift => "shigure_lift",
            ShigureCliQuery::Artin => "shigure_artin",
            ShigureCliQuery::Diagnostics => "shigure_diagnostics",
            ShigureCliQuery::Atlas => "shigure_atlas",
            ShigureCliQuery::Occurrence => "shigure_occurrence",
            ShigureCliQuery::Partial => "shigure_partial",
            ShigureCliQuery::Revision => "shigure_revision",
            ShigureCliQuery::Multisource => "shigure_multisource",
            ShigureCliQuery::RepairObs => "shigure_repair_obs",
            ShigureCliQuery::MigrationPlan => "shigure_migration_plan",
            ShigureCliQuery::Visibility => "shigure_visibility",
            ShigureCliQuery::SafeScheme => "shigure_safe_scheme",
            ShigureCliQuery::MultiLift => "shigure_multi_lift",
            ShigureCliQuery::OpenRepair => "shigure_open_repair",
            ShigureCliQuery::HankelRealization => "shigure_hankel_realization",
            ShigureCliQuery::IntegerObstruction => "shigure_integer_obstruction",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::run) struct DepRef {
    pub(in crate::run) request_id: String,
    pub(in crate::run) field: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::run) struct ParsedShigureRequest {
    pub(in crate::run) id: String,
    pub(in crate::run) text: String,
    pub(in crate::run) query: ShigureCliQuery,
    pub(in crate::run) task_name: String,
    pub(in crate::run) snapshot: Option<String>,
    pub(in crate::run) subject_bindings: BTreeMap<String, SubjectTarget>,
    pub(in crate::run) scalar_dep_bindings: BTreeMap<String, DepRef>,
    pub(in crate::run) architecture_dep: Option<String>,
    pub(in crate::run) dependencies: Vec<String>,
}

pub(in crate::run) enum ResolvedShigurePayload {
    Task(CheckedShigureTask, ShigureQueryKind),
    Diagram(CheckedDiagramTask),
    Path(Box<CheckedPathTask>),
    Transfer(CheckedTransferTask),
    Robustness(Box<CheckedRobustnessTask>),
    Chevalley(Box<CheckedChevalleyTask>),
    Observations(Box<CheckedObservationTask>),
    Lift(Box<CheckedLiftTask>),
    Artin(Box<CheckedArtinTask>),
    Diagnostics(Box<CheckedDiagnosticsTask>),
    Atlas(Box<CheckedAtlasTask>),
    Occurrence(Box<CheckedOccurrenceTask>),
    Partial(Box<CheckedPartialTask>),
    Revision(Box<CheckedRevisionTask>),
    Multisource(Box<CheckedMultisourceTask>),
    RepairObs(Box<CheckedRepairObsTask>),
    MigrationPlan(Box<CheckedMigrationPlanTask>),
    Visibility(Box<CheckedVisibilityTask>),
    SafeScheme(Box<CheckedSafeSchemeTask>),
    MultiLift(Box<CheckedMultiLiftTask>),
    OpenRepair(Box<CheckedOpenRepairTask>),
    HankelRealization(Box<CheckedHankelTask>),
    IntegerObstruction(Box<CheckedIntObsTask>),
    Silenced(SilenceReason),
}

pub(in crate::run) fn silenced_outcome(reason: SilenceReason) -> ShigureOutcome {
    ShigureOutcome {
        verdict: Verdict::Undetermined(reason),
        coeff_domain: CoeffDomain::Q,
        point_domain: PointDomain::RationalPoints,
        applicability: Vec::new(),
        provenance: Provenance::new(Vec::new(), Vec::new()),
        residual_ideal: Vec::new(),
        empty_witness: None,
        restored: None,
        interaction: None,
        diagram: None,
        path: None,
        transfer: None,
        robustness: None,
        chevalley: None,
        observations: None,
        lift: None,
        artin: None,
        diagnostics: None,
        atlas: None,
        occurrence: None,
        partial: None,
        revision: None,
        multisource: None,
        repair_obs: None,
        migration_plan: None,
        visibility: None,
        safe_scheme: None,
        multi_lift: None,
        open_repair: None,
        hankel_realization: None,
        integer_obstruction: None,
    }
}

impl ResolvedShigurePayload {
    pub(in crate::run) fn execute(&self, obs_pair_cap: Option<usize>) -> ShigureOutcome {
        match self {
            ResolvedShigurePayload::Task(task, kind) => execute_shigure_task(task, *kind),
            ResolvedShigurePayload::Diagram(task) => solve_diagram_task(task),
            ResolvedShigurePayload::Path(task) => solve_path_task(task),
            ResolvedShigurePayload::Transfer(task) => solve_transfer_task(task),
            ResolvedShigurePayload::Robustness(task) => solve_robustness_task(task),
            ResolvedShigurePayload::Chevalley(task) => solve_chevalley_task(task),
            ResolvedShigurePayload::Observations(task) => {
                solve_observation_task_with_pair_cap(task, obs_pair_cap)
            }
            ResolvedShigurePayload::Lift(task) => solve_lift_task(task),
            ResolvedShigurePayload::Artin(task) => solve_artin_task(task),
            ResolvedShigurePayload::Diagnostics(task) => solve_diagnostics_task(task),
            ResolvedShigurePayload::Atlas(task) => solve_atlas_task(task),
            ResolvedShigurePayload::Occurrence(task) => solve_occurrence_task(task),
            ResolvedShigurePayload::Partial(task) => solve_partial_task(task),
            ResolvedShigurePayload::Revision(task) => solve_revision_task(task),
            ResolvedShigurePayload::Multisource(task) => solve_multisource_task(task),
            ResolvedShigurePayload::RepairObs(task) => solve_repair_obs_task(task),
            ResolvedShigurePayload::MigrationPlan(task) => solve_migration_plan_task(task),
            ResolvedShigurePayload::Visibility(task) => solve_visibility_task(task),
            ResolvedShigurePayload::SafeScheme(task) => solve_safe_scheme_task(task),
            ResolvedShigurePayload::MultiLift(task) => solve_multi_lift_task(task),
            ResolvedShigurePayload::OpenRepair(task) => solve_open_repair_task(task),
            ResolvedShigurePayload::HankelRealization(task) => solve_hankel_realization_task(task),
            ResolvedShigurePayload::IntegerObstruction(task) => {
                solve_integer_obstruction_task(task)
            }
            ResolvedShigurePayload::Silenced(reason) => silenced_outcome(reason.clone()),
        }
    }

    /// `Control` をスレッドローカルへ束縛して実行し、実行前後・実行中に中断されていれば `Err(Signal)` を返す。
    pub(in crate::run) fn execute_controlled(
        &self,
        control: &Control,
        obs_pair_cap: Option<usize>,
    ) -> Result<ShigureOutcome, archsig_common::control::Signal> {
        control.checkpoint(Checkpoint::Work)?;
        let outcome =
            archsig_shigure::control::with_active_control(control, || self.execute(obs_pair_cap));
        if let Some(sig) = control.stop_reason() {
            Err(sig)
        } else {
            Ok(outcome)
        }
    }

    pub(in crate::run) fn extract_linear_system(&self) -> Option<ExtractedLinearSystem> {
        match self {
            ResolvedShigurePayload::Task(task, _) => extract_task_linear_system(task),
            _ => None,
        }
    }
}

pub(in crate::run) struct ResolvedShigureRequest {
    pub(in crate::run) parsed: ParsedShigureRequest,
    pub(in crate::run) resolved_task_name: String,
    pub(in crate::run) reading_name: String,
    pub(in crate::run) payload: ResolvedShigurePayload,
}

/// 検査済み `RunArgs` に対して SHIGURE 問い列を実行し、`archsig.summary/1` / `archsig.result/4` を配送する。
pub(super) fn run_shigure_validated(
    io: &mut dyn Io,
    signals: &mut dyn Signals,
    args: &RunArgs,
    control: &Control,
) -> Outcome {
    let parsed_requests = match parse::parse_shigure_requests(&args.asks, signals, control) {
        Ok(reqs) => reqs,
        Err(outcome) => return outcome,
    };

    let map_path = args.inputs.archmap.as_ref().expect("検査済みrunのArchMap");
    let mut io_issues = Vec::new();
    let definitions: Vec<_> = args
        .inputs
        .atom_definitions
        .iter()
        .map(|p| read(p, &mut io_issues))
        .collect();
    let law = read(&args.inputs.law, &mut io_issues);
    let map = read(map_path, &mut io_issues);
    if !io_issues.is_empty() {
        return output::without_result(signals, Status::Error, io_issues);
    }

    let sources = InputSources::from_bytes(
        definitions.into_iter().flatten().collect(),
        law.expect("読込成功を確認したLaw"),
        map.expect("読込成功を確認したArchMap"),
    );

    let checked = match check_inputs(sources, control) {
        Ok(checked) => checked,
        Err(failure) => {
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
            super::diagnostics::decorate_outcome_with_sources(&mut outcome, failure.sources());
            return outcome;
        }
    };

    let resolved = match resolve::resolve_and_convert(&checked, parsed_requests, signals, control) {
        Ok(resolved) => resolved,
        Err(outcome) => return outcome,
    };

    let mut warnings = Vec::new();
    if args.reuse.is_some() {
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

    crate::cli::emit_progress(&format!(
        "run: solving {} shigure question(s)",
        resolved.len()
    ));
    let obs_pair_cap = (crate::cli::effective_detail_level() == crate::cli::DetailLevel::Concise
        && args.inputs.out.is_none())
    .then_some(concise::MAX_CONCISE_EXAMPLES);
    let (executed, interrupted_reason) = parallel::execute_shigure_batch(
        resolved,
        checked.archmap(),
        args.root.as_deref(),
        control,
        crate::cli::active_jobs(),
        obs_pair_cap,
    );

    deliver::deliver_shigure(
        io,
        signals,
        args,
        &checked,
        executed,
        warnings,
        interrupted_reason,
        control,
    )
}

pub(crate) fn enrich_multisource_triage_locations(
    outcome: &mut ShigureOutcome,
    task: Option<&CheckedMultisourceTask>,
    archmap: &archsig_input::archmap::CheckedArchMap,
    root: Option<&std::path::Path>,
) {
    let Some(ms) = outcome.multisource.as_mut() else {
        return;
    };
    if ms.triage_items.is_empty() {
        return;
    }
    let source_to_origin: std::collections::BTreeMap<&str, &str> = task
        .map(|t| {
            t.sources()
                .iter()
                .map(|s| (s.source_id.as_str(), s.origin.origin_id.as_str()))
                .collect()
        })
        .unwrap_or_default();
    let origin_locs: std::collections::BTreeMap<&str, &[archsig_input::archmap::SourceLocation]> =
        archmap
            .origins()
            .iter()
            .map(|o| (o.id.as_str(), o.locations.as_slice()))
            .collect();
    let mut cand_origin: std::collections::BTreeMap<&str, &str> = std::collections::BTreeMap::new();
    for cands in archmap.all_candidates().values() {
        for c in cands {
            cand_origin.insert(c.id.as_str(), c.origin.as_str());
        }
    }
    let mut file_cache: std::collections::BTreeMap<std::path::PathBuf, Option<String>> =
        std::collections::BTreeMap::new();

    for item in &mut ms.triage_items {
        let mut orig_ids: std::collections::BTreeSet<&str> = std::collections::BTreeSet::new();
        for sid in &item.source_ids {
            if let Some(&mapped) = source_to_origin.get(sid.as_str()) {
                orig_ids.insert(mapped);
            } else {
                orig_ids.insert(sid.split_once('#').map_or(sid.as_str(), |(base, _)| base));
            }
        }
        for cid in &item.candidate_ids {
            if let Some(&oid) = cand_origin.get(cid.as_str()) {
                orig_ids.insert(oid);
            }
        }
        type LocationKey<'a> = (&'a str, &'a str, Option<(usize, usize)>);
        let mut dedup: std::collections::BTreeSet<LocationKey<'_>> =
            std::collections::BTreeSet::new();
        for oid in orig_ids {
            if let Some(locs) = origin_locs.get(oid) {
                for l in *locs {
                    let span = l.span.map(|(s, e)| (s as usize, e as usize));
                    dedup.insert((l.source.as_str(), l.path.as_str(), span));
                }
            }
        }
        item.locations = dedup
            .into_iter()
            .map(|(source, path, span)| {
                let (line_start, line_end) = if let Some(repo_root) = root {
                    let abs = repo_root.join(path);
                    let text_opt = file_cache.entry(abs.clone()).or_insert_with(|| {
                        archsig_common::limits::read_regular_file_bounded(
                            &abs,
                            crate::run::active_max_file_bytes(),
                        )
                        .ok()
                        .and_then(|b| String::from_utf8(b).ok())
                    });
                    match (text_opt.as_deref(), span) {
                        (Some(text), Some((s, e))) if text.get(s..e).is_some() => {
                            let (ls, le) =
                                crate::commands::evidence_all::byte_span_to_lines(text, s, e);
                            (Some(ls), Some(le))
                        }
                        (Some(text), None) => {
                            let (ls, le) = crate::commands::evidence_all::byte_span_to_lines(
                                text,
                                0,
                                text.len(),
                            );
                            (Some(ls), Some(le))
                        }
                        _ => (None, None),
                    }
                } else {
                    (None, None)
                };
                archsig_shigure::ir::TriageLocation {
                    source: source.to_owned(),
                    path: path.to_owned(),
                    span,
                    line_start,
                    line_end,
                }
            })
            .collect();
    }
}
