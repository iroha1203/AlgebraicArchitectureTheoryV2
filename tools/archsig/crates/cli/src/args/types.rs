//! CLI 引数型定義（共通オプション・16 コマンド別オプション構造体）。

use std::collections::BTreeMap;
use std::path::PathBuf;
use std::time::Duration;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OutputFormat {
    Json,
    Pretty,
    Human,
}

#[derive(Clone, Debug)]
pub struct GlobalOpts {
    pub workspace: Option<PathBuf>,
    pub root: Option<PathBuf>,
    pub schemas: Vec<PathBuf>,
    pub laws: Vec<PathBuf>,
    pub maps: Vec<PathBuf>,
    pub locked: bool,
    pub no_root: bool,
    pub no_cache: bool,
    pub format: OutputFormat,
    pub full_evidence: bool,
    pub limits: BTreeMap<String, u64>,
    pub timeout: Option<Duration>,
    pub jobs: usize,
    pub max_file_bytes: u64,
    pub out_dir: Option<PathBuf>,
    pub overwrite: bool,
    pub create_parents: bool,
    pub no_fsync: bool,
    pub verbose: bool,
}

impl Default for GlobalOpts {
    fn default() -> Self {
        Self {
            workspace: None,
            root: None,
            schemas: Vec::new(),
            laws: Vec::new(),
            maps: Vec::new(),
            locked: false,
            no_root: false,
            no_cache: false,
            format: OutputFormat::Json,
            full_evidence: false,
            limits: BTreeMap::new(),
            timeout: None,
            jobs: 1,
            max_file_bytes: archsig_common::limits::DEFAULT_MAX_FILE_BYTES,
            out_dir: None,
            overwrite: false,
            create_parents: false,
            no_fsync: false,
            verbose: false,
        }
    }
}

#[derive(Clone, Debug)]
pub struct ParsedCli {
    pub global: GlobalOpts,
    pub cmd: Command,
}

#[derive(Clone, Debug)]
pub enum Command {
    Init(InitOpts),
    Fmt(FmtOpts),
    Lock(LockOpts),
    Status(StatusOpts),
    Record(RecordOpts),
    Verify(VerifyOpts),
    Solve(SolveOpts),
    Compose(ComposeOpts),
    Triage(TriageOpts),
    PlanObs(PlanObsOpts),
    Diff(DiffOpts),
    Show(ShowOpts),
    Explain(ExplainOpts),
    TlaExport(TlaExportOpts),
    TlaIngest(TlaIngestOpts),
    Version,
    Help(HelpOpts),
}

impl Command {
    pub fn name(&self) -> &'static str {
        match self {
            Self::Init(_) => "init",
            Self::Fmt(_) => "fmt",
            Self::Lock(_) => "lock",
            Self::Status(_) => "status",
            Self::Record(_) => "record",
            Self::Verify(_) => "verify",
            Self::Solve(_) => "solve",
            Self::Compose(_) => "compose",
            Self::Triage(_) => "triage",
            Self::PlanObs(_) => "plan-obs",
            Self::Diff(_) => "diff",
            Self::Show(_) => "show",
            Self::Explain(_) => "explain",
            Self::TlaExport(_) => "tla export",
            Self::TlaIngest(_) => "tla ingest",
            Self::Version => "version",
            Self::Help(_) => "help",
        }
    }

    pub fn is_compute(&self) -> bool {
        matches!(
            self,
            Self::Verify(_)
                | Self::Solve(_)
                | Self::Compose(_)
                | Self::Triage(_)
                | Self::PlanObs(_)
                | Self::Diff(_)
                | Self::TlaExport(_)
                | Self::TlaIngest(_)
        )
    }
}

#[derive(Clone, Debug, Default)]
pub struct InitOpts {
    pub name: Option<String>,
    pub dir: Option<PathBuf>,
}

#[derive(Clone, Debug, Default)]
pub struct FmtOpts {
    pub check: bool,
    pub paths: Vec<PathBuf>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum LockMode {
    #[default]
    Update,
    Check,
    Relocate,
    Rehash,
}

#[derive(Clone, Debug, Default)]
pub struct LockOpts {
    pub mode: LockMode,
    pub anchor: Option<String>,
}

#[derive(Clone, Debug, Default)]
pub struct StatusOpts {
    pub freshness: bool,
}

#[derive(Clone, Debug, Default)]
pub struct ShowOpts {
    pub handle: String,
    pub evidence: bool,
    pub candidate: Option<usize>,
}

#[derive(Clone, Debug, Default)]
pub struct ExplainOpts {
    pub handle: String,
    pub candidate: Option<usize>,
}

#[derive(Clone, Debug, Default)]
pub struct HelpOpts {
    pub topic: Option<String>,
}

#[derive(Clone, Debug, Default)]
pub struct RecordOpts {
    pub batch: Option<String>,
    pub snapshot: Option<String>,
    pub extends: Option<String>,
    pub origin: Option<String>,
    pub mode: Option<String>,
    pub via: Option<String>,
    pub at: Option<String>,
    pub note: Option<String>,
    pub subject: Option<String>,
    pub owned_by: Option<String>,
    pub sets: Vec<String>,
    pub candidate: bool,
    pub aliases: Vec<String>,
    pub completes: Vec<String>,
    pub removes: Vec<String>,
    pub interpretation: Option<String>,
    pub on: Option<String>,
    pub adopt: Option<String>,
    pub branch: Option<String>,
    pub where_expr: Option<String>,
    pub branch_params: Vec<String>,
    pub trace: Option<String>,
    pub observing: Option<String>,
    pub entries: Vec<String>,
}

#[derive(Clone, Debug, Default)]
pub struct VerifyOpts {
    pub snapshot: Option<String>,
    pub law_module: Option<String>,
    pub targets: Vec<String>,
    pub ops: Vec<String>,
    pub eval_view: Option<String>,
    pub bindings: Vec<String>,
    pub on_handle: Option<String>,
    pub from_diff: Option<String>,
    pub baseline: Option<String>,
    pub all_words: bool,
    pub entity: Option<String>,
    pub param_vals: Vec<String>,
    pub dual_probe: bool,
    pub closed_scope: bool,
    pub exposes: Vec<String>,
    pub change: Option<String>,
    pub max_violations: Option<usize>,
    pub all_violations: bool,
    pub include_optional: bool,
}

#[derive(Clone, Debug, Default)]
pub struct SolveOpts {
    pub change: Option<String>,
    pub from_handle: Option<String>,
    pub on_handle: Option<String>,
    pub allow_scope: Option<Vec<String>>,
    pub freeze_slots: Vec<String>,
    pub snapshot: Option<String>,
    pub law_module: Option<String>,
    pub targets: Vec<String>,
    pub bindings: Vec<String>,
    pub diagnose: bool,
    pub optimize: Vec<String>,
    pub future_req: Option<String>,
    pub extra_future_reqs: Vec<String>,
    pub req_dirs: Vec<String>,
    pub compare_laws: Vec<String>,
    pub rational_relax: bool,
    pub max_candidates: Option<usize>,
    pub why_not: Vec<String>,
    pub each_violating: bool,
}

#[derive(Clone, Debug)]
pub struct ComposeOpts {
    pub mode: archsig_compiler::ComposeMode,
    pub correspondences: Vec<String>,
    pub snapshots: Vec<String>,
    pub joins: Vec<String>,
    pub handles: Vec<String>,
    pub exposes: Vec<String>,
    pub change: Option<String>,
    pub law_module: Option<String>,
    pub before_law: Option<String>,
    pub after_law: Option<String>,
    pub migrate: Option<String>,
    pub max_steps: Option<u64>,
    pub from_phase: Option<String>,
    pub to_phase: Option<String>,
    pub require_full_domain: bool,
    pub coarse: Option<String>,
    pub fine: Option<String>,
    pub coeff_target: Option<String>,
}

#[derive(Clone, Debug, Default)]
pub struct TriageOpts {
    pub snapshot: Option<String>,
    pub law_module: Option<String>,
    pub targets: Vec<String>,
    pub aliases: bool,
    pub correspondence: Option<String>,
    pub exposes: Vec<String>,
    pub context_closed: bool,
    pub compare_snapshots: Vec<String>,
}

#[derive(Clone, Debug, Default)]
pub struct PlanObsOpts {
    pub from_handle: Option<String>,
    pub on_handle: Option<String>,
    pub snapshot: Option<String>,
    pub targets: Vec<String>,
    pub interpretation: Option<String>,
    pub change: Option<String>,
    pub adaptive: bool,
    pub from_trace: Option<String>,
    pub max_state_dims: Vec<String>,
    pub compare: Option<String>,
    pub check_minimality: bool,
    pub check_fibers: bool,
    pub exposes: Vec<String>,
    pub goal: Option<String>,
    pub observations: Vec<String>,
    pub max_strata: Option<usize>,
    pub predict_words: Vec<String>,
    pub test_cases: bool,
    pub coverage: bool,
    pub op_graph: bool,
    pub from_diff: Option<String>,
    pub from_tla: Option<String>,
    pub law_module: Option<String>,
}

#[derive(Clone, Debug, Default)]
pub struct DiffOpts {
    pub impact: bool,
    pub changed: Vec<String>,
    pub changed_diff: Vec<String>,
    pub snapshots: Vec<String>,
    pub on_handle: Option<String>,
    pub targets: Vec<String>,
    pub snf_reuse: bool,
}

#[derive(Clone, Debug)]
pub struct TlaExportOpts {
    pub law_module: Option<String>,
    pub snapshot: Option<String>,
    pub subjects: Vec<String>,
    pub on_handle: Option<String>,
    pub from_mapping: Option<PathBuf>,
    pub module: Option<String>,
    pub bounds: Vec<(String, i64, i64)>,
    pub param_bounds: Vec<(String, i64, i64)>,
    pub ops: Vec<String>,
    pub state_constraints: Vec<String>,
    pub eventually: Vec<String>,
    pub fairness: Option<String>,
    pub check_deadlock_explicit: bool,
    pub check_deadlock: bool,
}

impl Default for TlaExportOpts {
    fn default() -> Self {
        Self {
            law_module: None,
            snapshot: None,
            subjects: Vec::new(),
            on_handle: None,
            from_mapping: None,
            module: None,
            bounds: Vec::new(),
            param_bounds: Vec::new(),
            ops: Vec::new(),
            state_constraints: Vec::new(),
            eventually: Vec::new(),
            fairness: None,
            check_deadlock_explicit: false,
            check_deadlock: true,
        }
    }
}

#[derive(Clone, Debug, Default)]
pub struct TlaIngestOpts {
    pub mapping: Option<PathBuf>,
    pub tlc_log: Option<PathBuf>,
    pub snapshot: Option<String>,
    pub record_entity: Option<String>,
    pub record_subject: Option<String>,
}
