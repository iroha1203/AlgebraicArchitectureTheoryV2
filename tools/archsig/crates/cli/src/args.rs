//! 全 16 コマンドの決定論的 CLI 引数パーサ・共通フラグ定義。

use crate::spec::{CommandSpec, FlagArity, GLOBAL_FLAGS, find_command_spec};
use archsig_common::limits::SHIGURE_LIMIT_KEYS;
use archsig_ir::{IrError, IrResult};
use std::collections::{BTreeMap, BTreeSet};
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

pub fn sniff_output_format(args: &[String]) -> OutputFormat {
    let mut fmt = OutputFormat::Json;
    let mut i = 0;
    while i < args.len() {
        let a = args[i].as_str();
        if a == "-H" || a == "--human" {
            fmt = OutputFormat::Human;
        } else if let Some(val) = a.strip_prefix("--format=") {
            fmt = match val {
                "human" => OutputFormat::Human,
                "pretty" => OutputFormat::Pretty,
                "json" => OutputFormat::Json,
                _ => fmt,
            };
        } else if a == "--format" && i + 1 < args.len() {
            fmt = match args[i + 1].as_str() {
                "human" => OutputFormat::Human,
                "pretty" => OutputFormat::Pretty,
                "json" => OutputFormat::Json,
                _ => fmt,
            };
            i += 1;
        }
        i += 1;
    }
    fmt
}

/// 引数スライス（サブコマンドから先頭、argv[0] なし想定）をパースする。
pub fn parse_cli_args(raw_args: &[String]) -> IrResult<ParsedCli> {
    let mut global = GlobalOpts::default();
    let mut seen_global = BTreeSet::<&'static str>::new();
    let mut remainder: Vec<String> = Vec::with_capacity(raw_args.len());
    let mut i = 0;
    while i < raw_args.len() {
        if consume_global_flag(&mut global, &mut seen_global, raw_args, &mut i)? {
            continue;
        }
        remainder.push(raw_args[i].clone());
        i += 1;
    }

    if global.root.is_some() && global.no_root {
        return Err(IrError::usage(
            "conflicting_flags",
            "cannot combine `--root` with `--no-root`",
        ));
    }
    if global.locked && global.no_root {
        return Err(IrError::usage(
            "conflicting_flags",
            "cannot combine `--locked` with `--no-root`",
        ));
    }

    if remainder.is_empty() {
        return Ok(ParsedCli {
            global,
            cmd: Command::Help(HelpOpts { topic: None }),
        });
    }

    let head = remainder[0].as_str();
    if head == "--help" || head == "-h" {
        return Ok(ParsedCli {
            global,
            cmd: Command::Help(HelpOpts { topic: None }),
        });
    }
    if head == "--version" || head == "-V" {
        return Ok(ParsedCli {
            global,
            cmd: Command::Version,
        });
    }
    if head.starts_with('-') {
        return Err(IrError::usage(
            "unknown_flag",
            format!("unknown global flag or missing command before `{head}`"),
        ));
    }

    let rest = &remainder[1..];
    let has_help = rest.iter().any(|a| a == "--help" || a == "-h");
    let cmd = match head {
        "version" if has_help => Command::Help(HelpOpts {
            topic: Some("version".to_owned()),
        }),
        "version" => {
            if let Some(x) = rest.first() {
                return Err(IrError::usage(
                    "unexpected_arg",
                    format!("`version` takes no arguments, found `{x}`"),
                ));
            }
            Command::Version
        }
        "help" if has_help => Command::Help(HelpOpts {
            topic: Some("help".to_owned()),
        }),
        "help" => {
            let topic = match rest {
                [] => None,
                [t] => Some(t.clone()),
                [a, b] if a == "tla" && matches!(b.as_str(), "export" | "ingest") => {
                    Some(format!("tla {b}"))
                }
                _ => {
                    return Err(IrError::usage(
                        "unexpected_arg",
                        "`help` accepts at most one command name (or `tla export`/`tla ingest`)",
                    ));
                }
            };
            Command::Help(HelpOpts { topic })
        }
        "init" | "fmt" | "lock" | "status" | "show" | "explain" | "record" | "verify" | "solve"
        | "compose" | "triage" | "plan-obs" | "diff"
            if has_help =>
        {
            Command::Help(HelpOpts {
                topic: Some(head.to_owned()),
            })
        }
        "init" => Command::Init(build_init_opts(rest)?),
        "fmt" => Command::Fmt(build_fmt_opts(rest)?),
        "lock" => Command::Lock(build_lock_opts(rest)?),
        "status" => Command::Status(build_status_opts(rest, &global)?),
        "show" => Command::Show(build_show_opts(rest)?),
        "explain" => Command::Explain(build_explain_opts(rest)?),
        "record" => Command::Record(build_record_opts(rest)?),
        "verify" => Command::Verify(build_verify_opts(rest)?),
        "solve" => Command::Solve(build_solve_opts(rest)?),
        "compose" => Command::Compose(build_compose_opts(rest)?),
        "triage" => Command::Triage(build_triage_opts(rest)?),
        "plan-obs" => Command::PlanObs(build_plan_obs_opts(rest)?),
        "diff" => Command::Diff(build_diff_opts(rest)?),
        "tla" => {
            if has_help {
                let topic = match rest.first().map(String::as_str) {
                    Some("export") => "tla export",
                    Some("ingest") => "tla ingest",
                    _ => "tla",
                };
                Command::Help(HelpOpts {
                    topic: Some(topic.to_owned()),
                })
            } else {
                let Some(sub) = rest.first().map(String::as_str) else {
                    return Err(IrError::usage(
                        "missing_subcommand",
                        "`archsig tla` requires subcommand `export` or `ingest`",
                    ));
                };
                let sub_rest = &rest[1..];
                match sub {
                    "export" => Command::TlaExport(build_tla_export_opts(sub_rest, &global)?),
                    "ingest" => Command::TlaIngest(build_tla_ingest_opts(sub_rest)?),
                    other => {
                        return Err(IrError::usage(
                            "unknown_subcommand",
                            format!("unknown `archsig tla` subcommand `{other}`"),
                        ));
                    }
                }
            }
        }
        other => {
            return Err(IrError::usage(
                "unknown_command",
                format!("unknown command `{other}` (run `archsig help`)"),
            ));
        }
    };

    Ok(ParsedCli { global, cmd })
}

fn split_flag_token(tok: &str) -> (&str, Option<&str>) {
    if tok.starts_with("--")
        && let Some((k, v)) = tok.split_once('=')
    {
        return (k, Some(v));
    }
    (tok, None)
}

fn reject_inline_val(flag: &str, inline: Option<&str>) -> IrResult<()> {
    if let Some(v) = inline {
        return Err(IrError::usage(
            "unexpected_flag_value",
            format!("flag `{flag}` does not accept a value (`={v}`)"),
        ));
    }
    Ok(())
}

fn next_val(
    args: &[String],
    idx: &mut usize,
    inline: Option<&str>,
    flag: &str,
) -> IrResult<String> {
    if let Some(v) = inline {
        *idx += 1;
        return Ok(v.to_owned());
    }
    if *idx + 1 >= args.len() {
        return Err(IrError::usage(
            "missing_flag_value",
            format!("flag `{flag}` requires a value"),
        ));
    }
    let val = args[*idx + 1].clone();
    *idx += 2;
    Ok(val)
}

fn consume_global_flag(
    g: &mut GlobalOpts,
    seen: &mut BTreeSet<&'static str>,
    args: &[String],
    idx: &mut usize,
) -> IrResult<bool> {
    let tok = args[*idx].as_str();
    let (name, inline_val) = split_flag_token(tok);
    let Some(spec) = GLOBAL_FLAGS.iter().find(|f| f.names.contains(&name)) else {
        return Ok(false);
    };
    let val = match spec.arity {
        FlagArity::Bool => {
            reject_inline_val(name, inline_val)?;
            *idx += 1;
            None
        }
        FlagArity::Value => Some(next_val(args, idx, inline_val, name)?),
        _ => unreachable!("global flag only uses Bool or Value"),
    };
    match spec.key {
        "--human" => {
            if !seen.insert("--format") {
                return Err(IrError::usage(
                    "conflicting_flags",
                    "cannot combine or repeat output format flags (`--format` / `-H`)",
                ));
            }
            g.format = OutputFormat::Human;
        }
        "--verbose" => g.verbose = true,
        "--locked" => g.locked = true,
        "--no-root" => g.no_root = true,
        "--no-cache" => g.no_cache = true,
        "--full-evidence" => g.full_evidence = true,
        "--overwrite" => g.overwrite = true,
        "--create-parents" => g.create_parents = true,
        "--no-fsync" => g.no_fsync = true,
        "--workspace" => {
            if !seen.insert("--workspace") {
                return Err(IrError::usage(
                    "conflicting_flags",
                    "duplicate flag `--workspace`",
                ));
            }
            g.workspace = Some(PathBuf::from(val.unwrap()));
        }
        "--root" => {
            if !seen.insert("--root") {
                return Err(IrError::usage(
                    "conflicting_flags",
                    "duplicate flag `--root`",
                ));
            }
            g.root = Some(PathBuf::from(val.unwrap()));
        }
        "--schema" => push_csv_paths(&mut g.schemas, &val.unwrap()),
        "--law" => push_csv_paths(&mut g.laws, &val.unwrap()),
        "--map" => push_csv_paths(&mut g.maps, &val.unwrap()),
        "--out" => {
            if !seen.insert("--out") {
                return Err(IrError::usage(
                    "conflicting_flags",
                    "duplicate flag `--out`",
                ));
            }
            g.out_dir = Some(PathBuf::from(val.unwrap()));
        }
        "--format" => {
            if !seen.insert("--format") {
                return Err(IrError::usage(
                    "conflicting_flags",
                    "cannot combine or repeat output format flags (`--format` / `-H`)",
                ));
            }
            let v = val.unwrap();
            g.format = match v.as_str() {
                "json" => OutputFormat::Json,
                "pretty" => OutputFormat::Pretty,
                "human" => OutputFormat::Human,
                _ => {
                    return Err(IrError::usage(
                        "invalid_format",
                        format!("invalid --format `{v}` (expected json|pretty|human)"),
                    ));
                }
            };
        }
        "--limit" => {
            let kv = val.unwrap();
            let (k, raw_v) = kv
                .split_once('=')
                .ok_or_else(|| IrError::usage("invalid_limit", "--limit must have form KEY=N"))?;
            if !SHIGURE_LIMIT_KEYS.contains(&k) {
                return Err(IrError::usage(
                    "unknown_limit_key",
                    format!("unknown --limit key `{k}`"),
                ));
            }
            let n = raw_v.parse::<u64>().map_err(|_| {
                IrError::usage(
                    "invalid_limit",
                    format!("invalid integer `{raw_v}` for `{k}`"),
                )
            })?;
            if n == 0 {
                return Err(IrError::usage(
                    "invalid_limit",
                    format!("`--limit {k}=0` must be >= 1"),
                ));
            }
            g.limits.insert(k.to_owned(), n);
        }
        "--timeout" => {
            if !seen.insert("--timeout") {
                return Err(IrError::usage(
                    "conflicting_flags",
                    "duplicate flag `--timeout`",
                ));
            }
            let raw = val.unwrap();
            g.timeout = Some(parse_duration(&raw)?);
        }
        "--jobs" => {
            if !seen.insert("--jobs") {
                return Err(IrError::usage(
                    "conflicting_flags",
                    "duplicate flag `--jobs`",
                ));
            }
            let raw = val.unwrap();
            let j = raw.parse::<usize>().map_err(|_| {
                IrError::usage("invalid_jobs", format!("invalid `--jobs` integer `{raw}`"))
            })?;
            if j == 0 {
                return Err(IrError::usage("invalid_jobs", "`--jobs` must be >= 1"));
            }
            g.jobs = j;
        }
        "--max-file-bytes" => {
            if !seen.insert("--max-file-bytes") {
                return Err(IrError::usage(
                    "conflicting_flags",
                    "duplicate flag `--max-file-bytes`",
                ));
            }
            let raw = val.unwrap();
            let b = raw.parse::<u64>().map_err(|_| {
                IrError::usage(
                    "invalid_max_file_bytes",
                    format!("invalid `--max-file-bytes` `{raw}`"),
                )
            })?;
            if b == 0 {
                return Err(IrError::usage(
                    "invalid_max_file_bytes",
                    "`--max-file-bytes` must be >= 1",
                ));
            }
            g.max_file_bytes = b;
        }
        other => unreachable!("unhandled global flag `{other}`"),
    }
    Ok(true)
}

fn push_csv_paths(dst: &mut Vec<PathBuf>, raw: &str) {
    for p in raw.split(',') {
        if !p.is_empty() {
            dst.push(PathBuf::from(p));
        }
    }
}

fn parse_duration(raw: &str) -> IrResult<Duration> {
    let s = raw.trim();
    if let Some(ms) = s.strip_suffix("ms") {
        let n = ms
            .parse::<u64>()
            .map_err(|_| IrError::usage("invalid_timeout", format!("invalid timeout `{raw}`")))?;
        if n == 0 {
            return Err(IrError::usage(
                "invalid_timeout",
                format!("`--timeout {raw}` must be > 0"),
            ));
        }
        return Ok(Duration::from_millis(n));
    }
    if let Some(secs) = s.strip_suffix('s') {
        let n = secs
            .parse::<u64>()
            .map_err(|_| IrError::usage("invalid_timeout", format!("invalid timeout `{raw}`")))?;
        if n == 0 {
            return Err(IrError::usage(
                "invalid_timeout",
                format!("`--timeout {raw}` must be > 0"),
            ));
        }
        return Ok(Duration::from_secs(n));
    }
    if let Some(mins) = s.strip_suffix('m') {
        let n = mins
            .parse::<u64>()
            .map_err(|_| IrError::usage("invalid_timeout", format!("invalid timeout `{raw}`")))?;
        if n == 0 {
            return Err(IrError::usage(
                "invalid_timeout",
                format!("`--timeout {raw}` must be > 0"),
            ));
        }
        return Ok(Duration::from_secs(n.saturating_mul(60)));
    }
    if let Some(hrs) = s.strip_suffix('h') {
        let n = hrs
            .parse::<u64>()
            .map_err(|_| IrError::usage("invalid_timeout", format!("invalid timeout `{raw}`")))?;
        if n == 0 {
            return Err(IrError::usage(
                "invalid_timeout",
                format!("`--timeout {raw}` must be > 0"),
            ));
        }
        return Ok(Duration::from_secs(n.saturating_mul(3600)));
    }
    Err(IrError::usage(
        "invalid_timeout",
        format!("invalid --timeout `{raw}` (expected e.g. 500ms, 30s, 5m, 1h)"),
    ))
}

#[derive(Clone, Debug)]
enum RawFlagVal {
    Present,
    Str(String),
    List(Vec<String>),
    BoolVal(bool),
}

impl RawFlagVal {
    fn as_str(&self) -> &str {
        match self {
            Self::Str(s) => s.as_str(),
            _ => unreachable!("expected string flag value"),
        }
    }

    fn into_string(self) -> String {
        match self {
            Self::Str(s) => s,
            _ => unreachable!("expected string flag value"),
        }
    }

    fn into_list(self) -> Vec<String> {
        match self {
            Self::List(v) => v,
            _ => unreachable!("expected list flag value"),
        }
    }

    fn as_bool(&self) -> bool {
        match self {
            Self::BoolVal(b) => *b,
            _ => unreachable!("expected bool flag value"),
        }
    }
}

struct ParsedSpecTokens {
    flags: Vec<(&'static str, RawFlagVal)>,
    positionals: Vec<String>,
}

fn unknown_flag_or_pos(tok: &str, cmd: &str) -> IrError {
    if tok.starts_with('-') {
        IrError::usage("unknown_flag", format!("unknown flag `{tok}` for `{cmd}`"))
    } else {
        IrError::usage(
            "unexpected_arg",
            format!("unexpected positional argument `{tok}` for `{cmd}`"),
        )
    }
}

fn is_repeatable_subcommand_flag(cmd_name: &str, key: &str) -> bool {
    matches!(
        (cmd_name, key),
        (
            "record",
            "--set" | "--alias" | "--complete" | "--remove" | "--param" | "--entry"
        ) | (
            "verify",
            "--target" | "--bind" | "--op" | "--param-val" | "--expose"
        ) | (
            "solve",
            "--freeze"
                | "--target"
                | "--bind"
                | "--optimize"
                | "--future-req"
                | "--req-dir"
                | "--compare-law"
                | "--why-not"
        ) | (
            "compose",
            "--correspondence" | "--snapshot" | "--join" | "--expose"
        ) | ("triage", "--target" | "--expose")
            | (
                "plan-obs",
                "--target" | "--max-state-dim" | "--expose" | "--observe" | "--predict"
            )
            | ("diff", "--changed" | "--changed-diff" | "--target")
            | (
                "tla export",
                "--subject"
                    | "--bound"
                    | "--param"
                    | "--op"
                    | "--state-constraint"
                    | "--eventually"
            )
    )
}

fn parse_with_spec(args: &[String], cmd_name: &str) -> IrResult<ParsedSpecTokens> {
    let spec: &CommandSpec = find_command_spec(cmd_name).expect("command spec must exist");
    let mut flags = Vec::new();
    let mut seen_single = BTreeSet::<&'static str>::new();
    let mut positionals = Vec::new();
    let mut i = 0;
    while i < args.len() {
        let tok = args[i].as_str();
        let (name, inline_val) = split_flag_token(tok);
        if let Some(fs) = spec.flags.iter().find(|f| f.matches(name)) {
            if matches!(fs.arity, FlagArity::Value)
                && !is_repeatable_subcommand_flag(cmd_name, fs.key)
                && !seen_single.insert(fs.key)
            {
                return Err(IrError::usage(
                    "conflicting_flags",
                    format!("duplicate flag `{}` for `{cmd_name}`", fs.key),
                ));
            }
            let val = match fs.arity {
                FlagArity::Bool => {
                    reject_inline_val(name, inline_val)?;
                    i += 1;
                    RawFlagVal::Present
                }
                FlagArity::Value => {
                    let v = next_val(args, &mut i, inline_val, name)?;
                    RawFlagVal::Str(v)
                }
                FlagArity::TwoTokensOrInline => {
                    if let Some(v) = inline_val {
                        i += 1;
                        RawFlagVal::Str(v.to_owned())
                    } else {
                        let first = next_val(args, &mut i, None, name)?;
                        if i >= args.len() || args[i].starts_with('-') {
                            return Err(IrError::usage(
                                "missing_flag_value",
                                format!("`{name}` expects KIND TARGET"),
                            ));
                        }
                        let second = args[i].clone();
                        i += 1;
                        RawFlagVal::Str(format!("{first} {second}"))
                    }
                }
                FlagArity::GreedyNonFlagCsv => {
                    reject_inline_val(name, inline_val)?;
                    i += 1;
                    let mut collected = Vec::new();
                    while i < args.len() && !args[i].starts_with('-') {
                        push_csv(&mut collected, &args[i]);
                        i += 1;
                    }
                    RawFlagVal::List(collected)
                }
                FlagArity::OptionalBool => {
                    let b = if let Some(v) = inline_val {
                        i += 1;
                        parse_bool_literal(v, name)?
                    } else if i + 1 < args.len() && matches!(args[i + 1].as_str(), "true" | "false")
                    {
                        let b = args[i + 1] == "true";
                        i += 2;
                        b
                    } else {
                        i += 1;
                        true
                    };
                    RawFlagVal::BoolVal(b)
                }
            };
            flags.push((fs.key, val));
        } else if !tok.starts_with('-') && spec.accepts_positionals {
            positionals.push(tok.to_owned());
            i += 1;
        } else {
            return Err(unknown_flag_or_pos(name, spec.name));
        }
    }
    Ok(ParsedSpecTokens { flags, positionals })
}

fn parse_bool_literal(raw: &str, flag: &str) -> IrResult<bool> {
    match raw {
        "true" => Ok(true),
        "false" => Ok(false),
        _ => Err(IrError::usage(
            "invalid_flag_value",
            format!("{flag} expects true|false, got `{raw}`"),
        )),
    }
}

fn push_csv(dst: &mut Vec<String>, raw: &str) {
    for part in raw.split(',') {
        let t = part.trim();
        if !t.is_empty() {
            dst.push(t.to_owned());
        }
    }
}

fn push_csv_balanced(dst: &mut Vec<String>, raw: &str) {
    let mut depth = 0usize;
    let mut in_str = false;
    let mut escaped = false;
    let mut start = 0usize;
    for (idx, ch) in raw.char_indices() {
        if in_str {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_str = false;
            }
            continue;
        }
        match ch {
            '"' => in_str = true,
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                let t = raw[start..idx].trim();
                if !t.is_empty() {
                    dst.push(t.to_owned());
                }
                start = idx + 1;
            }
            _ => {}
        }
    }
    let tail = raw[start..].trim();
    if !tail.is_empty() {
        dst.push(tail.to_owned());
    }
}

fn parse_bound_kv(raw: &str, flag: &str) -> IrResult<(String, i64, i64)> {
    let (key, range) = raw.split_once('=').ok_or_else(|| {
        IrError::usage("invalid_bound_arg", format!("{flag} expects KEY=MIN..MAX"))
    })?;
    let (min_s, max_s) = range
        .split_once("..")
        .ok_or_else(|| IrError::usage("invalid_bound_arg", format!("{flag} expects MIN..MAX")))?;
    let min = min_s.parse::<i64>().map_err(|_| {
        IrError::usage(
            "invalid_bound_arg",
            format!("invalid integer bound min `{min_s}`"),
        )
    })?;
    let max = max_s.parse::<i64>().map_err(|_| {
        IrError::usage(
            "invalid_bound_arg",
            format!("invalid integer bound max `{max_s}`"),
        )
    })?;
    Ok((key.to_owned(), min, max))
}

fn build_init_opts(args: &[String]) -> IrResult<InitOpts> {
    let parsed = parse_with_spec(args, "init")?;
    let mut out = InitOpts::default();
    for (k, v) in parsed.flags {
        match k {
            "--name" => out.name = Some(v.into_string()),
            "--dir" => out.dir = Some(PathBuf::from(v.into_string())),
            _ => unreachable!(),
        }
    }
    Ok(out)
}

fn build_fmt_opts(args: &[String]) -> IrResult<FmtOpts> {
    let parsed = parse_with_spec(args, "fmt")?;
    let mut out = FmtOpts::default();
    for (k, _) in parsed.flags {
        if k == "--check" {
            out.check = true;
        }
    }
    out.paths = parsed.positionals.into_iter().map(PathBuf::from).collect();
    Ok(out)
}

fn build_lock_opts(args: &[String]) -> IrResult<LockOpts> {
    let parsed = parse_with_spec(args, "lock")?;
    let mut out = LockOpts::default();
    let mut mode_set = false;
    let mut set_mode = |m: LockMode| -> IrResult<()> {
        if mode_set {
            return Err(IrError::usage(
                "conflicting_flags",
                "`archsig lock` accepts at most one of --check, --relocate, --rehash",
            ));
        }
        mode_set = true;
        out.mode = m;
        Ok(())
    };
    for (k, v) in parsed.flags {
        match k {
            "--check" => set_mode(LockMode::Check)?,
            "--relocate" => set_mode(LockMode::Relocate)?,
            "--rehash" => set_mode(LockMode::Rehash)?,
            "--anchor" => out.anchor = Some(v.into_string()),
            _ => unreachable!(),
        }
    }
    if out.anchor.is_some() && out.mode != LockMode::Rehash {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--anchor` can only be used with `archsig lock --rehash`",
        ));
    }
    Ok(out)
}

fn build_status_opts(args: &[String], global: &GlobalOpts) -> IrResult<StatusOpts> {
    let parsed = parse_with_spec(args, "status")?;
    let mut out = StatusOpts::default();
    for (k, _) in parsed.flags {
        if k == "--freshness" {
            out.freshness = true;
        }
    }
    if out.freshness && global.no_root {
        return Err(IrError::usage(
            "conflicting_flags",
            "`archsig status --freshness` cannot be combined with `--no-root`",
        ));
    }
    Ok(out)
}

fn build_show_opts(args: &[String]) -> IrResult<ShowOpts> {
    build_handle_inspect_opts(args, "show")
}

fn build_explain_opts(args: &[String]) -> IrResult<ExplainOpts> {
    let parsed = build_handle_inspect_opts(args, "explain")?;
    Ok(ExplainOpts {
        handle: parsed.handle,
        candidate: parsed.candidate,
    })
}

fn build_handle_inspect_opts(args: &[String], cmd_name: &str) -> IrResult<ShowOpts> {
    let parsed = parse_with_spec(args, cmd_name)?;
    let mut out = ShowOpts::default();
    let mut hash_candidate: Option<usize> = None;
    let mut flag_candidate: Option<usize> = None;

    if let Some(first_pos) = parsed.positionals.first() {
        let href = archsig_ir::store::HandleRef::parse(first_pos)?;
        out.handle = href.handle;
        hash_candidate = href.candidate_index;
    }
    if parsed.positionals.len() > 1 {
        return Err(unknown_flag_or_pos(&parsed.positionals[1], cmd_name));
    }
    for (k, v) in parsed.flags {
        match k {
            "--evidence" => out.evidence = true,
            "--candidate" => {
                if flag_candidate.is_some() || hash_candidate.is_some() {
                    return Err(IrError::usage(
                        "conflicting_flags",
                        "`--candidate` cannot be repeated or combined with `<handle>#<idx>`",
                    ));
                }
                let raw = v.as_str();
                if (raw.len() > 1 && raw.starts_with('0')) || raw.starts_with('+') {
                    return Err(IrError::usage(
                        "invalid_candidate",
                        format!("non-canonical candidate index `{raw}`"),
                    ));
                }
                let idx = raw.parse::<usize>().map_err(|_| {
                    IrError::usage("invalid_candidate", format!("invalid index `{raw}`"))
                })?;
                flag_candidate = Some(idx);
            }
            _ => unreachable!(),
        }
    }
    if out.handle.is_empty() {
        return Err(IrError::usage(
            "missing_handle",
            format!("`archsig {cmd_name} <handle>` requires a handle id"),
        ));
    }
    out.candidate = hash_candidate.or(flag_candidate);
    Ok(out)
}

fn build_record_opts(args: &[String]) -> IrResult<RecordOpts> {
    let parsed = parse_with_spec(args, "record")?;
    let mut out = RecordOpts::default();
    for (k, v) in parsed.flags {
        match k {
            "--batch" => out.batch = Some(v.into_string()),
            "--snapshot" => out.snapshot = Some(v.into_string()),
            "--extends" => out.extends = Some(v.into_string()),
            "--origin" => out.origin = Some(v.into_string()),
            "--mode" => out.mode = Some(v.into_string()),
            "--via" => out.via = Some(v.into_string()),
            "--at" => out.at = Some(v.into_string()),
            "--note" => out.note = Some(v.into_string()),
            "--subject" => out.subject = Some(v.into_string()),
            "--owned-by" => out.owned_by = Some(v.into_string()),
            "--set" => out.sets.push(v.into_string()),
            "--candidate" => out.candidate = true,
            "--alias" => out.aliases.push(v.into_string()),
            "--complete" => out.completes.push(v.into_string()),
            "--remove" => out.removes.push(v.into_string()),
            "--interpretation" => out.interpretation = Some(v.into_string()),
            "--on" => out.on = Some(v.into_string()),
            "--adopt" => out.adopt = Some(v.into_string()),
            "--branch" => out.branch = Some(v.into_string()),
            "--where" => out.where_expr = Some(v.into_string()),
            "--param" => out.branch_params.push(v.into_string()),
            "--trace" => out.trace = Some(v.into_string()),
            "--observing" => out.observing = Some(v.into_string()),
            "--entry" => out.entries.push(v.into_string()),
            _ => unreachable!(),
        }
    }
    Ok(out)
}

fn build_verify_opts(args: &[String]) -> IrResult<VerifyOpts> {
    let parsed = parse_with_spec(args, "verify")?;
    let mut out = VerifyOpts::default();
    for (k, v) in parsed.flags {
        match k {
            "--snapshot" => out.snapshot = Some(v.into_string()),
            "--law-module" => out.law_module = Some(v.into_string()),
            "--target" => push_csv(&mut out.targets, v.as_str()),
            "--eval" => out.eval_view = Some(v.into_string()),
            "--bind" => out.bindings.push(v.into_string()),
            "--on" => out.on_handle = Some(v.into_string()),
            "--from-diff" => out.from_diff = Some(v.into_string()),
            "--baseline" => out.baseline = Some(v.into_string()),
            "--all-words" => out.all_words = true,
            "--entity" => out.entity = Some(v.into_string()),
            "--op" => push_csv(&mut out.ops, v.as_str()),
            "--param-val" => out.param_vals.push(v.into_string()),
            "--dual-probe" => out.dual_probe = true,
            "--closed-scope" => out.closed_scope = true,
            "--expose" => push_csv(&mut out.exposes, v.as_str()),
            "--change" => out.change = Some(v.into_string()),
            "--max-violations" => {
                let raw = v.as_str();
                let n: usize = raw.parse().map_err(|_| {
                    IrError::usage(
                        "invalid_flag_value",
                        format!("`--max-violations` expects a positive integer >= 1, got `{raw}`"),
                    )
                })?;
                if n == 0 {
                    return Err(IrError::usage(
                        "invalid_flag_value",
                        "`--max-violations` must be >= 1",
                    ));
                }
                out.max_violations = Some(n);
            }
            "--all-violations" => out.all_violations = true,
            "--include-optional" => out.include_optional = true,
            _ => unreachable!(),
        }
    }
    let mode_count = usize::from(out.eval_view.is_some())
        + usize::from(out.all_words)
        + usize::from(out.closed_scope);
    if mode_count > 1 {
        return Err(IrError::usage(
            "conflicting_flags",
            "`archsig verify` accepts at most one of --eval, --all-words, --closed-scope",
        ));
    }
    if out.baseline.is_some() && out.from_diff.is_none() {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--baseline` on `archsig verify` requires `--from-diff <diff-handle>`",
        ));
    }
    if out.from_diff.is_some() && (mode_count > 0 || out.on_handle.is_some()) {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--from-diff` on `archsig verify` cannot be combined with `--eval`, `--all-words`, `--closed-scope`, or `--on`",
        ));
    }
    if (!out.exposes.is_empty() || out.change.is_some()) && !out.closed_scope {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--expose` and `--change` on `archsig verify` require `--closed-scope`",
        ));
    }
    if (out.entity.is_some() || !out.ops.is_empty() || !out.param_vals.is_empty() || out.dual_probe)
        && !out.all_words
    {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--entity`, `--op`, `--param-val`, and `--dual-probe` on `archsig verify` require `--all-words`",
        ));
    }
    if out.on_handle.is_some() && out.closed_scope {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--on` on `archsig verify` cannot be combined with `--closed-scope`",
        ));
    }
    if !out.bindings.is_empty() && (out.closed_scope || out.all_words) {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--bind` on `archsig verify` cannot be combined with `--all-words` or `--closed-scope`",
        ));
    }
    if out.eval_view.is_some() && !out.targets.is_empty() {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--eval` on `archsig verify` cannot be combined with `--target`",
        ));
    }
    if out.max_violations.is_some() && out.all_violations {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--max-violations` and `--all-violations` on `archsig verify` cannot be combined",
        ));
    }
    if (out.max_violations.is_some() || out.all_violations)
        && (out.eval_view.is_some() || out.all_words || out.closed_scope)
    {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--max-violations` / `--all-violations` on `archsig verify` cannot be combined with `--eval`, `--all-words`, or `--closed-scope`",
        ));
    }
    if out.include_optional && (out.eval_view.is_some() || out.all_words || out.closed_scope) {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--include-optional` on `archsig verify` cannot be combined with `--eval`, `--all-words`, or `--closed-scope`",
        ));
    }
    Ok(out)
}

fn build_solve_opts(args: &[String]) -> IrResult<SolveOpts> {
    let parsed = parse_with_spec(args, "solve")?;
    let mut out = SolveOpts::default();
    let mut allow_scope_saw_none = false;
    for (k, v) in parsed.flags {
        match k {
            "--change" => out.change = Some(v.into_string()),
            "--from" => out.from_handle = Some(v.into_string()),
            "--on" => out.on_handle = Some(v.into_string()),
            "--allow-scope" => {
                let raw = v.as_str().trim();
                let list = out.allow_scope.get_or_insert_with(Vec::new);
                if raw.is_empty() {
                    return Err(IrError::usage(
                        "invalid_flag_value",
                        "`--allow-scope` requires comma-separated slot/variable names or `none`",
                    ));
                }
                for part in raw.split(',') {
                    let tok = part.trim();
                    if tok.is_empty() {
                        return Err(IrError::usage(
                            "invalid_flag_value",
                            "`--allow-scope` contains an empty entry",
                        ));
                    }
                    if tok == "none" {
                        if !list.is_empty() {
                            return Err(IrError::usage(
                                "conflicting_flags",
                                "`--allow-scope none` cannot be combined with other slot names",
                            ));
                        }
                        allow_scope_saw_none = true;
                    } else {
                        if allow_scope_saw_none {
                            return Err(IrError::usage(
                                "conflicting_flags",
                                "`--allow-scope none` cannot be combined with other slot names",
                            ));
                        }
                        list.push(tok.to_owned());
                    }
                }
            }
            "--freeze" => {
                let raw = v.as_str().trim();
                if raw.is_empty() {
                    return Err(IrError::usage(
                        "invalid_flag_value",
                        "`--freeze` requires at least one slot or variable name",
                    ));
                }
                push_csv(&mut out.freeze_slots, raw);
            }
            "--snapshot" => out.snapshot = Some(v.into_string()),
            "--law-module" => out.law_module = Some(v.into_string()),
            "--target" => push_csv(&mut out.targets, v.as_str()),
            "--bind" => out.bindings.push(v.into_string()),
            "--diagnose" => out.diagnose = true,
            "--optimize" => {
                let raw = v.as_str();
                if raw.trim().is_empty() || raw.split(',').any(|p| p.trim().is_empty()) {
                    return Err(IrError::usage(
                        "invalid_flag_value",
                        "`--optimize` requires comma-separated axes (`scope`, `cost`)",
                    ));
                }
                push_csv(&mut out.optimize, raw);
            }
            "--future-req" => {
                let s = v.into_string();
                if out.future_req.is_none() {
                    out.future_req = Some(s);
                } else {
                    out.extra_future_reqs.push(s);
                }
            }
            "--req-dir" => push_csv(&mut out.req_dirs, v.as_str()),
            "--compare-law" => push_csv(&mut out.compare_laws, v.as_str()),
            "--rational-relax" => out.rational_relax = true,
            "--max-candidates" => {
                let raw = v.as_str();
                let n = raw.parse::<usize>().map_err(|_| {
                    IrError::usage("invalid_flag_value", format!("invalid count `{raw}`"))
                })?;
                if n == 0 {
                    return Err(IrError::usage(
                        "invalid_flag_value",
                        "`--max-candidates` must be >= 1",
                    ));
                }
                out.max_candidates = Some(n);
            }
            "--why-not" => {
                let raw = v.as_str();
                let before = out.why_not.len();
                push_csv_balanced(&mut out.why_not, raw);
                if out.why_not.len() == before {
                    return Err(IrError::usage(
                        "invalid_why_not",
                        "`--why-not` requires a non-empty assignment expression",
                    ));
                }
            }
            "--each-violating" => out.each_violating = true,
            _ => unreachable!(),
        }
    }
    if out.from_handle.is_some() && out.on_handle.is_some() {
        return Err(IrError::usage(
            "conflicting_flags",
            "cannot combine `--from <handle>` and `--on <handle>` on `archsig solve`",
        ));
    }
    if out.change.is_none() && out.from_handle.is_none() {
        return Err(IrError::usage(
            "missing_change",
            "`archsig solve` requires `--change <ChangeQName>` (or `--from <handle>`)",
        ));
    }
    if (out.allow_scope.is_some() || !out.freeze_slots.is_empty()) && out.from_handle.is_none() {
        return Err(IrError::usage(
            "missing_flag",
            "`--allow-scope` and `--freeze` on `archsig solve` require `--from <handle>`",
        ));
    }
    if out.allow_scope.is_some() && !out.freeze_slots.is_empty() {
        return Err(IrError::usage(
            "conflicting_flags",
            "`archsig solve` cannot combine `--allow-scope` with `--freeze`",
        ));
    }
    if out.from_handle.is_some() && (out.diagnose || out.rational_relax || !out.why_not.is_empty())
    {
        return Err(IrError::usage(
            "conflicting_flags",
            "`archsig solve --from` cannot combine with `--diagnose`, `--rational-relax`, or `--why-not`",
        ));
    }
    if out.each_violating
        && (out.from_handle.is_some()
            || out.on_handle.is_some()
            || !out.bindings.is_empty()
            || out.diagnose
            || out.rational_relax
            || !out.optimize.is_empty()
            || out.future_req.is_some()
            || !out.why_not.is_empty())
    {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--each-violating` on `archsig solve` cannot be combined with `--bind`, `--from`, `--on`, `--diagnose`, `--rational-relax`, `--optimize`, `--future-req`, or `--why-not`",
        ));
    }
    if !out.why_not.is_empty()
        && (out.diagnose
            || !out.optimize.is_empty()
            || out.future_req.is_some()
            || out.rational_relax
            || out.max_candidates.is_some())
    {
        return Err(IrError::usage(
            "conflicting_flags",
            "`archsig solve --why-not` cannot combine with `--diagnose`, `--optimize`, `--future-req`, `--rational-relax`, or `--max-candidates`",
        ));
    }
    let mut seen_axes = BTreeSet::new();
    for axis in &out.optimize {
        if axis != "scope" && axis != "cost" {
            return Err(IrError::usage(
                "invalid_flag_value",
                format!("unsupported `--optimize` axis `{axis}`; expected `scope` or `cost`"),
            ));
        }
        if !seen_axes.insert(axis.as_str()) {
            return Err(IrError::usage(
                "invalid_flag_value",
                format!("duplicate `--optimize` axis `{axis}`"),
            ));
        }
    }
    if (out.future_req.is_some() || !out.req_dirs.is_empty() || !out.compare_laws.is_empty())
        && (out.diagnose || !out.optimize.is_empty() || out.max_candidates.is_some())
    {
        return Err(IrError::usage(
            "conflicting_flags",
            "`archsig solve --future-req` / `--req-dir` / `--compare-law` cannot combine with `--diagnose`, `--optimize`, or `--max-candidates`",
        ));
    }
    if !out.optimize.is_empty() && out.rational_relax {
        return Err(IrError::usage(
            "conflicting_flags",
            "`archsig solve` cannot combine `--optimize` with `--rational-relax`",
        ));
    }
    if out.future_req.is_none()
        && out.from_handle.is_none()
        && (!out.req_dirs.is_empty() || !out.compare_laws.is_empty())
    {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--req-dir` and `--compare-law` on `archsig solve` require `--future-req` (or `--from <handle>`)",
        ));
    }
    Ok(out)
}

fn build_compose_opts(args: &[String]) -> IrResult<ComposeOpts> {
    use archsig_compiler::ComposeMode;

    let parsed = parse_with_spec(args, "compose")?;
    let mut assemble = false;
    let mut merge = false;
    let mut visibility = false;
    let mut internal_replace = false;
    let mut compare_reading = false;
    let mut out = ComposeOpts {
        mode: ComposeMode::Assemble,
        correspondences: Vec::new(),
        snapshots: Vec::new(),
        joins: Vec::new(),
        handles: Vec::new(),
        exposes: Vec::new(),
        change: None,
        law_module: None,
        before_law: None,
        after_law: None,
        migrate: None,
        max_steps: None,
        from_phase: None,
        to_phase: None,
        require_full_domain: false,
        coarse: None,
        fine: None,
        coeff_target: None,
    };
    for (k, v) in parsed.flags {
        match k {
            "--assemble" => assemble = true,
            "--merge" => {
                merge = true;
                out.handles.extend(v.into_list());
            }
            "--visibility" => visibility = true,
            "--internal-replace" => internal_replace = true,
            "--migrate" => out.migrate = Some(v.into_string()),
            "--compare-reading" => compare_reading = true,
            "--correspondence" => push_csv(&mut out.correspondences, v.as_str()),
            "--snapshot" => push_csv(&mut out.snapshots, v.as_str()),
            "--join" => out.joins.push(v.into_string()),
            "--expose" => push_csv(&mut out.exposes, v.as_str()),
            "--change" => out.change = Some(v.into_string()),
            "--law-module" => out.law_module = Some(v.into_string()),
            "--before-law" => out.before_law = Some(v.into_string()),
            "--after-law" => out.after_law = Some(v.into_string()),
            "--max-steps" => {
                let raw = v.as_str();
                let n = raw.parse::<u64>().map_err(|_| {
                    IrError::usage(
                        "invalid_flag_value",
                        format!("invalid `--max-steps` `{raw}`"),
                    )
                })?;
                out.max_steps = Some(n);
            }
            "--from-phase" => out.from_phase = Some(v.into_string()),
            "--to-phase" => out.to_phase = Some(v.into_string()),
            "--require-full-domain" => out.require_full_domain = true,
            "--coarse" => out.coarse = Some(v.into_string()),
            "--fine" => out.fine = Some(v.into_string()),
            "--coeff-target" => out.coeff_target = Some(v.into_string()),
            _ => unreachable!(),
        }
    }
    let mode_count = usize::from(assemble)
        + usize::from(merge)
        + usize::from(visibility)
        + usize::from(internal_replace)
        + usize::from(out.migrate.is_some())
        + usize::from(compare_reading);
    if mode_count != 1 {
        return Err(IrError::usage(
            "invalid_compose_mode",
            "`archsig compose` requires exactly one mode flag (--assemble|--merge|--visibility|--internal-replace|--migrate|--compare-reading)",
        ));
    }
    out.mode = if assemble {
        ComposeMode::Assemble
    } else if merge {
        ComposeMode::Merge
    } else if visibility {
        ComposeMode::Visibility
    } else if internal_replace {
        ComposeMode::InternalReplace
    } else if out.migrate.is_some() {
        ComposeMode::Migrate
    } else {
        ComposeMode::CompareReading
    };
    if !out.joins.is_empty() && !assemble {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--join` on `archsig compose` requires `--assemble`",
        ));
    }
    if out.law_module.is_some() && !merge {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--law-module` on `archsig compose` requires `--merge`",
        ));
    }
    if (out.before_law.is_some() || out.after_law.is_some()) && !internal_replace {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--before-law` and `--after-law` on `archsig compose` require `--internal-replace`",
        ));
    }
    if (out.max_steps.is_some()
        || out.from_phase.is_some()
        || out.to_phase.is_some()
        || out.require_full_domain)
        && out.migrate.is_none()
    {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--max-steps`, `--from-phase`, `--to-phase`, and `--require-full-domain` require `--migrate`",
        ));
    }
    if (out.coarse.is_some() || out.fine.is_some() || out.coeff_target.is_some())
        && !compare_reading
    {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--coarse`, `--fine`, and `--coeff-target` require `--compare-reading`",
        ));
    }
    if (!out.exposes.is_empty() || out.change.is_some())
        && !(merge || visibility || internal_replace)
    {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--expose` and `--change` on `archsig compose` require `--merge`, `--visibility`, or `--internal-replace`",
        ));
    }
    if !out.correspondences.is_empty() && visibility {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--correspondence` cannot be used with `--visibility`",
        ));
    }
    if out.snapshots.len() > 1 && (merge || visibility || internal_replace || compare_reading) {
        return Err(IrError::usage(
            "conflicting_flags",
            "single-snapshot `compose` mode accepts at most one `--snapshot`",
        ));
    }
    if internal_replace && out.correspondences.len() > 1 {
        return Err(IrError::usage(
            "conflicting_flags",
            "`archsig compose --internal-replace` accepts at most one `--correspondence`",
        ));
    }
    Ok(out)
}

fn build_triage_opts(args: &[String]) -> IrResult<TriageOpts> {
    let parsed = parse_with_spec(args, "triage")?;
    let mut out = TriageOpts::default();
    let mut compare_flag = false;
    for (k, v) in parsed.flags {
        match k {
            "--snapshot" => out.snapshot = Some(v.into_string()),
            "--law-module" => out.law_module = Some(v.into_string()),
            "--target" => push_csv(&mut out.targets, v.as_str()),
            "--aliases" => out.aliases = true,
            "--correspondence" => out.correspondence = Some(v.into_string()),
            "--expose" => push_csv(&mut out.exposes, v.as_str()),
            "--context-closed" => out.context_closed = true,
            "--compare" => compare_flag = true,
            _ => unreachable!(),
        }
    }
    if compare_flag {
        if out.aliases
            || out.snapshot.is_some()
            || out.correspondence.is_some()
            || !out.exposes.is_empty()
            || out.context_closed
        {
            return Err(IrError::usage(
                "conflicting_flags",
                "`--compare` on `archsig triage` cannot be combined with `--aliases`, `--snapshot`, `--correspondence`, `--expose`, or `--context-closed`",
            ));
        }
        for pos in parsed.positionals {
            push_csv(&mut out.compare_snapshots, pos.as_str());
        }
        if out.compare_snapshots.len() < 2 {
            return Err(IrError::usage(
                "invalid_flag_value",
                "`archsig triage --compare` requires at least 2 snapshot IDs",
            ));
        }
    } else if let Some(first_pos) = parsed.positionals.first() {
        return Err(unknown_flag_or_pos(first_pos, "triage"));
    }
    if (out.correspondence.is_some() || !out.exposes.is_empty() || out.context_closed)
        && !out.aliases
    {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--correspondence`, `--expose`, and `--context-closed` on `archsig triage` require `--aliases`",
        ));
    }
    Ok(out)
}

fn build_plan_obs_opts(args: &[String]) -> IrResult<PlanObsOpts> {
    let parsed = parse_with_spec(args, "plan-obs")?;
    let mut out = PlanObsOpts::default();
    for (k, v) in parsed.flags {
        match k {
            "--from" => out.from_handle = Some(v.into_string()),
            "--on" => out.on_handle = Some(v.into_string()),
            "--snapshot" => out.snapshot = Some(v.into_string()),
            "--target" => push_csv(&mut out.targets, v.as_str()),
            "--interpretation" => out.interpretation = Some(v.into_string()),
            "--change" => out.change = Some(v.into_string()),
            "--adaptive" => out.adaptive = true,
            "--from-trace" => out.from_trace = Some(v.into_string()),
            "--max-state-dim" => out.max_state_dims.push(v.into_string()),
            "--compare" => out.compare = Some(v.into_string()),
            "--check-minimality" => out.check_minimality = true,
            "--check-fibers" => out.check_fibers = true,
            "--expose" => push_csv(&mut out.exposes, v.as_str()),
            "--goal" => {
                let raw = v.into_string();
                archsig_compiler::PlanObsGoal::parse(&raw)?;
                out.goal = Some(raw);
            }
            "--observe" => push_csv_balanced(&mut out.observations, v.as_str()),
            "--max-strata" => {
                let raw = v.as_str();
                let n: usize = raw.parse().map_err(|_| {
                    IrError::usage(
                        "invalid_flag_value",
                        format!("`--max-strata` expects a positive integer >= 1, got `{raw}`"),
                    )
                })?;
                if n == 0 {
                    return Err(IrError::usage(
                        "invalid_flag_value",
                        "`--max-strata` must be >= 1",
                    ));
                }
                out.max_strata = Some(n);
            }
            "--predict" => {
                out.predict_words.push(v.into_string());
            }
            "--test-cases" => out.test_cases = true,
            "--coverage" => out.coverage = true,
            "--op-graph" => out.op_graph = true,
            "--from-diff" => out.from_diff = Some(v.into_string()),
            "--from-tla" => out.from_tla = Some(v.into_string()),
            "--law-module" => out.law_module = Some(v.into_string()),
            _ => unreachable!(),
        }
    }
    if out.test_cases && out.coverage {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--test-cases` and `--coverage` on `archsig plan-obs` cannot be combined",
        ));
    }
    if (out.from_diff.is_some() || out.from_tla.is_some() || out.on_handle.is_some())
        && !out.test_cases
    {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--from-diff`, `--from-tla`, and `--on` on `archsig plan-obs` require `--test-cases`",
        ));
    }
    let tc_src_count = usize::from(out.from_diff.is_some())
        + usize::from(out.from_tla.is_some())
        + usize::from(out.on_handle.is_some());
    if tc_src_count > 1 {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--from-diff`, `--from-tla`, and `--on` on `archsig plan-obs --test-cases` cannot be combined",
        ));
    }
    if out.from_tla.is_some()
        && (out.snapshot.is_some() || !out.targets.is_empty() || out.law_module.is_some())
    {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--from-tla` on `archsig plan-obs --test-cases` derives scope from the TLC handle and cannot be combined with `--snapshot`, `--target`, or `--law-module`",
        ));
    }
    if out.law_module.is_some() && !out.test_cases && !out.coverage && !out.op_graph {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--law-module` on `archsig plan-obs` requires `--test-cases`, `--coverage`, or `--op-graph`",
        ));
    }
    // Note: `--coverage` may optionally accept `--interpretation <ID>` to diagnose fault-hypothesis coverage.
    let mode_count = usize::from(out.from_handle.is_some())
        + usize::from(out.interpretation.is_some() && !out.coverage)
        + usize::from(out.from_trace.is_some())
        + usize::from(out.check_fibers)
        + usize::from(out.test_cases)
        + usize::from(out.coverage)
        + usize::from(out.op_graph);
    if mode_count > 1 {
        return Err(IrError::usage(
            "conflicting_flags",
            "`archsig plan-obs` accepts only one of --from, --interpretation, --from-trace, --check-fibers, --test-cases, --coverage, --op-graph",
        ));
    }
    if out.test_cases
        && (out.interpretation.is_some()
            || out.change.is_some()
            || out.goal.is_some()
            || !out.observations.is_empty()
            || out.adaptive
            || out.max_strata.is_some()
            || !out.exposes.is_empty())
    {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--test-cases` on `archsig plan-obs` cannot be combined with `--interpretation`, `--change`, `--goal`, `--observe`, `--adaptive`, `--max-strata`, or `--expose`",
        ));
    }
    if out.op_graph
        && (out.change.is_some()
            || out.goal.is_some()
            || !out.observations.is_empty()
            || out.adaptive
            || out.max_strata.is_some()
            || !out.targets.is_empty())
    {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--op-graph` on `archsig plan-obs` cannot be combined with `--change`, `--goal`, `--observe`, `--adaptive`, `--max-strata`, or `--target`",
        ));
    }
    if out.adaptive && (out.coverage || (out.interpretation.is_none() && out.from_handle.is_none()))
    {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--adaptive` on `archsig plan-obs` requires `--interpretation` or `--from` (not `--coverage`)",
        ));
    }
    if out.max_strata.is_some()
        && (out.coverage || (out.interpretation.is_none() && out.from_handle.is_none()))
    {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--max-strata` on `archsig plan-obs` requires `--interpretation` or `--from` (not `--coverage`)",
        ));
    }
    let goal_is_repair = out.goal.as_deref() == Some("repair");
    if out.goal.is_some()
        && !out.check_fibers
        && !out.coverage
        && out.interpretation.is_none()
        && out.from_handle.is_none()
    {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--goal` on `archsig plan-obs` requires `--check-fibers`, `--coverage`, `--interpretation`, or `--from`",
        ));
    }
    if goal_is_repair && out.change.is_none() && out.from_handle.is_none() {
        return Err(IrError::usage(
            "missing_change",
            "`--goal repair` on `archsig plan-obs` requires `--change <ChangeQName>`",
        ));
    }
    if !out.observations.is_empty()
        && (out.coverage || (out.interpretation.is_none() && out.from_handle.is_none()))
    {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--observe` on `archsig plan-obs` requires `--interpretation` or `--from` (not `--coverage`)",
        ));
    }
    if out.change.is_some()
        && (out.from_trace.is_some() || ((out.check_fibers || out.coverage) && !goal_is_repair))
    {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--change` on `archsig plan-obs` cannot be combined with `--from-trace`, and with `--check-fibers` or `--coverage` requires `--goal repair`",
        ));
    }
    if (!out.max_state_dims.is_empty()
        || out.compare.is_some()
        || out.check_minimality
        || !out.predict_words.is_empty())
        && out.from_trace.is_none()
    {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--max-state-dim`, `--compare`, `--check-minimality`, and `--predict` require `--from-trace`",
        ));
    }
    let allow_expose = out.check_fibers
        || out.coverage
        || out.op_graph
        || out.interpretation.is_some()
        || out.from_handle.is_some()
        || (out.from_trace.is_some() && out.compare.is_some());
    if !out.exposes.is_empty() && !allow_expose {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--expose` on `archsig plan-obs` requires `--check-fibers`, `--coverage`, `--op-graph`, `--interpretation`, `--from`, or `--from-trace ... --compare ...`",
        ));
    }
    Ok(out)
}

fn build_diff_opts(args: &[String]) -> IrResult<DiffOpts> {
    let parsed = parse_with_spec(args, "diff")?;
    let mut out = DiffOpts::default();
    for (k, v) in parsed.flags {
        match k {
            "--impact" => out.impact = true,
            "--changed" => push_csv(&mut out.changed, v.as_str()),
            "--changed-diff" => out.changed_diff.push(v.into_string()),
            "--on" => out.on_handle = Some(v.into_string()),
            "--target" => push_csv(&mut out.targets, v.as_str()),
            "--snf-reuse" => out.snf_reuse = true,
            _ => unreachable!(),
        }
    }
    out.snapshots = parsed.positionals;
    if (!out.changed.is_empty() || !out.changed_diff.is_empty()) && !out.impact {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--changed` and `--changed-diff` on `archsig diff` require `--impact`",
        ));
    }
    let stdin_count = out.changed.iter().filter(|s| s.as_str() == "-").count()
        + out
            .changed_diff
            .iter()
            .filter(|s| s.as_str() == "-")
            .count();
    if stdin_count > 1 {
        return Err(IrError::usage(
            "duplicate_stdin",
            "`--changed -` / `--changed-diff -` may read stdin at most once",
        ));
    }
    if out.impact && (out.snf_reuse || !out.snapshots.is_empty() || out.on_handle.is_some()) {
        return Err(IrError::usage(
            "conflicting_flags",
            "`archsig diff --impact` cannot be combined with `--snf-reuse`, `--on`, or snapshot arguments",
        ));
    }
    Ok(out)
}

fn build_tla_export_opts(args: &[String], global: &GlobalOpts) -> IrResult<TlaExportOpts> {
    let parsed = parse_with_spec(args, "tla export")?;
    let mut out = TlaExportOpts::default();
    let mut check_deadlock_set = false;
    let mut no_check_deadlock_set = false;
    for (k, v) in parsed.flags {
        match k {
            "--law-module" => out.law_module = Some(v.into_string()),
            "--snapshot" => out.snapshot = Some(v.into_string()),
            "--subject" => out.subjects.push(v.into_string()),
            "--on" => out.on_handle = Some(v.into_string()),
            "--from-mapping" => out.from_mapping = Some(PathBuf::from(v.into_string())),
            "--module" => out.module = Some(v.into_string()),
            "--bound" => out.bounds.push(parse_bound_kv(v.as_str(), "--bound")?),
            "--param" => out
                .param_bounds
                .push(parse_bound_kv(v.as_str(), "--param")?),
            "--op" => out.ops.push(v.into_string()),
            "--state-constraint" => out.state_constraints.push(v.into_string()),
            "--eventually" => out.eventually.push(v.into_string()),
            "--fairness" => out.fairness = Some(v.into_string()),
            "--check-deadlock" => {
                check_deadlock_set = true;
                out.check_deadlock_explicit = true;
                out.check_deadlock = v.as_bool();
            }
            "--no-check-deadlock" => {
                no_check_deadlock_set = true;
                out.check_deadlock_explicit = true;
                out.check_deadlock = false;
            }
            _ => unreachable!(),
        }
    }
    if check_deadlock_set && no_check_deadlock_set {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--check-deadlock` and `--no-check-deadlock` cannot both be specified",
        ));
    }
    if out.law_module.is_none() && out.on_handle.is_none() && out.from_mapping.is_none() {
        return Err(IrError::usage(
            "missing_law_module",
            "`archsig tla export` requires `--law-module <Module>` (or `--from-mapping <PATH>`)",
        ));
    }
    if global.out_dir.is_none() {
        return Err(IrError::usage(
            "missing_out_dir",
            "`archsig tla export` requires `--out <DIR>`",
        ));
    }
    Ok(out)
}

fn build_tla_ingest_opts(args: &[String]) -> IrResult<TlaIngestOpts> {
    let parsed = parse_with_spec(args, "tla ingest")?;
    let mut out = TlaIngestOpts::default();
    for (k, v) in parsed.flags {
        match k {
            "--mapping" => out.mapping = Some(PathBuf::from(v.into_string())),
            "--tlc-log" => out.tlc_log = Some(PathBuf::from(v.into_string())),
            "--snapshot" => out.snapshot = Some(v.into_string()),
            "--record-entity" => out.record_entity = Some(v.into_string()),
            "--record-subject" => out.record_subject = Some(v.into_string()),
            _ => unreachable!(),
        }
    }
    if out.mapping.is_none() || out.tlc_log.is_none() {
        return Err(IrError::usage(
            "missing_tla_inputs",
            "`archsig tla ingest` requires `--mapping <PATH>` and `--tlc-log <PATH>`",
        ));
    }
    Ok(out)
}
