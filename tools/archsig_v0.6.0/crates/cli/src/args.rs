//! 全 16 コマンドの決定論的 CLI 引数パーサ・共通フラグ定義。

use crate::args_sub::{
    next_val, parse_compose_args, parse_diff_args, parse_explain_args, parse_fmt_args,
    parse_init_args, parse_lock_args, parse_plan_obs_args, parse_record_args, parse_show_args,
    parse_solve_args, parse_status_args, parse_tla_export_args, parse_tla_ingest_args,
    parse_triage_args, parse_verify_args, split_flag_token,
};
use archsig_common::limits::SHIGURE_LIMIT_KEYS;
use archsig_ir::{IrError, IrResult};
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
    pub root: Option<String>,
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
    pub map_path: Option<PathBuf>,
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
    pub targets: Vec<String>,
    pub eval_view: Option<String>,
    pub bindings: Vec<String>,
    pub on_handle: Option<String>,
    pub all_words: bool,
    pub entity: Option<String>,
    pub param_vals: Vec<String>,
    pub dual_probe: bool,
    pub closed_scope: bool,
    pub exposes: Vec<String>,
    pub change: Option<String>,
    pub max_violations: Option<usize>,
    pub all_violations: bool,
}

#[derive(Clone, Debug, Default)]
pub struct SolveOpts {
    pub change: Option<String>,
    pub snapshot: Option<String>,
    pub targets: Vec<String>,
    pub bindings: Vec<String>,
    pub diagnose: bool,
    pub optimize: Vec<String>,
    pub future_req: Option<String>,
    pub req_dirs: Vec<String>,
    pub compare_laws: Vec<String>,
    pub rational_relax: bool,
    pub max_candidates: Option<usize>,
    pub why_not: Vec<String>,
}

#[derive(Clone, Debug, Default)]
pub struct ComposeOpts {
    pub assemble: bool,
    pub merge: bool,
    pub visibility: bool,
    pub internal_replace: bool,
    pub migrate: Option<String>,
    pub compare_reading: bool,
    pub correspondences: Vec<String>,
    pub snapshots: Vec<String>,
    pub joins: Vec<String>,
    pub handles: Vec<String>,
    pub exposes: Vec<String>,
    pub change: Option<String>,
    pub before_law: Option<String>,
    pub after_law: Option<String>,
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
    pub targets: Vec<String>,
    pub aliases: bool,
    pub correspondence: Option<String>,
    pub exposes: Vec<String>,
    pub context_closed: bool,
}

#[derive(Clone, Debug, Default)]
pub struct PlanObsOpts {
    pub from_handle: Option<String>,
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
}

#[derive(Clone, Debug, Default)]
pub struct DiffOpts {
    pub impact: bool,
    pub changed: Vec<String>,
    pub snapshots: Vec<String>,
    pub on_handle: Option<String>,
    pub targets: Vec<String>,
    pub snf_reuse: bool,
}

#[derive(Clone, Debug)]
pub struct TlaExportOpts {
    pub law_module: Option<String>,
    pub snapshot: Option<String>,
    pub subject: Option<String>,
    pub on_handle: Option<String>,
    pub module: Option<String>,
    pub bounds: Vec<(String, i64, i64)>,
    pub param_bounds: Vec<(String, i64, i64)>,
    pub check_deadlock: bool,
    pub check_deadlock_set: bool,
    pub no_check_deadlock_set: bool,
}

impl Default for TlaExportOpts {
    fn default() -> Self {
        Self {
            law_module: None,
            snapshot: None,
            subject: None,
            on_handle: None,
            module: None,
            bounds: Vec::new(),
            param_bounds: Vec::new(),
            check_deadlock: true,
            check_deadlock_set: false,
            no_check_deadlock_set: false,
        }
    }
}

#[derive(Clone, Debug, Default)]
pub struct TlaIngestOpts {
    pub mapping: Option<PathBuf>,
    pub tlc_log: Option<PathBuf>,
    pub map_path: Option<PathBuf>,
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

    // 共通フラグを位置に関係なく先読み/除去する。
    let mut remainder: Vec<String> = Vec::with_capacity(raw_args.len());
    let mut i = 0;
    while i < raw_args.len() {
        let tok = &raw_args[i];
        if consume_global_flag(&mut global, raw_args, &mut i)? {
            continue;
        }
        remainder.push(tok.clone());
        i += 1;
    }

    // グローバル `--flag value` がサブコマンド後にも書かれるため、上ループで既に全体からグローバルフラグを抽出済み。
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
        "init" => Command::Init(parse_init_args(rest)?),
        "fmt" => Command::Fmt(parse_fmt_args(rest)?),
        "lock" => Command::Lock(parse_lock_args(rest)?),
        "status" => Command::Status(parse_status_args(rest, &global)?),
        "show" => Command::Show(parse_show_args(rest)?),
        "explain" => Command::Explain(parse_explain_args(rest)?),
        "record" => Command::Record(parse_record_args(rest)?),
        "verify" => Command::Verify(parse_verify_args(rest)?),
        "solve" => Command::Solve(parse_solve_args(rest)?),
        "compose" => Command::Compose(parse_compose_args(rest)?),
        "triage" => Command::Triage(parse_triage_args(rest)?),
        "plan-obs" => Command::PlanObs(parse_plan_obs_args(rest)?),
        "diff" => Command::Diff(parse_diff_args(rest)?),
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
                    "export" => Command::TlaExport(parse_tla_export_args(sub_rest, &global)?),
                    "ingest" => Command::TlaIngest(parse_tla_ingest_args(sub_rest)?),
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

fn consume_global_flag(g: &mut GlobalOpts, args: &[String], idx: &mut usize) -> IrResult<bool> {
    let tok = args[*idx].as_str();
    let (name, inline_val) = split_flag_token(tok);
    if name == "-H" || name == "--human" {
        crate::args_sub::reject_inline_val(name, inline_val)?;
        g.format = OutputFormat::Human;
        *idx += 1;
        return Ok(true);
    }
    if name == "--verbose" || name == "--progress" {
        crate::args_sub::reject_inline_val(name, inline_val)?;
        g.verbose = true;
        *idx += 1;
        return Ok(true);
    }
    for (flag, dst) in [
        ("--locked", &mut g.locked),
        ("--no-root", &mut g.no_root),
        ("--no-cache", &mut g.no_cache),
        ("--full-evidence", &mut g.full_evidence),
        ("--overwrite", &mut g.overwrite),
        ("--create-parents", &mut g.create_parents),
        ("--no-fsync", &mut g.no_fsync),
    ] {
        if name == flag {
            crate::args_sub::reject_inline_val(name, inline_val)?;
            *dst = true;
            *idx += 1;
            return Ok(true);
        }
    }

    match name {
        "--workspace" => {
            g.workspace = Some(PathBuf::from(next_val(args, idx, inline_val, name)?));
        }
        "--root" => {
            // 注意: `init` コマンド自身の `--root <PATH>` が文字列として必要になる可能性を考慮し、
            // 最初の非フラグ位置が `init` のときはグローバルに飲ませないか init でも PathBuf から読める。
            // PathBuf::from は文字列を欠損せず保持するため両方共有で問題ない。
            g.root = Some(PathBuf::from(next_val(args, idx, inline_val, name)?));
        }
        "--schema" => {
            for p in next_val(args, idx, inline_val, name)?.split(',') {
                if !p.is_empty() {
                    g.schemas.push(PathBuf::from(p));
                }
            }
        }
        "--law" => {
            for p in next_val(args, idx, inline_val, name)?.split(',') {
                if !p.is_empty() {
                    g.laws.push(PathBuf::from(p));
                }
            }
        }
        "--map" => {
            for p in next_val(args, idx, inline_val, name)?.split(',') {
                if !p.is_empty() {
                    g.maps.push(PathBuf::from(p));
                }
            }
        }
        "--format" => {
            let v = next_val(args, idx, inline_val, name)?;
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
            let kv = next_val(args, idx, inline_val, name)?;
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
            g.limits.insert(k.to_owned(), n);
        }
        "--timeout" => {
            let raw = next_val(args, idx, inline_val, name)?;
            g.timeout = Some(parse_duration(&raw)?);
        }
        "--jobs" => {
            let raw = next_val(args, idx, inline_val, name)?;
            let j = raw.parse::<usize>().map_err(|_| {
                IrError::usage("invalid_jobs", format!("invalid `--jobs` integer `{raw}`"))
            })?;
            if j == 0 {
                return Err(IrError::usage("invalid_jobs", "`--jobs` must be >= 1"));
            }
            g.jobs = j;
        }
        "--max-file-bytes" => {
            let raw = next_val(args, idx, inline_val, name)?;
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
        "--out" => {
            g.out_dir = Some(PathBuf::from(next_val(args, idx, inline_val, name)?));
        }
        _ => return Ok(false),
    }
    Ok(true)
}

fn parse_duration(raw: &str) -> IrResult<Duration> {
    let s = raw.trim();
    if let Some(ms) = s.strip_suffix("ms") {
        let n = ms
            .parse::<u64>()
            .map_err(|_| IrError::usage("invalid_timeout", format!("invalid timeout `{raw}`")))?;
        return Ok(Duration::from_millis(n));
    }
    if let Some(secs) = s.strip_suffix('s') {
        let n = secs
            .parse::<u64>()
            .map_err(|_| IrError::usage("invalid_timeout", format!("invalid timeout `{raw}`")))?;
        return Ok(Duration::from_secs(n));
    }
    if let Some(mins) = s.strip_suffix('m') {
        let n = mins
            .parse::<u64>()
            .map_err(|_| IrError::usage("invalid_timeout", format!("invalid timeout `{raw}`")))?;
        return Ok(Duration::from_secs(n.saturating_mul(60)));
    }
    if let Some(hrs) = s.strip_suffix('h') {
        let n = hrs
            .parse::<u64>()
            .map_err(|_| IrError::usage("invalid_timeout", format!("invalid timeout `{raw}`")))?;
        return Ok(Duration::from_secs(n.saturating_mul(3600)));
    }
    Err(IrError::usage(
        "invalid_timeout",
        format!("invalid --timeout `{raw}` (expected e.g. 500ms, 30s, 5m, 1h)"),
    ))
}
