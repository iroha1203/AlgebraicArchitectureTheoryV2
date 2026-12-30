//! 全 16 コマンドの決定論的 CLI 引数パーサ・共通フラグ定義。

mod builders_basic;
mod builders_compute;
mod spec_tokens;
mod types;

pub use types::*;

use crate::spec::{FlagArity, GLOBAL_FLAGS};
use archsig_common::limits::SHIGURE_LIMIT_KEYS;
use archsig_ir::{IrError, IrResult};
use builders_basic::{
    build_diff_opts, build_explain_opts, build_fmt_opts, build_init_opts, build_lock_opts,
    build_record_opts, build_show_opts, build_status_opts, build_tla_export_opts,
    build_tla_ingest_opts,
};
use builders_compute::{
    build_compose_opts, build_plan_obs_opts, build_solve_opts, build_triage_opts, build_verify_opts,
};
use std::collections::BTreeSet;
use std::path::PathBuf;
use std::time::Duration;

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

pub(super) fn split_flag_token(tok: &str) -> (&str, Option<&str>) {
    if tok.starts_with("--")
        && let Some((k, v)) = tok.split_once('=')
    {
        return (k, Some(v));
    }
    (tok, None)
}

pub(super) fn reject_inline_val(flag: &str, inline: Option<&str>) -> IrResult<()> {
    if let Some(v) = inline {
        return Err(IrError::usage(
            "unexpected_flag_value",
            format!("flag `{flag}` does not accept a value (`={v}`)"),
        ));
    }
    Ok(())
}

pub(super) fn next_val(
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
