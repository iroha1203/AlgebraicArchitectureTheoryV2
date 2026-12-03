//! `archsig tla export` / `archsig tla ingest` サブコマンド用 CLI パーサ。

use super::parser::{
    CommonFlagPolicy, CommonFlagState, load_project, parse_common_flag, prescan_max_file_bytes,
    take_value, tokenize_flag, usage,
};
use super::{
    CliCommand, CliError, CliOptions, IntBound, ParsedCli, TlaExportArgs, TlaIngestArgs, help,
};
use archsig_common::limits::DEFAULT_MAX_FILE_BYTES;
use std::collections::BTreeMap;
use std::ffi::OsString;
use std::path::PathBuf;

pub(super) fn parse_tla(rest: &[OsString]) -> Result<ParsedCli, CliError> {
    match rest {
        [] => Err(usage("tla", "specify tla subcommand `export` or `ingest`")),
        [only] if matches!(only.to_str(), Some("--help" | "-h" | "help")) => Ok(ParsedCli {
            command: CliCommand::Help(help::TLA_HELP),
            options: CliOptions::default(),
        }),
        [first, tail @ ..] if first.to_str() == Some("export") => parse_tla_export(tail),
        [first, tail @ ..] if first.to_str() == Some("ingest") => parse_tla_ingest(tail),
        [first, ..] => {
            let arg = first.to_string_lossy();
            Err(usage(
                arg.as_ref(),
                "expected tla subcommand `export` or `ingest`",
            ))
        }
    }
}

fn parse_bound_arg(flag: &str, raw: &str) -> Result<(String, IntBound), CliError> {
    let Some((name, range)) = raw.split_once('=') else {
        return Err(usage(flag, "expected NAME=MIN..MAX"));
    };
    let Some((min_s, max_s)) = range.split_once("..") else {
        return Err(usage(flag, "expected NAME=MIN..MAX"));
    };
    let name = name.trim();
    if name.is_empty() {
        return Err(usage(flag, "bound target name must be nonempty"));
    }
    let min: i64 = min_s
        .trim()
        .parse()
        .map_err(|_| usage(flag, format!("invalid integer bound min `{min_s}`")))?;
    let max: i64 = max_s
        .trim()
        .parse()
        .map_err(|_| usage(flag, format!("invalid integer bound max `{max_s}`")))?;
    if min > max {
        return Err(usage(
            flag,
            format!("bound min ({min}) exceeds max ({max})"),
        ));
    }
    Ok((name.to_owned(), IntBound { min, max }))
}

fn parse_tla_export(rest: &[OsString]) -> Result<ParsedCli, CliError> {
    if rest.len() == 1 && matches!(rest[0].to_str(), Some("--help" | "-h")) {
        return Ok(ParsedCli {
            command: CliCommand::Help(help::TLA_HELP),
            options: CliOptions::default(),
        });
    }
    let prescanned_max = prescan_max_file_bytes(rest)?;
    let effective_read_max = prescanned_max.unwrap_or(DEFAULT_MAX_FILE_BYTES);
    let mut options = CliOptions::default();
    if let Some(n) = prescanned_max {
        options.max_file_bytes = n;
    }

    let mut project_path: Option<PathBuf> = None;
    let mut definitions: Vec<PathBuf> = Vec::new();
    let mut law: Option<PathBuf> = None;
    let mut archmap: Option<PathBuf> = None;
    let mut reading: Option<String> = None;
    let mut snapshot: Option<String> = None;
    let mut subject: Option<String> = None;
    let mut module: Option<String> = None;
    let mut bounds: BTreeMap<String, IntBound> = BTreeMap::new();
    let mut param_bounds: BTreeMap<String, IntBound> = BTreeMap::new();
    let mut check_deadlock = true;
    let mut saw_deadlock = false;
    let mut out: Option<PathBuf> = None;
    let mut state = CommonFlagState::default();
    let policy = CommonFlagPolicy {
        allow_out_flags: true,
        allow_detail: false,
    };

    let mut i = 0;
    while i < rest.len() {
        let tok = tokenize_flag(&rest[i], i);
        if parse_common_flag(&tok, rest, &mut i, &mut options, &mut state, policy)? {
            continue;
        }
        match tok.flag.as_str() {
            "--project" => {
                if project_path.is_some() {
                    return Err(usage("--project", "duplicate flag"));
                }
                let val = take_value(&tok, rest, &mut i)?;
                if val.is_empty() {
                    return Err(usage("--project", "project path must be nonempty"));
                }
                project_path = Some(PathBuf::from(val));
            }
            "--atom-definition" => {
                let val = take_value(&tok, rest, &mut i)?;
                if val.is_empty() {
                    return Err(usage("--atom-definition", "path must be nonempty"));
                }
                definitions.push(PathBuf::from(val));
            }
            "--law" => {
                if law.is_some() {
                    return Err(usage("--law", "duplicate flag"));
                }
                let val = take_value(&tok, rest, &mut i)?;
                if val.is_empty() {
                    return Err(usage("--law", "path must be nonempty"));
                }
                law = Some(PathBuf::from(val));
            }
            "--archmap" => {
                if archmap.is_some() {
                    return Err(usage("--archmap", "duplicate flag"));
                }
                let val = take_value(&tok, rest, &mut i)?;
                if val.is_empty() {
                    return Err(usage("--archmap", "path must be nonempty"));
                }
                archmap = Some(PathBuf::from(val));
            }
            "--reading" => {
                if reading.is_some() {
                    return Err(usage("--reading", "duplicate flag"));
                }
                let val = take_value(&tok, rest, &mut i)?;
                let text = val
                    .to_str()
                    .filter(|s| !s.is_empty())
                    .ok_or_else(|| usage("--reading", "reading name must be nonempty UTF-8"))?;
                reading = Some(text.to_owned());
            }
            "--snapshot" => {
                if snapshot.is_some() {
                    return Err(usage("--snapshot", "duplicate flag"));
                }
                let val = take_value(&tok, rest, &mut i)?;
                let text = val
                    .to_str()
                    .filter(|s| !s.is_empty())
                    .ok_or_else(|| usage("--snapshot", "snapshot id must be nonempty UTF-8"))?;
                snapshot = Some(text.to_owned());
            }
            "--subject" => {
                if subject.is_some() {
                    return Err(usage("--subject", "duplicate flag"));
                }
                let val = take_value(&tok, rest, &mut i)?;
                let text = val
                    .to_str()
                    .filter(|s| !s.is_empty())
                    .ok_or_else(|| usage("--subject", "subject id must be nonempty UTF-8"))?;
                subject = Some(text.to_owned());
            }
            "--module" => {
                if module.is_some() {
                    return Err(usage("--module", "duplicate flag"));
                }
                let val = take_value(&tok, rest, &mut i)?;
                let text = val
                    .to_str()
                    .filter(|s| !s.is_empty())
                    .ok_or_else(|| usage("--module", "module name must be nonempty UTF-8"))?;
                module = Some(text.to_owned());
            }
            "--bound" => {
                let val = take_value(&tok, rest, &mut i)?;
                let text = val
                    .to_str()
                    .ok_or_else(|| usage("--bound", "bound must be UTF-8"))?;
                let (k, b) = parse_bound_arg("--bound", text)?;
                if bounds.insert(k.clone(), b).is_some() {
                    return Err(usage("--bound", format!("duplicate bound for `{k}`")));
                }
            }
            "--param" => {
                let val = take_value(&tok, rest, &mut i)?;
                let text = val
                    .to_str()
                    .ok_or_else(|| usage("--param", "param bound must be UTF-8"))?;
                let (k, b) = parse_bound_arg("--param", text)?;
                if param_bounds.insert(k.clone(), b).is_some() {
                    return Err(usage("--param", format!("duplicate param bound for `{k}`")));
                }
            }
            "--check-deadlock" => {
                if saw_deadlock {
                    return Err(usage("--check-deadlock", "duplicate flag"));
                }
                let val = take_value(&tok, rest, &mut i)?;
                match val.to_str() {
                    Some("true") => check_deadlock = true,
                    Some("false") => check_deadlock = false,
                    _ => {
                        return Err(usage("--check-deadlock", "expected `true` or `false`"));
                    }
                }
                saw_deadlock = true;
            }
            "--out" => {
                if out.is_some() {
                    return Err(usage("--out", "duplicate flag"));
                }
                let val = take_value(&tok, rest, &mut i)?;
                if val.is_empty() {
                    return Err(usage("--out", "output directory must be nonempty"));
                }
                out = Some(PathBuf::from(val));
            }
            other => {
                return Err(usage(
                    other,
                    format!("unknown flag or positional argument `{other}`"),
                ));
            }
        }
    }

    if let Some(p) = project_path.as_deref() {
        let m = load_project(p, effective_read_max)?;
        if !state.saw_max_file_bytes
            && let Some(limit) = m.max_file_bytes
        {
            options.max_file_bytes = limit;
        }
        if definitions.is_empty() {
            definitions = m.atom_definitions;
        }
        if law.is_none() {
            law = Some(m.law);
        }
        if archmap.is_none() {
            archmap = m.archmap;
        }
    }

    if definitions.is_empty() {
        return Err(usage("--atom-definition", "missing required flag"));
    }
    let law = law.ok_or_else(|| usage("--law", "missing required flag"))?;
    let archmap = archmap.ok_or_else(|| usage("--archmap", "missing required flag"))?;
    let reading = reading.ok_or_else(|| usage("--reading", "missing required flag"))?;
    let out = out.ok_or_else(|| usage("--out", "missing required flag"))?;

    Ok(ParsedCli {
        command: CliCommand::TlaExport(TlaExportArgs {
            atom_definitions: definitions,
            law,
            archmap,
            reading,
            snapshot,
            subject,
            module,
            bounds,
            param_bounds,
            check_deadlock,
            out,
        }),
        options,
    })
}

fn parse_tla_ingest(rest: &[OsString]) -> Result<ParsedCli, CliError> {
    if rest.len() == 1 && matches!(rest[0].to_str(), Some("--help" | "-h")) {
        return Ok(ParsedCli {
            command: CliCommand::Help(help::TLA_HELP),
            options: CliOptions::default(),
        });
    }
    let prescanned_max = prescan_max_file_bytes(rest)?;
    let mut options = CliOptions::default();
    if let Some(n) = prescanned_max {
        options.max_file_bytes = n;
    }

    let mut mapping: Option<PathBuf> = None;
    let mut tlc_log: Option<PathBuf> = None;
    let mut archmap: Option<PathBuf> = None;
    let mut root: Option<PathBuf> = None;
    let mut snapshot_id: Option<String> = None;
    let mut record_entity: Option<String> = None;
    let mut record_subject: Option<String> = None;
    let mut out: Option<PathBuf> = None;
    let mut state = CommonFlagState::default();
    let policy = CommonFlagPolicy {
        allow_out_flags: true,
        allow_detail: false,
    };

    let mut i = 0;
    while i < rest.len() {
        let tok = tokenize_flag(&rest[i], i);
        if parse_common_flag(&tok, rest, &mut i, &mut options, &mut state, policy)? {
            continue;
        }
        match tok.flag.as_str() {
            "--mapping" => {
                if mapping.is_some() {
                    return Err(usage("--mapping", "duplicate flag"));
                }
                let val = take_value(&tok, rest, &mut i)?;
                if val.is_empty() {
                    return Err(usage("--mapping", "path must be nonempty"));
                }
                mapping = Some(PathBuf::from(val));
            }
            "--tlc-log" => {
                if tlc_log.is_some() {
                    return Err(usage("--tlc-log", "duplicate flag"));
                }
                let val = take_value(&tok, rest, &mut i)?;
                if val.is_empty() {
                    return Err(usage("--tlc-log", "path must be nonempty"));
                }
                tlc_log = Some(PathBuf::from(val));
            }
            "--archmap" => {
                if archmap.is_some() {
                    return Err(usage("--archmap", "duplicate flag"));
                }
                let val = take_value(&tok, rest, &mut i)?;
                if val.is_empty() {
                    return Err(usage("--archmap", "path must be nonempty"));
                }
                archmap = Some(PathBuf::from(val));
            }
            "--root" => {
                if root.is_some() {
                    return Err(usage("--root", "duplicate flag"));
                }
                let val = take_value(&tok, rest, &mut i)?;
                if val.is_empty() {
                    return Err(usage("--root", "root path must be nonempty"));
                }
                root = Some(PathBuf::from(val));
            }
            "--snapshot-id" => {
                if snapshot_id.is_some() {
                    return Err(usage("--snapshot-id", "duplicate flag"));
                }
                let val = take_value(&tok, rest, &mut i)?;
                let text = val
                    .to_str()
                    .filter(|s| !s.is_empty())
                    .ok_or_else(|| usage("--snapshot-id", "snapshot id must be nonempty UTF-8"))?;
                snapshot_id = Some(text.to_owned());
            }
            "--record-entity" => {
                if record_entity.is_some() {
                    return Err(usage("--record-entity", "duplicate flag"));
                }
                let val = take_value(&tok, rest, &mut i)?;
                let text = val.to_str().filter(|s| !s.is_empty()).ok_or_else(|| {
                    usage("--record-entity", "entity QName must be nonempty UTF-8")
                })?;
                record_entity = Some(text.to_owned());
            }
            "--record-subject" => {
                if record_subject.is_some() {
                    return Err(usage("--record-subject", "duplicate flag"));
                }
                let val = take_value(&tok, rest, &mut i)?;
                let text = val.to_str().filter(|s| !s.is_empty()).ok_or_else(|| {
                    usage("--record-subject", "subject id must be nonempty UTF-8")
                })?;
                record_subject = Some(text.to_owned());
            }
            "--out" => {
                if out.is_some() {
                    return Err(usage("--out", "duplicate flag"));
                }
                let val = take_value(&tok, rest, &mut i)?;
                if val.is_empty() {
                    return Err(usage("--out", "output ArchMap path must be nonempty"));
                }
                out = Some(PathBuf::from(val));
            }
            other => {
                return Err(usage(
                    other,
                    format!("unknown flag or positional argument `{other}`"),
                ));
            }
        }
    }

    let mapping = mapping.ok_or_else(|| usage("--mapping", "missing required flag"))?;
    let tlc_log = tlc_log.ok_or_else(|| usage("--tlc-log", "missing required flag"))?;
    let archmap = archmap.ok_or_else(|| usage("--archmap", "missing required flag"))?;
    let out = out.ok_or_else(|| usage("--out", "missing required flag"))?;
    if record_subject.is_some() && record_entity.is_none() {
        return Err(usage(
            "--record-subject",
            "--record-subject requires --record-entity",
        ));
    }

    Ok(ParsedCli {
        command: CliCommand::TlaIngest(TlaIngestArgs {
            mapping,
            tlc_log,
            archmap,
            root,
            snapshot_id,
            record_entity,
            record_subject,
            out,
        }),
        options,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn os(args: &[&str]) -> Vec<OsString> {
        args.iter().map(OsString::from).collect()
    }

    fn usage_arg(err: CliError) -> String {
        match err {
            CliError::Usage(u) => u.argument,
            other => panic!("expected CliError::Usage, got {other:?}"),
        }
    }

    #[test]
    fn tla_rejects_missing_subcommand_and_extra_help_args() {
        assert_eq!(usage_arg(parse_tla(&os(&[])).unwrap_err()), "tla");
        assert_eq!(
            usage_arg(parse_tla(&os(&["--help", "--bogus"])).unwrap_err()),
            "--help"
        );
        assert_eq!(
            usage_arg(parse_tla(&os(&["help", "extra"])).unwrap_err()),
            "help"
        );
        assert!(matches!(
            parse_tla(&os(&["--help"])).unwrap().command,
            CliCommand::Help(_)
        ));
    }

    #[test]
    fn ingest_rejects_record_subject_without_record_entity() {
        let err = parse_tla(&os(&[
            "ingest",
            "--mapping",
            "m.json",
            "--tlc-log",
            "t.log",
            "--archmap",
            "a.json",
            "--record-subject",
            "rec_1",
            "--out",
            "out.json",
        ]))
        .expect_err("must reject --record-subject without --record-entity");
        assert_eq!(usage_arg(err), "--record-subject");
    }

    #[test]
    fn export_rejects_duplicate_and_inverted_bounds() {
        let dup = parse_tla(&os(&[
            "export",
            "--atom-definition",
            "d.json",
            "--law",
            "l.law",
            "--archmap",
            "a.json",
            "--reading",
            "R",
            "--bound",
            "x=0..2",
            "--bound",
            "x=0..3",
            "--out",
            "dir",
        ]))
        .expect_err("duplicate --bound key must fail");
        assert_eq!(usage_arg(dup), "--bound");

        let inv = parse_tla(&os(&[
            "export",
            "--atom-definition",
            "d.json",
            "--law",
            "l.law",
            "--archmap",
            "a.json",
            "--reading",
            "R",
            "--param",
            "act.p=5..2",
            "--out",
            "dir",
        ]))
        .expect_err("inverted --param min > max must fail");
        assert_eq!(usage_arg(inv), "--param");
    }

    #[test]
    fn export_parses_negative_bounds_and_common_flags() {
        let parsed = parse_tla(&os(&[
            "export",
            "--atom-definition",
            "d.json",
            "--law",
            "l.law",
            "--archmap",
            "a.json",
            "--reading",
            "R",
            "--bound",
            "delta=-5..5",
            "--param",
            "step.k=-2..2",
            "--no-fsync",
            "--timeout",
            "30s",
            "--out",
            "dir",
        ]))
        .expect("should parse valid export args");
        assert!(parsed.options.out_options.no_fsync);
        assert_eq!(
            parsed.options.timeout,
            Some(std::time::Duration::from_secs(30))
        );
        match parsed.command {
            CliCommand::TlaExport(a) => {
                assert_eq!(a.bounds.get("delta"), Some(&IntBound { min: -5, max: 5 }));
                assert_eq!(
                    a.param_bounds.get("step.k"),
                    Some(&IntBound { min: -2, max: 2 })
                );
            }
            _ => panic!("expected TlaExport"),
        }
    }
}
