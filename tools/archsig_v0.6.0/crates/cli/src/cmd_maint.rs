//! 保守・準備・情報コマンド群: `init`, `fmt`, `lock`, `status`, `show`, `version`, `help`。

use crate::args::{
    FmtOpts, GlobalOpts, HelpOpts, InitOpts, LockMode, LockOpts, ShowOpts, StatusOpts,
};
use crate::loader::{load_workspace_context, read_bounded_utf8, resolve_cli_path};
use archsig_common::control::{Checkpoint, Control};
use archsig_ir::model::{FieldState, IrDeclKind, IrNode};
use archsig_ir::store::{HandleRef, load_evidence, load_handle};
use archsig_ir::{
    EvidenceDoc, Finding, FindingKind, IrError, IrResult, MissingSlot, NextAction, RESPONSE_FORMAT,
    RESPONSE_SEMANTICS, ResponseEnvelope, Severity, Verdict, WireJson,
};
use archsig_lang::ast::workspace::WorkspaceFile;
use archsig_lang::fmt::{
    archmap::format_archmap_file, law::format_law_file, lock::format_lock_file,
    schema::format_schema_file, workspace::format_workspace_file,
};
use archsig_lang::lock::{
    AnchorStatus, compute_schema_lock_entries, rehash_lock_opts, reject_symlink_if_exists,
    relocate_lock_opts, update_lock_safe_opts, write_atomic_no_symlink_opts,
};
use archsig_lang::parser::{
    archmap::parse_archmap_file, law::parse_law_file, lock::parse_lock_file,
    schema::parse_schema_file, workspace::parse_workspace_file,
};
use archsig_lang::span::{SourceFile, Span};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

pub(crate) type CmdResult = IrResult<(ResponseEnvelope, Option<EvidenceDoc>, bool)>;

fn noncompute_envelope(
    command: &str,
    verdict: Verdict,
    summary: String,
    findings: Vec<Finding>,
    missing_slots: Vec<MissingSlot>,
    next_actions: Vec<NextAction>,
) -> IrResult<(ResponseEnvelope, Option<EvidenceDoc>, bool)> {
    let exit_code = archsig_ir::resolve_exit_code(verdict, None)?;
    Ok((
        ResponseEnvelope {
            format: RESPONSE_FORMAT.to_owned(),
            semantics: RESPONSE_SEMANTICS.to_owned(),
            command: command.to_owned(),
            verdict,
            exit_code,
            interrupt_kind: None,
            handle: None,
            summary,
            findings,
            candidates: Vec::new(),
            missing_slots,
            next_actions,
            proof_scope: None,
            evidence_ref: None,
            issues: Vec::new(),
        },
        None,
        true,
    ))
}

pub(crate) fn run_version(_global: &GlobalOpts, _stderr: &mut String) -> CmdResult {
    noncompute_envelope(
        "version",
        Verdict::Established,
        format!(
            "archsig {} (semantics {RESPONSE_SEMANTICS})",
            env!("CARGO_PKG_VERSION")
        ),
        vec![Finding {
            id: "version.info".to_owned(),
            kind: FindingKind::CandidateSolution,
            severity: Severity::Info,
            code: "version_info".to_owned(),
            title: "ArchSig CLI version".to_owned(),
            detail: WireJson::obj([
                (
                    "version",
                    WireJson::Str(env!("CARGO_PKG_VERSION").to_owned()),
                ),
                ("format", WireJson::Str(RESPONSE_FORMAT.to_owned())),
                ("semantics", WireJson::Str(RESPONSE_SEMANTICS.to_owned())),
            ]),
            locations: Vec::new(),
        }],
        Vec::new(),
        Vec::new(),
    )
}

pub(crate) fn run_help(opts: &HelpOpts, _global: &GlobalOpts, _stderr: &mut String) -> CmdResult {
    struct CmdHelp {
        name: &'static str,
        usage: &'static str,
        modes: &'static [(&'static str, &'static str)],
    }
    let cmds: &[CmdHelp] = &[
        CmdHelp {
            name: "init",
            usage: "archsig init [--name NAME] [--root PATH] [--dir PATH]",
            modes: &[("default", "--name NAME, --root PATH, --dir PATH")],
        },
        CmdHelp {
            name: "fmt",
            usage: "archsig fmt [--check] [PATHS...]",
            modes: &[
                ("format", "[PATHS...]"),
                ("check", "--check [PATHS...]"),
            ],
        },
        CmdHelp {
            name: "lock",
            usage: "archsig lock [--check | --relocate | --rehash [--anchor STR]]",
            modes: &[
                ("update", "(no mode flag): add unlocked entries and verify locked anchors"),
                ("check", "--check"),
                ("relocate", "--relocate"),
                ("rehash", "--rehash [--anchor PATH:L1-L2]"),
            ],
        },
        CmdHelp {
            name: "status",
            usage: "archsig status [--freshness]",
            modes: &[("default", "[--freshness]")],
        },
        CmdHelp {
            name: "record",
            usage: "archsig record --map PATH --snapshot ID ...",
            modes: &[
                ("fact", "--snapshot ID [--extends ID] --origin ID [--via KIND] [--at PATH:L1-L2] --subject ID:Type --set FIELD=VAL..."),
                ("candidate", "--candidate --snapshot ID --origin ID --mode proposed --via KIND (--set SUBJ.FIELD=VAL | --alias S1==S2)"),
                ("remove", "--snapshot ID --remove (subject|field|candidate) TARGET --origin ID"),
                ("interpretation", "--interpretation ID --on SNAP --branch ID --origin ID [--where EXPR] [--param P:Type]... --set ..."),
                ("trace", "--trace ID --on TypeRef --observing TypeExpr --origin ID --entry ..."),
            ],
        },
        CmdHelp {
            name: "verify",
            usage: "archsig verify [--snapshot ID] [--target DECL]... [--eval VIEW | --on H | --all-words | --closed-scope]",
            modes: &[
                ("default", "[--snapshot ID] [--target DECL]... [--bind P=@SNAP/SUBJ]... [--on H]"),
                ("eval", "--eval VIEW [--snapshot ID] [--bind P=@SNAP/SUBJ]... [--on H]"),
                ("all-words", "--all-words [--snapshot ID] [--target DECL]... [--entity TYPE] [--param-val P=V]... [--dual-probe]"),
                ("closed-scope", "--closed-scope --expose DECL... [--change DECL] [--target DECL]... [--snapshot ID]"),
            ],
        },
        CmdHelp {
            name: "solve",
            usage: "archsig solve --change DECL [--snapshot ID] [--diagnose] [--optimize ...] [--future-req DECL] [--rational-relax]",
            modes: &[
                ("default", "--change DECL [--snapshot ID] [--target DECL]... [--bind P=@SNAP/SUBJ]... [--diagnose] [--rational-relax] [--max-candidates N]"),
                ("optimize", "--change DECL --optimize scope|cost [--snapshot ID] [--target DECL]... [--bind ...]"),
                ("future-req", "--change DECL --future-req DECL [--req-dir P=V]... [--compare-law MOD]... [--snapshot ID] [--target DECL]..."),
            ],
        },
        CmdHelp {
            name: "compose",
            usage: "archsig compose (--assemble | --merge ... | --visibility | --internal-replace | --migrate DECL | --compare-reading)",
            modes: &[
                ("assemble", "--assemble [--correspondence DECL]... [--snapshots S1,S2]... [--join L==R]..."),
                ("merge", "--merge [H1 H2...] [--correspondence DECL]... [--expose DECL]... [--change DECL] [--snapshot ID]"),
                ("visibility", "--visibility --expose DECL... [--change DECL] [--snapshot ID]"),
                ("internal-replace", "--internal-replace --expose DECL... --before-law MOD --after-law MOD [--correspondence DECL]... [--change DECL] [--snapshot ID]"),
                ("migrate", "--migrate DECL [--correspondence DECL]... [--max-steps N] [--from-phase P] [--to-phase P] [--require-full-domain] [--snapshot ID]"),
                ("compare-reading", "--compare-reading --coarse MOD --fine MOD [--correspondence DECL]... [--coeff-target TYPE] [--snapshot ID]"),
            ],
        },
        CmdHelp {
            name: "triage",
            usage: "archsig triage [--snapshot ID] [--target DECL]... [--aliases ...]",
            modes: &[
                ("multisource", "[--snapshot ID] [--target DECL]..."),
                ("aliases", "--aliases [--correspondence DECL] [--expose DECL]... [--context-closed] [--snapshot ID] [--target DECL]..."),
            ],
        },
        CmdHelp {
            name: "plan-obs",
            usage: "archsig plan-obs (--from H | --interpretation ID | --from-trace ID | --check-fibers) ...",
            modes: &[
                ("needed", "[--snapshot ID] [--target DECL]..."),
                ("from-handle", "--from HANDLE [--snapshot ID] [--target DECL]..."),
                ("interpretation", "--interpretation ID [--change DECL] [--target DECL]... [--adaptive] [--snapshot ID]"),
                ("from-trace", "--from-trace ID [--max-state-dim N|E=N]... [--compare ID] [--check-minimality]"),
                ("check-fibers", "--check-fibers --expose DECL... --target DECL... [--snapshot ID]"),
            ],
        },
        CmdHelp {
            name: "diff",
            usage: "archsig diff (--impact [--changed PATH] | <SNAP1> [<SNAP2> | --on H]) [--target DECL]...",
            modes: &[
                ("impact", "--impact [--changed PATH]... [--target DECL]..."),
                ("snapshots", "<SNAP1> <SNAP2> [--target DECL]... [--snf-reuse]"),
                ("on-handle", "<SNAP1> --on HANDLE [--target DECL]... [--snf-reuse]"),
            ],
        },
        CmdHelp {
            name: "show",
            usage: "archsig show <HANDLE>[#<IDX>] [--evidence] [--candidate IDX]",
            modes: &[("default", "<HANDLE>[#<IDX>] [--evidence] [--candidate IDX]")],
        },
        CmdHelp {
            name: "tla",
            usage: "archsig tla (export --law-module MOD --out DIR ... | ingest --mapping PATH --tlc-log PATH --map PATH ...)",
            modes: &[
                ("export", "tla export --law-module MOD --out DIR [--snapshot ID] [--subject ID] [--on H] [--module NAME] [--bound K=MIN..MAX]... [--param K=MIN..MAX]... [--check-deadlock]"),
                ("ingest", "tla ingest --mapping PATH --tlc-log PATH --map PATH [--snapshot ID] [--record-entity ENT] [--record-subject SUBJ]"),
            ],
        },
        CmdHelp {
            name: "tla export",
            usage: "archsig tla export --law-module MOD --out DIR [--snapshot ID] [--subject ID] [--on H] [--module NAME] [--bound K=MIN..MAX]... [--param K=MIN..MAX]... [--check-deadlock]",
            modes: &[("export", "--law-module MOD --out DIR [--snapshot ID] [--subject ID] [--on H] [--module NAME] [--bound K=MIN..MAX]... [--param K=MIN..MAX]... [--check-deadlock]")],
        },
        CmdHelp {
            name: "tla ingest",
            usage: "archsig tla ingest --mapping PATH --tlc-log PATH --map PATH [--snapshot ID] [--record-entity ENT] [--record-subject SUBJ]",
            modes: &[("ingest", "--mapping PATH --tlc-log PATH --map PATH [--snapshot ID] [--record-entity ENT] [--record-subject SUBJ]")],
        },
        CmdHelp {
            name: "version",
            usage: "archsig version",
            modes: &[("default", "no command-specific options")],
        },
        CmdHelp {
            name: "help",
            usage: "archsig help [COMMAND]",
            modes: &[("default", "[COMMAND | tla export | tla ingest]")],
        },
    ];
    let selected: Option<&CmdHelp> = match opts.topic.as_deref() {
        Some(t) => Some(cmds.iter().find(|c| c.name == t).ok_or_else(|| {
            IrError::usage("unknown_command", format!("unknown help topic `{t}`"))
        })?),
        None => None,
    };
    let summary = match selected {
        Some(c) => format!(
            "{} | modes: {}",
            c.usage,
            c.modes
                .iter()
                .map(|(m, _)| *m)
                .collect::<Vec<_>>()
                .join(", ")
        ),
        None => "ArchSig v0.6.0 unified AI-native architecture CLI (15 commands)".to_owned(),
    };
    let list_json: Vec<WireJson> = match selected {
        Some(c) => vec![WireJson::obj([
            ("command", WireJson::Str(c.name.to_owned())),
            ("usage", WireJson::Str(c.usage.to_owned())),
            (
                "modes",
                WireJson::Arr(
                    c.modes
                        .iter()
                        .map(|(m, o)| {
                            WireJson::obj([
                                ("mode", WireJson::Str((*m).to_owned())),
                                ("options", WireJson::Str((*o).to_owned())),
                            ])
                        })
                        .collect(),
                ),
            ),
        ])],
        None => cmds
            .iter()
            .filter(|c| !c.name.contains(' '))
            .map(|c| {
                WireJson::obj([
                    ("command", WireJson::Str(c.name.to_owned())),
                    ("usage", WireJson::Str(c.usage.to_owned())),
                ])
            })
            .collect(),
    };
    let mut detail_pairs = vec![
        ("commands", WireJson::Arr(list_json)),
        (
            "global_flags",
            WireJson::Str(
                "--workspace --root --schema --law --map --locked --no-root --no-cache -H/--human --format --full-evidence --limit --timeout --jobs --max-file-bytes --out --overwrite --create-parents --no-fsync --verbose"
                    .to_owned(),
            ),
        ),
    ];
    if let Some(c) = selected {
        detail_pairs.push((
            "modes",
            WireJson::Arr(
                c.modes
                    .iter()
                    .map(|(m, o)| {
                        WireJson::obj([
                            ("mode", WireJson::Str((*m).to_owned())),
                            ("options", WireJson::Str((*o).to_owned())),
                        ])
                    })
                    .collect(),
            ),
        ));
    }
    noncompute_envelope(
        "help",
        Verdict::Established,
        summary.clone(),
        vec![Finding {
            id: "help.commands".to_owned(),
            kind: FindingKind::CandidateSolution,
            severity: Severity::Info,
            code: "cli_help".to_owned(),
            title: summary,
            detail: WireJson::obj(detail_pairs),
            locations: Vec::new(),
        }],
        Vec::new(),
        Vec::new(),
    )
}

pub(crate) fn run_init(
    opts: &InitOpts,
    global: &GlobalOpts,
    cwd: &Path,
    stderr: &mut String,
) -> CmdResult {
    let target_dir = match &opts.dir {
        Some(d) => resolve_cli_path(cwd, d),
        None => cwd.to_path_buf(),
    };
    reject_symlink_if_exists(&target_dir)?;
    if target_dir.exists() && !target_dir.is_dir() {
        return Err(IrError::invalid(
            "invalid_init_dir",
            format!("init path `{}` is not a directory", target_dir.display()),
        ));
    }
    fs::create_dir_all(&target_dir).map_err(|e| {
        IrError::io_error(format!("failed creating `{}`: {e}", target_dir.display()))
    })?;
    reject_symlink_if_exists(&target_dir)?;

    let ws_path = target_dir.join("archsig.workspace");
    reject_symlink_if_exists(&ws_path)?;
    if ws_path.exists() && !global.overwrite {
        return Err(IrError::usage(
            "workspace_exists",
            format!(
                "`{}` already exists (pass --overwrite to reinitialize)",
                ws_path.display()
            ),
        ));
    }

    let ws_name = opts.name.clone().unwrap_or_else(|| "Workspace".to_owned());
    let root_str = opts
        .root
        .clone()
        .or_else(|| global.root.as_ref().map(|p| p.display().to_string()))
        .unwrap_or_else(|| ".".to_owned());
    let ast = WorkspaceFile {
        doc_comments: Vec::new(),
        name: ws_name.clone(),
        root: root_str.clone(),
        schemas: Vec::new(),
        laws: Vec::new(),
        maps: Vec::new(),
        default_snapshot: None,
        limits: Vec::new(),
        span: Span::new(0, 0, 0),
    };
    let formatted = format_workspace_file(&ast);
    let check_src = SourceFile::new(0, ws_path.display().to_string(), formatted.clone());
    let _ = parse_workspace_file(&check_src)?;

    for sub in ["schemas", "laws", "maps"] {
        let sd = target_dir.join(sub);
        reject_symlink_if_exists(&sd)?;
        fs::create_dir_all(&sd)
            .map_err(|e| IrError::io_error(format!("failed creating `{}`: {e}", sd.display())))?;
        reject_symlink_if_exists(&sd)?;
    }
    write_atomic_no_symlink_opts(&ws_path, formatted.as_bytes(), global.no_fsync)?;

    if global.verbose {
        stderr.push_str(&format!(
            "[archsig] initialized workspace `{ws_name}` at `{}`\n",
            target_dir.display()
        ));
    }

    noncompute_envelope(
        "init",
        Verdict::Established,
        format!(
            "initialized workspace `{ws_name}` (`{}`); add `.archsig/` to `.gitignore`",
            ws_path.display()
        ),
        vec![Finding {
            id: "init.created".to_owned(),
            kind: FindingKind::CandidateSolution,
            severity: Severity::Info,
            code: "workspace_initialized".to_owned(),
            title: "Workspace created; add `.archsig/` to `.gitignore`".to_owned(),
            detail: WireJson::obj([
                ("workspace", WireJson::Str(ws_path.display().to_string())),
                ("root", WireJson::Str(root_str)),
                ("gitignore_entry", WireJson::Str(".archsig/".to_owned())),
            ]),
            locations: Vec::new(),
        }],
        Vec::new(),
        vec![NextAction::RunCommand {
            command: "archsig status".to_owned(),
            reason: "verify workspace inputs after adding schema/law/archmap files".to_owned(),
        }],
    )
}

pub(crate) fn run_fmt(
    opts: &FmtOpts,
    global: &GlobalOpts,
    cwd: &Path,
    control: &Control,
    stderr: &mut String,
) -> CmdResult {
    let mut targets: Vec<PathBuf> = if !opts.paths.is_empty() {
        opts.paths
            .iter()
            .map(|p| resolve_cli_path(cwd, p))
            .collect()
    } else {
        let wp = global
            .workspace
            .as_ref()
            .map(|p| resolve_cli_path(cwd, p))
            .unwrap_or_else(|| cwd.join("archsig.workspace"));
        let ws_dir = wp
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."));
        let ws_text = read_bounded_utf8(&wp, global.max_file_bytes)?;
        let ws_src = SourceFile::new(0, wp.display().to_string(), ws_text);
        let ws_ast = parse_workspace_file(&ws_src)?;
        let mut list = vec![wp.clone()];
        for rel in ws_ast
            .schemas
            .iter()
            .chain(&ws_ast.laws)
            .chain(&ws_ast.maps)
        {
            archsig_lang::lock::reject_symlink_rel(ws_dir, rel)?;
            list.push(archsig_lang::check::resolve_rel_path(ws_dir, rel)?);
        }
        list
    };
    targets.sort();
    targets.dedup();

    let jobs = global.jobs.min(targets.len().max(1));
    let shared_ctrl = control.shared();
    let mut results: BTreeMap<usize, IrResult<(PathBuf, String, bool)>> = BTreeMap::new();
    std::thread::scope(|scope| {
        let mut handles = Vec::new();
        for (idx, path) in targets.iter().enumerate() {
            let max_b = global.max_file_bytes;
            let worker_shared = shared_ctrl.clone();
            handles.push((
                idx,
                scope.spawn(move || -> IrResult<(PathBuf, String, bool)> {
                    let worker_ctrl = worker_shared.into_control();
                    if let Err(sig) = worker_ctrl.checkpoint(Checkpoint::Work) {
                        return Err(IrError::internal(
                            "interrupted",
                            format!("interrupted ({})", sig.wire()),
                        ));
                    }
                    let orig = read_bounded_utf8(path, max_b)?;
                    let formatted = format_dsl_by_ext(path, &orig)?;
                    let changed = formatted != orig;
                    Ok((path.clone(), formatted, changed))
                }),
            ));
            if handles.len() >= jobs {
                for (i, h) in handles.drain(..) {
                    let r = h.join().unwrap_or_else(|_| {
                        Err(IrError::internal("thread_panic", "fmt worker failed"))
                    });
                    results.insert(i, r);
                }
            }
        }
        for (i, h) in handles {
            let r = h
                .join()
                .unwrap_or_else(|_| Err(IrError::internal("thread_panic", "fmt worker failed")));
            results.insert(i, r);
        }
    });

    if let Err(sig) = control.checkpoint(Checkpoint::Work) {
        return Ok((crate::interrupted_envelope("fmt", sig), None, true));
    }

    // 全ファイルをパース・フォーマット検証し、1件でもエラーがあれば書込みせず即失敗させる（exit 65 非変更原則）
    let mut prepared = Vec::with_capacity(results.len());
    for (_idx, item) in results {
        prepared.push(item?);
    }

    let mut changed_files = Vec::new();
    for (path, formatted, changed) in prepared {
        if changed {
            if !opts.check {
                write_atomic_no_symlink_opts(&path, formatted.as_bytes(), global.no_fsync)?;
            }
            changed_files.push(path);
        }
    }

    if global.verbose {
        stderr.push_str(&format!(
            "[archsig] fmt scanned={} changed={} check={}\n",
            targets.len(),
            changed_files.len(),
            opts.check
        ));
    }

    if opts.check && !changed_files.is_empty() {
        let findings = changed_files
            .iter()
            .enumerate()
            .map(|(i, p)| Finding {
                id: format!("fmt.{i}"),
                kind: FindingKind::Violation,
                severity: Severity::Blocking,
                code: "format_diff".to_owned(),
                title: format!("file `{}` is not canonically formatted", p.display()),
                detail: WireJson::obj([("path", WireJson::Str(p.display().to_string()))]),
                locations: Vec::new(),
            })
            .collect();
        return noncompute_envelope(
            "fmt",
            Verdict::Refuted,
            format!("{} file(s) need `archsig fmt`", changed_files.len()),
            findings,
            Vec::new(),
            vec![NextAction::RunCommand {
                command: "archsig fmt".to_owned(),
                reason: "rewrite files to canonical DSL format".to_owned(),
            }],
        );
    }

    noncompute_envelope(
        "fmt",
        Verdict::Established,
        if opts.check {
            format!("all {} file(s) are canonically formatted", targets.len())
        } else {
            format!(
                "formatted {} file(s) ({} updated)",
                targets.len(),
                changed_files.len()
            )
        },
        Vec::new(),
        Vec::new(),
        Vec::new(),
    )
}

fn format_dsl_by_ext(path: &Path, src_text: &str) -> IrResult<String> {
    let src = SourceFile::new(0, path.display().to_string(), src_text.to_owned());
    let ext = path.extension().and_then(|e| e.to_str()).unwrap_or("");
    let out = match ext {
        "workspace" => format_workspace_file(&parse_workspace_file(&src)?),
        "atoms" => format_schema_file(&parse_schema_file(&src)?),
        "law" => format_law_file(&parse_law_file(&src)?),
        "archmap" => format_archmap_file(&parse_archmap_file(&src)?),
        "lock" => format_lock_file(&parse_lock_file(&src)?),
        _ => {
            return Err(IrError::usage(
                "unsupported_fmt_extension",
                format!(
                    "cannot infer DSL format for `{}` (expected .workspace/.atoms/.law/.archmap/.lock)",
                    path.display()
                ),
            ));
        }
    };
    Ok(out)
}

pub(crate) fn run_lock(
    opts: &LockOpts,
    global: &GlobalOpts,
    cwd: &Path,
    control: &Control,
    stderr: &mut String,
) -> CmdResult {
    if global.locked && opts.mode != LockMode::Check {
        return Err(IrError::invalid(
            "lock_stale",
            "`--locked` forbids modifying `archsig.lock`",
        ));
    }
    let ctx = load_workspace_context(global, cwd, stderr)?;
    let Some(ws_path) = ctx.ws_path.as_deref() else {
        return Err(IrError::usage(
            "missing_workspace",
            "`archsig lock` requires `archsig.workspace`",
        ));
    };
    let root_ov = global.root.as_ref().map(|r| resolve_cli_path(cwd, r));
    if let Err(sig) = control.checkpoint(Checkpoint::Work) {
        return Ok((crate::interrupted_envelope("lock", sig), None, true));
    }

    match opts.mode {
        LockMode::Check => {
            let Some(rep) = ctx.lock_report else {
                return Err(IrError::usage(
                    "conflicting_flags",
                    "`archsig lock --check` cannot be combined with `--no-root`",
                ));
            };
            if !rep.is_all_fresh() {
                let mut findings = lock_report_findings(&rep);
                if !rep.lock_present {
                    findings.push(Finding {
                        id: "lock.missing".to_owned(),
                        kind: FindingKind::Violation,
                        severity: Severity::Blocking,
                        code: "lock_missing".to_owned(),
                        title: "`archsig.lock` does not exist".to_owned(),
                        detail: WireJson::obj([("lock_present", WireJson::Bool(false))]),
                        locations: Vec::new(),
                    });
                }
                return noncompute_envelope(
                    "lock",
                    Verdict::Refuted,
                    format!("lock check failed ({} finding(s))", findings.len()),
                    findings,
                    Vec::new(),
                    vec![NextAction::RunCommand {
                        command: "archsig lock".to_owned(),
                        reason: "create or safely update `archsig.lock`".to_owned(),
                    }],
                );
            }
            noncompute_envelope(
                "lock",
                Verdict::Established,
                "archsig.lock is fresh and complete".to_owned(),
                Vec::new(),
                Vec::new(),
                Vec::new(),
            )
        }
        LockMode::Update => {
            match update_lock_safe_opts(ws_path, root_ov.as_deref(), global.no_fsync) {
                Ok(lock) => noncompute_envelope(
                    "lock",
                    Verdict::Established,
                    format!(
                        "updated `archsig.lock` ({} schema(s), {} source(s))",
                        lock.schemas.len(),
                        lock.sources.len()
                    ),
                    Vec::new(),
                    Vec::new(),
                    Vec::new(),
                ),
                Err(e) if matches!(e.exit, archsig_lang::error::LangExitKind::Refuted) => {
                    let findings = ctx
                        .lock_report
                        .as_ref()
                        .map(lock_report_findings)
                        .unwrap_or_default();
                    noncompute_envelope(
                    "lock",
                    Verdict::Refuted,
                    e.message.clone(),
                    findings,
                    Vec::new(),
                    vec![NextAction::RunCommand {
                        command: "archsig lock --relocate".to_owned(),
                        reason: "follow uniquely shifted anchors, or inspect drifted content before `--rehash`"
                            .to_owned(),
                    }],
                )
                }
                Err(e) => Err(IrError::from(e)),
            }
        }
        LockMode::Relocate => {
            match relocate_lock_opts(ws_path, root_ov.as_deref(), global.no_fsync) {
                Ok(rep) => {
                    let skipped_findings: Vec<Finding> = rep
                        .skipped
                        .iter()
                        .enumerate()
                        .map(|(i, (p, rng, st))| Finding {
                            id: format!("relocate.skip.{i}"),
                            kind: FindingKind::Violation,
                            severity: Severity::Warning,
                            code: "relocate_skipped".to_owned(),
                            title: format!("skipped `{p}:{rng}` ({st:?})"),
                            detail: WireJson::obj([
                                ("path", WireJson::Str(p.clone())),
                                ("range", WireJson::Str(rng.clone())),
                            ]),
                            locations: Vec::new(),
                        })
                        .collect();
                    let verdict = if skipped_findings.is_empty() {
                        Verdict::Established
                    } else {
                        Verdict::Refuted
                    };
                    noncompute_envelope(
                        "lock",
                        verdict,
                        format!(
                            "relocated {} anchor(s), skipped {}",
                            rep.relocated.len(),
                            rep.skipped.len()
                        ),
                        skipped_findings,
                        Vec::new(),
                        Vec::new(),
                    )
                }
                Err(e) if matches!(e.exit, archsig_lang::error::LangExitKind::Refuted) => {
                    noncompute_envelope(
                        "lock",
                        Verdict::Refuted,
                        e.message.clone(),
                        Vec::new(),
                        Vec::new(),
                        Vec::new(),
                    )
                }
                Err(e) => Err(IrError::from(e)),
            }
        }
        LockMode::Rehash => {
            let lock = rehash_lock_opts(
                ws_path,
                opts.anchor.as_deref(),
                root_ov.as_deref(),
                global.no_fsync,
            )?;
            noncompute_envelope(
                "lock",
                Verdict::Established,
                format!(
                    "rehashed `archsig.lock` ({} schema(s), {} source(s))",
                    lock.schemas.len(),
                    lock.sources.len()
                ),
                Vec::new(),
                Vec::new(),
                Vec::new(),
            )
        }
    }
}

pub(crate) fn run_status(
    opts: &StatusOpts,
    global: &GlobalOpts,
    cwd: &Path,
    control: &Control,
    stderr: &mut String,
) -> CmdResult {
    let ctx = load_workspace_context(global, cwd, stderr)?;
    if let Err(sig) = control.checkpoint(Checkpoint::Work) {
        return Ok((crate::interrupted_envelope("status", sig), None, true));
    }
    let ir = ctx.lower_ir()?;

    let mut missing_slots = Vec::new();
    for snap in ir.object_model.snapshots.values() {
        for subj in snap.subjects.values() {
            for (fname, fstate) in &subj.fields {
                if let FieldState::Missing { ty } = fstate {
                    missing_slots.push(MissingSlot {
                        snapshot: snap.id.clone(),
                        subject: subj.id.clone(),
                        field: fname.clone(),
                        field_type: archsig_lang::digest::format_resolved_type(ty),
                        suggested_locations: Vec::new(),
                    });
                }
            }
        }
    }

    let mut findings = Vec::new();
    let has_drift = if let Some(rep) = &ctx.lock_report {
        findings.extend(lock_report_findings(rep));
        rep.has_drift_on_locked() || (opts.freshness && !rep.is_all_fresh())
    } else {
        false
    };

    let schema_entries = compute_schema_lock_entries(&ctx.bundle.schemas);
    let schemas_json: Vec<WireJson> = schema_entries
        .iter()
        .map(|s| {
            WireJson::obj([
                ("name", WireJson::Str(s.name.clone())),
                ("version", WireJson::Nat(s.version)),
                ("digest", WireJson::Str(s.digest.clone())),
            ])
        })
        .collect();
    let decls_json: Vec<WireJson> = ir
        .dependency_graph
        .forward
        .keys()
        .filter_map(|node| match node {
            IrNode::LawDecl { kind, qname } => Some(WireJson::obj([
                (
                    "kind",
                    WireJson::Str(
                        match kind {
                            IrDeclKind::View => "view",
                            IrDeclKind::Expose => "expose",
                            IrDeclKind::Invariant => "invariant",
                            IrDeclKind::Operation => "operation",
                            IrDeclKind::Change => "change",
                            IrDeclKind::Correspondence => "correspondence",
                            IrDeclKind::Migration => "migration",
                        }
                        .to_owned(),
                    ),
                ),
                ("qname", WireJson::Str(qname.clone())),
            ])),
            _ => None,
        })
        .collect();
    let snaps_json: Vec<WireJson> = ir
        .object_model
        .snapshots
        .keys()
        .map(|s| WireJson::Str(s.clone()))
        .collect();

    findings.push(Finding {
        id: "status.summary".to_owned(),
        kind: FindingKind::CandidateSolution,
        severity: Severity::Info,
        code: "workspace_status".to_owned(),
        title: format!(
            "{} snapshot(s), {} law declaration(s), {} missing slot(s)",
            ir.object_model.snapshots.len(),
            decls_json.len(),
            missing_slots.len()
        ),
        detail: WireJson::obj([
            ("ir_digest", WireJson::Str(ir.ir_digest.clone())),
            ("schemas", WireJson::Arr(schemas_json)),
            ("snapshots", WireJson::Arr(snaps_json)),
            ("declarations", WireJson::Arr(decls_json)),
            (
                "freshness",
                WireJson::Str(ctx.source_freshness.as_str().to_owned()),
            ),
        ]),
        locations: Vec::new(),
    });

    let verdict = if has_drift {
        Verdict::Refuted
    } else {
        Verdict::Established
    };
    let next_actions = if has_drift {
        vec![
            NextAction::RunCommand {
                command: "archsig lock --relocate".to_owned(),
                reason: "relocate shifted anchors or run `archsig diff --impact`".to_owned(),
            },
            NextAction::RunCommand {
                command: "archsig diff --impact".to_owned(),
                reason: "compute exact affected law declarations".to_owned(),
            },
        ]
    } else {
        Vec::new()
    };

    noncompute_envelope(
        "status",
        verdict,
        format!(
            "status {}: {} snapshot(s), {} missing slot(s), freshness={}",
            verdict.as_str(),
            ir.object_model.snapshots.len(),
            missing_slots.len(),
            ctx.source_freshness.as_str()
        ),
        findings,
        missing_slots,
        next_actions,
    )
}

pub(crate) fn run_show(
    opts: &ShowOpts,
    global: &GlobalOpts,
    cwd: &Path,
    _stderr: &mut String,
) -> CmdResult {
    let base_dir = if let Some(wp) = &global.workspace {
        let abs = resolve_cli_path(cwd, wp);
        abs.parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."))
            .to_path_buf()
    } else {
        cwd.to_path_buf()
    };
    let state_dir = base_dir.join(".archsig");
    let href = HandleRef::parse(&opts.handle)?;
    let stored = load_handle(&state_dir, &href.handle)?;
    let cand_idx = opts.candidate.or(href.candidate_index);

    let mut findings = Vec::new();
    let mut selected_cands = stored.envelope.candidates.clone();
    if let Some(idx) = cand_idx {
        let Some(c) = stored.envelope.candidates.iter().find(|c| c.index == idx) else {
            return Err(IrError::invalid(
                "out_of_range_candidate",
                format!(
                    "candidate #{idx} not present in `{}` ({} candidates)",
                    stored.handle,
                    stored.envelope.candidates.len()
                ),
            ));
        };
        selected_cands = vec![c.clone()];
        findings.push(Finding {
            id: format!("show.candidate.{idx}"),
            kind: FindingKind::CandidateSolution,
            severity: Severity::Info,
            code: "handle_candidate".to_owned(),
            title: format!("{}#{idx}: {}", stored.handle, c.label),
            detail: c.payload.clone(),
            locations: Vec::new(),
        });
    } else {
        findings.push(Finding {
            id: "show.handle".to_owned(),
            kind: FindingKind::CandidateSolution,
            severity: Severity::Info,
            code: "stored_handle".to_owned(),
            title: format!(
                "{} (command={}, verdict={})",
                stored.handle,
                stored.command,
                stored.envelope.verdict.as_str()
            ),
            detail: WireJson::obj([
                ("handle", WireJson::Str(stored.handle.clone())),
                ("command", WireJson::Str(stored.command.clone())),
                ("ir_digest", WireJson::Str(stored.ir_digest.clone())),
                (
                    "stored_verdict",
                    WireJson::Str(stored.envelope.verdict.as_str().to_owned()),
                ),
                (
                    "candidates_count",
                    WireJson::Nat(u64::try_from(selected_cands.len()).unwrap_or(0)),
                ),
            ]),
            locations: Vec::new(),
        });
    }

    let ev_opt = if opts.evidence || global.full_evidence {
        let ev = load_evidence(&state_dir, &stored.handle)?;
        findings.push(Finding {
            id: "show.evidence".to_owned(),
            kind: FindingKind::CandidateSolution,
            severity: Severity::Info,
            code: "evidence_doc".to_owned(),
            title: format!("evidence for {}", stored.handle),
            detail: ev.to_wire_json(),
            locations: Vec::new(),
        });
        Some(ev)
    } else {
        None
    };

    findings.extend(stored.envelope.findings.clone());

    let (mut env, _, _) = noncompute_envelope(
        "show",
        Verdict::Established,
        format!(
            "loaded handle `{}` ({}, verdict={}): {}",
            stored.handle,
            stored.command,
            stored.envelope.verdict.as_str(),
            stored.envelope.summary
        ),
        findings,
        stored.envelope.missing_slots.clone(),
        stored.envelope.next_actions.clone(),
    )?;
    env.handle = stored.envelope.handle.clone().or(Some(stored.handle));
    env.evidence_ref = stored.envelope.evidence_ref.clone();
    env.proof_scope = stored.envelope.proof_scope.clone();
    env.candidates = selected_cands;
    Ok((env, ev_opt, true))
}

fn lock_report_findings(rep: &archsig_lang::lock::LockCheckReport) -> Vec<Finding> {
    let mut out = Vec::new();
    for (i, m) in rep.schema_mismatches.iter().enumerate() {
        out.push(Finding {
            id: format!("lock.schema.{i}"),
            kind: FindingKind::Violation,
            severity: Severity::Blocking,
            code: "schema_digest_mismatch".to_owned(),
            title: format!("schema digest mismatch: {m}"),
            detail: WireJson::obj([("schema", WireJson::Str(m.clone()))]),
            locations: Vec::new(),
        });
    }
    for (i, anc) in rep.anchors.iter().enumerate() {
        let (code, sev, title) = match &anc.status {
            AnchorStatus::Fresh => continue,
            AnchorStatus::Unlocked => (
                "unlocked_anchor",
                Severity::Warning,
                format!("unlocked anchor `{}:{}`", anc.path, anc.range_label),
            ),
            AnchorStatus::LineShifted {
                new_start_line,
                new_end_line,
                ..
            } => (
                "line_shifted",
                Severity::Blocking,
                format!(
                    "anchor `{}:{}` shifted to {new_start_line}-{new_end_line}",
                    anc.path, anc.range_label
                ),
            ),
            AnchorStatus::StaleContent { .. } => (
                "stale_content",
                Severity::Blocking,
                format!("anchor `{}:{}` content drifted", anc.path, anc.range_label),
            ),
            AnchorStatus::MissingFile => (
                "missing_file",
                Severity::Blocking,
                format!("anchored file `{}` missing", anc.path),
            ),
        };
        out.push(Finding {
            id: format!("lock.anchor.{i}"),
            kind: FindingKind::Violation,
            severity: sev,
            code: code.to_owned(),
            title,
            detail: WireJson::obj([
                ("origin_id", WireJson::Str(anc.origin_id.clone())),
                ("path", WireJson::Str(anc.path.clone())),
                ("range_label", WireJson::Str(anc.range_label.clone())),
            ]),
            locations: Vec::new(),
        });
    }
    for (i, (p, rng)) in rep.stale_lock_only_anchors.iter().enumerate() {
        out.push(Finding {
            id: format!("lock.orphan.{i}"),
            kind: FindingKind::Violation,
            severity: Severity::Blocking,
            code: "orphaned_lock_anchor".to_owned(),
            title: format!("orphaned anchor `{p}:{rng}` in `archsig.lock`"),
            detail: WireJson::obj([
                ("path", WireJson::Str(p.clone())),
                ("range", WireJson::Str(rng.clone())),
            ]),
            locations: Vec::new(),
        });
    }
    out
}
