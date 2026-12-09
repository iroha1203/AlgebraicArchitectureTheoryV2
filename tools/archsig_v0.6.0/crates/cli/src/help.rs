//! `help` サブコマンド実装（全 16 コマンド・サブコマンドモード一覧）。

use crate::args::{GlobalOpts, HelpOpts};
use crate::cmd_maint::{CmdResult, noncompute_envelope};
use archsig_ir::{Finding, FindingKind, IrError, Severity, Verdict, WireJson};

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
            modes: &[("format", "[PATHS...]"), ("check", "--check [PATHS...]")],
        },
        CmdHelp {
            name: "lock",
            usage: "archsig lock [--check | --relocate | --rehash [--anchor STR]]",
            modes: &[
                (
                    "update",
                    "(no mode flag): add unlocked entries and verify locked anchors",
                ),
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
            usage: "archsig record [--map PATH] (--batch <FILE|-> | --snapshot ID ...)",
            modes: &[
                (
                    "fact",
                    "--snapshot ID [--extends ID] --origin ID [--mode MODE] [--via KIND] [--at PATH:L1-L2] --subject ID:Type --set FIELD=VAL...",
                ),
                (
                    "candidate",
                    "--candidate --snapshot ID --origin ID --mode proposed --via KIND [--at PATH:L1-L2] (--set SUBJ.FIELD=VAL | --alias S1==S2)",
                ),
                (
                    "complete",
                    "--snapshot ID --complete TypeRef [--where FIELD==SUBJ] --origin ID [--mode MODE] [--via KIND] [--at PATH:L1-L2]",
                ),
                (
                    "remove",
                    "--snapshot ID --remove (subject|field|complete|candidate) TARGET [--origin ID]",
                ),
                (
                    "interpretation",
                    "--interpretation ID --on SNAP --branch ID --origin ID [--at PATH:L1-L2] [--where EXPR] [--param P:Type]... --set ...",
                ),
                (
                    "trace",
                    "--trace ID --on TypeRef --observing TypeExpr --origin ID [--at PATH:L1-L2] --entry ...",
                ),
                (
                    "batch",
                    "--batch <FILE|-> [--map PATH] [--snapshot ID] [--origin ID] [--via KIND] [--mode MODE]",
                ),
            ],
        },
        CmdHelp {
            name: "verify",
            usage: "archsig verify [--snapshot ID] [--target DECL]... [--max-violations N | --all-violations] [--eval VIEW | --on H | --all-words | --closed-scope]",
            modes: &[
                (
                    "default",
                    "[--snapshot ID] [--target DECL]... [--bind P=@SNAP/SUBJ]... [--on H] [--max-violations N | --all-violations]",
                ),
                (
                    "eval",
                    "--eval VIEW [--snapshot ID] [--bind P=@SNAP/SUBJ]... [--on H]",
                ),
                (
                    "all-words",
                    "--all-words [--snapshot ID] [--target DECL]... [--entity TYPE] [--param-val P=V]... [--dual-probe]",
                ),
                (
                    "closed-scope",
                    "--closed-scope --expose DECL... [--change DECL] [--target DECL]... [--snapshot ID]",
                ),
            ],
        },
        CmdHelp {
            name: "solve",
            usage: "archsig solve --change DECL [--snapshot ID] [--diagnose] [--optimize ...] [--future-req DECL] [--why-not SUBJ.FIELD=VAL] [--rational-relax]",
            modes: &[
                (
                    "default",
                    "--change DECL [--snapshot ID] [--target DECL]... [--bind P=@SNAP/SUBJ]... [--diagnose] [--rational-relax] [--max-candidates N]",
                ),
                (
                    "optimize",
                    "--change DECL --optimize scope|cost [--snapshot ID] [--target DECL]... [--bind ...]",
                ),
                (
                    "future-req",
                    "--change DECL --future-req DECL [--req-dir P=V]... [--compare-law MOD]... [--snapshot ID] [--target DECL]...",
                ),
                (
                    "why-not",
                    "--change DECL --why-not SUBJ.FIELD=VAL [--why-not ...] [--snapshot ID] [--target DECL]... [--bind ...]",
                ),
            ],
        },
        CmdHelp {
            name: "compose",
            usage: "archsig compose (--assemble | --merge ... | --visibility | --internal-replace | --migrate DECL | --compare-reading)",
            modes: &[
                (
                    "assemble",
                    "--assemble [--correspondence DECL]... [--snapshots S1,S2]... [--join L==R]...",
                ),
                (
                    "merge",
                    "--merge [H1 H2...] [--correspondence DECL]... [--expose DECL]... [--change DECL] [--snapshot ID]",
                ),
                (
                    "visibility",
                    "--visibility --expose DECL... [--change DECL] [--snapshot ID]",
                ),
                (
                    "internal-replace",
                    "--internal-replace --expose DECL... --before-law MOD --after-law MOD [--correspondence DECL] [--change DECL] [--snapshot ID]",
                ),
                (
                    "migrate",
                    "--migrate DECL [--correspondence DECL]... [--max-steps N] [--from-phase P] [--to-phase P] [--require-full-domain] [--snapshot ID]",
                ),
                (
                    "compare-reading",
                    "--compare-reading --coarse MOD --fine MOD [--correspondence DECL]... [--coeff-target TYPE] [--snapshot ID]",
                ),
            ],
        },
        CmdHelp {
            name: "triage",
            usage: "archsig triage [--snapshot ID] [--target DECL]... [--aliases ...]",
            modes: &[
                ("multisource", "[--snapshot ID] [--target DECL]..."),
                (
                    "aliases",
                    "--aliases [--correspondence DECL] [--expose DECL]... [--context-closed] [--snapshot ID] [--target DECL]...",
                ),
            ],
        },
        CmdHelp {
            name: "plan-obs",
            usage: "archsig plan-obs [--from H | --interpretation ID | --from-trace ID | --check-fibers] ...",
            modes: &[
                (
                    "needed",
                    "[--snapshot ID] [--target DECL]... [--change DECL]",
                ),
                (
                    "from-handle",
                    "--from HANDLE [--snapshot ID] [--target DECL]... [--change DECL]",
                ),
                (
                    "interpretation",
                    "--interpretation ID [--change DECL] [--target DECL]... [--adaptive] [--snapshot ID]",
                ),
                (
                    "from-trace",
                    "--from-trace ID [--max-state-dim N|E=N]... [--compare ID [--expose DECL]...] [--check-minimality]",
                ),
                (
                    "check-fibers",
                    "--check-fibers --expose DECL... --target DECL... [--snapshot ID]",
                ),
            ],
        },
        CmdHelp {
            name: "diff",
            usage: "archsig diff (--impact [--changed PATH] | <SNAP1> [<SNAP2> | --on H]) [--target DECL]...",
            modes: &[
                ("impact", "--impact [--changed PATH]... [--target DECL]..."),
                (
                    "snapshots",
                    "<SNAP1> <SNAP2> [--target DECL]... [--snf-reuse]",
                ),
                (
                    "on-handle",
                    "<SNAP1> --on HANDLE [--target DECL]... [--snf-reuse]",
                ),
            ],
        },
        CmdHelp {
            name: "show",
            usage: "archsig show <HANDLE>[#<IDX>] [--evidence] [--candidate IDX]",
            modes: &[("default", "<HANDLE>[#<IDX>] [--evidence] [--candidate IDX]")],
        },
        CmdHelp {
            name: "explain",
            usage: "archsig explain <HANDLE>[#<IDX>] [--candidate IDX]",
            modes: &[("default", "<HANDLE>[#<IDX>] [--candidate IDX]")],
        },
        CmdHelp {
            name: "tla",
            usage: "archsig tla (export --law-module MOD --out DIR ... | ingest --mapping PATH --tlc-log PATH --map PATH ...)",
            modes: &[
                (
                    "export",
                    "tla export --law-module MOD --out DIR [--snapshot ID] [--subject ID] [--on H] [--module NAME] [--bound K=MIN..MAX]... [--param K=MIN..MAX]... [--check-deadlock true|false | --no-check-deadlock]",
                ),
                (
                    "ingest",
                    "tla ingest --mapping PATH --tlc-log PATH --map PATH [--snapshot ID] [--record-entity ENT] [--record-subject SUBJ]",
                ),
            ],
        },
        CmdHelp {
            name: "tla export",
            usage: "archsig tla export --law-module MOD --out DIR [--snapshot ID] [--subject ID] [--on H] [--module NAME] [--bound K=MIN..MAX]... [--param K=MIN..MAX]... [--check-deadlock true|false | --no-check-deadlock]",
            modes: &[(
                "export",
                "--law-module MOD --out DIR [--snapshot ID] [--subject ID] [--on H] [--module NAME] [--bound K=MIN..MAX]... [--param K=MIN..MAX]... [--check-deadlock true|false | --no-check-deadlock]",
            )],
        },
        CmdHelp {
            name: "tla ingest",
            usage: "archsig tla ingest --mapping PATH --tlc-log PATH --map PATH [--snapshot ID] [--record-entity ENT] [--record-subject SUBJ]",
            modes: &[(
                "ingest",
                "--mapping PATH --tlc-log PATH --map PATH [--snapshot ID] [--record-entity ENT] [--record-subject SUBJ]",
            )],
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
        None => "ArchSig v0.6.0 unified AI-native architecture CLI (16 commands)".to_owned(),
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
                "--workspace --root --schema --law --map --locked --no-root --no-cache -H/--human --format --full-evidence --limit --timeout --jobs --max-file-bytes --out --overwrite --create-parents --no-fsync --verbose/--progress"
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
            code: archsig_ir::FindingCode::Domain(archsig_ir::DomainFindingCode::CliHelp),
            title: summary,
            detail: WireJson::obj(detail_pairs),
            locations: Vec::new(),
        }],
        Vec::new(),
        Vec::new(),
    )
}
