//! 単一真実源としての CLI コマンド・共通フラグ・ヘルプ仕様定義（`args` / `help` 共有）。

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum FlagArity {
    Bool,
    Value,
    TwoTokensOrInline,
    GreedyNonFlagCsv,
    OptionalBool,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct GlobalFlagSpec {
    pub(crate) key: &'static str,
    pub(crate) names: &'static [&'static str],
    pub(crate) help_label: &'static str,
    pub(crate) arity: FlagArity,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct FlagSpec {
    pub(crate) key: &'static str,
    pub(crate) names: &'static [&'static str],
    pub(crate) arity: FlagArity,
    pub(crate) repeatable: bool,
}

impl FlagSpec {
    pub(crate) const fn bool_flag(key: &'static str) -> Self {
        Self {
            key,
            names: &[],
            arity: FlagArity::Bool,
            repeatable: false,
        }
    }

    pub(crate) const fn value_flag(key: &'static str) -> Self {
        Self {
            key,
            names: &[],
            arity: FlagArity::Value,
            repeatable: false,
        }
    }

    pub(crate) const fn repeatable_value_flag(key: &'static str) -> Self {
        Self {
            key,
            names: &[],
            arity: FlagArity::Value,
            repeatable: true,
        }
    }

    pub(crate) const fn aliases(key: &'static str, names: &'static [&'static str]) -> Self {
        Self {
            key,
            names,
            arity: FlagArity::Value,
            repeatable: false,
        }
    }

    pub(crate) const fn repeatable(mut self) -> Self {
        self.repeatable = true;
        self
    }

    pub(crate) fn matches(&self, tok: &str) -> bool {
        tok == self.key || self.names.contains(&tok)
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct CommandSpec {
    pub(crate) name: &'static str,
    pub(crate) usage: &'static str,
    pub(crate) modes: &'static [(&'static str, &'static str)],
    pub(crate) flags: &'static [FlagSpec],
    pub(crate) accepts_positionals: bool,
}

pub(crate) const GLOBAL_FLAGS: &[GlobalFlagSpec] = &[
    GlobalFlagSpec {
        key: "--workspace",
        names: &["--workspace"],
        help_label: "--workspace",
        arity: FlagArity::Value,
    },
    GlobalFlagSpec {
        key: "--root",
        names: &["--root"],
        help_label: "--root",
        arity: FlagArity::Value,
    },
    GlobalFlagSpec {
        key: "--schema",
        names: &["--schema"],
        help_label: "--schema",
        arity: FlagArity::Value,
    },
    GlobalFlagSpec {
        key: "--law",
        names: &["--law"],
        help_label: "--law",
        arity: FlagArity::Value,
    },
    GlobalFlagSpec {
        key: "--map",
        names: &["--map"],
        help_label: "--map",
        arity: FlagArity::Value,
    },
    GlobalFlagSpec {
        key: "--locked",
        names: &["--locked"],
        help_label: "--locked",
        arity: FlagArity::Bool,
    },
    GlobalFlagSpec {
        key: "--no-root",
        names: &["--no-root"],
        help_label: "--no-root",
        arity: FlagArity::Bool,
    },
    GlobalFlagSpec {
        key: "--no-cache",
        names: &["--no-cache"],
        help_label: "--no-cache",
        arity: FlagArity::Bool,
    },
    GlobalFlagSpec {
        key: "--human",
        names: &["-H", "--human"],
        help_label: "-H/--human",
        arity: FlagArity::Bool,
    },
    GlobalFlagSpec {
        key: "--format",
        names: &["--format"],
        help_label: "--format",
        arity: FlagArity::Value,
    },
    GlobalFlagSpec {
        key: "--full-evidence",
        names: &["--full-evidence"],
        help_label: "--full-evidence",
        arity: FlagArity::Bool,
    },
    GlobalFlagSpec {
        key: "--limit",
        names: &["--limit"],
        help_label: "--limit",
        arity: FlagArity::Value,
    },
    GlobalFlagSpec {
        key: "--timeout",
        names: &["--timeout"],
        help_label: "--timeout",
        arity: FlagArity::Value,
    },
    GlobalFlagSpec {
        key: "--jobs",
        names: &["--jobs"],
        help_label: "--jobs",
        arity: FlagArity::Value,
    },
    GlobalFlagSpec {
        key: "--max-file-bytes",
        names: &["--max-file-bytes"],
        help_label: "--max-file-bytes",
        arity: FlagArity::Value,
    },
    GlobalFlagSpec {
        key: "--out",
        names: &["--out"],
        help_label: "--out",
        arity: FlagArity::Value,
    },
    GlobalFlagSpec {
        key: "--overwrite",
        names: &["--overwrite"],
        help_label: "--overwrite",
        arity: FlagArity::Bool,
    },
    GlobalFlagSpec {
        key: "--create-parents",
        names: &["--create-parents"],
        help_label: "--create-parents",
        arity: FlagArity::Bool,
    },
    GlobalFlagSpec {
        key: "--no-fsync",
        names: &["--no-fsync"],
        help_label: "--no-fsync",
        arity: FlagArity::Bool,
    },
    GlobalFlagSpec {
        key: "--verbose",
        names: &["--verbose", "--progress"],
        help_label: "--verbose/--progress",
        arity: FlagArity::Bool,
    },
];

pub(crate) const COMMAND_SPECS: &[CommandSpec] = &[
    CommandSpec {
        name: "init",
        usage: "archsig init [--name NAME] [--root PATH] [--dir PATH]",
        modes: &[("default", "--name NAME, --root PATH, --dir PATH")],
        flags: &[
            FlagSpec::value_flag("--name"),
            FlagSpec::value_flag("--dir"),
        ],
        accepts_positionals: false,
    },
    CommandSpec {
        name: "fmt",
        usage: "archsig fmt [--check] [PATHS...]",
        modes: &[("format", "[PATHS...]"), ("check", "--check [PATHS...]")],
        flags: &[FlagSpec::bool_flag("--check")],
        accepts_positionals: true,
    },
    CommandSpec {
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
        flags: &[
            FlagSpec::bool_flag("--check"),
            FlagSpec::bool_flag("--relocate"),
            FlagSpec::bool_flag("--rehash"),
            FlagSpec::value_flag("--anchor"),
        ],
        accepts_positionals: false,
    },
    CommandSpec {
        name: "status",
        usage: "archsig status [--freshness]",
        modes: &[("default", "[--freshness]")],
        flags: &[FlagSpec::bool_flag("--freshness")],
        accepts_positionals: false,
    },
    CommandSpec {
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
            (
                "from-handle",
                "--on HANDLE[#IDX] [--snapshot ID] [--extends ID] [--origin ID] [--via KIND] [--at PATH:L1-L2] [--note TEXT]",
            ),
            (
                "adopt",
                "--adopt TRIAGE_HANDLE[#IDX] --snapshot ID [--extends ID] [--origin ID] [--at PATH:L1-L2] [--note TEXT]",
            ),
        ],
        flags: &[
            FlagSpec::value_flag("--batch"),
            FlagSpec::value_flag("--snapshot"),
            FlagSpec::value_flag("--extends"),
            FlagSpec::value_flag("--origin"),
            FlagSpec::value_flag("--mode"),
            FlagSpec::value_flag("--via"),
            FlagSpec::value_flag("--at"),
            FlagSpec::value_flag("--note"),
            FlagSpec::value_flag("--subject"),
            FlagSpec::value_flag("--owned-by"),
            FlagSpec::repeatable_value_flag("--set"),
            FlagSpec::bool_flag("--candidate"),
            FlagSpec::repeatable_value_flag("--alias"),
            FlagSpec::repeatable_value_flag("--complete"),
            FlagSpec {
                key: "--remove",
                names: &[],
                arity: FlagArity::TwoTokensOrInline,
                repeatable: true,
            },
            FlagSpec::value_flag("--interpretation"),
            FlagSpec::value_flag("--on"),
            FlagSpec::value_flag("--adopt"),
            FlagSpec::value_flag("--branch"),
            FlagSpec::value_flag("--where"),
            FlagSpec::repeatable_value_flag("--param"),
            FlagSpec::value_flag("--trace"),
            FlagSpec::value_flag("--observing"),
            FlagSpec::repeatable_value_flag("--entry"),
        ],
        accepts_positionals: false,
    },
    CommandSpec {
        name: "verify",
        usage: "archsig verify [--snapshot ID] [--law-module MOD] [--target DECL]... [--from-diff H [--baseline H]] [--max-violations N | --all-violations] [--include-optional] [--eval VIEW | --on H | --all-words | --closed-scope]",
        modes: &[
            (
                "default",
                "[--snapshot ID] [--law-module MOD] [--target DECL]... [--bind P=@SNAP/SUBJ]... [--on H] [--max-violations N | --all-violations] [--include-optional]",
            ),
            (
                "incremental",
                "--from-diff DIFF_HANDLE [--baseline VERIFY_HANDLE] [--snapshot ID] [--law-module MOD] [--target DECL]... [--bind P=@SNAP/SUBJ]... [--max-violations N | --all-violations] [--include-optional]",
            ),
            (
                "eval",
                "--eval VIEW [--snapshot ID] [--law-module MOD] [--bind P=@SNAP/SUBJ]... [--on H]",
            ),
            (
                "all-words",
                "--all-words [--snapshot ID | --on H] [--law-module MOD] [--target DECL]... [--entity TYPE] [--op OP]... [--param-val P=V]... [--dual-probe]",
            ),
            (
                "closed-scope",
                "--closed-scope --expose DECL... [--law-module MOD] [--change DECL] [--target DECL]... [--snapshot ID]",
            ),
        ],
        flags: &[
            FlagSpec::value_flag("--snapshot"),
            FlagSpec::value_flag("--law-module"),
            FlagSpec::aliases("--target", &["--target", "--targets"]).repeatable(),
            FlagSpec::value_flag("--eval"),
            FlagSpec::repeatable_value_flag("--bind"),
            FlagSpec::value_flag("--on"),
            FlagSpec::value_flag("--from-diff"),
            FlagSpec::value_flag("--baseline"),
            FlagSpec::bool_flag("--all-words"),
            FlagSpec::value_flag("--entity"),
            FlagSpec::repeatable_value_flag("--op"),
            FlagSpec::repeatable_value_flag("--param-val"),
            FlagSpec::bool_flag("--dual-probe"),
            FlagSpec::bool_flag("--closed-scope"),
            FlagSpec::repeatable_value_flag("--expose"),
            FlagSpec::value_flag("--change"),
            FlagSpec::value_flag("--max-violations"),
            FlagSpec::bool_flag("--all-violations"),
            FlagSpec::bool_flag("--include-optional"),
        ],
        accepts_positionals: false,
    },
    CommandSpec {
        name: "solve",
        usage: "archsig solve (--change DECL | --from HANDLE) [--on HANDLE] [--snapshot ID] [--law-module MOD] [--each-violating] [--diagnose] [--optimize ...] [--future-req DECL] [--allow-scope SLOTS | --freeze SLOTS] [--why-not SUBJ.FIELD=VAL] [--rational-relax]",
        modes: &[
            (
                "default",
                "--change DECL [--on HANDLE] [--snapshot ID] [--law-module MOD] [--target DECL]... [--bind P=@SNAP/SUBJ]... [--each-violating] [--diagnose] [--rational-relax] [--max-candidates N]",
            ),
            (
                "optimize",
                "--change DECL --optimize scope|cost [--on HANDLE] [--snapshot ID] [--law-module MOD] [--target DECL]... [--bind ...]",
            ),
            (
                "future-req",
                "--change DECL --future-req DECL [--on HANDLE] [--req-dir P=V]... [--compare-law MOD]... [--snapshot ID] [--law-module MOD] [--target DECL]...",
            ),
            (
                "reuse",
                "--from HANDLE [--allow-scope SLOTS | --freeze SLOTS | --change DECL] [--req-dir P=V]... [--snapshot ID] [--law-module MOD]",
            ),
            (
                "why-not",
                "--change DECL --why-not SUBJ.FIELD=VAL [--why-not ...] [--on HANDLE] [--snapshot ID] [--law-module MOD] [--target DECL]... [--bind ...]",
            ),
        ],
        flags: &[
            FlagSpec::value_flag("--change"),
            FlagSpec::value_flag("--from"),
            FlagSpec::value_flag("--on"),
            FlagSpec::value_flag("--allow-scope"),
            FlagSpec::repeatable_value_flag("--freeze"),
            FlagSpec::value_flag("--snapshot"),
            FlagSpec::value_flag("--law-module"),
            FlagSpec::aliases("--target", &["--target", "--targets"]).repeatable(),
            FlagSpec::repeatable_value_flag("--bind"),
            FlagSpec::bool_flag("--each-violating"),
            FlagSpec::bool_flag("--diagnose"),
            FlagSpec::repeatable_value_flag("--optimize"),
            FlagSpec::repeatable_value_flag("--future-req"),
            FlagSpec::repeatable_value_flag("--req-dir"),
            FlagSpec::repeatable_value_flag("--compare-law"),
            FlagSpec::bool_flag("--rational-relax"),
            FlagSpec::value_flag("--max-candidates"),
            FlagSpec::repeatable_value_flag("--why-not"),
        ],
        accepts_positionals: false,
    },
    CommandSpec {
        name: "compose",
        usage: "archsig compose (--assemble | --merge ... | --visibility | --internal-replace | --migrate DECL | --compare-reading)",
        modes: &[
            (
                "assemble",
                "--assemble --snapshots S1,S2... (--correspondence DECL... | --join L==R...)",
            ),
            (
                "merge",
                "--merge (H1 H2... [--correspondence DECL]... | --expose E1,E2,E3... [--correspondence DECL]... | --correspondence DECL...) [--change DECL] [--law-module MOD] [--snapshot ID]",
            ),
            (
                "visibility",
                "--visibility --expose DECL... --change DECL [--snapshot ID]",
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
        flags: &[
            FlagSpec::bool_flag("--assemble"),
            FlagSpec {
                key: "--merge",
                names: &[],
                arity: FlagArity::GreedyNonFlagCsv,
                repeatable: false,
            },
            FlagSpec::bool_flag("--visibility"),
            FlagSpec::bool_flag("--internal-replace"),
            FlagSpec::value_flag("--migrate"),
            FlagSpec::bool_flag("--compare-reading"),
            FlagSpec::repeatable_value_flag("--correspondence"),
            FlagSpec::aliases("--snapshot", &["--snapshot", "--snapshots"]).repeatable(),
            FlagSpec::repeatable_value_flag("--join"),
            FlagSpec::repeatable_value_flag("--expose"),
            FlagSpec::value_flag("--change"),
            FlagSpec::value_flag("--law-module"),
            FlagSpec::value_flag("--before-law"),
            FlagSpec::value_flag("--after-law"),
            FlagSpec::value_flag("--max-steps"),
            FlagSpec::value_flag("--from-phase"),
            FlagSpec::value_flag("--to-phase"),
            FlagSpec::bool_flag("--require-full-domain"),
            FlagSpec::value_flag("--coarse"),
            FlagSpec::value_flag("--fine"),
            FlagSpec::value_flag("--coeff-target"),
        ],
        accepts_positionals: false,
    },
    CommandSpec {
        name: "triage",
        usage: "archsig triage ([--snapshot ID] | --compare SNAP1 SNAP2... | --aliases ...) [--law-module MOD] [--target DECL]...",
        modes: &[
            (
                "multisource",
                "[--snapshot ID] [--law-module MOD] [--target DECL]...",
            ),
            (
                "compare",
                "--compare SNAP1 SNAP2 [SNAP3...] [--law-module MOD] [--target DECL]...",
            ),
            (
                "aliases",
                "--aliases [--correspondence DECL] [--expose DECL]... [--context-closed] [--snapshot ID] [--law-module MOD] [--target DECL]...",
            ),
        ],
        flags: &[
            FlagSpec::value_flag("--snapshot"),
            FlagSpec::value_flag("--law-module"),
            FlagSpec::aliases("--target", &["--target", "--targets"]).repeatable(),
            FlagSpec::bool_flag("--aliases"),
            FlagSpec::value_flag("--correspondence"),
            FlagSpec::repeatable_value_flag("--expose"),
            FlagSpec::bool_flag("--context-closed"),
            FlagSpec::bool_flag("--compare"),
        ],
        accepts_positionals: true,
    },
    CommandSpec {
        name: "plan-obs",
        usage: "archsig plan-obs [--from H | --interpretation ID | --from-trace ID | --check-fibers | --test-cases | --coverage | --op-graph] ...",
        modes: &[
            (
                "needed",
                "[--snapshot ID] [--target DECL]... [--change DECL]",
            ),
            (
                "from-handle",
                "--from HANDLE [--observe K=V]... [--goal detect|decide|repair|identify] [--adaptive] [--max-strata N] [--expose DECL]... [--snapshot ID] [--target DECL]... [--change DECL]",
            ),
            (
                "interpretation",
                "--interpretation ID [--change DECL] [--target DECL]... [--expose DECL]... [--goal detect|decide|repair|identify] [--observe K=V]... [--adaptive] [--max-strata N] [--snapshot ID]",
            ),
            (
                "from-trace",
                "--from-trace ID [--max-state-dim N|E=N]... [--predict \"OP1->OP2\"]... [--compare ID [--expose DECL]...] [--check-minimality]",
            ),
            (
                "check-fibers",
                "--check-fibers --expose DECL... --target DECL... [--goal detect|decide|repair|identify] [--change DECL] [--snapshot ID]",
            ),
            (
                "test-cases",
                "--test-cases [--snapshot ID] [--target DECL]... [--law-module MOD] [--from-diff HANDLE | --from-tla HANDLE | --on HANDLE]",
            ),
            (
                "coverage",
                "--coverage [--snapshot ID] [--interpretation ID] [--expose DECL]... [--target DECL]... [--change DECL] [--goal detect|decide|repair|identify] [--law-module MOD]",
            ),
            (
                "op-graph",
                "--op-graph [--snapshot ID] [--expose DECL]... [--law-module MOD]",
            ),
        ],
        flags: &[
            FlagSpec::value_flag("--from"),
            FlagSpec::value_flag("--on"),
            FlagSpec::value_flag("--snapshot"),
            FlagSpec::aliases("--target", &["--target", "--targets"]).repeatable(),
            FlagSpec::value_flag("--interpretation"),
            FlagSpec::value_flag("--change"),
            FlagSpec::bool_flag("--adaptive"),
            FlagSpec::value_flag("--from-trace"),
            FlagSpec::repeatable_value_flag("--max-state-dim"),
            FlagSpec::value_flag("--compare"),
            FlagSpec::bool_flag("--check-minimality"),
            FlagSpec::bool_flag("--check-fibers"),
            FlagSpec::repeatable_value_flag("--expose"),
            FlagSpec::value_flag("--goal"),
            FlagSpec::repeatable_value_flag("--observe"),
            FlagSpec::value_flag("--max-strata"),
            FlagSpec::repeatable_value_flag("--predict"),
            FlagSpec::bool_flag("--test-cases"),
            FlagSpec::bool_flag("--coverage"),
            FlagSpec::bool_flag("--op-graph"),
            FlagSpec::value_flag("--from-diff"),
            FlagSpec::value_flag("--from-tla"),
            FlagSpec::value_flag("--law-module"),
        ],
        accepts_positionals: false,
    },
    CommandSpec {
        name: "diff",
        usage: "archsig diff (--impact [--changed PATH|-] [--changed-diff PATH|-] | <SNAP1> [<SNAP2> | --on H]) [--target DECL]...",
        modes: &[
            (
                "impact",
                "--impact [--changed PATH|-]... [--changed-diff PATH|-]... [--target DECL]...",
            ),
            (
                "snapshots",
                "<SNAP1> <SNAP2> [--target DECL]... [--snf-reuse]",
            ),
            (
                "on-handle",
                "<SNAP1> --on HANDLE [--target DECL]... [--snf-reuse]",
            ),
        ],
        flags: &[
            FlagSpec::bool_flag("--impact"),
            FlagSpec::repeatable_value_flag("--changed"),
            FlagSpec::repeatable_value_flag("--changed-diff"),
            FlagSpec::value_flag("--on"),
            FlagSpec::aliases("--target", &["--target", "--targets"]).repeatable(),
            FlagSpec::bool_flag("--snf-reuse"),
        ],
        accepts_positionals: true,
    },
    CommandSpec {
        name: "show",
        usage: "archsig show <HANDLE>[#<IDX>] [--evidence] [--candidate IDX]",
        modes: &[("default", "<HANDLE>[#<IDX>] [--evidence] [--candidate IDX]")],
        flags: &[
            FlagSpec::bool_flag("--evidence"),
            FlagSpec::value_flag("--candidate"),
        ],
        accepts_positionals: true,
    },
    CommandSpec {
        name: "explain",
        usage: "archsig explain <HANDLE>[#<IDX>] [--candidate IDX]",
        modes: &[("default", "<HANDLE>[#<IDX>] [--candidate IDX]")],
        flags: &[FlagSpec::value_flag("--candidate")],
        accepts_positionals: true,
    },
    CommandSpec {
        name: "tla",
        usage: "archsig tla (export --law-module MOD --out DIR ... | ingest --mapping PATH --tlc-log PATH --map PATH ...)",
        modes: &[
            (
                "export",
                "tla export --law-module MOD --out DIR [--snapshot ID] [--subject ID]... [--on H] [--from-mapping PATH] [--module NAME] [--bound K=MIN..MAX]... [--param K=MIN..MAX]... [--op OP]... [--state-constraint VIEW]... [--eventually VIEW]... [--fairness weak|strong|none] [--check-deadlock true|false | --no-check-deadlock]",
            ),
            (
                "ingest",
                "tla ingest --mapping PATH --tlc-log PATH --map PATH [--snapshot ID] [--record-entity ENT] [--record-subject SUBJ]",
            ),
        ],
        flags: &[],
        accepts_positionals: true,
    },
    CommandSpec {
        name: "tla export",
        usage: "archsig tla export --law-module MOD --out DIR [--snapshot ID] [--subject ID]... [--on H] [--from-mapping PATH] [--module NAME] [--bound K=MIN..MAX]... [--param K=MIN..MAX]... [--op OP]... [--state-constraint VIEW]... [--eventually VIEW]... [--fairness weak|strong|none] [--check-deadlock true|false | --no-check-deadlock]",
        modes: &[(
            "export",
            "--law-module MOD --out DIR [--snapshot ID] [--subject ID]... [--on H] [--from-mapping PATH] [--module NAME] [--bound K=MIN..MAX]... [--param K=MIN..MAX]... [--op OP]... [--state-constraint VIEW]... [--eventually VIEW]... [--fairness weak|strong|none] [--check-deadlock true|false | --no-check-deadlock]",
        )],
        flags: &[
            FlagSpec::value_flag("--law-module"),
            FlagSpec::value_flag("--snapshot"),
            FlagSpec::repeatable_value_flag("--subject"),
            FlagSpec::value_flag("--on"),
            FlagSpec::value_flag("--from-mapping"),
            FlagSpec::value_flag("--module"),
            FlagSpec::repeatable_value_flag("--bound"),
            FlagSpec::repeatable_value_flag("--param"),
            FlagSpec::repeatable_value_flag("--op"),
            FlagSpec::repeatable_value_flag("--state-constraint"),
            FlagSpec::repeatable_value_flag("--eventually"),
            FlagSpec::value_flag("--fairness"),
            FlagSpec {
                key: "--check-deadlock",
                names: &[],
                arity: FlagArity::OptionalBool,
                repeatable: false,
            },
            FlagSpec::bool_flag("--no-check-deadlock"),
        ],
        accepts_positionals: false,
    },
    CommandSpec {
        name: "tla ingest",
        usage: "archsig tla ingest --mapping PATH --tlc-log PATH --map PATH [--snapshot ID] [--record-entity ENT] [--record-subject SUBJ]",
        modes: &[(
            "ingest",
            "--mapping PATH --tlc-log PATH --map PATH [--snapshot ID] [--record-entity ENT] [--record-subject SUBJ]",
        )],
        flags: &[
            FlagSpec::value_flag("--mapping"),
            FlagSpec::value_flag("--tlc-log"),
            FlagSpec::value_flag("--snapshot"),
            FlagSpec::value_flag("--record-entity"),
            FlagSpec::value_flag("--record-subject"),
        ],
        accepts_positionals: false,
    },
    CommandSpec {
        name: "version",
        usage: "archsig version",
        modes: &[("default", "no command-specific options")],
        flags: &[],
        accepts_positionals: false,
    },
    CommandSpec {
        name: "help",
        usage: "archsig help [COMMAND]",
        modes: &[("default", "[COMMAND | tla export | tla ingest]")],
        flags: &[],
        accepts_positionals: true,
    },
];

pub(crate) fn find_command_spec(name: &str) -> Option<&'static CommandSpec> {
    COMMAND_SPECS.iter().find(|c| c.name == name)
}

pub(crate) fn global_flags_help_string() -> String {
    GLOBAL_FLAGS
        .iter()
        .map(|f| f.help_label)
        .collect::<Vec<_>>()
        .join(" ")
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;

    #[test]
    fn cli_specs_have_16_top_level_commands_and_unique_flags() {
        let top_level_count = COMMAND_SPECS
            .iter()
            .filter(|c| !c.name.contains(' '))
            .count();
        assert_eq!(top_level_count, 16);

        let mut global_names = BTreeSet::new();
        for gf in GLOBAL_FLAGS {
            for &name in gf.names {
                assert!(
                    global_names.insert(name),
                    "duplicate global flag name `{name}`"
                );
            }
        }

        let mut cmd_names = BTreeSet::new();
        for spec in COMMAND_SPECS {
            assert!(
                cmd_names.insert(spec.name),
                "duplicate command spec `{}`",
                spec.name
            );
            assert!(!spec.usage.is_empty());
            assert!(!spec.modes.is_empty());

            let mut local_names = BTreeSet::new();
            for fs in spec.flags {
                let spellings: &[&str] = if fs.names.is_empty() {
                    std::slice::from_ref(&fs.key)
                } else {
                    fs.names
                };
                for &sp in spellings {
                    assert!(
                        local_names.insert(sp),
                        "duplicate flag `{sp}` in `{}`",
                        spec.name
                    );
                    assert!(
                        !global_names.contains(sp),
                        "command `{}` flag `{sp}` collides with global flags",
                        spec.name
                    );
                }
            }
        }
    }
}
