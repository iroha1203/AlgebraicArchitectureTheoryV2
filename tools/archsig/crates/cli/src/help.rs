//! `help` サブコマンド実装（`spec` からコマンド・モード・共通フラグ一覧を描画する純粋レンダラ）。

use crate::args::{GlobalOpts, HelpOpts};
use crate::cmd_maint::{CmdResult, noncompute_envelope};
use crate::spec::{COMMAND_SPECS, CommandSpec, find_command_spec, global_flags_help_string};
use archsig_ir::{Finding, FindingKind, IrError, Severity, Verdict, WireJson};

fn modes_wire_json(modes: &[(&str, &str)]) -> WireJson {
    WireJson::Arr(
        modes
            .iter()
            .map(|(m, o)| {
                WireJson::obj([
                    ("mode", WireJson::Str((*m).to_owned())),
                    ("options", WireJson::Str((*o).to_owned())),
                ])
            })
            .collect(),
    )
}

pub(crate) fn run_help(opts: &HelpOpts, _global: &GlobalOpts, _stderr: &mut String) -> CmdResult {
    let selected: Option<&CommandSpec> = match opts.topic.as_deref() {
        Some(t) => Some(find_command_spec(t).ok_or_else(|| {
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
        None => concat!(
            "ArchSig v",
            env!("CARGO_PKG_VERSION"),
            " unified AI-native architecture CLI (16 commands)"
        )
        .to_owned(),
    };
    let list_json: Vec<WireJson> = match selected {
        Some(c) => vec![WireJson::obj([
            ("command", WireJson::Str(c.name.to_owned())),
            ("usage", WireJson::Str(c.usage.to_owned())),
            ("modes", modes_wire_json(c.modes)),
        ])],
        None => COMMAND_SPECS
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
        ("global_flags", WireJson::Str(global_flags_help_string())),
    ];
    if let Some(c) = selected {
        detail_pairs.push(("modes", modes_wire_json(c.modes)));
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
