//! SHIGURE CLI `--ask` 構文の分類と解析。

use super::deliver::usage_issue;
use super::{AskPartition, DepRef, ParsedShigureRequest, ShigureCliQuery};
use crate::run::{Outcome, Signals, output};
use archsig_common::control::{Checkpoint, Control};
use archsig_input::result::Status;
use archsig_shigure::convert::SubjectTarget;
use archsig_shigure::solver::ShigureQueryKind;
use std::collections::{BTreeMap, BTreeSet};

const SHIGURE_QUERY_PREFIXES: [&str; 25] = [
    "shigure_preservation",
    "shigure_solve",
    "shigure_interaction",
    "shigure_diagram",
    "shigure_path",
    "shigure_transfer",
    "shigure_robustness",
    "shigure_chevalley",
    "shigure_observations",
    "shigure_lift",
    "shigure_artin",
    "shigure_diagnostics",
    "shigure_atlas",
    "shigure_occurrence",
    "shigure_partial",
    "shigure_revision",
    "shigure_multisource",
    "shigure_repair_obs",
    "shigure_migration_plan",
    "shigure_visibility",
    "shigure_safe_scheme",
    "shigure_multi_lift",
    "shigure_open_repair",
    "shigure_hankel_realization",
    "shigure_integer_obstruction",
];

/// `--ask` 文字列列に SHIGURE 問いが含まれるかを判定する。
pub(in crate::run) fn classify_asks(asks: &[String]) -> AskPartition {
    let mut shigure_count = 0usize;
    for ask in asks {
        if looks_like_shigure_ask(ask) {
            shigure_count += 1;
        }
    }
    if shigure_count == 0 {
        AskPartition::None
    } else if shigure_count == asks.len() {
        AskPartition::AllShigure
    } else {
        AskPartition::Mixed
    }
}

/// `asks` の SHIGURE 問い同士・`needed($shigure_id)` に `$id` 依存があるか判定する。
pub(in crate::run) fn has_shigure_dependencies(asks: &[String]) -> bool {
    let mut shigure_ids = BTreeSet::new();
    let mut has_deps = false;
    for ask in asks {
        if let Ok(parsed) = parse_single_ask(ask) {
            if !parsed.dependencies.is_empty() {
                has_deps = true;
            }
            shigure_ids.insert(parsed.id);
        }
    }
    if has_deps {
        return true;
    }
    asks.iter().any(|ask| {
        parse_needed_shigure_target(ask).is_some_and(|(_, target)| shigure_ids.contains(&target))
    })
}

#[derive(Clone, Debug)]
pub(crate) struct ShigureAskSummary {
    pub id: String,
    pub task_name: String,
    pub snapshot: Option<String>,
    pub bound_subjects: Vec<(String, String)>,
    pub dependencies: Vec<String>,
}

pub(crate) fn summarize_shigure_ask(ask: &str) -> Result<ShigureAskSummary, String> {
    let parsed = parse_single_ask(ask)?;
    Ok(ShigureAskSummary {
        id: parsed.id,
        task_name: parsed.task_name,
        snapshot: parsed.snapshot,
        bound_subjects: parsed
            .subject_bindings
            .into_values()
            .map(|t| (t.snapshot, t.subject))
            .collect(),
        dependencies: parsed.dependencies,
    })
}

/// `ID=needed($target)` 形式（空白許容）を `(id, target)` として解析する。
pub(crate) fn parse_needed_shigure_target(ask: &str) -> Option<(String, String)> {
    let eq_pos = ask.find('=')?;
    let id = ask[..eq_pos].trim();
    if !is_ident(id) {
        return None;
    }
    let rhs = ask[eq_pos + 1..].trim();
    let inner = rhs.strip_prefix("needed")?.trim();
    let inner = inner.strip_prefix('(')?.strip_suffix(')')?.trim();
    let target = inner.strip_prefix('$')?.trim();
    if is_ident(target) {
        Some((id.to_owned(), target.to_owned()))
    } else {
        None
    }
}

/// `asks` の中で `looks_like_shigure_ask` によって SHIGURE 問いと判定される先頭語を返す。
pub(crate) fn is_shigure_ask_str(ask: &str) -> bool {
    looks_like_shigure_ask(ask)
}

fn looks_like_shigure_ask(ask: &str) -> bool {
    let rhs = match (ask.find('='), ask.find('(')) {
        (Some(eq), Some(open)) if eq < open => ask[eq + 1..].trim_start(),
        (Some(eq), None) => ask[eq + 1..].trim_start(),
        _ => ask.trim_start(),
    };
    let head = rhs
        .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        .next()
        .unwrap_or("");
    if SHIGURE_QUERY_PREFIXES.contains(&head) {
        return true;
    }
    head.starts_with("shigure_")
        && !archsig_common::diagnostic::suggest_identifiers(
            head,
            SHIGURE_QUERY_PREFIXES.iter().copied(),
            1,
        )
        .is_empty()
}

pub(super) fn parse_shigure_requests(
    asks: &[String],
    signals: &mut dyn Signals,
    control: &Control,
) -> Result<Vec<ParsedShigureRequest>, Outcome> {
    let max_errors = archsig_common::diagnostic::DEFAULT_MAX_COLLECTED_ERRORS;
    let mut parsed = Vec::with_capacity(asks.len());
    let mut seen_ids = BTreeSet::new();
    let mut issues: Vec<archsig_common::canonical::Json> = Vec::new();
    for ask in asks {
        if let Err(signal) = control.checkpoint(Checkpoint::RequestSyntax) {
            return Err(output::notify(
                signals,
                Status::Interrupted,
                75,
                control.stop_reason(),
                vec![signal.issue()],
            ));
        }
        match parse_single_ask(ask) {
            Ok(req) => {
                if !seen_ids.insert(req.id.clone()) && issues.len() < max_errors {
                    issues.push(usage_issue(
                        Some(&req.id),
                        &format!("duplicate request id `{}`", req.id),
                    ));
                } else {
                    parsed.push(req);
                }
            }
            Err(msg) => {
                if issues.len() < max_errors {
                    let mut issue = usage_issue(None, &msg);
                    enrich_shigure_parse_issue(&mut issue, ask);
                    issues.push(issue);
                }
            }
        }
    }
    if !issues.is_empty() {
        return Err(output::notify(
            signals,
            Status::Invalid,
            64,
            control.stop_reason(),
            issues,
        ));
    }
    Ok(parsed)
}

fn enrich_shigure_parse_issue(issue: &mut archsig_common::canonical::Json, ask: &str) {
    let archsig_common::canonical::Json::Obj(fields) = issue else {
        return;
    };
    let Some(msg) = fields.get("message").and_then(|v| match v {
        archsig_common::canonical::Json::Str(s) => Some(s.clone()),
        _ => None,
    }) else {
        return;
    };
    if msg.starts_with("unknown SHIGURE query kind `")
        && let Some(rest) = msg.strip_prefix("unknown SHIGURE query kind `")
        && let Some(bad_kind) = rest.split('`').next()
    {
        let suggestions = archsig_common::diagnostic::suggest_identifiers(
            bad_kind,
            SHIGURE_QUERY_PREFIXES.iter().copied(),
            3,
        );
        if let Some(archsig_common::canonical::Json::Obj(details)) = fields.get_mut("details") {
            crate::run::diagnostics::attach_suggestions(details, suggestions);
        }
    } else if msg.contains("unknown argument `")
        && let Some(archsig_common::canonical::Json::Obj(details)) = fields.get_mut("details")
    {
        let _ = ask;
        details.insert(
            "hint".to_owned(),
            archsig_common::canonical::Json::str(
                "supported SHIGURE arguments: optional `snapshot=<SnapshotId>`, `bind.<Name>=@<Snapshot>/<Subject>`, `<Param>=$<Id>[.<Field>]`, `architecture=$<Id>`",
            ),
        );
    }
}

pub(in crate::run) fn parse_single_ask(ask: &str) -> Result<ParsedShigureRequest, String> {
    let Some(eq_pos) = ask.find('=') else {
        return Err(format!(
            "invalid SHIGURE request `{ask}`: expected `ID=shigure_<kind>(DeclName[, ...])`"
        ));
    };
    let id = ask[..eq_pos].trim();
    if !is_ident(id) {
        return Err(format!(
            "invalid request id `{id}` in `{ask}`: expected ASCII identifier"
        ));
    }
    let rhs = ask[eq_pos + 1..].trim();
    let Some(open_pos) = rhs.find('(') else {
        return Err(format!(
            "invalid SHIGURE request `{ask}`: expected `(` after query kind"
        ));
    };
    if !rhs.ends_with(')') {
        return Err(format!(
            "invalid SHIGURE request `{ask}`: expected closing `)`"
        ));
    }
    let kind_str = rhs[..open_pos].trim();
    let query = match kind_str {
        "shigure_preservation" => ShigureCliQuery::Task(ShigureQueryKind::SemanticPreservation),
        "shigure_solve" => ShigureCliQuery::Task(ShigureQueryKind::ConditionalSolutionSpace),
        "shigure_interaction" => ShigureCliQuery::Task(ShigureQueryKind::InteractionAnalysis),
        "shigure_diagram" => ShigureCliQuery::Diagram,
        "shigure_path" => ShigureCliQuery::Path,
        "shigure_transfer" => ShigureCliQuery::Transfer,
        "shigure_robustness" => ShigureCliQuery::Robustness,
        "shigure_chevalley" => ShigureCliQuery::Chevalley,
        "shigure_observations" => ShigureCliQuery::Observations,
        "shigure_lift" => ShigureCliQuery::Lift,
        "shigure_artin" => ShigureCliQuery::Artin,
        "shigure_diagnostics" => ShigureCliQuery::Diagnostics,
        "shigure_atlas" => ShigureCliQuery::Atlas,
        "shigure_occurrence" => ShigureCliQuery::Occurrence,
        "shigure_partial" => ShigureCliQuery::Partial,
        "shigure_revision" => ShigureCliQuery::Revision,
        "shigure_multisource" => ShigureCliQuery::Multisource,
        "shigure_repair_obs" => ShigureCliQuery::RepairObs,
        "shigure_migration_plan" => ShigureCliQuery::MigrationPlan,
        "shigure_visibility" => ShigureCliQuery::Visibility,
        "shigure_safe_scheme" => ShigureCliQuery::SafeScheme,
        "shigure_multi_lift" => ShigureCliQuery::MultiLift,
        "shigure_open_repair" => ShigureCliQuery::OpenRepair,
        "shigure_hankel_realization" => ShigureCliQuery::HankelRealization,
        "shigure_integer_obstruction" => ShigureCliQuery::IntegerObstruction,
        other => {
            return Err(format!(
                "unknown SHIGURE query kind `{other}` in `{ask}`; expected `shigure_preservation`, `shigure_solve`, `shigure_interaction`, `shigure_diagram`, `shigure_path`, `shigure_transfer`, `shigure_robustness`, `shigure_chevalley`, `shigure_observations`, `shigure_lift`, `shigure_artin`, `shigure_diagnostics`, `shigure_atlas`, `shigure_occurrence`, `shigure_partial`, `shigure_revision`, `shigure_multisource`, `shigure_repair_obs`, `shigure_migration_plan`, `shigure_visibility`, `shigure_safe_scheme`, `shigure_multi_lift`, `shigure_open_repair`, `shigure_hankel_realization`, or `shigure_integer_obstruction`"
            ));
        }
    };
    let inner = rhs[open_pos + 1..rhs.len() - 1].trim();
    if inner.is_empty() {
        return Err(format!(
            "missing SHIGURE declaration name in `{ask}`; expected `{kind_str}(DeclName[, ...])`"
        ));
    }
    let mut parts = inner.split(',');
    let head = parts.next().expect("non-empty split").trim();
    if !is_qname(head) {
        return Err(format!(
            "invalid SHIGURE declaration name `{head}` in `{ask}`: expected identifier or qualified `Reading.Decl` name"
        ));
    }
    let mut snapshot: Option<String> = None;
    let mut subject_bindings: BTreeMap<String, SubjectTarget> = BTreeMap::new();
    let mut scalar_dep_bindings: BTreeMap<String, DepRef> = BTreeMap::new();
    let mut bound_names: BTreeMap<String, String> = BTreeMap::new();
    let mut architecture_dep: Option<String> = None;
    let mut dependencies: Vec<String> = Vec::new();
    let mut seen_deps: BTreeSet<String> = BTreeSet::new();

    let push_dep = |dep_id: &str, deps: &mut Vec<String>, seen: &mut BTreeSet<String>| {
        if seen.insert(dep_id.to_owned()) {
            deps.push(dep_id.to_owned());
        }
    };

    for raw_arg in parts {
        let arg = raw_arg.trim();
        if arg.is_empty() {
            return Err(format!(
                "empty argument in SHIGURE request `{ask}` (trailing or duplicate comma)"
            ));
        }
        let Some(arg_eq) = arg.find('=') else {
            return Err(format!(
                "invalid argument `{arg}` in `{ask}`: expected `key=value`"
            ));
        };
        let key = arg[..arg_eq].trim();
        let val = arg[arg_eq + 1..].trim();
        if key == "snapshot" {
            if snapshot.is_some() {
                return Err(format!("duplicate argument `snapshot` in `{ask}`"));
            }
            if !is_snapshot_id(val) {
                return Err(format!(
                    "invalid snapshot id `{val}` in `{ask}`: expected non-empty ArchMap snapshot identifier"
                ));
            }
            snapshot = Some(val.to_owned());
        } else if key == "architecture" {
            if architecture_dep.is_some() {
                return Err(format!("duplicate argument `architecture` in `{ask}`"));
            }
            let dep_id = val.strip_prefix('$').ok_or_else(|| {
                format!("invalid architecture binding `{arg}` in `{ask}`: expected `architecture=$DepId`")
            })?;
            if !is_ident(dep_id) {
                return Err(format!(
                    "invalid architecture dependency id `{dep_id}` in `{ask}`"
                ));
            }
            architecture_dep = Some(dep_id.to_owned());
            push_dep(dep_id, &mut dependencies, &mut seen_deps);
        } else if let Some(target_at) = val.strip_prefix('@') {
            let bind_name = key.strip_prefix("bind.").unwrap_or(key);
            if !is_qname(bind_name) {
                return Err(format!("invalid subject binding key `{key}` in `{ask}`"));
            }
            let Some((snap, subj)) = target_at.split_once('/') else {
                return Err(format!(
                    "invalid subject target `{val}` in `{ask}`: expected `@Snapshot/Subject`"
                ));
            };
            if !is_snapshot_id(snap) || !is_subject_id(subj) {
                return Err(format!(
                    "invalid subject target `{val}` in `{ask}`: expected `@Snapshot/Subject`"
                ));
            }
            if let Some(prev_key) = bound_names.insert(bind_name.to_owned(), key.to_owned()) {
                return Err(format!(
                    "duplicate binding for parameter `{bind_name}` (`{prev_key}` and `{key}`) in `{ask}`"
                ));
            }
            subject_bindings.insert(
                bind_name.to_owned(),
                SubjectTarget {
                    snapshot: snap.to_owned(),
                    subject: subj.to_owned(),
                },
            );
        } else if let Some(dep_str) = val.strip_prefix('$') {
            let bind_name = key.strip_prefix("bind.").unwrap_or(key);
            if !is_qname(bind_name) {
                return Err(format!("invalid dependency binding key `{key}` in `{ask}`"));
            }
            let (dep_id, field) = match dep_str.split_once('.') {
                Some((id_part, fld_part)) => {
                    if !is_ident(id_part) || !is_qname(fld_part) {
                        return Err(format!(
                            "invalid dependency reference `{val}` in `{ask}`: expected `$Id` or `$Id.field`"
                        ));
                    }
                    (id_part.to_owned(), Some(fld_part.to_owned()))
                }
                None => {
                    if !is_ident(dep_str) {
                        return Err(format!(
                            "invalid dependency reference `{val}` in `{ask}`: expected `$Id` or `$Id.field`"
                        ));
                    }
                    (dep_str.to_owned(), None)
                }
            };
            if let Some(prev_key) = bound_names.insert(bind_name.to_owned(), key.to_owned()) {
                return Err(format!(
                    "duplicate binding for parameter `{bind_name}` (`{prev_key}` and `{key}`) in `{ask}`"
                ));
            }
            push_dep(&dep_id, &mut dependencies, &mut seen_deps);
            scalar_dep_bindings.insert(
                bind_name.to_owned(),
                DepRef {
                    request_id: dep_id,
                    field,
                },
            );
        } else {
            return Err(format!(
                "unknown argument `{key}` in SHIGURE request `{ask}`; expected `snapshot=SnapshotId`, `bind.<Name>=@Snapshot/Subject`, `<Param>=$Id[.field]`, or `architecture=$Id`"
            ));
        }
    }
    Ok(ParsedShigureRequest {
        id: id.to_owned(),
        text: ask.to_owned(),
        query,
        task_name: head.to_owned(),
        snapshot,
        subject_bindings,
        scalar_dep_bindings,
        architecture_dep,
        dependencies,
    })
}

pub(in crate::run) fn is_valid_ident(s: &str) -> bool {
    is_ident(s)
}

fn is_ident(s: &str) -> bool {
    let mut bytes = s.bytes();
    let Some(first) = bytes.next() else {
        return false;
    };
    first.is_ascii_alphabetic()
        && bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_')
        && !archsig_common::names::is_reserved(s)
}

fn is_qname(s: &str) -> bool {
    !s.is_empty() && s.split('.').all(is_ident)
}

fn is_snapshot_id(s: &str) -> bool {
    let mut bytes = s.bytes();
    let Some(first) = bytes.next() else {
        return false;
    };
    first.is_ascii_alphabetic()
        && bytes.all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.' | b'-'))
}

fn is_subject_id(s: &str) -> bool {
    !s.is_empty()
        && s.bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.' | b'-' | b':'))
}

#[cfg(test)]
mod tests {
    use super::parse_single_ask;

    #[test]
    fn parse_single_ask_rejects_duplicate_and_conflicting_parameter_bindings() {
        for bad in [
            "r=shigure_preservation(R.move,p=@s1/p1,p=@s1/p2)",
            "r=shigure_solve(R.move,bind.x=@s1/a,bind.x=@s1/b)",
            "r=shigure_preservation(R.move,p=@s1/p1,bind.p=@s1/p2)",
            "r=shigure_preservation(R.move,bind.p=@s1/p1,p=@s1/p2)",
            "r=shigure_solve(R.move,d=$q0.x,d=$q1.x)",
            "r=shigure_solve(R.move,d=$q0.x,bind.d=$q1.x)",
            "r=shigure_solve(R.move,d=@s1/a,d=$q0.x)",
            "r=shigure_solve(R.move,d=$q0.x,bind.d=@s1/a)",
        ] {
            let err = parse_single_ask(bad).expect_err(&format!("must reject duplicate: {bad}"));
            assert!(
                err.contains("duplicate binding for parameter"),
                "unexpected message for `{bad}`: {err}"
            );
        }

        let ok = parse_single_ask(
            "r=shigure_solve(R.move,snapshot=s1,bind.Account=@s1/acc1,eps=$q0,architecture=$arch)",
        )
        .expect("distinct bindings must succeed");
        assert!(ok.subject_bindings.contains_key("Account"));
        assert!(ok.scalar_dep_bindings.contains_key("eps"));
        assert_eq!(ok.architecture_dep.as_deref(), Some("arch"));
    }
}
