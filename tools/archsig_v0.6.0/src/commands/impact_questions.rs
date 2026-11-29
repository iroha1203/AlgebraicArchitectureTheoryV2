//! `archsig impact` 用の質問パーズと cone 判定補助。

use crate::run::shigure::parse::{
    is_shigure_ask_str, parse_needed_shigure_target, summarize_shigure_ask,
};
use crate::run::{Signals, output};
use archsig_common::canonical::Json;
use archsig_common::control::Control;
use archsig_computation::observed::request::check_request_syntax;
use archsig_input::input::CheckedInputs;
use archsig_input::result::{ResultIssue, Status};
use archsig_shigure::bridge::resolve_reading_change_decl;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug)]
pub(super) struct ParsedImpactQuestion {
    pub id: String,
    pub kind_label: &'static str,
    pub verb: Option<String>,
    pub raw: String,
    pub head: Option<String>,
    pub extra_decls: Vec<String>,
    pub snapshot: Option<String>,
    pub bound_subjects: Vec<(String, String)>,
    pub deps: Vec<String>,
}

pub(super) fn parse_impact_questions(
    asks: &[String],
    signals: &mut dyn Signals,
    control: &Control,
) -> Result<Vec<ParsedImpactQuestion>, crate::run::Outcome> {
    let mut out = Vec::with_capacity(asks.len());
    for ask in asks {
        if is_shigure_ask_str(ask) {
            let sum = summarize_shigure_ask(ask).map_err(|msg| {
                output::usage_without_result(
                    signals,
                    ResultIssue::Usage {
                        argument: "--ask".into(),
                        message: msg,
                    },
                )
            })?;
            out.push(ParsedImpactQuestion {
                id: sum.id,
                kind_label: "shigure",
                verb: None,
                raw: ask.clone(),
                head: Some(sum.task_name),
                extra_decls: vec![],
                snapshot: sum.snapshot,
                bound_subjects: sum.bound_subjects,
                deps: sum.dependencies,
            });
        } else if let Some((id, target)) = parse_needed_shigure_target(ask) {
            out.push(ParsedImpactQuestion {
                id,
                kind_label: "needed",
                verb: None,
                raw: ask.clone(),
                head: None,
                extra_decls: vec![],
                snapshot: None,
                bound_subjects: vec![],
                deps: vec![target],
            });
        } else {
            check_request_syntax(&[ask.as_str()], control).map_err(|err| match err {
                archsig_computation::observed::request::ResolveFailure::Invalid {
                    issues, ..
                } => output::notify(
                    signals,
                    Status::Invalid,
                    64,
                    control.stop_reason(),
                    issues.iter().map(|i| i.wire()).collect(),
                ),
                archsig_computation::observed::request::ResolveFailure::Interrupted { reason } => {
                    output::notify(
                        signals,
                        Status::Interrupted,
                        75,
                        control.stop_reason(),
                        vec![reason.issue()],
                    )
                }
                archsig_computation::observed::request::ResolveFailure::NotApplicable {
                    request,
                    kind,
                    ..
                } => output::usage_without_result(
                    signals,
                    ResultIssue::Usage {
                        argument: "--ask".into(),
                        message: format!("question `{request}` (`{kind}`) not applicable"),
                    },
                ),
            })?;
            let parsed = parse_observed_ask_refs(ask);
            out.push(ParsedImpactQuestion {
                id: parsed.id,
                kind_label: "observed",
                verb: parsed.verb,
                raw: ask.clone(),
                head: parsed.head,
                extra_decls: parsed.extra_decls,
                snapshot: None,
                bound_subjects: parsed.bound_subjects,
                deps: parsed.deps,
            });
        }
    }
    Ok(out)
}

struct ParsedObservedAsk {
    id: String,
    verb: Option<String>,
    head: Option<String>,
    extra_decls: Vec<String>,
    bound_subjects: Vec<(String, String)>,
    deps: Vec<String>,
}

fn split_top_level_args(args: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut start = 0usize;
    let mut depth = 0usize;
    let mut in_quotes = false;
    let mut escaped = false;
    for (idx, ch) in args.char_indices() {
        if in_quotes {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_quotes = false;
            }
            continue;
        }
        match ch {
            '"' => in_quotes = true,
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                parts.push(args[start..idx].trim());
                start = idx + 1;
            }
            _ => {}
        }
    }
    let tail = args[start..].trim();
    if !tail.is_empty() {
        parts.push(tail);
    }
    parts
}

fn split_top_level_kv(item: &str) -> Option<(&str, &str)> {
    let mut depth = 0usize;
    let mut in_quotes = false;
    let mut escaped = false;
    for (idx, ch) in item.char_indices() {
        if in_quotes {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_quotes = false;
            }
            continue;
        }
        match ch {
            '"' => in_quotes = true,
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth = depth.saturating_sub(1),
            '=' if depth == 0 => return Some((item[..idx].trim(), item[idx + 1..].trim())),
            _ => {}
        }
    }
    None
}

fn is_decl_token(tok: &str) -> bool {
    let bytes = tok.as_bytes();
    !bytes.is_empty()
        && (bytes[0].is_ascii_alphabetic() || bytes[0] == b'_')
        && !bytes
            .iter()
            .any(|&b| !(b.is_ascii_alphanumeric() || b == b'_' || b == b'.'))
        && !tok.starts_with('.')
        && !tok.ends_with('.')
        && !tok.contains("..")
}

fn is_decl_keyword(key: &str) -> bool {
    matches!(
        key,
        "using"
            | "law"
            | "laws"
            | "along"
            | "reading"
            | "to_reading"
            | "from_reading"
            | "inputs"
            | "internal"
            | "relation"
            | "change"
            | "view"
            | "local"
            | "target"
            | "source"
            | "with"
            | "via"
            | "correspondence"
            | "arrow"
            | "entity"
            | "by"
            | "through"
    )
}

fn extract_decl_tokens(val: &str, key: &str, out: &mut Vec<String>) {
    let inner = val
        .strip_prefix('[')
        .and_then(|s| s.strip_suffix(']'))
        .or_else(|| val.strip_prefix('{').and_then(|s| s.strip_suffix('}')))
        .unwrap_or(val)
        .trim();
    for piece in split_top_level_args(inner) {
        let tok = piece.trim();
        if !is_decl_token(tok) {
            continue;
        }
        let non_decl_kw = matches!(
            key,
            "mode"
                | "order"
                | "limit"
                | "degree"
                | "index"
                | "candidate"
                | "policy"
                | "strategy"
                | "snapshot"
                | "on"
                | "at"
        );
        if is_decl_keyword(key) || (tok.contains('.') && !non_decl_kw) {
            out.push(tok.to_owned());
        }
    }
}

fn parse_observed_ask_refs(ask: &str) -> ParsedObservedAsk {
    let (id_part, rhs) = ask.split_once('=').unwrap_or(("", ask));
    let id = id_part.trim().to_owned();
    let mut verb = None;
    let mut head = None;
    let mut extra_decls = Vec::new();
    if let (Some(open), Some(close)) = (rhs.find('('), rhs.rfind(')'))
        && open < close
    {
        let verb_raw = rhs[..open].trim();
        if !verb_raw.is_empty() {
            verb = Some(verb_raw.to_owned());
        }
        let args = &rhs[open + 1..close];
        for arg in split_top_level_args(args) {
            if let Some((key, val)) = split_top_level_kv(arg) {
                extract_decl_tokens(val, key, &mut extra_decls);
            } else if is_decl_token(arg) {
                if head.is_none() {
                    head = Some(arg.to_owned());
                } else {
                    extra_decls.push(arg.to_owned());
                }
            }
        }
    }
    let mut subjects = Vec::new();
    let mut deps = Vec::new();
    let bytes = rhs.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'@' {
            let mut j = i + 1;
            while j < bytes.len()
                && (bytes[j].is_ascii_alphanumeric()
                    || matches!(bytes[j], b'_' | b'-' | b'/' | b'.'))
            {
                j += 1;
            }
            let tok = &rhs[i + 1..j];
            if let Some((snap, subj)) = tok.split_once('/') {
                subjects.push((snap.to_owned(), subj.to_owned()));
            }
            i = j;
        } else if bytes[i] == b'$' {
            let mut j = i + 1;
            while j < bytes.len() && (bytes[j].is_ascii_alphanumeric() || bytes[j] == b'_') {
                j += 1;
            }
            if j > i + 1 {
                deps.push(rhs[i + 1..j].to_owned());
            }
            i = j;
        } else {
            i += 1;
        }
    }
    ParsedObservedAsk {
        id,
        verb,
        head,
        extra_decls,
        bound_subjects: subjects,
        deps,
    }
}

fn resolve_decl_match(
    checked: &CheckedInputs,
    head: &str,
    has_stale: bool,
    affected_decls: &BTreeSet<String>,
    affected_readings: &BTreeSet<String>,
    decl_coords: &BTreeMap<String, BTreeSet<String>>,
) -> (bool, Option<String>) {
    let law = checked.law();
    if affected_decls.contains(head) || affected_readings.contains(head) {
        return (
            true,
            Some(format!("references affected declaration `{head}`")),
        );
    }
    let suffix = format!(".{head}");
    for ad in affected_decls {
        if ad.ends_with(&suffix) {
            return (
                true,
                Some(format!("short name `{head}` matches affected `{ad}`")),
            );
        }
    }
    if let Ok(full_change) = resolve_reading_change_decl(checked, head) {
        if affected_decls.contains(&full_change) {
            return (
                true,
                Some(format!(
                    "reading bridge `{full_change}` touches invalidation cone"
                )),
            );
        }
        if let Some((reading, _)) = full_change.rsplit_once('.')
            && affected_readings.contains(reading)
        {
            return (
                true,
                Some(format!("reading `{reading}` touches invalidation cone")),
            );
        }
        return (false, None);
    }
    let known = decl_coords.contains_key(head)
        || decl_coords.keys().any(|k| k.ends_with(&suffix))
        || law.declarations().contains_key(head)
        || law
            .declarations()
            .keys()
            .any(|k| k.ends_with(&suffix) || k.starts_with(&format!("{head}.")))
        || law.shigure().tasks.contains_key(head)
        || law.shigure().tasks.keys().any(|k| k.ends_with(&suffix));
    if !known && has_stale {
        return (
            true,
            Some(format!(
                "declaration scope `{head}` could not be bounded outside cone (fail-closed)"
            )),
        );
    }
    (false, None)
}

pub(super) fn classify_questions(
    questions: &[ParsedImpactQuestion],
    checked: &CheckedInputs,
    delta_coords: &BTreeSet<String>,
    cone_coords: &BTreeSet<String>,
    affected_decls: &BTreeSet<String>,
    affected_readings: &BTreeSet<String>,
    decl_coords: &BTreeMap<String, BTreeSet<String>>,
) -> (Vec<Json>, Vec<Json>) {
    let has_stale = !delta_coords.is_empty();
    let mut affected_ids: BTreeSet<String> = BTreeSet::new();
    let mut reasons_by_id: BTreeMap<String, Vec<String>> = BTreeMap::new();

    for _ in 0..=questions.len() {
        let mut changed = false;
        for q in questions {
            let mut reasons = BTreeSet::new();
            let head_resolved_to_decl = q.head.as_deref().is_some_and(|head| {
                decl_coords.contains_key(head)
                    || decl_coords.keys().any(|k| k.ends_with(&format!(".{head}")))
            });
            let can_narrow_by_head = q.kind_label == "observed"
                && matches!(q.verb.as_deref(), Some("evaluate" | "check"))
                && q.extra_decls.is_empty()
                && head_resolved_to_decl;
            if !can_narrow_by_head {
                for (snap, subj) in &q.bound_subjects {
                    let prefix = format!("{snap}:{subj}:");
                    if cone_coords.iter().any(|c| c.starts_with(&prefix)) {
                        reasons.insert(format!(
                            "bound subject @{snap}/{subj} intersects Cone(Delta)"
                        ));
                    }
                }
            }
            if let Some(snap) = &q.snapshot
                && q.bound_subjects.is_empty()
            {
                let prefix = format!("{snap}:");
                if cone_coords.iter().any(|c| c.starts_with(&prefix)) {
                    reasons.insert(format!("snapshot `{snap}` intersects Cone(Delta)"));
                }
            }
            for decl_ref in q.head.iter().chain(q.extra_decls.iter()) {
                let (is_aff, r_opt) = resolve_decl_match(
                    checked,
                    decl_ref,
                    has_stale,
                    affected_decls,
                    affected_readings,
                    decl_coords,
                );
                if is_aff {
                    reasons.insert(r_opt.unwrap_or_else(|| {
                        format!("declaration `{decl_ref}` intersects Cone(Delta)")
                    }));
                }
            }
            if q.head.is_none()
                && q.extra_decls.is_empty()
                && has_stale
                && q.kind_label != "needed"
                && q.deps.is_empty()
                && q.bound_subjects.is_empty()
            {
                reasons.insert(
                    "question scope could not be bounded disjoint from Cone(Delta)".to_owned(),
                );
            }
            for dep in &q.deps {
                if affected_ids.contains(dep) {
                    reasons.insert(format!("depends on affected request `${dep}`"));
                }
            }
            if !reasons.is_empty() && affected_ids.insert(q.id.clone()) {
                changed = true;
            }
            if !reasons.is_empty() {
                reasons_by_id
                    .entry(q.id.clone())
                    .or_default()
                    .extend(reasons);
            }
        }
        if !changed {
            break;
        }
    }

    let mut affected = Vec::new();
    let mut unaffected = Vec::new();
    for q in questions {
        let is_aff = affected_ids.contains(&q.id);
        let reasons: Vec<String> = if is_aff {
            reasons_by_id
                .get(&q.id)
                .map(|v| {
                    v.iter()
                        .cloned()
                        .collect::<BTreeSet<_>>()
                        .into_iter()
                        .collect()
                })
                .unwrap_or_default()
        } else {
            vec!["disjoint from invalidation cone Cone(Delta)".to_owned()]
        };
        let obj = Json::obj([
            ("id", Json::str(&q.id)),
            ("kind", Json::str(q.kind_label)),
            ("request", Json::str(&q.raw)),
            ("affected", Json::Bool(is_aff)),
            (
                "reasons",
                Json::Arr(reasons.into_iter().map(Json::str).collect()),
            ),
        ]);
        if is_aff {
            affected.push(obj);
        } else {
            unaffected.push(obj);
        }
    }
    (affected, unaffected)
}
