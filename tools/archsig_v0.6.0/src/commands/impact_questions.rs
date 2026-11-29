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
    pub raw: String,
    pub head: Option<String>,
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
                raw: ask.clone(),
                head: Some(sum.task_name),
                snapshot: sum.snapshot,
                bound_subjects: sum.bound_subjects,
                deps: sum.dependencies,
            });
        } else if let Some((id, target)) = parse_needed_shigure_target(ask) {
            out.push(ParsedImpactQuestion {
                id,
                kind_label: "needed",
                raw: ask.clone(),
                head: None,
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
                raw: ask.clone(),
                head: parsed.head,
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
    head: Option<String>,
    bound_subjects: Vec<(String, String)>,
    deps: Vec<String>,
}

fn parse_observed_ask_refs(ask: &str) -> ParsedObservedAsk {
    let (id_part, rhs) = ask.split_once('=').unwrap_or(("", ask));
    let id = id_part.trim().to_owned();
    let mut head = None;
    if let (Some(open), Some(close)) = (rhs.find('('), rhs.rfind(')'))
        && open < close
    {
        let args = &rhs[open + 1..close];
        let first = args.split(',').next().unwrap_or("").trim();
        if !first.is_empty() && !first.starts_with('@') && !first.starts_with('$') {
            head = Some(first.to_owned());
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
        head,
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
            if !head_resolved_to_decl {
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
            if let Some(head) = &q.head {
                let (is_aff, r_opt) = resolve_decl_match(
                    checked,
                    head,
                    has_stale,
                    affected_decls,
                    affected_readings,
                    decl_coords,
                );
                if is_aff {
                    reasons.insert(
                        r_opt.unwrap_or_else(|| {
                            format!("declaration `{head}` intersects Cone(Delta)")
                        }),
                    );
                }
            } else if has_stale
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
