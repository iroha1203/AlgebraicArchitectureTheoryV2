//! TLC2 実行ログの厳格な fail-closed パーサ（`archsig_tla_bridge.md §3`）。

use crate::ident::TLA_STDLIB_MODULES;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TlcOutcomeKind {
    BoundedPass,
    ExactFinitePass,
    InvariantViolated(String),
    LivenessViolated(Option<String>),
    BoundExceeded,
    Deadlock,
}

impl TlcOutcomeKind {
    pub fn verdict_str(&self) -> &'static str {
        match self {
            TlcOutcomeKind::BoundedPass => "bounded_pass",
            TlcOutcomeKind::ExactFinitePass => "exact_finite_pass",
            TlcOutcomeKind::InvariantViolated(_) => "counterexample_found",
            TlcOutcomeKind::LivenessViolated(_) => "liveness_violated",
            TlcOutcomeKind::BoundExceeded => "bound_exceeded",
            TlcOutcomeKind::Deadlock => "deadlock_found",
        }
    }

    pub fn has_trace_state(&self) -> bool {
        matches!(
            self,
            TlcOutcomeKind::InvariantViolated(_)
                | TlcOutcomeKind::LivenessViolated(_)
                | TlcOutcomeKind::BoundExceeded
                | TlcOutcomeKind::Deadlock
        )
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TlcTraceStep {
    pub step: u64,
    pub action: String,
    pub vars: BTreeMap<String, String>,
}

#[derive(Debug)]
pub struct ParsedTlcLog {
    pub outcome: TlcOutcomeKind,
    pub violated_invariant: Option<String>,
    pub violated_property: Option<String>,
    pub deadlock: bool,
    pub type_ok_violated: bool,
    pub liveness_violated: bool,
    pub lasso_loop_start: Option<u64>,
    pub lasso_back_action: Option<String>,
    pub lasso_stuttering: bool,
    pub states_generated: u64,
    pub distinct_states: u64,
    pub depth: u64,
    pub counterexample_length: u64,
    pub final_state: BTreeMap<String, String>,
    pub trace_steps: Vec<TlcTraceStep>,
    pub verdict_span: (usize, usize),
    pub final_state_span: Option<(usize, usize)>,
}

struct TraceAcc {
    cur_num: Option<u64>,
    cur_action: String,
    cur_start: usize,
    cur_end: usize,
    cur_var: Option<(String, String)>,
    cur_vars: BTreeMap<String, String>,
    last_num: u64,
    last_span: Option<(usize, usize)>,
    last_vars: BTreeMap<String, String>,
    steps: Vec<TlcTraceStep>,
}

impl TraceAcc {
    fn new() -> Self {
        Self {
            cur_num: None,
            cur_action: String::new(),
            cur_start: 0,
            cur_end: 0,
            cur_var: None,
            cur_vars: BTreeMap::new(),
            last_num: 0,
            last_span: None,
            last_vars: BTreeMap::new(),
            steps: Vec::new(),
        }
    }

    fn flush_var(&mut self) -> Result<(), String> {
        if let Some((var, val)) = self.cur_var.take() {
            let trimmed = val.trim();
            if trimmed.is_empty() {
                return Err(format!(
                    "incomplete TLC log: variable `{var}` in `State {}` has no value",
                    self.cur_num.unwrap_or(0)
                ));
            }
            self.cur_vars.insert(var, trimmed.to_owned());
        }
        Ok(())
    }

    fn close(&mut self) -> Result<(), String> {
        self.flush_var()?;
        if let Some(prev_num) = self.cur_num.take() {
            if self.cur_vars.is_empty() {
                return Err(format!(
                    "incomplete TLC log: state trace block `State {prev_num}` has no variable assignments"
                ));
            }
            let vars = std::mem::take(&mut self.cur_vars);
            let action = std::mem::take(&mut self.cur_action);
            self.steps.push(TlcTraceStep {
                step: prev_num,
                action: if action.is_empty() {
                    if prev_num == 1 {
                        "Initial predicate".to_owned()
                    } else {
                        format!("Step {prev_num}")
                    }
                } else {
                    action
                },
                vars: vars.clone(),
            });
            self.last_num = prev_num;
            self.last_span = Some((self.cur_start, self.cur_end));
            self.last_vars = vars;
        }
        Ok(())
    }
}

pub fn parse_tlc_log(
    text: &str,
    expected_module: &str,
    correspondence_kind: &str,
    expected_invariants: &BTreeSet<String>,
) -> Result<ParsedTlcLog, String> {
    parse_tlc_log_ext(
        text,
        expected_module,
        correspondence_kind,
        expected_invariants,
        &BTreeSet::new(),
    )
}

pub fn parse_tlc_log_ext(
    text: &str,
    expected_module: &str,
    correspondence_kind: &str,
    expected_invariants: &BTreeSet<String>,
    expected_properties: &BTreeSet<String>,
) -> Result<ParsedTlcLog, String> {
    let mut completed_ok_count: usize = 0;
    let mut tlc2_banner_count: usize = 0;
    let mut invariant_errors: Vec<String> = Vec::new();
    let mut liveness_errors: Vec<Option<String>> = Vec::new();
    let mut initial_state_violation = false;
    let mut saw_finished = false;
    let mut deadlock_count: usize = 0;
    let mut lasso_loop_start: Option<u64> = None;
    let mut lasso_back_action: Option<String> = None;
    let mut lasso_stuttering = false;
    let mut lasso_closed = false;
    let mut states_generated: Option<u64> = None;
    let mut distinct_states: Option<u64> = None;
    let mut states_left_on_queue: Option<u64> = None;
    let mut search_depth: Option<u64> = None;
    let mut verdict_span: Option<(usize, usize)> = None;
    let mut observed_modules: BTreeSet<String> = BTreeSet::new();
    let mut trace = TraceAcc::new();

    let mut pos: usize = 0;
    for raw_line in text.split_inclusive('\n') {
        let line_start = pos;
        let line_end = pos + raw_line.len();
        pos = line_end;
        let trimmed = raw_line.trim_end_matches(['\r', '\n']).trim();

        if trimmed.starts_with("TLC2 Version ") {
            tlc2_banner_count += 1;
        }
        if let Some(m) = parse_module_header_line(trimmed)
            && !TLA_STDLIB_MODULES.contains(&m.as_str())
        {
            observed_modules.insert(m);
        }

        if trimmed == "Model checking completed. No error has been found." {
            trace.close()?;
            completed_ok_count += 1;
            verdict_span = Some((line_start, line_end));
            continue;
        }

        if trimmed.starts_with("Error:") {
            trace.close()?;
            if trimmed == "Error: The behavior up to this point is:"
                || trimmed == "Error: The following behavior constitutes a counter-example:"
            {
                continue;
            }
            if trimmed == "Error: The initial state itself violates the invariant:"
                && !invariant_errors.is_empty()
            {
                initial_state_violation = true;
                trace.cur_num = Some(1);
                trace.cur_start = line_start;
                trace.cur_end = line_end;
                continue;
            }
            if trimmed == "Error: Deadlock reached." {
                deadlock_count += 1;
                verdict_span = Some((line_start, line_end));
                continue;
            }
            if trimmed == "Error: Temporal properties were violated." {
                liveness_errors.push(None);
                verdict_span = Some((line_start, line_end));
                continue;
            }
            if let Some(rest) = trimmed.strip_prefix("Error: Temporal property ")
                && let Some(prop) = rest
                    .strip_suffix(" was violated.")
                    .or_else(|| rest.strip_suffix(" is violated."))
            {
                let prop_name = prop.trim().to_owned();
                if matches!(liveness_errors.last(), Some(None)) {
                    *liveness_errors.last_mut().unwrap() = Some(prop_name);
                } else {
                    liveness_errors.push(Some(prop_name));
                }
                verdict_span = Some((line_start, line_end));
                continue;
            }
            if let Some(rest) = trimmed.strip_prefix("Error: Property ")
                && let Some(prop) = rest.strip_suffix(" is violated.")
            {
                let prop_name = prop.trim().to_owned();
                if matches!(liveness_errors.last(), Some(None)) {
                    *liveness_errors.last_mut().unwrap() = Some(prop_name);
                } else {
                    liveness_errors.push(Some(prop_name));
                }
                verdict_span = Some((line_start, line_end));
                continue;
            }
            if let Some(rest) = trimmed.strip_prefix("Error: Invariant ") {
                if let Some(inv) = rest.strip_suffix(" is violated.") {
                    invariant_errors.push(inv.trim().to_owned());
                    verdict_span = Some((line_start, line_end));
                    continue;
                }
                if let Some(inv) = rest.strip_suffix(" is violated by the initial state:") {
                    invariant_errors.push(inv.trim().to_owned());
                    initial_state_violation = true;
                    verdict_span = Some((line_start, line_end));
                    trace.cur_num = Some(1);
                    trace.cur_start = line_start;
                    trace.cur_end = line_end;
                    continue;
                }
            }
            return Err(format!(
                "unrecognized TLC error line (refusing to ignore): `{trimmed}`"
            ));
        }

        if let Some((generated, dist, left)) = parse_states_summary_line(trimmed) {
            trace.close()?;
            states_generated = Some(generated);
            distinct_states = Some(dist);
            states_left_on_queue = left;
            continue;
        }
        if let Some(d) = parse_depth_line(trimmed) {
            trace.close()?;
            search_depth = Some(d);
            continue;
        }
        if trimmed.starts_with("Finished in ") {
            trace.close()?;
            saw_finished = true;
            continue;
        }
        if let Some((loop_st, back_act)) = parse_back_to_state_line(trimmed) {
            trace.close()?;
            if trace.last_num == 0 || lasso_closed {
                return Err(
                    "invalid TLC lasso closure: `Back to state` appeared before any trace state or more than once"
                        .to_owned(),
                );
            }
            lasso_loop_start = Some(loop_st);
            lasso_back_action = back_act;
            lasso_closed = true;
            continue;
        }
        if trimmed == "Stuttering" || trimmed.starts_with("Stuttering ") {
            trace.close()?;
            if trace.last_num == 0 || lasso_closed {
                return Err(
                    "invalid TLC lasso closure: `Stuttering` appeared before any trace state or more than once"
                        .to_owned(),
                );
            }
            lasso_stuttering = true;
            lasso_loop_start = Some(trace.last_num);
            lasso_closed = true;
            continue;
        }
        if trimmed.starts_with("Progress(") || trimmed.starts_with("Warning:") {
            trace.close()?;
            continue;
        }
        if let Some((num, action)) = parse_state_header(trimmed) {
            trace.close()?;
            if let Some((loop_st, back_act)) = parse_back_to_state_line(&action) {
                if trace.last_num == 0 || lasso_closed {
                    return Err(
                        "invalid TLC lasso closure: `Back to state` appeared before any trace state or more than once"
                            .to_owned(),
                    );
                }
                lasso_loop_start = Some(loop_st);
                lasso_back_action = back_act;
                lasso_closed = true;
                continue;
            }
            if action == "Stuttering" || action.starts_with("Stuttering ") {
                if trace.last_num == 0 || lasso_closed {
                    return Err(
                        "invalid TLC lasso closure: `Stuttering` appeared before any trace state or more than once"
                            .to_owned(),
                    );
                }
                lasso_stuttering = true;
                lasso_loop_start = Some(trace.last_num);
                lasso_closed = true;
                continue;
            }
            if lasso_closed {
                return Err(format!(
                    "invalid TLC trace: unexpected `State {num}` after lasso closure"
                ));
            }
            trace.cur_num = Some(num);
            trace.cur_action = action;
            trace.cur_start = line_start;
            trace.cur_end = line_end;
            continue;
        }
        if trace.cur_num.is_some() {
            if trimmed.is_empty() {
                trace.close()?;
            } else if let Some((var, val)) = parse_state_assignment_start(
                trimmed,
                trace.cur_var.is_none() && trace.cur_vars.is_empty(),
            ) {
                trace.flush_var()?;
                trace.cur_var = Some((var, val));
                trace.cur_end = line_end;
            } else if let Some((_, cur_val)) = &mut trace.cur_var {
                if !cur_val.is_empty() {
                    cur_val.push(' ');
                }
                cur_val.push_str(trimmed);
                trace.cur_end = line_end;
            } else {
                trace.close()?;
            }
        }
    }
    trace.close()?;

    if observed_modules.is_empty() {
        return Err(format!(
            "incomplete TLC log: no module header found to verify expected module `{expected_module}`"
        ));
    }
    if !observed_modules.contains(expected_module) || observed_modules.len() > 1 {
        let found: Vec<&str> = observed_modules.iter().map(String::as_str).collect();
        return Err(format!(
            "TLC log module mismatch: mapping expects `{expected_module}`, but log processed [{}]",
            found.join(", ")
        ));
    }

    if tlc2_banner_count > 1 {
        return Err(
            "ambiguous TLC log: multiple TLC2 run banners found (concatenated log rejected)"
                .to_owned(),
        );
    }
    let error_count = invariant_errors.len() + deadlock_count + liveness_errors.len();
    if completed_ok_count > 1 {
        return Err(
            "ambiguous TLC log: multiple completion lines found (concatenated log rejected)"
                .to_owned(),
        );
    }
    if completed_ok_count > 0 && error_count > 0 {
        return Err(
            "conflicting TLC log: both clean completion and error lines found (concatenated log rejected)"
                .to_owned(),
        );
    }
    if error_count > 1 {
        return Err(format!(
            "ambiguous TLC log: {error_count} error reports found (multi-error or concatenated log rejected)"
        ));
    }

    if completed_ok_count == 1 {
        if !saw_finished {
            return Err(
                "incomplete TLC log: completion line found without `Finished in ...` trailer"
                    .to_owned(),
            );
        }
        let (Some(generated), Some(dist)) = (states_generated, distinct_states) else {
            return Err(
                "incomplete TLC log: completion line found without states generated/distinct summary"
                    .to_owned(),
            );
        };
        if states_left_on_queue != Some(0) {
            return Err(format!(
                "incomplete TLC log: completion line reported with states left on queue = {states_left_on_queue:?} (expected 0)"
            ));
        }
        let Some(depth) = search_depth else {
            return Err(
                "incomplete TLC log: completion line found without search depth summary".to_owned(),
            );
        };
        let outcome = if correspondence_kind == "exact_finite_domain" {
            TlcOutcomeKind::ExactFinitePass
        } else {
            TlcOutcomeKind::BoundedPass
        };
        return Ok(ParsedTlcLog {
            outcome,
            violated_invariant: None,
            violated_property: None,
            deadlock: false,
            type_ok_violated: false,
            liveness_violated: false,
            lasso_loop_start: None,
            lasso_back_action: None,
            lasso_stuttering: false,
            states_generated: generated,
            distinct_states: dist,
            depth,
            counterexample_length: 0,
            final_state: BTreeMap::new(),
            trace_steps: Vec::new(),
            verdict_span: verdict_span.unwrap_or((0, text.len())),
            final_state_span: None,
        });
    }

    if error_count == 1 {
        if !saw_finished {
            return Err(
                "incomplete TLC log: error reported without `Finished in ...` trailer".to_owned(),
            );
        }
        if trace.last_num == 0 || trace.last_vars.is_empty() {
            return Err(
                "incomplete TLC log: error reported without a parseable state trace".to_owned(),
            );
        }
        let (generated, dist) = match (states_generated, distinct_states) {
            (Some(g), Some(d)) => (g, d),
            _ if initial_state_violation => (1, 1),
            _ => {
                return Err(
                    "incomplete TLC log: error reported without states generated/distinct summary"
                        .to_owned(),
                );
            }
        };
        let v_span = verdict_span.unwrap_or((0, text.len()));
        if deadlock_count == 1 {
            return Ok(ParsedTlcLog {
                outcome: TlcOutcomeKind::Deadlock,
                violated_invariant: None,
                violated_property: None,
                deadlock: true,
                type_ok_violated: false,
                liveness_violated: false,
                lasso_loop_start: None,
                lasso_back_action: None,
                lasso_stuttering: false,
                states_generated: generated,
                distinct_states: dist,
                depth: search_depth.unwrap_or(trace.last_num),
                counterexample_length: trace.last_num,
                final_state: trace.last_vars,
                trace_steps: trace.steps,
                verdict_span: v_span,
                final_state_span: trace.last_span,
            });
        }
        if liveness_errors.len() == 1 {
            let prop_opt = liveness_errors.remove(0);
            if expected_properties.is_empty() {
                return Err(
                    "TLC log reported temporal/liveness violation, but tla-mapping.json declares no temporal `properties`"
                        .to_owned(),
                );
            }
            if let Some(p) = &prop_opt
                && !expected_properties.contains(p)
            {
                return Err(format!(
                    "TLC log reported temporal property violation `{p}` which is not declared in tla-mapping.json"
                ));
            }
            if lasso_loop_start.is_none() && !lasso_stuttering {
                return Err(
                    "incomplete TLC liveness counterexample: missing `Back to state <K>` or `Stuttering` lasso closure"
                        .to_owned(),
                );
            }
            if let Some(ls) = lasso_loop_start
                && !trace.steps.iter().any(|s| s.step == ls)
            {
                return Err(format!(
                    "invalid TLC lasso loop target `Back to state {ls}` does not match any state in counterexample trace"
                ));
            }
            let resolved_prop = prop_opt.or_else(|| {
                if expected_properties.len() == 1 {
                    expected_properties.iter().next().cloned()
                } else {
                    None
                }
            });
            return Ok(ParsedTlcLog {
                outcome: TlcOutcomeKind::LivenessViolated(resolved_prop.clone()),
                violated_invariant: None,
                violated_property: resolved_prop,
                deadlock: false,
                type_ok_violated: false,
                liveness_violated: true,
                lasso_loop_start,
                lasso_back_action,
                lasso_stuttering,
                states_generated: generated,
                distinct_states: dist,
                depth: search_depth.unwrap_or(trace.last_num),
                counterexample_length: trace.last_num,
                final_state: trace.last_vars,
                trace_steps: trace.steps,
                verdict_span: v_span,
                final_state_span: trace.last_span,
            });
        }
        let inv = invariant_errors.remove(0);
        if inv == "TypeOK" {
            return Ok(ParsedTlcLog {
                outcome: TlcOutcomeKind::BoundExceeded,
                violated_invariant: Some(inv),
                violated_property: None,
                deadlock: false,
                type_ok_violated: true,
                liveness_violated: false,
                lasso_loop_start: None,
                lasso_back_action: None,
                lasso_stuttering: false,
                states_generated: generated,
                distinct_states: dist,
                depth: search_depth.unwrap_or(trace.last_num),
                counterexample_length: trace.last_num,
                final_state: trace.last_vars,
                trace_steps: trace.steps,
                verdict_span: v_span,
                final_state_span: trace.last_span,
            });
        }
        if !expected_invariants.contains(&inv) {
            return Err(format!(
                "TLC log reported invariant violation `{inv}` which is not declared in tla-mapping.json"
            ));
        }
        return Ok(ParsedTlcLog {
            outcome: TlcOutcomeKind::InvariantViolated(inv.clone()),
            violated_invariant: Some(inv),
            violated_property: None,
            deadlock: false,
            type_ok_violated: false,
            liveness_violated: false,
            lasso_loop_start: None,
            lasso_back_action: None,
            lasso_stuttering: false,
            states_generated: generated,
            distinct_states: dist,
            depth: search_depth.unwrap_or(trace.last_num),
            counterexample_length: trace.last_num,
            final_state: trace.last_vars,
            trace_steps: trace.steps,
            verdict_span: v_span,
            final_state_span: trace.last_span,
        });
    }

    Err(
        "unrecognized or aborted TLC log: neither clean completion nor invariant/deadlock/liveness report was found"
            .to_owned(),
    )
}

fn parse_back_to_state_line(trimmed: &str) -> Option<(u64, Option<String>)> {
    let rest = trimmed.strip_prefix("Back to state ")?;
    let num_str = rest
        .split(|c: char| !c.is_ascii_digit())
        .next()
        .unwrap_or("");
    if num_str.is_empty() {
        return None;
    }
    let state_num = num_str.parse::<u64>().ok()?;
    let after_num = rest[num_str.len()..].trim();
    let action_name = after_num.strip_prefix(':').and_then(|s| {
        let s = s.trim();
        let inner = s.strip_prefix('<').unwrap_or(s);
        let tok = inner
            .split(|c: char| c.is_whitespace() || c == '>' || c == '(')
            .next()
            .unwrap_or("")
            .trim();
        (!tok.is_empty()).then(|| tok.to_owned())
    });
    Some((state_num, action_name))
}

fn parse_module_header_line(trimmed: &str) -> Option<String> {
    for prefix in ["Semantic processing of module ", "Linting of module "] {
        if let Some(rest) = trimmed.strip_prefix(prefix) {
            let name = rest.trim();
            if !name.is_empty() && name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
                return Some(name.to_owned());
            }
        }
    }
    if let Some(rest) = trimmed.strip_prefix("Parsing file ") {
        if rest.contains("StandardModules/") || rest.contains("StandardModules\\") {
            return None;
        }
        let path_part = rest.split(" (").next().unwrap_or(rest).trim();
        let file = path_part.rsplit(['/', '\\']).next().unwrap_or(path_part);
        if let Some(stem) = file.strip_suffix(".tla")
            && !stem.is_empty()
            && stem.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
        {
            return Some(stem.to_owned());
        }
    }
    None
}

fn parse_states_summary_line(trimmed: &str) -> Option<(u64, u64, Option<u64>)> {
    let (gen_part, rest) = trimmed.split_once(" states generated, ")?;
    let (dist_part, tail) = rest.split_once(" distinct states found")?;
    let generated = gen_part.trim().replace(',', "").parse::<u64>().ok()?;
    let dist = dist_part.trim().replace(',', "").parse::<u64>().ok()?;
    let left = tail
        .strip_prefix(", ")
        .and_then(|s| s.split_once(" states left on queue"))
        .and_then(|(n, _)| n.trim().replace(',', "").parse::<u64>().ok());
    Some((generated, dist, left))
}

fn parse_depth_line(trimmed: &str) -> Option<u64> {
    let rest = trimmed.strip_prefix("The depth of the complete state graph search is ")?;
    rest.trim()
        .trim_end_matches('.')
        .replace(',', "")
        .parse::<u64>()
        .ok()
}

fn parse_state_header(trimmed: &str) -> Option<(u64, String)> {
    let rest = trimmed.strip_prefix("State ")?;
    let (num_str, label) = rest.split_once(':')?;
    let num = num_str.trim().parse::<u64>().ok()?;
    let clean_label = label
        .trim()
        .trim_start_matches('<')
        .trim_end_matches('>')
        .trim()
        .to_owned();
    Some((num, clean_label))
}

fn parse_state_assignment_start(trimmed: &str, allow_bare: bool) -> Option<(String, String)> {
    let body = if let Some(rest) = trimmed.strip_prefix("/\\") {
        rest.trim()
    } else if allow_bare {
        trimmed
    } else {
        return None;
    };
    let (lhs, rhs) = body.split_once('=')?;
    let var = lhs.trim();
    let val = rhs.trim();
    if var.is_empty() || !var.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
        return None;
    }
    Some((var.to_owned(), val.to_owned()))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn invs(names: &[&str]) -> BTreeSet<String> {
        names.iter().map(|s| (*s).to_owned()).collect()
    }

    #[test]
    fn parses_typeok_initial_violation_and_rejects_bad_logs() -> Result<(), String> {
        let log_typeok = "\
Parsing file /tmp/Demo.tla (file:/tmp/Demo.tla)
Parsing file /tmp/TLCExt.tla (jar:file:/tla2tools.jar!/tla2sany/StandardModules/TLCExt.tla)
Semantic processing of module Integers
Semantic processing of module Demo
Error: Invariant TypeOK is violated.
Error: The behavior up to this point is:
State 1: <Initial predicate>
/\\ x = 0

State 2: <Action_inc>
/\\ x = 3

4 states generated, 3 distinct states found, 1 states left on queue.
The depth of the complete state graph search is 2.
Finished in 00s at (2026-12-27 00:00:00)
";
        let parsed = parse_tlc_log(
            log_typeok,
            "Demo",
            "finite_model_bounded",
            &invs(&["Inv_ok"]),
        )?;
        assert_eq!(parsed.outcome, TlcOutcomeKind::BoundExceeded);
        assert!(parsed.type_ok_violated);
        assert_eq!(parsed.final_state.get("x").map(String::as_str), Some("3"));

        let log_init = "\
Parsing file Demo.tla
Semantic processing of module Demo
Error: Invariant Inv_ok is violated by the initial state:
/\\ x = 5

Finished in 00s at (2026-12-03 11:56:39)
";
        let p_init = parse_tlc_log(log_init, "Demo", "finite_model_bounded", &invs(&["Inv_ok"]))?;
        assert_eq!(
            p_init.outcome,
            TlcOutcomeKind::InvariantViolated("Inv_ok".to_owned())
        );
        assert_eq!(p_init.states_generated, 1);
        assert_eq!(p_init.final_state.get("x").map(String::as_str), Some("5"));

        // F3: Liveness lasso trace parsing
        let log_live = "\
Parsing file Live.tla
Semantic processing of module Live
Error: Temporal properties were violated.
Error: The following behavior constitutes a counter-example:
State 1: <Initial predicate>
/\\ x = 0

State 2: <Action_loop line 10, col 3 to line 12, col 10 of module Live>
/\\ x = 1

State 3: Back to state 2: <Action_loop line 10, col 3 to line 12, col 10 of module Live>
5 states generated, 2 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 2.
Finished in 00s at (2026-12-27 00:00:00)
";
        let p_live = parse_tlc_log_ext(
            log_live,
            "Live",
            "finite_model_bounded",
            &invs(&[]),
            &invs(&["Prop_done"]),
        )?;
        assert_eq!(
            p_live.outcome,
            TlcOutcomeKind::LivenessViolated(Some("Prop_done".to_owned()))
        );
        assert!(p_live.liveness_violated);
        assert_eq!(p_live.lasso_loop_start, Some(2));
        assert!(!p_live.lasso_stuttering);
        assert_eq!(p_live.trace_steps.len(), 2);

        // Liveness error without declared properties fails closed
        assert!(
            parse_tlc_log_ext(
                log_live,
                "Live",
                "finite_model_bounded",
                &invs(&[]),
                &invs(&[]),
            )
            .is_err()
        );

        let wrong_mod = "\
Semantic processing of module OtherMod
Model checking completed. No error has been found.
5 states generated, 3 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 2.
Finished in 00s at (2026-12-27 00:00:00)
";
        assert!(parse_tlc_log(wrong_mod, "Demo", "finite_model_bounded", &invs(&[])).is_err());

        let nonzero_q = "\
Semantic processing of module Demo
Model checking completed. No error has been found.
5 states generated, 3 distinct states found, 2 states left on queue.
The depth of the complete state graph search is 2.
Finished in 00s at (2026-12-27 00:00:00)
";
        assert!(parse_tlc_log(nonzero_q, "Demo", "finite_model_bounded", &invs(&[])).is_err());

        let no_depth = "\
Semantic processing of module Demo
Model checking completed. No error has been found.
5 states generated, 3 distinct states found, 0 states left on queue.
Finished in 00s at (2026-12-27 00:00:00)
";
        assert!(parse_tlc_log(no_depth, "Demo", "finite_model_bounded", &invs(&[])).is_err());

        let empty_state = "\
Semantic processing of module Demo
Error: Invariant Inv_ok is violated.
Error: The behavior up to this point is:
State 1: <Init>
/\\ x = 0

State 2: <Step>

3 states generated, 2 distinct states found, 0 states left on queue.
Finished in 00s at (2026-12-27 00:00:00)
";
        assert!(
            parse_tlc_log(
                empty_state,
                "Demo",
                "finite_model_bounded",
                &invs(&["Inv_ok"])
            )
            .is_err()
        );
        Ok(())
    }
}
