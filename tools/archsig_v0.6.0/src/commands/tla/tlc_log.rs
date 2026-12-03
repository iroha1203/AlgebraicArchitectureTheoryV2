//! TLC2 実行ログの厳格な fail-closed パーサ。
//!
//! - 対象モジュール名の一致検証（別モデルログのすり替え防止）
//! - 通過・不変条件違反・初期状態不変条件違反・`TypeOK` 境界超過・デッドロックの厳密分離
//! - 連結ログ・複数エラー・未知 `Error:` 行・通過時の未完了キュー（`states left on queue != 0`）の拒否

use super::TLA_STDLIB_MODULES;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TlcOutcomeKind {
    BoundedPass,
    ExactFinitePass,
    InvariantViolated(String),
    BoundExceeded,
    Deadlock,
}

impl TlcOutcomeKind {
    pub fn verdict_str(&self) -> &'static str {
        match self {
            TlcOutcomeKind::BoundedPass => "bounded_pass",
            TlcOutcomeKind::ExactFinitePass => "exact_finite_pass",
            TlcOutcomeKind::InvariantViolated(_) => "counterexample_found",
            TlcOutcomeKind::BoundExceeded => "bound_exceeded",
            TlcOutcomeKind::Deadlock => "deadlock_found",
        }
    }

    pub fn has_trace_state(&self) -> bool {
        matches!(
            self,
            TlcOutcomeKind::InvariantViolated(_)
                | TlcOutcomeKind::BoundExceeded
                | TlcOutcomeKind::Deadlock
        )
    }
}

#[derive(Debug)]
pub struct ParsedTlcLog {
    pub outcome: TlcOutcomeKind,
    pub violated_invariant: Option<String>,
    pub deadlock: bool,
    pub type_ok_violated: bool,
    pub states_generated: u64,
    pub distinct_states: u64,
    pub depth: u64,
    pub counterexample_length: u64,
    pub final_state: BTreeMap<String, String>,
    pub verdict_span: (usize, usize),
    pub final_state_span: Option<(usize, usize)>,
}

pub fn parse_tlc_log(
    text: &str,
    expected_module: &str,
    correspondence_kind: &str,
    expected_invariants: &BTreeSet<String>,
) -> Result<ParsedTlcLog, String> {
    let mut completed_ok_count: usize = 0;
    let mut invariant_errors: Vec<String> = Vec::new();
    let mut initial_state_violation = false;
    let mut saw_finished = false;
    let mut deadlock_count: usize = 0;
    let mut states_generated: Option<u64> = None;
    let mut distinct_states: Option<u64> = None;
    let mut states_left_on_queue: Option<u64> = None;
    let mut search_depth: Option<u64> = None;
    let mut verdict_span: Option<(usize, usize)> = None;
    let mut observed_modules: BTreeSet<String> = BTreeSet::new();

    let mut current_state_num: Option<u64> = None;
    let mut current_state_start: usize = 0;
    let mut current_state_end: usize = 0;
    let mut current_state_vars: BTreeMap<String, String> = BTreeMap::new();

    let mut last_state_num: u64 = 0;
    let mut last_state_span: Option<(usize, usize)> = None;
    let mut last_state_vars: BTreeMap<String, String> = BTreeMap::new();

    let mut pos: usize = 0;
    for raw_line in text.split_inclusive('\n') {
        let line_start = pos;
        let line_end = pos + raw_line.len();
        pos = line_end;
        let line = raw_line.trim_end_matches(['\r', '\n']);
        let trimmed = line.trim();

        if let Some(m) = parse_module_header_line(trimmed)
            && !TLA_STDLIB_MODULES.contains(&m.as_str())
        {
            observed_modules.insert(m);
        }

        if trimmed == "Model checking completed. No error has been found." {
            close_state_block(
                &mut current_state_num,
                current_state_start,
                current_state_end,
                &mut current_state_vars,
                &mut last_state_num,
                &mut last_state_span,
                &mut last_state_vars,
            )?;
            completed_ok_count += 1;
            verdict_span = Some((line_start, line_end));
            continue;
        }

        if trimmed.starts_with("Error:") {
            close_state_block(
                &mut current_state_num,
                current_state_start,
                current_state_end,
                &mut current_state_vars,
                &mut last_state_num,
                &mut last_state_span,
                &mut last_state_vars,
            )?;
            if trimmed == "Error: The behavior up to this point is:" {
                continue;
            }
            if trimmed == "Error: Deadlock reached." {
                deadlock_count += 1;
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
                    // 初期状態違反では `State 1:` 見出しを伴わず直後に `/\ var = val` が続く
                    current_state_num = Some(1);
                    current_state_start = line_start;
                    current_state_end = line_end;
                    continue;
                }
            }
            return Err(format!(
                "unrecognized TLC error line (refusing to ignore): `{trimmed}`"
            ));
        }

        if let Some((generated, dist, left)) = parse_states_summary_line(trimmed) {
            states_generated = Some(generated);
            distinct_states = Some(dist);
            states_left_on_queue = left;
        }

        if let Some(d) = parse_depth_line(trimmed) {
            search_depth = Some(d);
        }
        if trimmed.starts_with("Finished in ") {
            saw_finished = true;
        }

        if let Some(num) = parse_state_header(trimmed) {
            close_state_block(
                &mut current_state_num,
                current_state_start,
                current_state_end,
                &mut current_state_vars,
                &mut last_state_num,
                &mut last_state_span,
                &mut last_state_vars,
            )?;
            current_state_num = Some(num);
            current_state_start = line_start;
            current_state_end = line_end;
            continue;
        }

        if current_state_num.is_some() {
            if trimmed.is_empty() {
                close_state_block(
                    &mut current_state_num,
                    current_state_start,
                    current_state_end,
                    &mut current_state_vars,
                    &mut last_state_num,
                    &mut last_state_span,
                    &mut last_state_vars,
                )?;
            } else if let Some((var, val)) = parse_state_assignment(trimmed) {
                current_state_vars.insert(var, val);
                current_state_end = line_end;
            } else {
                close_state_block(
                    &mut current_state_num,
                    current_state_start,
                    current_state_end,
                    &mut current_state_vars,
                    &mut last_state_num,
                    &mut last_state_span,
                    &mut last_state_vars,
                )?;
            }
        }
    }

    close_state_block(
        &mut current_state_num,
        current_state_start,
        current_state_end,
        &mut current_state_vars,
        &mut last_state_num,
        &mut last_state_span,
        &mut last_state_vars,
    )?;

    // 1. モジュール整合検証（ログに必須のモジュール名ヘッダがあり、mapping.module と厳密一致すること）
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

    // 2. 連結・複数エラー・通過＋エラー混在の拒否
    let error_count = invariant_errors.len() + deadlock_count;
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

    // 3. 通過ケース
    if completed_ok_count == 1 {
        let (Some(generated), Some(dist)) = (states_generated, distinct_states) else {
            return Err(
                "incomplete TLC log: completion line found without states generated/distinct summary"
                    .to_owned(),
            );
        };
        if states_left_on_queue != Some(0) {
            return Err(format!(
                "incomplete TLC log: completion line reported with states left on queue = {:?} (expected 0)",
                states_left_on_queue
            ));
        }
        let Some(depth) = search_depth else {
            return Err(
                "incomplete TLC log: completion line found without search depth summary"
                    .to_owned(),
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
            deadlock: false,
            type_ok_violated: false,
            states_generated: generated,
            distinct_states: dist,
            depth,
            counterexample_length: 0,
            final_state: BTreeMap::new(),
            verdict_span: verdict_span.unwrap_or((0, text.len())),
            final_state_span: None,
        });
    }

    // 4. 反例・境界超過・デッドロックケース
    if error_count == 1 {
        if last_state_num == 0 || last_state_vars.is_empty() {
            return Err(
                "incomplete TLC log: error reported without a parseable state trace".to_owned(),
            );
        }
        let (generated, dist) = match (states_generated, distinct_states) {
            (Some(g), Some(d)) => (g, d),
            // 実 TLC2 は初期状態不変条件違反時に状態数サマリ行を出さず `Finished in ...` で終了する
            _ if initial_state_violation && saw_finished => (1, 1),
            _ => {
                return Err(
                    "incomplete TLC log: error reported without states generated/distinct summary"
                        .to_owned(),
                );
            }
        };
        if deadlock_count == 1 {
            return Ok(ParsedTlcLog {
                outcome: TlcOutcomeKind::Deadlock,
                violated_invariant: None,
                deadlock: true,
                type_ok_violated: false,
                states_generated: generated,
                distinct_states: dist,
                depth: search_depth.unwrap_or(last_state_num),
                counterexample_length: last_state_num,
                final_state: last_state_vars,
                verdict_span: verdict_span.unwrap_or((0, text.len())),
                final_state_span: last_state_span,
            });
        }
        let inv = invariant_errors.remove(0);
        if inv == "TypeOK" {
            return Ok(ParsedTlcLog {
                outcome: TlcOutcomeKind::BoundExceeded,
                violated_invariant: Some(inv),
                deadlock: false,
                type_ok_violated: true,
                states_generated: generated,
                distinct_states: dist,
                depth: search_depth.unwrap_or(last_state_num),
                counterexample_length: last_state_num,
                final_state: last_state_vars,
                verdict_span: verdict_span.unwrap_or((0, text.len())),
                final_state_span: last_state_span,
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
            deadlock: false,
            type_ok_violated: false,
            states_generated: generated,
            distinct_states: dist,
            depth: search_depth.unwrap_or(last_state_num),
            counterexample_length: last_state_num,
            final_state: last_state_vars,
            verdict_span: verdict_span.unwrap_or((0, text.len())),
            final_state_span: last_state_span,
        });
    }

    Err(
        "unrecognized or aborted TLC log: neither clean completion nor invariant/deadlock report was found (refusing to treat incomplete run as pass)"
            .to_owned(),
    )
}

fn close_state_block(
    current_state_num: &mut Option<u64>,
    current_state_start: usize,
    current_state_end: usize,
    current_state_vars: &mut BTreeMap<String, String>,
    last_state_num: &mut u64,
    last_state_span: &mut Option<(usize, usize)>,
    last_state_vars: &mut BTreeMap<String, String>,
) -> Result<(), String> {
    if let Some(prev_num) = current_state_num.take() {
        if current_state_vars.is_empty() {
            return Err(format!(
                "incomplete TLC log: state trace block `State {prev_num}` has no variable assignments"
            ));
        }
        *last_state_num = prev_num;
        *last_state_span = Some((current_state_start, current_state_end));
        *last_state_vars = std::mem::take(current_state_vars);
    }
    Ok(())
}

fn parse_module_header_line(trimmed: &str) -> Option<String> {
    if let Some(rest) = trimmed.strip_prefix("Semantic processing of module ") {
        let name = rest.trim();
        if !name.is_empty() && name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
            return Some(name.to_owned());
        }
    }
    if let Some(rest) = trimmed.strip_prefix("Linting of module ") {
        let name = rest.trim();
        if !name.is_empty() && name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
            return Some(name.to_owned());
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
    // Example: "18 states generated, 12 distinct states found, 0 states left on queue."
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
    let num = rest.trim().trim_end_matches('.');
    num.replace(',', "").parse::<u64>().ok()
}

fn parse_state_header(trimmed: &str) -> Option<u64> {
    let rest = trimmed.strip_prefix("State ")?;
    let (num_str, _) = rest.split_once(':')?;
    num_str.trim().parse::<u64>().ok()
}

fn parse_state_assignment(trimmed: &str) -> Option<(String, String)> {
    let body = trimmed.strip_prefix("/\\").unwrap_or(trimmed).trim();
    let (lhs, rhs) = body.split_once('=')?;
    let var = lhs.trim();
    let val = rhs.trim();
    if var.is_empty()
        || val.is_empty()
        || !var.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
    {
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
    fn parses_typeok_violation_as_bound_exceeded_not_design_refutation() {
        let log = "\
Parsing file /tmp/Demo.tla (file:/tmp/Demo.tla)
Parsing file /tmp/TLCExt.tla (jar:file:/tla2tools.jar!/tla2sany/StandardModules/TLCExt.tla)
Semantic processing of module Integers
Semantic processing of module TLCExt
Semantic processing of module _TLCTrace
Semantic processing of module Demo
Linting of module TLCExt
Linting of module _TLCTrace
Linting of module Demo
Error: Invariant TypeOK is violated.
Error: The behavior up to this point is:
State 1: <Initial predicate>
/\\ x = 0

State 2: <Action_inc>
/\\ x = 3

4 states generated, 3 distinct states found, 1 states left on queue.
The depth of the complete state graph search is 2.
";
        let parsed = parse_tlc_log(log, "Demo", "finite_model_bounded", &invs(&["Inv_ok"]))
            .expect("TypeOK violation must parse as bound_exceeded");
        assert_eq!(parsed.outcome, TlcOutcomeKind::BoundExceeded);
        assert_eq!(parsed.outcome.verdict_str(), "bound_exceeded");
        assert!(parsed.type_ok_violated);
        assert!(!parsed.deadlock);
        assert_eq!(parsed.violated_invariant.as_deref(), Some("TypeOK"));
        assert_eq!(parsed.final_state.get("x").map(String::as_str), Some("3"));
        assert_eq!(parsed.depth, 2);
    }

    #[test]
    fn parses_initial_state_invariant_violation_format() {
        // 実 TLC2 は初期状態不変条件違反時に状態数サマリを出さず `Finished in ...` で終了する
        let log = "\
Parsing file Demo.tla
Semantic processing of module Demo
Computing initial states...
Error: Invariant Inv_ok is violated by the initial state:
/\\ x = 5
/\\ cap = 1

Finished in 00s at (2026-12-03 11:56:39)
";
        let parsed = parse_tlc_log(log, "Demo", "finite_model_bounded", &invs(&["Inv_ok"]))
            .expect("initial state invariant violation must parse");
        assert_eq!(
            parsed.outcome,
            TlcOutcomeKind::InvariantViolated("Inv_ok".to_owned())
        );
        assert_eq!(parsed.counterexample_length, 1);
        assert_eq!(parsed.states_generated, 1);
        assert_eq!(parsed.distinct_states, 1);
        assert_eq!(parsed.final_state.get("x").map(String::as_str), Some("5"));
        assert_eq!(parsed.final_state.get("cap").map(String::as_str), Some("1"));
        assert!(parsed.final_state_span.is_some());
    }

    #[test]
    fn rejects_wrong_module_concatenated_unknown_error_and_nonzero_queue() {
        let ok_other_module = "\
Parsing file OtherMod.tla
Semantic processing of module OtherMod
Model checking completed. No error has been found.
5 states generated, 3 distinct states found, 0 states left on queue.
";
        let err = parse_tlc_log(ok_other_module, "ClaimNonAtomic", "finite_model_bounded", &invs(&[]))
            .expect_err("wrong module log must be rejected");
        assert!(err.contains("module mismatch"));

        let concat = "\
Parsing file Demo.tla
Error: Invariant Inv_ok is violated.
State 1: <Init>
/\\ x = 1
Model checking completed. No error has been found.
2 states generated, 2 distinct states found, 0 states left on queue.
";
        assert!(
            parse_tlc_log(concat, "Demo", "finite_model_bounded", &invs(&["Inv_ok"])).is_err()
        );

        let unknown_err = "\
Parsing file Demo.tla
Error: TLC threw an unexpected exception.
Model checking completed. No error has been found.
2 states generated, 2 distinct states found, 0 states left on queue.
";
        assert!(
            parse_tlc_log(unknown_err, "Demo", "finite_model_bounded", &invs(&[])).is_err()
        );

        let nonzero_queue = "\
Parsing file Demo.tla
Model checking completed. No error has been found.
5 states generated, 3 distinct states found, 2 states left on queue.
";
        assert!(
            parse_tlc_log(nonzero_queue, "Demo", "finite_model_bounded", &invs(&[])).is_err()
        );

        let unknown_inv = "\
Parsing file Demo.tla
Error: Invariant Inv_unknown is violated.
State 1: <Init>
/\\ x = 1
1 states generated, 1 distinct states found, 0 states left on queue.
";
        assert!(
            parse_tlc_log(unknown_inv, "Demo", "finite_model_bounded", &invs(&["Inv_ok"])).is_err()
        );

        // モジュールヘッダ欠落ログ（末尾抜粋すり替え）を拒否
        let headerless = "\
Model checking completed. No error has been found.
5 states generated, 3 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 2.
";
        let err_hdr = parse_tlc_log(headerless, "Demo", "finite_model_bounded", &invs(&[]))
            .expect_err("headerless TLC log must be rejected");
        assert!(err_hdr.contains("no module header"));

        // 通過ログの depth 行欠落を拒否（0 補完しない）
        let no_depth = "\
Parsing file Demo.tla
Semantic processing of module Demo
Model checking completed. No error has been found.
5 states generated, 3 distinct states found, 0 states left on queue.
";
        let err_depth = parse_tlc_log(no_depth, "Demo", "finite_model_bounded", &invs(&[]))
            .expect_err("passing TLC log without depth must be rejected");
        assert!(err_depth.contains("search depth"));

        // 末尾の State N: に変数割当が 0 件の場合、State N-1 へ黙ってフォールバックせず拒否
        let empty_trailing_blank = "\
Parsing file Demo.tla
Error: Invariant Inv_ok is violated.
Error: The behavior up to this point is:
State 1: <Initial predicate>
/\\ x = 0

State 2: <Action_step>

3 states generated, 2 distinct states found, 0 states left on queue.
";
        let err_empty_blank = parse_tlc_log(
            empty_trailing_blank,
            "Demo",
            "finite_model_bounded",
            &invs(&["Inv_ok"]),
        )
        .expect_err("empty trailing State block followed by blank line must be rejected");
        assert!(err_empty_blank.contains("no variable assignments"));

        let empty_trailing_summary = "\
Parsing file Demo.tla
Error: Invariant Inv_ok is violated.
Error: The behavior up to this point is:
State 1: <Initial predicate>
/\\ x = 0

State 2: <Action_step>
3 states generated, 2 distinct states found, 0 states left on queue.
";
        assert!(
            parse_tlc_log(
                empty_trailing_summary,
                "Demo",
                "finite_model_bounded",
                &invs(&["Inv_ok"])
            )
            .is_err()
        );

        let empty_trailing_eof = "\
Parsing file Demo.tla
Error: Invariant Inv_ok is violated.
Error: The behavior up to this point is:
State 1: <Initial predicate>
/\\ x = 0

State 2: <Action_step>
";
        assert!(
            parse_tlc_log(
                empty_trailing_eof,
                "Demo",
                "finite_model_bounded",
                &invs(&["Inv_ok"])
            )
            .is_err()
        );
    }
}
