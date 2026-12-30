//! verify / solve / compose / triage / plan-obs コマンドのオプション構築。

use super::spec_tokens::{parse_with_spec, push_csv, push_csv_balanced, unknown_flag_or_pos};
use super::types::*;
use archsig_ir::{IrError, IrResult};
use std::collections::BTreeSet;

pub(super) fn build_verify_opts(args: &[String]) -> IrResult<VerifyOpts> {
    let parsed = parse_with_spec(args, "verify")?;
    let mut out = VerifyOpts::default();
    for (k, v) in parsed.flags {
        match k {
            "--snapshot" => out.snapshot = Some(v.into_string()),
            "--law-module" => out.law_module = Some(v.into_string()),
            "--target" => push_csv(&mut out.targets, v.as_str()),
            "--eval" => out.eval_view = Some(v.into_string()),
            "--bind" => out.bindings.push(v.into_string()),
            "--on" => out.on_handle = Some(v.into_string()),
            "--from-diff" => out.from_diff = Some(v.into_string()),
            "--baseline" => out.baseline = Some(v.into_string()),
            "--all-words" => out.all_words = true,
            "--entity" => out.entity = Some(v.into_string()),
            "--op" => push_csv(&mut out.ops, v.as_str()),
            "--param-val" => out.param_vals.push(v.into_string()),
            "--dual-probe" => out.dual_probe = true,
            "--closed-scope" => out.closed_scope = true,
            "--expose" => push_csv(&mut out.exposes, v.as_str()),
            "--change" => out.change = Some(v.into_string()),
            "--max-violations" => {
                let raw = v.as_str();
                let n: usize = raw.parse().map_err(|_| {
                    IrError::usage(
                        "invalid_flag_value",
                        format!("`--max-violations` expects a positive integer >= 1, got `{raw}`"),
                    )
                })?;
                if n == 0 {
                    return Err(IrError::usage(
                        "invalid_flag_value",
                        "`--max-violations` must be >= 1",
                    ));
                }
                out.max_violations = Some(n);
            }
            "--all-violations" => out.all_violations = true,
            "--include-optional" => out.include_optional = true,
            _ => unreachable!(),
        }
    }
    let mode_count = usize::from(out.eval_view.is_some())
        + usize::from(out.all_words)
        + usize::from(out.closed_scope);
    if mode_count > 1 {
        return Err(IrError::usage(
            "conflicting_flags",
            "`archsig verify` accepts at most one of --eval, --all-words, --closed-scope",
        ));
    }
    if out.baseline.is_some() && out.from_diff.is_none() {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--baseline` on `archsig verify` requires `--from-diff <diff-handle>`",
        ));
    }
    if out.from_diff.is_some() && (mode_count > 0 || out.on_handle.is_some()) {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--from-diff` on `archsig verify` cannot be combined with `--eval`, `--all-words`, `--closed-scope`, or `--on`",
        ));
    }
    if (!out.exposes.is_empty() || out.change.is_some()) && !out.closed_scope {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--expose` and `--change` on `archsig verify` require `--closed-scope`",
        ));
    }
    if (out.entity.is_some() || !out.ops.is_empty() || !out.param_vals.is_empty() || out.dual_probe)
        && !out.all_words
    {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--entity`, `--op`, `--param-val`, and `--dual-probe` on `archsig verify` require `--all-words`",
        ));
    }
    if out.on_handle.is_some() && out.closed_scope {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--on` on `archsig verify` cannot be combined with `--closed-scope`",
        ));
    }
    if !out.bindings.is_empty() && (out.closed_scope || out.all_words) {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--bind` on `archsig verify` cannot be combined with `--all-words` or `--closed-scope`",
        ));
    }
    if out.eval_view.is_some() && !out.targets.is_empty() {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--eval` on `archsig verify` cannot be combined with `--target`",
        ));
    }
    if out.max_violations.is_some() && out.all_violations {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--max-violations` and `--all-violations` on `archsig verify` cannot be combined",
        ));
    }
    if (out.max_violations.is_some() || out.all_violations)
        && (out.eval_view.is_some() || out.all_words || out.closed_scope)
    {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--max-violations` / `--all-violations` on `archsig verify` cannot be combined with `--eval`, `--all-words`, or `--closed-scope`",
        ));
    }
    if out.include_optional && (out.eval_view.is_some() || out.all_words || out.closed_scope) {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--include-optional` on `archsig verify` cannot be combined with `--eval`, `--all-words`, or `--closed-scope`",
        ));
    }
    Ok(out)
}

pub(super) fn build_solve_opts(args: &[String]) -> IrResult<SolveOpts> {
    let parsed = parse_with_spec(args, "solve")?;
    let mut out = SolveOpts::default();
    let mut allow_scope_saw_none = false;
    for (k, v) in parsed.flags {
        match k {
            "--change" => out.change = Some(v.into_string()),
            "--from" => out.from_handle = Some(v.into_string()),
            "--on" => out.on_handle = Some(v.into_string()),
            "--allow-scope" => {
                let raw = v.as_str().trim();
                let list = out.allow_scope.get_or_insert_with(Vec::new);
                if raw.is_empty() {
                    return Err(IrError::usage(
                        "invalid_flag_value",
                        "`--allow-scope` requires comma-separated slot/variable names or `none`",
                    ));
                }
                for part in raw.split(',') {
                    let tok = part.trim();
                    if tok.is_empty() {
                        return Err(IrError::usage(
                            "invalid_flag_value",
                            "`--allow-scope` contains an empty entry",
                        ));
                    }
                    if tok == "none" {
                        if !list.is_empty() {
                            return Err(IrError::usage(
                                "conflicting_flags",
                                "`--allow-scope none` cannot be combined with other slot names",
                            ));
                        }
                        allow_scope_saw_none = true;
                    } else {
                        if allow_scope_saw_none {
                            return Err(IrError::usage(
                                "conflicting_flags",
                                "`--allow-scope none` cannot be combined with other slot names",
                            ));
                        }
                        list.push(tok.to_owned());
                    }
                }
            }
            "--freeze" => {
                let raw = v.as_str().trim();
                if raw.is_empty() {
                    return Err(IrError::usage(
                        "invalid_flag_value",
                        "`--freeze` requires at least one slot or variable name",
                    ));
                }
                push_csv(&mut out.freeze_slots, raw);
            }
            "--snapshot" => out.snapshot = Some(v.into_string()),
            "--law-module" => out.law_module = Some(v.into_string()),
            "--target" => push_csv(&mut out.targets, v.as_str()),
            "--bind" => out.bindings.push(v.into_string()),
            "--diagnose" => out.diagnose = true,
            "--optimize" => {
                let raw = v.as_str();
                if raw.trim().is_empty() || raw.split(',').any(|p| p.trim().is_empty()) {
                    return Err(IrError::usage(
                        "invalid_flag_value",
                        "`--optimize` requires comma-separated axes (`scope`, `cost`)",
                    ));
                }
                push_csv(&mut out.optimize, raw);
            }
            "--future-req" => {
                let s = v.into_string();
                if out.future_req.is_none() {
                    out.future_req = Some(s);
                } else {
                    out.extra_future_reqs.push(s);
                }
            }
            "--req-dir" => push_csv(&mut out.req_dirs, v.as_str()),
            "--compare-law" => push_csv(&mut out.compare_laws, v.as_str()),
            "--rational-relax" => out.rational_relax = true,
            "--max-candidates" => {
                let raw = v.as_str();
                let n = raw.parse::<usize>().map_err(|_| {
                    IrError::usage("invalid_flag_value", format!("invalid count `{raw}`"))
                })?;
                if n == 0 {
                    return Err(IrError::usage(
                        "invalid_flag_value",
                        "`--max-candidates` must be >= 1",
                    ));
                }
                out.max_candidates = Some(n);
            }
            "--why-not" => {
                let raw = v.as_str();
                let before = out.why_not.len();
                push_csv_balanced(&mut out.why_not, raw);
                if out.why_not.len() == before {
                    return Err(IrError::usage(
                        "invalid_why_not",
                        "`--why-not` requires a non-empty assignment expression",
                    ));
                }
            }
            "--each-violating" => out.each_violating = true,
            _ => unreachable!(),
        }
    }
    if out.from_handle.is_some() && out.on_handle.is_some() {
        return Err(IrError::usage(
            "conflicting_flags",
            "cannot combine `--from <handle>` and `--on <handle>` on `archsig solve`",
        ));
    }
    if out.change.is_none() && out.from_handle.is_none() {
        return Err(IrError::usage(
            "missing_change",
            "`archsig solve` requires `--change <ChangeQName>` (or `--from <handle>`)",
        ));
    }
    if (out.allow_scope.is_some() || !out.freeze_slots.is_empty()) && out.from_handle.is_none() {
        return Err(IrError::usage(
            "missing_flag",
            "`--allow-scope` and `--freeze` on `archsig solve` require `--from <handle>`",
        ));
    }
    if out.allow_scope.is_some() && !out.freeze_slots.is_empty() {
        return Err(IrError::usage(
            "conflicting_flags",
            "`archsig solve` cannot combine `--allow-scope` with `--freeze`",
        ));
    }
    if out.from_handle.is_some() && (out.diagnose || out.rational_relax || !out.why_not.is_empty())
    {
        return Err(IrError::usage(
            "conflicting_flags",
            "`archsig solve --from` cannot combine with `--diagnose`, `--rational-relax`, or `--why-not`",
        ));
    }
    if out.each_violating
        && (out.from_handle.is_some()
            || out.on_handle.is_some()
            || !out.bindings.is_empty()
            || out.diagnose
            || out.rational_relax
            || !out.optimize.is_empty()
            || out.future_req.is_some()
            || !out.why_not.is_empty())
    {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--each-violating` on `archsig solve` cannot be combined with `--bind`, `--from`, `--on`, `--diagnose`, `--rational-relax`, `--optimize`, `--future-req`, or `--why-not`",
        ));
    }
    if !out.why_not.is_empty()
        && (out.diagnose
            || !out.optimize.is_empty()
            || out.future_req.is_some()
            || out.rational_relax
            || out.max_candidates.is_some())
    {
        return Err(IrError::usage(
            "conflicting_flags",
            "`archsig solve --why-not` cannot combine with `--diagnose`, `--optimize`, `--future-req`, `--rational-relax`, or `--max-candidates`",
        ));
    }
    let mut seen_axes = BTreeSet::new();
    for axis in &out.optimize {
        if axis != "scope" && axis != "cost" {
            return Err(IrError::usage(
                "invalid_flag_value",
                format!("unsupported `--optimize` axis `{axis}`; expected `scope` or `cost`"),
            ));
        }
        if !seen_axes.insert(axis.as_str()) {
            return Err(IrError::usage(
                "invalid_flag_value",
                format!("duplicate `--optimize` axis `{axis}`"),
            ));
        }
    }
    if (out.future_req.is_some() || !out.req_dirs.is_empty() || !out.compare_laws.is_empty())
        && (out.diagnose || !out.optimize.is_empty() || out.max_candidates.is_some())
    {
        return Err(IrError::usage(
            "conflicting_flags",
            "`archsig solve --future-req` / `--req-dir` / `--compare-law` cannot combine with `--diagnose`, `--optimize`, or `--max-candidates`",
        ));
    }
    if !out.optimize.is_empty() && out.rational_relax {
        return Err(IrError::usage(
            "conflicting_flags",
            "`archsig solve` cannot combine `--optimize` with `--rational-relax`",
        ));
    }
    if out.future_req.is_none()
        && out.from_handle.is_none()
        && (!out.req_dirs.is_empty() || !out.compare_laws.is_empty())
    {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--req-dir` and `--compare-law` on `archsig solve` require `--future-req` (or `--from <handle>`)",
        ));
    }
    Ok(out)
}

pub(super) fn build_compose_opts(args: &[String]) -> IrResult<ComposeOpts> {
    use archsig_compiler::ComposeMode;

    let parsed = parse_with_spec(args, "compose")?;
    let mut assemble = false;
    let mut merge = false;
    let mut visibility = false;
    let mut internal_replace = false;
    let mut compare_reading = false;
    let mut out = ComposeOpts {
        mode: ComposeMode::Assemble,
        correspondences: Vec::new(),
        snapshots: Vec::new(),
        joins: Vec::new(),
        handles: Vec::new(),
        exposes: Vec::new(),
        change: None,
        law_module: None,
        before_law: None,
        after_law: None,
        migrate: None,
        max_steps: None,
        from_phase: None,
        to_phase: None,
        require_full_domain: false,
        coarse: None,
        fine: None,
        coeff_target: None,
    };
    for (k, v) in parsed.flags {
        match k {
            "--assemble" => assemble = true,
            "--merge" => {
                merge = true;
                out.handles.extend(v.into_list());
            }
            "--visibility" => visibility = true,
            "--internal-replace" => internal_replace = true,
            "--migrate" => out.migrate = Some(v.into_string()),
            "--compare-reading" => compare_reading = true,
            "--correspondence" => push_csv(&mut out.correspondences, v.as_str()),
            "--snapshot" => push_csv(&mut out.snapshots, v.as_str()),
            "--join" => out.joins.push(v.into_string()),
            "--expose" => push_csv(&mut out.exposes, v.as_str()),
            "--change" => out.change = Some(v.into_string()),
            "--law-module" => out.law_module = Some(v.into_string()),
            "--before-law" => out.before_law = Some(v.into_string()),
            "--after-law" => out.after_law = Some(v.into_string()),
            "--max-steps" => {
                let raw = v.as_str();
                let n = raw.parse::<u64>().map_err(|_| {
                    IrError::usage(
                        "invalid_flag_value",
                        format!("invalid `--max-steps` `{raw}`"),
                    )
                })?;
                out.max_steps = Some(n);
            }
            "--from-phase" => out.from_phase = Some(v.into_string()),
            "--to-phase" => out.to_phase = Some(v.into_string()),
            "--require-full-domain" => out.require_full_domain = true,
            "--coarse" => out.coarse = Some(v.into_string()),
            "--fine" => out.fine = Some(v.into_string()),
            "--coeff-target" => out.coeff_target = Some(v.into_string()),
            _ => unreachable!(),
        }
    }
    let mode_count = usize::from(assemble)
        + usize::from(merge)
        + usize::from(visibility)
        + usize::from(internal_replace)
        + usize::from(out.migrate.is_some())
        + usize::from(compare_reading);
    if mode_count != 1 {
        return Err(IrError::usage(
            "invalid_compose_mode",
            "`archsig compose` requires exactly one mode flag (--assemble|--merge|--visibility|--internal-replace|--migrate|--compare-reading)",
        ));
    }
    out.mode = if assemble {
        ComposeMode::Assemble
    } else if merge {
        ComposeMode::Merge
    } else if visibility {
        ComposeMode::Visibility
    } else if internal_replace {
        ComposeMode::InternalReplace
    } else if out.migrate.is_some() {
        ComposeMode::Migrate
    } else {
        ComposeMode::CompareReading
    };
    if !out.joins.is_empty() && !assemble {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--join` on `archsig compose` requires `--assemble`",
        ));
    }
    if out.law_module.is_some() && !merge {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--law-module` on `archsig compose` requires `--merge`",
        ));
    }
    if (out.before_law.is_some() || out.after_law.is_some()) && !internal_replace {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--before-law` and `--after-law` on `archsig compose` require `--internal-replace`",
        ));
    }
    if (out.max_steps.is_some()
        || out.from_phase.is_some()
        || out.to_phase.is_some()
        || out.require_full_domain)
        && out.migrate.is_none()
    {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--max-steps`, `--from-phase`, `--to-phase`, and `--require-full-domain` require `--migrate`",
        ));
    }
    if (out.coarse.is_some() || out.fine.is_some() || out.coeff_target.is_some())
        && !compare_reading
    {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--coarse`, `--fine`, and `--coeff-target` require `--compare-reading`",
        ));
    }
    if (!out.exposes.is_empty() || out.change.is_some())
        && !(merge || visibility || internal_replace)
    {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--expose` and `--change` on `archsig compose` require `--merge`, `--visibility`, or `--internal-replace`",
        ));
    }
    if !out.correspondences.is_empty() && visibility {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--correspondence` cannot be used with `--visibility`",
        ));
    }
    if out.snapshots.len() > 1 && (merge || visibility || internal_replace || compare_reading) {
        return Err(IrError::usage(
            "conflicting_flags",
            "single-snapshot `compose` mode accepts at most one `--snapshot`",
        ));
    }
    if internal_replace && out.correspondences.len() > 1 {
        return Err(IrError::usage(
            "conflicting_flags",
            "`archsig compose --internal-replace` accepts at most one `--correspondence`",
        ));
    }
    Ok(out)
}

pub(super) fn build_triage_opts(args: &[String]) -> IrResult<TriageOpts> {
    let parsed = parse_with_spec(args, "triage")?;
    let mut out = TriageOpts::default();
    let mut compare_flag = false;
    for (k, v) in parsed.flags {
        match k {
            "--snapshot" => out.snapshot = Some(v.into_string()),
            "--law-module" => out.law_module = Some(v.into_string()),
            "--target" => push_csv(&mut out.targets, v.as_str()),
            "--aliases" => out.aliases = true,
            "--correspondence" => out.correspondence = Some(v.into_string()),
            "--expose" => push_csv(&mut out.exposes, v.as_str()),
            "--context-closed" => out.context_closed = true,
            "--compare" => compare_flag = true,
            _ => unreachable!(),
        }
    }
    if compare_flag {
        if out.aliases
            || out.snapshot.is_some()
            || out.correspondence.is_some()
            || !out.exposes.is_empty()
            || out.context_closed
        {
            return Err(IrError::usage(
                "conflicting_flags",
                "`--compare` on `archsig triage` cannot be combined with `--aliases`, `--snapshot`, `--correspondence`, `--expose`, or `--context-closed`",
            ));
        }
        for pos in parsed.positionals {
            push_csv(&mut out.compare_snapshots, pos.as_str());
        }
        if out.compare_snapshots.len() < 2 {
            return Err(IrError::usage(
                "invalid_flag_value",
                "`archsig triage --compare` requires at least 2 snapshot IDs",
            ));
        }
    } else if let Some(first_pos) = parsed.positionals.first() {
        return Err(unknown_flag_or_pos(first_pos, "triage"));
    }
    if (out.correspondence.is_some() || !out.exposes.is_empty() || out.context_closed)
        && !out.aliases
    {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--correspondence`, `--expose`, and `--context-closed` on `archsig triage` require `--aliases`",
        ));
    }
    Ok(out)
}

pub(super) fn build_plan_obs_opts(args: &[String]) -> IrResult<PlanObsOpts> {
    let parsed = parse_with_spec(args, "plan-obs")?;
    let mut out = PlanObsOpts::default();
    for (k, v) in parsed.flags {
        match k {
            "--from" => out.from_handle = Some(v.into_string()),
            "--on" => out.on_handle = Some(v.into_string()),
            "--snapshot" => out.snapshot = Some(v.into_string()),
            "--target" => push_csv(&mut out.targets, v.as_str()),
            "--interpretation" => out.interpretation = Some(v.into_string()),
            "--change" => out.change = Some(v.into_string()),
            "--adaptive" => out.adaptive = true,
            "--from-trace" => out.from_trace = Some(v.into_string()),
            "--max-state-dim" => out.max_state_dims.push(v.into_string()),
            "--compare" => out.compare = Some(v.into_string()),
            "--check-minimality" => out.check_minimality = true,
            "--check-fibers" => out.check_fibers = true,
            "--expose" => push_csv(&mut out.exposes, v.as_str()),
            "--goal" => {
                let raw = v.into_string();
                archsig_compiler::PlanObsGoal::parse(&raw)?;
                out.goal = Some(raw);
            }
            "--observe" => push_csv_balanced(&mut out.observations, v.as_str()),
            "--max-strata" => {
                let raw = v.as_str();
                let n: usize = raw.parse().map_err(|_| {
                    IrError::usage(
                        "invalid_flag_value",
                        format!("`--max-strata` expects a positive integer >= 1, got `{raw}`"),
                    )
                })?;
                if n == 0 {
                    return Err(IrError::usage(
                        "invalid_flag_value",
                        "`--max-strata` must be >= 1",
                    ));
                }
                out.max_strata = Some(n);
            }
            "--predict" => {
                out.predict_words.push(v.into_string());
            }
            "--test-cases" => out.test_cases = true,
            "--coverage" => out.coverage = true,
            "--op-graph" => out.op_graph = true,
            "--from-diff" => out.from_diff = Some(v.into_string()),
            "--from-tla" => out.from_tla = Some(v.into_string()),
            "--law-module" => out.law_module = Some(v.into_string()),
            _ => unreachable!(),
        }
    }
    if out.test_cases && out.coverage {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--test-cases` and `--coverage` on `archsig plan-obs` cannot be combined",
        ));
    }
    if (out.from_diff.is_some() || out.from_tla.is_some() || out.on_handle.is_some())
        && !out.test_cases
    {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--from-diff`, `--from-tla`, and `--on` on `archsig plan-obs` require `--test-cases`",
        ));
    }
    let tc_src_count = usize::from(out.from_diff.is_some())
        + usize::from(out.from_tla.is_some())
        + usize::from(out.on_handle.is_some());
    if tc_src_count > 1 {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--from-diff`, `--from-tla`, and `--on` on `archsig plan-obs --test-cases` cannot be combined",
        ));
    }
    if out.from_tla.is_some()
        && (out.snapshot.is_some() || !out.targets.is_empty() || out.law_module.is_some())
    {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--from-tla` on `archsig plan-obs --test-cases` derives scope from the TLC handle and cannot be combined with `--snapshot`, `--target`, or `--law-module`",
        ));
    }
    if out.law_module.is_some() && !out.test_cases && !out.coverage && !out.op_graph {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--law-module` on `archsig plan-obs` requires `--test-cases`, `--coverage`, or `--op-graph`",
        ));
    }
    // Note: `--coverage` may optionally accept `--interpretation <ID>` to diagnose fault-hypothesis coverage.
    let mode_count = usize::from(out.from_handle.is_some())
        + usize::from(out.interpretation.is_some() && !out.coverage)
        + usize::from(out.from_trace.is_some())
        + usize::from(out.check_fibers)
        + usize::from(out.test_cases)
        + usize::from(out.coverage)
        + usize::from(out.op_graph);
    if mode_count > 1 {
        return Err(IrError::usage(
            "conflicting_flags",
            "`archsig plan-obs` accepts only one of --from, --interpretation, --from-trace, --check-fibers, --test-cases, --coverage, --op-graph",
        ));
    }
    if out.test_cases
        && (out.interpretation.is_some()
            || out.change.is_some()
            || out.goal.is_some()
            || !out.observations.is_empty()
            || out.adaptive
            || out.max_strata.is_some()
            || !out.exposes.is_empty())
    {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--test-cases` on `archsig plan-obs` cannot be combined with `--interpretation`, `--change`, `--goal`, `--observe`, `--adaptive`, `--max-strata`, or `--expose`",
        ));
    }
    if out.op_graph
        && (out.change.is_some()
            || out.goal.is_some()
            || !out.observations.is_empty()
            || out.adaptive
            || out.max_strata.is_some()
            || !out.targets.is_empty())
    {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--op-graph` on `archsig plan-obs` cannot be combined with `--change`, `--goal`, `--observe`, `--adaptive`, `--max-strata`, or `--target`",
        ));
    }
    if out.adaptive && (out.coverage || (out.interpretation.is_none() && out.from_handle.is_none()))
    {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--adaptive` on `archsig plan-obs` requires `--interpretation` or `--from` (not `--coverage`)",
        ));
    }
    if out.max_strata.is_some()
        && (out.coverage || (out.interpretation.is_none() && out.from_handle.is_none()))
    {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--max-strata` on `archsig plan-obs` requires `--interpretation` or `--from` (not `--coverage`)",
        ));
    }
    let goal_is_repair = out.goal.as_deref() == Some("repair");
    if out.goal.is_some()
        && !out.check_fibers
        && !out.coverage
        && out.interpretation.is_none()
        && out.from_handle.is_none()
    {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--goal` on `archsig plan-obs` requires `--check-fibers`, `--coverage`, `--interpretation`, or `--from`",
        ));
    }
    if goal_is_repair && out.change.is_none() && out.from_handle.is_none() {
        return Err(IrError::usage(
            "missing_change",
            "`--goal repair` on `archsig plan-obs` requires `--change <ChangeQName>`",
        ));
    }
    if !out.observations.is_empty()
        && (out.coverage || (out.interpretation.is_none() && out.from_handle.is_none()))
    {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--observe` on `archsig plan-obs` requires `--interpretation` or `--from` (not `--coverage`)",
        ));
    }
    if out.change.is_some()
        && (out.from_trace.is_some() || ((out.check_fibers || out.coverage) && !goal_is_repair))
    {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--change` on `archsig plan-obs` cannot be combined with `--from-trace`, and with `--check-fibers` or `--coverage` requires `--goal repair`",
        ));
    }
    if (!out.max_state_dims.is_empty()
        || out.compare.is_some()
        || out.check_minimality
        || !out.predict_words.is_empty())
        && out.from_trace.is_none()
    {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--max-state-dim`, `--compare`, `--check-minimality`, and `--predict` require `--from-trace`",
        ));
    }
    let allow_expose = out.check_fibers
        || out.coverage
        || out.op_graph
        || out.interpretation.is_some()
        || out.from_handle.is_some()
        || (out.from_trace.is_some() && out.compare.is_some());
    if !out.exposes.is_empty() && !allow_expose {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--expose` on `archsig plan-obs` requires `--check-fibers`, `--coverage`, `--op-graph`, `--interpretation`, `--from`, or `--from-trace ... --compare ...`",
        ));
    }
    Ok(out)
}
