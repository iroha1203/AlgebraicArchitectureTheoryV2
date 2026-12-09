//! サブコマンド固有の引数パーサ補助。

use crate::args::{
    ComposeOpts, DiffOpts, ExplainOpts, FmtOpts, GlobalOpts, InitOpts, LockMode, LockOpts,
    PlanObsOpts, RecordOpts, ShowOpts, SolveOpts, StatusOpts, TlaExportOpts, TlaIngestOpts,
    TriageOpts, VerifyOpts,
};
use archsig_ir::{IrError, IrResult};
use std::path::PathBuf;

pub(crate) fn split_flag_token(tok: &str) -> (&str, Option<&str>) {
    if tok.starts_with("--")
        && let Some((k, v)) = tok.split_once('=')
    {
        return (k, Some(v));
    }
    (tok, None)
}

pub(crate) fn reject_inline_val(flag: &str, inline: Option<&str>) -> IrResult<()> {
    if let Some(v) = inline {
        return Err(IrError::usage(
            "unexpected_flag_value",
            format!("flag `{flag}` does not accept a value (`={v}`)"),
        ));
    }
    Ok(())
}

pub(crate) fn next_val(
    args: &[String],
    idx: &mut usize,
    inline: Option<&str>,
    flag: &str,
) -> IrResult<String> {
    if let Some(v) = inline {
        *idx += 1;
        return Ok(v.to_owned());
    }
    if *idx + 1 >= args.len() {
        return Err(IrError::usage(
            "missing_flag_value",
            format!("flag `{flag}` requires a value"),
        ));
    }
    let val = args[*idx + 1].clone();
    *idx += 2;
    Ok(val)
}

fn push_csv_balanced(dst: &mut Vec<String>, raw: &str) {
    let mut depth = 0usize;
    let mut in_str = false;
    let mut escaped = false;
    let mut start = 0usize;
    for (idx, ch) in raw.char_indices() {
        if in_str {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_str = false;
            }
            continue;
        }
        match ch {
            '"' => in_str = true,
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                let t = raw[start..idx].trim();
                if !t.is_empty() {
                    dst.push(t.to_owned());
                }
                start = idx + 1;
            }
            _ => {}
        }
    }
    let tail = raw[start..].trim();
    if !tail.is_empty() {
        dst.push(tail.to_owned());
    }
}

fn push_csv(dst: &mut Vec<String>, raw: &str) {
    for part in raw.split(',') {
        let t = part.trim();
        if !t.is_empty() {
            dst.push(t.to_owned());
        }
    }
}

pub(crate) fn parse_bound_kv(raw: &str, flag: &str) -> IrResult<(String, i64, i64)> {
    let (key, range) = raw.split_once('=').ok_or_else(|| {
        IrError::usage("invalid_bound_arg", format!("{flag} expects KEY=MIN..MAX"))
    })?;
    let (min_s, max_s) = range
        .split_once("..")
        .ok_or_else(|| IrError::usage("invalid_bound_arg", format!("{flag} expects MIN..MAX")))?;
    let min = min_s.parse::<i64>().map_err(|_| {
        IrError::usage(
            "invalid_bound_arg",
            format!("invalid integer bound min `{min_s}`"),
        )
    })?;
    let max = max_s.parse::<i64>().map_err(|_| {
        IrError::usage(
            "invalid_bound_arg",
            format!("invalid integer bound max `{max_s}`"),
        )
    })?;
    Ok((key.to_owned(), min, max))
}

fn unknown_flag_or_pos(tok: &str, cmd: &str) -> IrError {
    if tok.starts_with('-') {
        IrError::usage("unknown_flag", format!("unknown flag `{tok}` for `{cmd}`"))
    } else {
        IrError::usage(
            "unexpected_arg",
            format!("unexpected positional argument `{tok}` for `{cmd}`"),
        )
    }
}

pub(crate) fn parse_init_args(args: &[String]) -> IrResult<InitOpts> {
    let mut out = InitOpts::default();
    let mut i = 0;
    while i < args.len() {
        let (k, iv) = split_flag_token(&args[i]);
        match k {
            "--name" => out.name = Some(next_val(args, &mut i, iv, k)?),
            "--dir" => out.dir = Some(PathBuf::from(next_val(args, &mut i, iv, k)?)),
            other => return Err(unknown_flag_or_pos(other, "init")),
        }
    }
    Ok(out)
}

pub(crate) fn parse_fmt_args(args: &[String]) -> IrResult<FmtOpts> {
    let mut out = FmtOpts::default();
    for tok in args {
        let (k, iv) = split_flag_token(tok);
        if k == "--check" {
            reject_inline_val(k, iv)?;
            out.check = true;
        } else if k.starts_with('-') {
            return Err(unknown_flag_or_pos(k, "fmt"));
        } else {
            out.paths.push(PathBuf::from(tok));
        }
    }
    Ok(out)
}

pub(crate) fn parse_lock_args(args: &[String]) -> IrResult<LockOpts> {
    let mut out = LockOpts::default();
    let mut mode_set = false;
    let mut set_mode = |m: LockMode| -> IrResult<()> {
        if mode_set {
            return Err(IrError::usage(
                "conflicting_flags",
                "`archsig lock` accepts at most one of --check, --relocate, --rehash",
            ));
        }
        mode_set = true;
        out.mode = m;
        Ok(())
    };
    let mut i = 0;
    while i < args.len() {
        let (k, iv) = split_flag_token(&args[i]);
        match k {
            "--check" => {
                reject_inline_val(k, iv)?;
                set_mode(LockMode::Check)?;
                i += 1;
            }
            "--relocate" => {
                reject_inline_val(k, iv)?;
                set_mode(LockMode::Relocate)?;
                i += 1;
            }
            "--rehash" => {
                reject_inline_val(k, iv)?;
                set_mode(LockMode::Rehash)?;
                i += 1;
            }
            "--anchor" => out.anchor = Some(next_val(args, &mut i, iv, k)?),
            other => return Err(unknown_flag_or_pos(other, "lock")),
        }
    }
    if out.anchor.is_some() && out.mode != LockMode::Rehash {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--anchor` can only be used with `archsig lock --rehash`",
        ));
    }
    Ok(out)
}

pub(crate) fn parse_status_args(args: &[String], global: &GlobalOpts) -> IrResult<StatusOpts> {
    let mut out = StatusOpts::default();
    for a in args {
        let (k, iv) = split_flag_token(a);
        if k == "--freshness" {
            reject_inline_val(k, iv)?;
            out.freshness = true;
        } else {
            return Err(unknown_flag_or_pos(k, "status"));
        }
    }
    if out.freshness && global.no_root {
        return Err(IrError::usage(
            "conflicting_flags",
            "`archsig status --freshness` cannot be combined with `--no-root`",
        ));
    }
    Ok(out)
}

pub(crate) fn parse_show_args(args: &[String]) -> IrResult<ShowOpts> {
    parse_handle_inspect_args(args, "show", true)
}

pub(crate) fn parse_explain_args(args: &[String]) -> IrResult<ExplainOpts> {
    let parsed = parse_handle_inspect_args(args, "explain", false)?;
    Ok(ExplainOpts {
        handle: parsed.handle,
        candidate: parsed.candidate,
    })
}

fn parse_handle_inspect_args(
    args: &[String],
    cmd_name: &str,
    allow_evidence: bool,
) -> IrResult<ShowOpts> {
    let mut out = ShowOpts::default();
    let mut hash_candidate: Option<usize> = None;
    let mut flag_candidate: Option<usize> = None;
    let mut i = 0;
    while i < args.len() {
        let (k, iv) = split_flag_token(&args[i]);
        match k {
            "--evidence" if allow_evidence => {
                reject_inline_val(k, iv)?;
                out.evidence = true;
                i += 1;
            }
            "--candidate" => {
                if flag_candidate.is_some() || hash_candidate.is_some() {
                    return Err(IrError::usage(
                        "conflicting_flags",
                        "`--candidate` cannot be repeated or combined with `<handle>#<idx>`",
                    ));
                }
                let v = next_val(args, &mut i, iv, k)?;
                if (v.len() > 1 && v.starts_with('0')) || v.starts_with('+') {
                    return Err(IrError::usage(
                        "invalid_candidate",
                        format!("non-canonical candidate index `{v}`"),
                    ));
                }
                let idx = v.parse::<usize>().map_err(|_| {
                    IrError::usage("invalid_candidate", format!("invalid index `{v}`"))
                })?;
                flag_candidate = Some(idx);
            }
            tok if !tok.starts_with('-') && out.handle.is_empty() => {
                let href = archsig_ir::store::HandleRef::parse(tok)?;
                out.handle = href.handle;
                if let Some(idx) = href.candidate_index {
                    if flag_candidate.is_some() {
                        return Err(IrError::usage(
                            "conflicting_flags",
                            "`<handle>#<idx>` cannot be combined with `--candidate`",
                        ));
                    }
                    hash_candidate = Some(idx);
                }
                i += 1;
            }
            other => return Err(unknown_flag_or_pos(other, cmd_name)),
        }
    }
    if out.handle.is_empty() {
        return Err(IrError::usage(
            "missing_handle",
            format!("`archsig {cmd_name} <handle>` requires a handle id"),
        ));
    }
    out.candidate = hash_candidate.or(flag_candidate);
    Ok(out)
}

pub(crate) fn parse_record_args(args: &[String]) -> IrResult<RecordOpts> {
    let mut out = RecordOpts::default();
    let mut i = 0;
    while i < args.len() {
        let (k, iv) = split_flag_token(&args[i]);
        match k {
            "--batch" => out.batch = Some(next_val(args, &mut i, iv, k)?),
            "--snapshot" => out.snapshot = Some(next_val(args, &mut i, iv, k)?),
            "--extends" => out.extends = Some(next_val(args, &mut i, iv, k)?),
            "--origin" => out.origin = Some(next_val(args, &mut i, iv, k)?),
            "--mode" => out.mode = Some(next_val(args, &mut i, iv, k)?),
            "--via" => out.via = Some(next_val(args, &mut i, iv, k)?),
            "--at" => out.at = Some(next_val(args, &mut i, iv, k)?),
            "--note" => out.note = Some(next_val(args, &mut i, iv, k)?),
            "--subject" => out.subject = Some(next_val(args, &mut i, iv, k)?),
            "--owned-by" => out.owned_by = Some(next_val(args, &mut i, iv, k)?),
            "--set" => out.sets.push(next_val(args, &mut i, iv, k)?),
            "--candidate" => {
                reject_inline_val(k, iv)?;
                out.candidate = true;
                i += 1;
            }
            "--alias" => out.aliases.push(next_val(args, &mut i, iv, k)?),
            "--complete" => out.completes.push(next_val(args, &mut i, iv, k)?),
            "--remove" => {
                // 2 トークン（例 `--remove candidate inv.cap` or `--remove subject x` or `--remove field x.y`）
                if let Some(v) = iv {
                    out.removes.push(v.to_owned());
                    i += 1;
                } else {
                    let kind = next_val(args, &mut i, None, "--remove")?;
                    if i >= args.len() || args[i].starts_with('-') {
                        return Err(IrError::usage(
                            "missing_flag_value",
                            "`--remove` expects KIND TARGET",
                        ));
                    }
                    let target = args[i].clone();
                    i += 1;
                    out.removes.push(format!("{kind} {target}"));
                }
            }
            "--interpretation" => out.interpretation = Some(next_val(args, &mut i, iv, k)?),
            "--on" => out.on = Some(next_val(args, &mut i, iv, k)?),
            "--branch" => out.branch = Some(next_val(args, &mut i, iv, k)?),
            "--where" => out.where_expr = Some(next_val(args, &mut i, iv, k)?),
            "--param" => out.branch_params.push(next_val(args, &mut i, iv, k)?),
            "--trace" => out.trace = Some(next_val(args, &mut i, iv, k)?),
            "--observing" => out.observing = Some(next_val(args, &mut i, iv, k)?),
            "--entry" => out.entries.push(next_val(args, &mut i, iv, k)?),
            other => return Err(unknown_flag_or_pos(other, "record")),
        }
    }
    Ok(out)
}

pub(crate) fn parse_verify_args(args: &[String]) -> IrResult<VerifyOpts> {
    let mut out = VerifyOpts::default();
    let mut i = 0;
    while i < args.len() {
        let (k, iv) = split_flag_token(&args[i]);
        match k {
            "--snapshot" => out.snapshot = Some(next_val(args, &mut i, iv, k)?),
            "--target" | "--targets" => push_csv(&mut out.targets, &next_val(args, &mut i, iv, k)?),
            "--eval" => out.eval_view = Some(next_val(args, &mut i, iv, k)?),
            "--bind" => out.bindings.push(next_val(args, &mut i, iv, k)?),
            "--on" => out.on_handle = Some(next_val(args, &mut i, iv, k)?),
            "--all-words" => {
                reject_inline_val(k, iv)?;
                out.all_words = true;
                i += 1;
            }
            "--entity" => out.entity = Some(next_val(args, &mut i, iv, k)?),
            "--param-val" => out.param_vals.push(next_val(args, &mut i, iv, k)?),
            "--dual-probe" => {
                reject_inline_val(k, iv)?;
                out.dual_probe = true;
                i += 1;
            }
            "--closed-scope" => {
                reject_inline_val(k, iv)?;
                out.closed_scope = true;
                i += 1;
            }
            "--expose" => push_csv(&mut out.exposes, &next_val(args, &mut i, iv, k)?),
            "--change" => out.change = Some(next_val(args, &mut i, iv, k)?),
            "--max-violations" => {
                let raw = next_val(args, &mut i, iv, k)?;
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
            "--all-violations" => {
                reject_inline_val(k, iv)?;
                out.all_violations = true;
                i += 1;
            }
            other => return Err(unknown_flag_or_pos(other, "verify")),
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
    if (!out.exposes.is_empty() || out.change.is_some()) && !out.closed_scope {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--expose` and `--change` on `archsig verify` require `--closed-scope`",
        ));
    }
    if (out.entity.is_some() || !out.param_vals.is_empty() || out.dual_probe) && !out.all_words {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--entity`, `--param-val`, and `--dual-probe` on `archsig verify` require `--all-words`",
        ));
    }
    if out.on_handle.is_some() && (out.all_words || out.closed_scope) {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--on` on `archsig verify` cannot be combined with `--all-words` or `--closed-scope`",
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
    Ok(out)
}

pub(crate) fn parse_solve_args(args: &[String]) -> IrResult<SolveOpts> {
    let mut out = SolveOpts::default();
    let mut i = 0;
    while i < args.len() {
        let (k, iv) = split_flag_token(&args[i]);
        match k {
            "--change" => out.change = Some(next_val(args, &mut i, iv, k)?),
            "--snapshot" => out.snapshot = Some(next_val(args, &mut i, iv, k)?),
            "--target" | "--targets" => push_csv(&mut out.targets, &next_val(args, &mut i, iv, k)?),
            "--bind" => out.bindings.push(next_val(args, &mut i, iv, k)?),
            "--diagnose" => {
                reject_inline_val(k, iv)?;
                out.diagnose = true;
                i += 1;
            }
            "--optimize" => {
                let raw = next_val(args, &mut i, iv, k)?;
                if raw.trim().is_empty() || raw.split(',').any(|p| p.trim().is_empty()) {
                    return Err(IrError::usage(
                        "invalid_flag_value",
                        "`--optimize` requires comma-separated axes (`scope`, `cost`)",
                    ));
                }
                push_csv(&mut out.optimize, &raw);
            }
            "--future-req" => out.future_req = Some(next_val(args, &mut i, iv, k)?),
            "--req-dir" => push_csv(&mut out.req_dirs, &next_val(args, &mut i, iv, k)?),
            "--compare-law" => push_csv(&mut out.compare_laws, &next_val(args, &mut i, iv, k)?),
            "--rational-relax" => {
                reject_inline_val(k, iv)?;
                out.rational_relax = true;
                i += 1;
            }
            "--max-candidates" => {
                let v = next_val(args, &mut i, iv, k)?;
                let n = v.parse::<usize>().map_err(|_| {
                    IrError::usage("invalid_flag_value", format!("invalid count `{v}`"))
                })?;
                if n == 0 {
                    return Err(IrError::usage(
                        "invalid_flag_value",
                        "`--max-candidates` must be >= 1",
                    ));
                }
                out.max_candidates = Some(n);
            }
            "--why-not" => push_csv_balanced(&mut out.why_not, &next_val(args, &mut i, iv, k)?),
            other => return Err(unknown_flag_or_pos(other, "solve")),
        }
    }
    if out.change.is_none() {
        return Err(IrError::usage(
            "missing_change",
            "`archsig solve` requires `--change <ChangeQName>`",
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
    let mut seen_axes = std::collections::BTreeSet::new();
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
    if out.future_req.is_some()
        && (out.diagnose
            || !out.optimize.is_empty()
            || out.rational_relax
            || out.max_candidates.is_some())
    {
        return Err(IrError::usage(
            "conflicting_flags",
            "`archsig solve --future-req` cannot combine with `--diagnose`, `--optimize`, `--rational-relax`, or `--max-candidates`",
        ));
    }
    if !out.optimize.is_empty() && out.rational_relax {
        return Err(IrError::usage(
            "conflicting_flags",
            "`archsig solve` cannot combine `--optimize` with `--rational-relax`",
        ));
    }
    if out.future_req.is_none() && (!out.req_dirs.is_empty() || !out.compare_laws.is_empty()) {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--req-dir` and `--compare-law` on `archsig solve` require `--future-req`",
        ));
    }
    Ok(out)
}

pub(crate) fn parse_compose_args(args: &[String]) -> IrResult<ComposeOpts> {
    use archsig_compiler::ComposeMode;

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
    let mut i = 0;
    while i < args.len() {
        let (k, iv) = split_flag_token(&args[i]);
        match k {
            "--assemble" => {
                reject_inline_val(k, iv)?;
                assemble = true;
                i += 1;
            }
            "--merge" => {
                reject_inline_val(k, iv)?;
                merge = true;
                i += 1;
                while i < args.len() && !args[i].starts_with('-') {
                    push_csv(&mut out.handles, &args[i]);
                    i += 1;
                }
            }
            "--visibility" => {
                reject_inline_val(k, iv)?;
                visibility = true;
                i += 1;
            }
            "--internal-replace" => {
                reject_inline_val(k, iv)?;
                internal_replace = true;
                i += 1;
            }
            "--migrate" => out.migrate = Some(next_val(args, &mut i, iv, k)?),
            "--compare-reading" => {
                reject_inline_val(k, iv)?;
                compare_reading = true;
                i += 1;
            }
            "--correspondence" => {
                push_csv(&mut out.correspondences, &next_val(args, &mut i, iv, k)?)
            }
            "--snapshots" | "--snapshot" => {
                push_csv(&mut out.snapshots, &next_val(args, &mut i, iv, k)?)
            }
            "--join" => out.joins.push(next_val(args, &mut i, iv, k)?),
            "--expose" => push_csv(&mut out.exposes, &next_val(args, &mut i, iv, k)?),
            "--change" => out.change = Some(next_val(args, &mut i, iv, k)?),
            "--before-law" => out.before_law = Some(next_val(args, &mut i, iv, k)?),
            "--after-law" => out.after_law = Some(next_val(args, &mut i, iv, k)?),
            "--max-steps" => {
                let v = next_val(args, &mut i, iv, k)?;
                let n = v.parse::<u64>().map_err(|_| {
                    IrError::usage("invalid_flag_value", format!("invalid `--max-steps` `{v}`"))
                })?;
                out.max_steps = Some(n);
            }
            "--from-phase" => out.from_phase = Some(next_val(args, &mut i, iv, k)?),
            "--to-phase" => out.to_phase = Some(next_val(args, &mut i, iv, k)?),
            "--require-full-domain" => {
                reject_inline_val(k, iv)?;
                out.require_full_domain = true;
                i += 1;
            }
            "--coarse" => out.coarse = Some(next_val(args, &mut i, iv, k)?),
            "--fine" => out.fine = Some(next_val(args, &mut i, iv, k)?),
            "--coeff-target" => out.coeff_target = Some(next_val(args, &mut i, iv, k)?),
            other => return Err(unknown_flag_or_pos(other, "compose")),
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

pub(crate) fn parse_triage_args(args: &[String]) -> IrResult<TriageOpts> {
    let mut out = TriageOpts::default();
    let mut i = 0;
    while i < args.len() {
        let (k, iv) = split_flag_token(&args[i]);
        match k {
            "--snapshot" => out.snapshot = Some(next_val(args, &mut i, iv, k)?),
            "--target" | "--targets" => push_csv(&mut out.targets, &next_val(args, &mut i, iv, k)?),
            "--aliases" => {
                reject_inline_val(k, iv)?;
                out.aliases = true;
                i += 1;
            }
            "--correspondence" => out.correspondence = Some(next_val(args, &mut i, iv, k)?),
            "--expose" => push_csv(&mut out.exposes, &next_val(args, &mut i, iv, k)?),
            "--context-closed" => {
                reject_inline_val(k, iv)?;
                out.context_closed = true;
                i += 1;
            }
            other => return Err(unknown_flag_or_pos(other, "triage")),
        }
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

pub(crate) fn parse_plan_obs_args(args: &[String]) -> IrResult<PlanObsOpts> {
    let mut out = PlanObsOpts::default();
    let mut i = 0;
    while i < args.len() {
        let (k, iv) = split_flag_token(&args[i]);
        match k {
            "--from" => out.from_handle = Some(next_val(args, &mut i, iv, k)?),
            "--snapshot" => out.snapshot = Some(next_val(args, &mut i, iv, k)?),
            "--target" | "--targets" => push_csv(&mut out.targets, &next_val(args, &mut i, iv, k)?),
            "--interpretation" => out.interpretation = Some(next_val(args, &mut i, iv, k)?),
            "--change" => out.change = Some(next_val(args, &mut i, iv, k)?),
            "--adaptive" => {
                reject_inline_val(k, iv)?;
                out.adaptive = true;
                i += 1;
            }
            "--from-trace" => out.from_trace = Some(next_val(args, &mut i, iv, k)?),
            "--max-state-dim" => out.max_state_dims.push(next_val(args, &mut i, iv, k)?),
            "--compare" => out.compare = Some(next_val(args, &mut i, iv, k)?),
            "--check-minimality" => {
                reject_inline_val(k, iv)?;
                out.check_minimality = true;
                i += 1;
            }
            "--check-fibers" => {
                reject_inline_val(k, iv)?;
                out.check_fibers = true;
                i += 1;
            }
            "--expose" => push_csv(&mut out.exposes, &next_val(args, &mut i, iv, k)?),
            other => return Err(unknown_flag_or_pos(other, "plan-obs")),
        }
    }
    let mode_count = usize::from(out.from_handle.is_some())
        + usize::from(out.interpretation.is_some())
        + usize::from(out.from_trace.is_some())
        + usize::from(out.check_fibers);
    if mode_count > 1 {
        return Err(IrError::usage(
            "conflicting_flags",
            "`archsig plan-obs` accepts only one of --from, --interpretation, --from-trace, --check-fibers",
        ));
    }
    if out.adaptive && out.interpretation.is_none() {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--adaptive` on `archsig plan-obs` requires `--interpretation`",
        ));
    }
    if out.change.is_some() && (out.from_trace.is_some() || out.check_fibers) {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--change` on `archsig plan-obs` cannot be combined with `--from-trace` or `--check-fibers`",
        ));
    }
    if (!out.max_state_dims.is_empty() || out.compare.is_some() || out.check_minimality)
        && out.from_trace.is_none()
    {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--max-state-dim`, `--compare`, and `--check-minimality` require `--from-trace`",
        ));
    }
    let allow_expose = out.check_fibers || (out.from_trace.is_some() && out.compare.is_some());
    if !out.exposes.is_empty() && !allow_expose {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--expose` on `archsig plan-obs` requires `--check-fibers` or `--from-trace ... --compare ...`",
        ));
    }
    Ok(out)
}

pub(crate) fn parse_diff_args(args: &[String]) -> IrResult<DiffOpts> {
    let mut out = DiffOpts::default();
    let mut i = 0;
    while i < args.len() {
        let (k, iv) = split_flag_token(&args[i]);
        match k {
            "--impact" => {
                reject_inline_val(k, iv)?;
                out.impact = true;
                i += 1;
            }
            "--changed" => push_csv(&mut out.changed, &next_val(args, &mut i, iv, k)?),
            "--on" => out.on_handle = Some(next_val(args, &mut i, iv, k)?),
            "--target" | "--targets" => push_csv(&mut out.targets, &next_val(args, &mut i, iv, k)?),
            "--snf-reuse" => {
                reject_inline_val(k, iv)?;
                out.snf_reuse = true;
                i += 1;
            }
            tok if !tok.starts_with('-') => {
                out.snapshots.push(tok.to_owned());
                i += 1;
            }
            other => return Err(unknown_flag_or_pos(other, "diff")),
        }
    }
    if !out.changed.is_empty() && !out.impact {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--changed` on `archsig diff` requires `--impact`",
        ));
    }
    if out.impact && (out.snf_reuse || !out.snapshots.is_empty() || out.on_handle.is_some()) {
        return Err(IrError::usage(
            "conflicting_flags",
            "`archsig diff --impact` cannot be combined with `--snf-reuse`, `--on`, or snapshot arguments",
        ));
    }
    Ok(out)
}

pub(crate) fn parse_tla_export_args(
    args: &[String],
    global: &GlobalOpts,
) -> IrResult<TlaExportOpts> {
    let mut out = TlaExportOpts::default();
    let mut i = 0;
    while i < args.len() {
        let (k, iv) = split_flag_token(&args[i]);
        match k {
            "--law-module" => out.law_module = Some(next_val(args, &mut i, iv, k)?),
            "--snapshot" => out.snapshot = Some(next_val(args, &mut i, iv, k)?),
            "--subject" => out.subject = Some(next_val(args, &mut i, iv, k)?),
            "--on" => out.on_handle = Some(next_val(args, &mut i, iv, k)?),
            "--module" => out.module = Some(next_val(args, &mut i, iv, k)?),
            "--bound" => {
                let raw = next_val(args, &mut i, iv, k)?;
                out.bounds.push(parse_bound_kv(&raw, "--bound")?);
            }
            "--param" => {
                let raw = next_val(args, &mut i, iv, k)?;
                out.param_bounds.push(parse_bound_kv(&raw, "--param")?);
            }
            "--check-deadlock" => {
                out.check_deadlock_set = true;
                if let Some(v) = iv {
                    out.check_deadlock = match v {
                        "true" => true,
                        "false" => false,
                        _ => {
                            return Err(IrError::usage(
                                "invalid_flag_value",
                                format!("--check-deadlock expects true|false, got `{v}`"),
                            ));
                        }
                    };
                    i += 1;
                } else if i + 1 < args.len() && matches!(args[i + 1].as_str(), "true" | "false") {
                    out.check_deadlock = args[i + 1] == "true";
                    i += 2;
                } else {
                    out.check_deadlock = true;
                    i += 1;
                }
            }
            "--no-check-deadlock" => {
                reject_inline_val(k, iv)?;
                out.no_check_deadlock_set = true;
                out.check_deadlock = false;
                i += 1;
            }
            other => return Err(unknown_flag_or_pos(other, "tla export")),
        }
    }
    if out.check_deadlock_set && out.no_check_deadlock_set {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--check-deadlock` and `--no-check-deadlock` cannot both be specified",
        ));
    }
    if out.law_module.is_none() {
        return Err(IrError::usage(
            "missing_law_module",
            "`archsig tla export` requires `--law-module <Module>`",
        ));
    }
    if global.out_dir.is_none() {
        return Err(IrError::usage(
            "missing_out_dir",
            "`archsig tla export` requires `--out <DIR>`",
        ));
    }
    Ok(out)
}

pub(crate) fn parse_tla_ingest_args(args: &[String]) -> IrResult<TlaIngestOpts> {
    let mut out = TlaIngestOpts::default();
    let mut i = 0;
    while i < args.len() {
        let (k, iv) = split_flag_token(&args[i]);
        match k {
            "--mapping" => out.mapping = Some(PathBuf::from(next_val(args, &mut i, iv, k)?)),
            "--tlc-log" => out.tlc_log = Some(PathBuf::from(next_val(args, &mut i, iv, k)?)),
            "--snapshot" => out.snapshot = Some(next_val(args, &mut i, iv, k)?),
            "--record-entity" => out.record_entity = Some(next_val(args, &mut i, iv, k)?),
            "--record-subject" => out.record_subject = Some(next_val(args, &mut i, iv, k)?),
            other => return Err(unknown_flag_or_pos(other, "tla ingest")),
        }
    }
    if out.mapping.is_none() || out.tlc_log.is_none() {
        return Err(IrError::usage(
            "missing_tla_inputs",
            "`archsig tla ingest` requires `--mapping <PATH>` and `--tlc-log <PATH>`",
        ));
    }
    Ok(out)
}
