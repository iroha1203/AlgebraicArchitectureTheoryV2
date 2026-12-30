//! 中核計算コマンド群: `verify`, `solve`, `triage`, `plan-obs`, `diff`, `compose`, `tla export`, `tla ingest`。

use crate::args::{
    ComposeOpts, DiffOpts, GlobalOpts, PlanObsOpts, SolveOpts, TlaExportOpts, TlaIngestOpts,
    TriageOpts, VerifyOpts,
};
use crate::cmd_maint::CmdResult;
use crate::loader::{load_workspace_context_with_mode, read_bounded_utf8, resolve_cli_path};
use archsig_common::control::{Checkpoint, Control};
use archsig_common::fs::reject_symlink_if_exists;
use archsig_compiler::{
    CompileCtx, ComposeMode, ComposeRequest, DiffMode, DiffRequest, PlanObsMode, PlanObsRequest,
    SolveRequest, SolveRequestInput, TriageRequest, VerifyMode, VerifyRequest, ViolationLimit,
    compile_and_run_compose, compile_and_run_diff, compile_and_run_plan_obs,
    compile_and_run_solve_with_jobs, compile_and_run_triage_with_jobs,
    compile_and_run_verify_with_jobs, parse_why_not_assignments,
    stale_anchor_keys_from_lock_report, typecheck_why_not_assignments,
};
use archsig_ir::error::fs_err_to_ir;
use archsig_ir::{IrError, IrResult, UnifiedIr};
use archsig_lang::lock::LockCheckMode;
use archsig_tla::{
    IntBound, TlaExportCtx, TlaExportRequest, TlaIngestCliRequest, TlaOutOptions, run_tla_export,
    run_tla_ingest_cli,
};
use std::collections::BTreeMap;
use std::path::Path;

pub(crate) fn parse_kv_pair(raw: &str, flag: &str) -> IrResult<(String, String)> {
    let (k, v) = raw.split_once('=').ok_or_else(|| {
        IrError::usage(
            "invalid_flag_value",
            format!("{flag} expects KEY=VAL, got `{raw}`"),
        )
    })?;
    Ok((k.trim().to_owned(), v.trim().to_owned()))
}

pub(crate) fn parse_bind_pairs(raws: &[String]) -> IrResult<BTreeMap<String, (String, String)>> {
    let mut map = BTreeMap::new();
    for raw in raws {
        let (param, target) = parse_kv_pair(raw, "--bind")?;
        let target_clean = target.trim_start_matches('@');
        let (snap, subj) = target_clean.split_once('/').ok_or_else(|| {
            IrError::usage(
                "invalid_binding",
                format!("`--bind` expects PARAM=@SNAP/SUBJ, got `{raw}`"),
            )
        })?;
        map.insert(param, (snap.to_owned(), subj.to_owned()));
    }
    Ok(map)
}

pub(crate) fn run_ir_compute<F>(
    cmd_name: &str,
    global: &GlobalOpts,
    cwd: &Path,
    control: &Control,
    stderr: &mut String,
    f: F,
) -> CmdResult
where
    F: FnOnce(
        &UnifiedIr,
        &CompileCtx<'_>,
    ) -> IrResult<(archsig_ir::ResponseEnvelope, archsig_ir::EvidenceDoc)>,
{
    run_ir_compute_for_snapshot(cmd_name, global, cwd, control, stderr, None, f)
}

pub(crate) fn run_ir_compute_for_snapshot<F>(
    cmd_name: &str,
    global: &GlobalOpts,
    cwd: &Path,
    control: &Control,
    stderr: &mut String,
    target_snapshot: Option<&str>,
    f: F,
) -> CmdResult
where
    F: FnOnce(
        &UnifiedIr,
        &CompileCtx<'_>,
    ) -> IrResult<(archsig_ir::ResponseEnvelope, archsig_ir::EvidenceDoc)>,
{
    run_ir_compute_for_snapshot_opts(
        cmd_name,
        global,
        cwd,
        control,
        stderr,
        IrComputeOpts {
            target_snapshot,
            lower_opts: archsig_ir::LowerOptions::default(),
        },
        f,
    )
}

pub(crate) struct IrComputeOpts<'a> {
    pub(crate) target_snapshot: Option<&'a str>,
    pub(crate) lower_opts: archsig_ir::LowerOptions,
}

pub(crate) fn run_ir_compute_for_snapshot_opts<F>(
    cmd_name: &str,
    global: &GlobalOpts,
    cwd: &Path,
    control: &Control,
    stderr: &mut String,
    opts: IrComputeOpts<'_>,
    f: F,
) -> CmdResult
where
    F: FnOnce(
        &UnifiedIr,
        &CompileCtx<'_>,
    ) -> IrResult<(archsig_ir::ResponseEnvelope, archsig_ir::EvidenceDoc)>,
{
    let mut ctx_loaded = crate::loader::load_workspace_context_with_mode_and_snapshot(
        global,
        cwd,
        stderr,
        LockCheckMode::FastFreshness,
        opts.target_snapshot,
    )?;
    if let Err(sig) = control.checkpoint(Checkpoint::Work) {
        return Ok((crate::interrupted_envelope(cmd_name, sig), None, true));
    }
    let ir = ctx_loaded.lower_ir_with_options(control, opts.lower_opts)?;
    let cctx = CompileCtx {
        ir: &ir,
        state_dir: Some(&ctx_loaded.state_dir),
        control,
        no_cache: global.no_cache,
        no_fsync: global.no_fsync,
        source_freshness: ctx_loaded.source_freshness,
    };
    let (env, ev) = f(&ir, &cctx)?;
    Ok((env, Some(ev), true))
}

pub(crate) fn run_verify(
    opts: &VerifyOpts,
    global: &GlobalOpts,
    cwd: &Path,
    control: &Control,
    stderr: &mut String,
) -> CmdResult {
    let bindings = parse_bind_pairs(&opts.bindings)?;
    let mut param_vals = BTreeMap::new();
    for pv in &opts.param_vals {
        let (k, v) = parse_kv_pair(pv, "--param-val")?;
        param_vals.insert(k, v);
    }
    let mode = if let Some(view) = opts.eval_view.clone() {
        VerifyMode::EvalView { view }
    } else if opts.all_words {
        VerifyMode::SafeScheme {
            entity: opts.entity.clone(),
            param_vals,
            dual_probe: opts.dual_probe,
        }
    } else if opts.closed_scope {
        VerifyMode::ClosedScope {
            exposes: opts.exposes.clone(),
            change: opts.change.clone(),
        }
    } else {
        let violation_limit = if opts.all_violations {
            Some(ViolationLimit::All)
        } else {
            opts.max_violations.map(ViolationLimit::UpTo)
        };
        VerifyMode::Invariants { violation_limit }
    };
    let needs_dep_graph = matches!(mode, VerifyMode::SafeScheme { .. });
    let req = VerifyRequest {
        snapshot: opts.snapshot.clone(),
        law_module: opts.law_module.clone(),
        targets: opts.targets.clone(),
        ops: opts.ops.clone(),
        bindings,
        on_handle: opts.on_handle.clone(),
        from_diff: opts.from_diff.clone(),
        baseline_handle: opts.baseline.clone(),
        include_optional: opts.include_optional,
        mode,
    };

    run_ir_compute_for_snapshot_opts(
        "verify",
        global,
        cwd,
        control,
        stderr,
        IrComputeOpts {
            target_snapshot: opts.snapshot.as_deref(),
            lower_opts: archsig_ir::LowerOptions {
                build_dependency_graph: needs_dep_graph,
            },
        },
        |_ir, cctx| compile_and_run_verify_with_jobs(cctx, &req, global.jobs),
    )
}

pub(crate) fn run_solve(
    opts: &SolveOpts,
    global: &GlobalOpts,
    cwd: &Path,
    control: &Control,
    stderr: &mut String,
) -> CmdResult {
    let change = match (&opts.change, &opts.from_handle) {
        (Some(c), _) => c.clone(),
        (None, Some(_)) => String::new(),
        (None, None) => {
            return Err(IrError::usage(
                "missing_change",
                "`archsig solve` requires `--change <ChangeQName>` (or `--from <handle>`)",
            ));
        }
    };
    let bindings = parse_bind_pairs(&opts.bindings)?;
    let mut req_dirs = BTreeMap::new();
    for rd in &opts.req_dirs {
        let (k, v) = parse_kv_pair(rd, "--req-dir")?;
        req_dirs.insert(k, v);
    }
    if opts.why_not.is_empty() {
        let req = SolveRequest::try_from(SolveRequestInput {
            change,
            from_handle: opts.from_handle.clone(),
            on_handle: opts.on_handle.clone(),
            allow_scope: opts.allow_scope.clone(),
            freeze_slots: opts.freeze_slots.clone(),
            snapshot: opts.snapshot.clone(),
            law_module: opts.law_module.clone(),
            targets: opts.targets.clone(),
            bindings,
            diagnose: opts.diagnose,
            optimize: opts.optimize.clone(),
            future_req: opts.future_req.clone(),
            extra_future_reqs: opts.extra_future_reqs.clone(),
            req_dirs,
            compare_laws: opts.compare_laws.clone(),
            rational_relax: opts.rational_relax,
            max_candidates: opts.max_candidates,
            why_not: Vec::new(),
            each_violating: opts.each_violating,
        })?;
        return run_ir_compute_for_snapshot(
            "solve",
            global,
            cwd,
            control,
            stderr,
            opts.snapshot.as_deref(),
            |_ir, cctx| compile_and_run_solve_with_jobs(cctx, &req, global.jobs),
        );
    }

    let parsed_raw = parse_why_not_assignments(&opts.why_not)?;
    let mut ctx_loaded = crate::loader::load_workspace_context_with_mode_and_snapshot(
        global,
        cwd,
        stderr,
        LockCheckMode::FastFreshness,
        opts.snapshot.as_deref(),
    )?;
    if let Err(sig) = control.checkpoint(Checkpoint::Work) {
        return Ok((crate::interrupted_envelope("solve", sig), None, true));
    }
    let ir = ctx_loaded.lower_ir(control)?;
    let why_not = typecheck_why_not_assignments(
        &parsed_raw,
        opts.snapshot.as_deref(),
        &ir,
        &ctx_loaded.bundle.schemas,
    )?;
    let req = SolveRequest::try_from(SolveRequestInput {
        change,
        from_handle: opts.from_handle.clone(),
        on_handle: opts.on_handle.clone(),
        allow_scope: opts.allow_scope.clone(),
        freeze_slots: opts.freeze_slots.clone(),
        snapshot: opts.snapshot.clone(),
        law_module: opts.law_module.clone(),
        targets: opts.targets.clone(),
        bindings,
        diagnose: opts.diagnose,
        optimize: opts.optimize.clone(),
        future_req: opts.future_req.clone(),
        extra_future_reqs: opts.extra_future_reqs.clone(),
        req_dirs,
        compare_laws: opts.compare_laws.clone(),
        rational_relax: opts.rational_relax,
        max_candidates: opts.max_candidates,
        why_not,
        each_violating: opts.each_violating,
    })?;
    let cctx = CompileCtx {
        ir: &ir,
        state_dir: Some(&ctx_loaded.state_dir),
        control,
        no_cache: global.no_cache,
        no_fsync: global.no_fsync,
        source_freshness: ctx_loaded.source_freshness,
    };
    let (env, ev) = compile_and_run_solve_with_jobs(&cctx, &req, global.jobs)?;
    Ok((env, Some(ev), true))
}

pub(crate) fn run_triage(
    opts: &TriageOpts,
    global: &GlobalOpts,
    cwd: &Path,
    control: &Control,
    stderr: &mut String,
) -> CmdResult {
    let req = TriageRequest {
        snapshot: opts.snapshot.clone(),
        law_module: opts.law_module.clone(),
        targets: opts.targets.clone(),
        aliases: opts.aliases,
        correspondence: opts.correspondence.clone(),
        exposes: opts.exposes.clone(),
        context_closed: opts.context_closed,
        compare_snapshots: opts.compare_snapshots.clone(),
    };
    // `--compare` は複数スナップショットを比較するため、先頭 1 件だけでロック鮮度検査を絞らず全アンカーを検証する。
    let snap_for_lock = if !opts.compare_snapshots.is_empty() {
        None
    } else {
        opts.snapshot.as_deref()
    };
    run_ir_compute_for_snapshot(
        "triage",
        global,
        cwd,
        control,
        stderr,
        snap_for_lock,
        |_ir, cctx| compile_and_run_triage_with_jobs(cctx, &req, global.jobs),
    )
}

pub(crate) fn run_plan_obs(
    opts: &PlanObsOpts,
    global: &GlobalOpts,
    cwd: &Path,
    control: &Control,
    stderr: &mut String,
) -> CmdResult {
    let mode_flags = [
        opts.from_handle.is_some(),
        opts.interpretation.is_some() && !opts.coverage,
        opts.from_trace.is_some(),
        opts.check_fibers,
        opts.test_cases,
        opts.coverage,
        opts.op_graph,
    ]
    .into_iter()
    .filter(|b| *b)
    .count();
    if mode_flags > 1 {
        return Err(IrError::usage(
            "conflicting_flags",
            "`archsig plan-obs` accepts only one of --from, --interpretation, --from-trace, --check-fibers, --test-cases, --coverage, --op-graph",
        ));
    }

    let mode = if opts.op_graph {
        PlanObsMode::OpGraph
    } else if opts.test_cases {
        PlanObsMode::TestCases
    } else if opts.coverage {
        PlanObsMode::Coverage
    } else if opts.from_handle.is_some() {
        PlanObsMode::FromHandle
    } else if opts.interpretation.is_some() {
        PlanObsMode::Interpretation
    } else if opts.from_trace.is_some() {
        PlanObsMode::FromTrace
    } else if opts.check_fibers {
        PlanObsMode::CheckFibers
    } else {
        PlanObsMode::Needed
    };

    let mut max_state_dims = BTreeMap::new();
    let mut default_max_state_dim = None;
    for raw in &opts.max_state_dims {
        if let Some((ent, val_s)) = raw.split_once('=') {
            let dim = val_s.parse::<usize>().map_err(|_| {
                IrError::usage(
                    "invalid_flag_value",
                    format!("invalid dim `{val_s}` in `{raw}`"),
                )
            })?;
            max_state_dims.insert(ent.trim().to_owned(), dim);
        } else {
            let dim = raw.parse::<usize>().map_err(|_| {
                IrError::usage(
                    "invalid_flag_value",
                    format!("invalid `--max-state-dim` `{raw}`"),
                )
            })?;
            default_max_state_dim = Some(dim);
        }
    }

    let goal = match opts.goal.as_deref() {
        Some(raw) => Some(archsig_compiler::PlanObsGoal::parse(raw)?),
        None => None,
    };
    let mut observations = Vec::with_capacity(opts.observations.len());
    for raw in &opts.observations {
        observations.push(parse_kv_pair(raw, "--observe")?);
    }

    let req = PlanObsRequest {
        mode,
        from_handle: opts.from_handle.clone(),
        snapshot: opts.snapshot.clone(),
        targets: opts.targets.clone(),
        interpretation: opts.interpretation.clone(),
        change: opts.change.clone(),
        adaptive: opts.adaptive,
        trace: opts.from_trace.clone(),
        max_state_dims,
        default_max_state_dim,
        compare: opts.compare.clone(),
        check_minimality: opts.check_minimality,
        exposes: opts.exposes.clone(),
        goal,
        observations,
        max_strata: opts.max_strata,
        predict_words: opts.predict_words.clone(),
        law_module: opts.law_module.clone(),
        from_diff: opts.from_diff.clone(),
        from_tla: opts.from_tla.clone(),
        on_handle: opts.on_handle.clone(),
    };
    run_ir_compute("plan-obs", global, cwd, control, stderr, |_ir, cctx| {
        compile_and_run_plan_obs(cctx, &req)
    })
}

fn read_bounded_stdin_utf8(
    max_file_bytes: u64,
    flag_label: &str,
    err_code: &str,
) -> IrResult<String> {
    use std::io::Read;
    let mut buf = Vec::new();
    std::io::stdin()
        .take(max_file_bytes.saturating_add(1))
        .read_to_end(&mut buf)
        .map_err(|e| IrError::io_error(format!("failed to read stdin for `{flag_label}`: {e}")))?;
    if buf.len() as u64 > max_file_bytes {
        return Err(IrError::invalid(
            "file_too_large",
            format!(
                "stdin input for `{flag_label}` exceeds `--max-file-bytes` ({max_file_bytes} bytes)"
            ),
        ));
    }
    if buf.contains(&0) {
        return Err(IrError::invalid(
            err_code,
            format!("stdin input for `{flag_label}` contains a NUL byte"),
        ));
    }
    String::from_utf8(buf).map_err(|e| {
        IrError::invalid(
            "invalid_utf8",
            format!("stdin input for `{flag_label}` must be valid UTF-8: {e}"),
        )
    })
}

fn read_changed_paths_from_stdin(max_file_bytes: u64) -> IrResult<Vec<String>> {
    let text = read_bounded_stdin_utf8(max_file_bytes, "--changed -", "invalid_changed_path")?;
    let mut paths = Vec::new();
    for line in text.lines() {
        let trimmed = line.trim();
        if !trimmed.is_empty() {
            paths.push(trimmed.to_owned());
        }
    }
    Ok(paths)
}

fn read_changed_diff_anchors(item: &str, cwd: &Path, max_file_bytes: u64) -> IrResult<Vec<String>> {
    let text = if item == "-" {
        read_bounded_stdin_utf8(max_file_bytes, "--changed-diff -", "invalid_unified_diff")?
    } else {
        let path = resolve_cli_path(cwd, Path::new(item));
        let content = read_bounded_utf8(&path, max_file_bytes)?;
        if content.as_bytes().contains(&0) {
            return Err(IrError::invalid(
                "invalid_unified_diff",
                format!("unified diff file `{item}` contains a NUL byte"),
            ));
        }
        content
    };
    crate::unified_diff::parse_unified_diff_anchors(&text)
}

pub(crate) fn run_diff(
    opts: &DiffOpts,
    global: &GlobalOpts,
    cwd: &Path,
    control: &Control,
    stderr: &mut String,
) -> CmdResult {
    let mut ctx_loaded =
        load_workspace_context_with_mode(global, cwd, stderr, LockCheckMode::FastFreshness)?;
    if let Err(sig) = control.checkpoint(Checkpoint::Work) {
        return Ok((crate::interrupted_envelope("diff", sig), None, true));
    }

    let req = if opts.impact {
        if !opts.snapshots.is_empty() || opts.on_handle.is_some() {
            return Err(IrError::usage(
                "conflicting_flags",
                "`diff --impact` cannot take snapshot arguments or `--on`",
            ));
        }
        let changed = if !opts.changed.is_empty() || !opts.changed_diff.is_empty() {
            let stdin_count = opts.changed.iter().filter(|s| s.as_str() == "-").count()
                + opts
                    .changed_diff
                    .iter()
                    .filter(|s| s.as_str() == "-")
                    .count();
            if stdin_count > 1 {
                return Err(IrError::usage(
                    "duplicate_stdin",
                    "`--changed -` / `--changed-diff -` may read stdin at most once",
                ));
            }
            let mut expanded = Vec::with_capacity(opts.changed.len());
            for item in &opts.changed {
                if item == "-" {
                    expanded.extend(read_changed_paths_from_stdin(global.max_file_bytes)?);
                } else {
                    expanded.push(item.clone());
                }
            }
            for diff_src in &opts.changed_diff {
                expanded.extend(read_changed_diff_anchors(
                    diff_src,
                    cwd,
                    global.max_file_bytes,
                )?);
            }
            expanded
        } else if let Some(rep) = &ctx_loaded.lock_report {
            stale_anchor_keys_from_lock_report(rep)
        } else {
            Vec::new()
        };
        DiffRequest {
            mode: DiffMode::Impact,
            changed_anchors: changed,
            base_snapshot: None,
            target_snapshot: None,
            on_handle: None,
            targets: opts.targets.clone(),
            force_snf_reuse: opts.snf_reuse,
        }
    } else if opts.on_handle.is_some() {
        if opts.snapshots.len() > 1 {
            return Err(IrError::usage(
                "invalid_diff_args",
                "`diff <snap> --on <handle>` accepts at most one snapshot",
            ));
        }
        DiffRequest {
            mode: DiffMode::Snapshots,
            changed_anchors: Vec::new(),
            base_snapshot: opts.snapshots.first().cloned(),
            target_snapshot: None,
            on_handle: opts.on_handle.clone(),
            targets: opts.targets.clone(),
            force_snf_reuse: opts.snf_reuse,
        }
    } else {
        if opts.snapshots.len() != 2 {
            return Err(IrError::usage(
                "invalid_diff_args",
                "`archsig diff` expects `--impact`, `<snap1> <snap2>`, or `<snap1> --on <handle>`",
            ));
        }
        DiffRequest {
            mode: DiffMode::Snapshots,
            changed_anchors: Vec::new(),
            base_snapshot: Some(opts.snapshots[0].clone()),
            target_snapshot: Some(opts.snapshots[1].clone()),
            on_handle: None,
            targets: opts.targets.clone(),
            force_snf_reuse: opts.snf_reuse,
        }
    };

    let ir = ctx_loaded.lower_ir(control)?;
    let cctx = CompileCtx {
        ir: &ir,
        state_dir: Some(&ctx_loaded.state_dir),
        control,
        no_cache: global.no_cache,
        no_fsync: global.no_fsync,
        source_freshness: ctx_loaded.source_freshness,
    };
    let (env, ev) = compile_and_run_diff(&cctx, &req)?;
    Ok((env, Some(ev), true))
}

pub(crate) fn run_compose(
    opts: &ComposeOpts,
    global: &GlobalOpts,
    cwd: &Path,
    control: &Control,
    stderr: &mut String,
) -> CmdResult {
    let req = match opts.mode {
        ComposeMode::Assemble => ComposeRequest::Assemble {
            correspondences: opts.correspondences.clone(),
            snapshots: opts.snapshots.clone(),
            joins: opts.joins.clone(),
        },
        ComposeMode::Merge => ComposeRequest::Merge {
            handles: opts.handles.clone(),
            exposes: opts.exposes.clone(),
            correspondences: opts.correspondences.clone(),
            snapshots: opts.snapshots.clone(),
            change: opts.change.clone(),
            law_module: opts.law_module.clone(),
        },
        ComposeMode::Visibility => ComposeRequest::Visibility {
            exposes: opts.exposes.clone(),
            snapshots: opts.snapshots.clone(),
            change: opts.change.clone(),
        },
        ComposeMode::InternalReplace => ComposeRequest::InternalReplace {
            exposes: opts.exposes.clone(),
            correspondences: opts.correspondences.clone(),
            snapshots: opts.snapshots.clone(),
            change: opts.change.clone(),
            before_law: opts.before_law.clone(),
            after_law: opts.after_law.clone(),
        },
        ComposeMode::Migrate => ComposeRequest::Migrate {
            correspondences: opts.correspondences.clone(),
            snapshots: opts.snapshots.clone(),
            migration: opts.migrate.clone(),
            max_steps: opts.max_steps,
            from_phase: opts.from_phase.clone(),
            to_phase: opts.to_phase.clone(),
            require_full_domain: opts.require_full_domain,
        },
        ComposeMode::CompareReading => ComposeRequest::CompareReading {
            coarse: opts.coarse.clone(),
            fine: opts.fine.clone(),
            correspondences: opts.correspondences.clone(),
            snapshots: opts.snapshots.clone(),
            coeff_target: opts.coeff_target.clone(),
        },
    };

    run_ir_compute("compose", global, cwd, control, stderr, |_ir, cctx| {
        compile_and_run_compose(cctx, &req)
    })
}

pub(crate) fn run_tla_export_cmd(
    opts: &TlaExportOpts,
    global: &GlobalOpts,
    cwd: &Path,
    control: &Control,
    stderr: &mut String,
) -> CmdResult {
    let mut ctx_loaded =
        load_workspace_context_with_mode(global, cwd, stderr, LockCheckMode::FastFreshness)?;
    if let Err(sig) = control.checkpoint(Checkpoint::Work) {
        return Ok((crate::interrupted_envelope("tla export", sig), None, false));
    }
    let ir = ctx_loaded.lower_ir(control)?;

    let raw_out = global.out_dir.as_ref().ok_or_else(|| {
        IrError::usage(
            "missing_out_dir",
            "`archsig tla export` requires `--out <DIR>`",
        )
    })?;
    let out_dir = resolve_cli_path(cwd, raw_out);
    let law_module = match &opts.law_module {
        Some(lm) => lm.clone(),
        None if opts.on_handle.is_some() || opts.from_mapping.is_some() => String::new(),
        None => {
            return Err(IrError::usage(
                "missing_law_module",
                "`archsig tla export` requires `--law-module <Module>` (or `--from-mapping <PATH>`)",
            ));
        }
    };

    let fairness = match opts.fairness.as_deref() {
        None => None,
        Some(raw) => Some(archsig_tla::FairnessMode::parse_str(raw).ok_or_else(|| {
            IrError::usage(
                "invalid_fairness",
                format!("invalid `--fairness {raw}`: expected `weak`, `strong`, or `none`"),
            )
        })?),
    };

    let mut bounds = BTreeMap::new();
    for (k, min, max) in &opts.bounds {
        if bounds.contains_key(k) {
            return Err(IrError::invalid(
                "conflicting_bound",
                format!("duplicate `--bound` for `{k}`"),
            ));
        }
        bounds.insert(
            k.clone(),
            IntBound {
                min: *min,
                max: *max,
            },
        );
    }
    let mut param_bounds = BTreeMap::new();
    for (k, min, max) in &opts.param_bounds {
        if param_bounds.contains_key(k) {
            return Err(IrError::invalid(
                "conflicting_bound",
                format!("duplicate `--param` for `{k}`"),
            ));
        }
        param_bounds.insert(
            k.clone(),
            IntBound {
                min: *min,
                max: *max,
            },
        );
    }

    let target_map_path = global
        .maps
        .first()
        .map(|m| m.display().to_string())
        .or_else(|| ctx_loaded.bundle.workspace.maps.first().cloned());

    let req = TlaExportRequest {
        law_module,
        snapshot: opts.snapshot.clone(),
        subject: if opts.subjects.len() == 1 {
            Some(opts.subjects[0].clone())
        } else {
            None
        },
        subjects: opts.subjects.clone(),
        on_handle: opts.on_handle.clone(),
        module: opts.module.clone(),
        bounds,
        param_bounds,
        ops: opts.ops.clone(),
        state_constraints: opts.state_constraints.clone(),
        eventually: opts.eventually.clone(),
        fairness,
        from_mapping: opts.from_mapping.as_ref().map(|p| resolve_cli_path(cwd, p)),
        check_deadlock_explicit: opts.check_deadlock_explicit,
        check_deadlock: opts.check_deadlock,
        max_file_bytes: global.max_file_bytes,
        target_map_path,
        out_dir,
        out_opts: TlaOutOptions {
            create_parents: global.create_parents,
            overwrite: global.overwrite,
            no_fsync: global.no_fsync,
        },
    };
    let (env, ev) = run_tla_export(
        TlaExportCtx {
            ir: &ir,
            state_dir: Some(&ctx_loaded.state_dir),
            control,
            source_freshness: ctx_loaded.source_freshness,
        },
        &req,
    )?;
    // `tla export` は `--out DIR` 自体に `.tla` / `.cfg` / `tla-mapping.json` を書き出すため `publish_out_bundle = false`
    Ok((env, Some(ev), false))
}

pub(crate) fn run_tla_ingest_cmd(
    opts: &TlaIngestOpts,
    global: &GlobalOpts,
    cwd: &Path,
    control: &Control,
    stderr: &mut String,
) -> CmdResult {
    if global.locked {
        return Err(IrError::invalid(
            "lock_stale",
            "`--locked` forbids modifying `.archmap` and `archsig.lock` via `archsig tla ingest`",
        ));
    }
    let mapping_raw = opts.mapping.as_ref().ok_or_else(|| {
        IrError::usage(
            "missing_mapping",
            "`archsig tla ingest` requires `--mapping <PATH>`",
        )
    })?;
    let log_raw = opts.tlc_log.as_ref().ok_or_else(|| {
        IrError::usage(
            "missing_tlc_log",
            "`archsig tla ingest` requires `--tlc-log <PATH>`",
        )
    })?;
    let raw_map = match global.maps.as_slice() {
        [] => None,
        [single] => Some(single.as_path()),
        _ => {
            return Err(IrError::usage(
                "ambiguous_map",
                "`archsig tla ingest` accepts exactly one `--map <PATH>`",
            ));
        }
    };
    let default_ws = cwd.join("archsig.workspace");
    let workspace_path = if let Some(wp) = &global.workspace {
        Some(resolve_cli_path(cwd, wp))
    } else {
        reject_symlink_if_exists(&default_ws).map_err(fs_err_to_ir)?;
        if default_ws.exists() {
            Some(default_ws)
        } else {
            None
        }
    };

    let root_dir = global.root.as_ref().map(|r| resolve_cli_path(cwd, r));
    let base_dir = workspace_path
        .as_deref()
        .and_then(|p| p.parent())
        .filter(|p| !p.as_os_str().is_empty())
        .map(Path::to_path_buf)
        .or_else(|| root_dir.clone())
        .unwrap_or_else(|| cwd.to_path_buf());
    let state_dir = base_dir.join(".archsig");

    if let Err(sig) = control.checkpoint(Checkpoint::Work) {
        return Ok((crate::interrupted_envelope("tla ingest", sig), None, true));
    }
    if global.verbose {
        stderr.push_str(&format!(
            "[archsig] tla ingest mapping=`{}` log=`{}`\n",
            mapping_raw.display(),
            log_raw.display()
        ));
    }

    let req = TlaIngestCliRequest {
        cwd,
        raw_map,
        mapping_path: resolve_cli_path(cwd, mapping_raw),
        tlc_log_path: resolve_cli_path(cwd, log_raw),
        workspace_path,
        root_dir,
        state_dir: Some(state_dir),
        snapshot_id: opts.snapshot.clone(),
        record_entity: opts.record_entity.clone(),
        record_subject: opts.record_subject.clone(),
        out_opts: TlaOutOptions {
            create_parents: global.create_parents,
            overwrite: global.overwrite,
            no_fsync: global.no_fsync,
        },
        limits: global.limits.clone(),
        no_root: global.no_root,
        max_file_bytes: global.max_file_bytes,
    };
    let (env, ev) = run_tla_ingest_cli(&req, control)?;
    Ok((env, Some(ev), true))
}
