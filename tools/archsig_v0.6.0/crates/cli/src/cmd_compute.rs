//! 中核計算コマンド群: `verify`, `solve`, `triage`, `plan-obs`, `diff`。

use crate::args::{DiffOpts, GlobalOpts, PlanObsOpts, SolveOpts, TriageOpts, VerifyOpts};
use crate::cmd_maint::CmdResult;
use crate::loader::load_workspace_context_with_mode;
use archsig_common::control::{Checkpoint, Control};
use archsig_compiler::CompileCtx;
use archsig_compiler::{
    DiffMode, DiffRequest, PlanObsMode, PlanObsRequest, SolveRequest, SolveRequestInput,
    TriageRequest, VerifyMode, VerifyRequest, ViolationLimit, WhyNotAssignment,
    compile_and_run_diff, compile_and_run_plan_obs, compile_and_run_solve,
    compile_and_run_triage_with_jobs, compile_and_run_verify_with_jobs,
    stale_anchor_keys_from_lock_report,
};
use archsig_ir::{FieldState, IrError, IrResult, UnifiedIr, try_lower_value_expr_with_type};
use archsig_lang::check::value_type::{ValueTypeCtx, check_value_expr};
use archsig_lang::lock::LockCheckMode;
use std::collections::{BTreeMap, BTreeSet, HashMap};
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
    let mut ctx_loaded =
        load_workspace_context_with_mode(global, cwd, stderr, LockCheckMode::FastFreshness)?;
    if let Err(sig) = control.checkpoint(Checkpoint::Work) {
        return Ok((crate::interrupted_envelope(cmd_name, sig), None, true));
    }
    let ir = ctx_loaded.lower_ir()?;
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
    let req = VerifyRequest {
        snapshot: opts.snapshot.clone(),
        targets: opts.targets.clone(),
        bindings,
        on_handle: opts.on_handle.clone(),
        mode,
    };

    run_ir_compute("verify", global, cwd, control, stderr, |_ir, cctx| {
        compile_and_run_verify_with_jobs(cctx, &req, global.jobs)
    })
}

pub(crate) fn run_solve(
    opts: &SolveOpts,
    global: &GlobalOpts,
    cwd: &Path,
    control: &Control,
    stderr: &mut String,
) -> CmdResult {
    let change = opts.change.clone().ok_or_else(|| {
        IrError::usage(
            "missing_change",
            "`archsig solve` requires `--change <ChangeQName>`",
        )
    })?;
    let bindings = parse_bind_pairs(&opts.bindings)?;
    let mut req_dirs = BTreeMap::new();
    for rd in &opts.req_dirs {
        let (k, v) = parse_kv_pair(rd, "--req-dir")?;
        req_dirs.insert(k, v);
    }
    if opts.why_not.is_empty() {
        let req = SolveRequest::try_from(SolveRequestInput {
            change,
            snapshot: opts.snapshot.clone(),
            targets: opts.targets.clone(),
            bindings,
            diagnose: opts.diagnose,
            optimize: opts.optimize.clone(),
            future_req: opts.future_req.clone(),
            req_dirs,
            compare_laws: opts.compare_laws.clone(),
            rational_relax: opts.rational_relax,
            max_candidates: opts.max_candidates,
            why_not: Vec::new(),
        })?;
        return run_ir_compute("solve", global, cwd, control, stderr, |_ir, cctx| {
            compile_and_run_solve(cctx, &req)
        });
    }

    let parsed_raw = parse_why_not_raw(&opts.why_not)?;
    let mut ctx_loaded =
        load_workspace_context_with_mode(global, cwd, stderr, LockCheckMode::FastFreshness)?;
    if let Err(sig) = control.checkpoint(Checkpoint::Work) {
        return Ok((crate::interrupted_envelope("solve", sig), None, true));
    }
    let ir = ctx_loaded.lower_ir()?;
    let why_not = typecheck_why_not_assignments(
        &parsed_raw,
        opts.snapshot.as_deref(),
        &ir,
        &ctx_loaded.bundle.schemas,
    )?;
    let req = SolveRequest::try_from(SolveRequestInput {
        change,
        snapshot: opts.snapshot.clone(),
        targets: opts.targets.clone(),
        bindings,
        diagnose: opts.diagnose,
        optimize: opts.optimize.clone(),
        future_req: opts.future_req.clone(),
        req_dirs,
        compare_laws: opts.compare_laws.clone(),
        rational_relax: opts.rational_relax,
        max_candidates: opts.max_candidates,
        why_not,
    })?;
    let cctx = CompileCtx {
        ir: &ir,
        state_dir: Some(&ctx_loaded.state_dir),
        control,
        no_cache: global.no_cache,
        no_fsync: global.no_fsync,
        source_freshness: ctx_loaded.source_freshness,
    };
    let (env, ev) = compile_and_run_solve(&cctx, &req)?;
    Ok((env, Some(ev), true))
}

fn parse_why_not_raw(
    raws: &[String],
) -> IrResult<
    Vec<(
        String,
        String,
        archsig_lang::ast::archmap::ValueExpr,
        String,
    )>,
> {
    let mut seen = BTreeSet::new();
    let mut out = Vec::with_capacity(raws.len());
    for raw in raws {
        let (lhs, val_raw) = raw.split_once('=').ok_or_else(|| {
            IrError::usage(
                "invalid_why_not",
                format!("`--why-not` expects <subject>.<field>=<value>, got `{raw}`"),
            )
        })?;
        let (subj, field) = lhs.trim().split_once('.').ok_or_else(|| {
            IrError::usage(
                "invalid_why_not",
                format!("`--why-not` expects <subject>.<field>=<value>, got `{raw}`"),
            )
        })?;
        let subj = subj.trim();
        let field = field.trim();
        if subj.is_empty() || field.is_empty() || field.contains('.') {
            return Err(IrError::usage(
                "invalid_why_not",
                format!("invalid slot `{lhs}` in `--why-not`; expected `<subject>.<field>`"),
            ));
        }
        if !seen.insert((subj.to_owned(), field.to_owned())) {
            return Err(IrError::usage(
                "duplicate_why_not_slot",
                format!("duplicate `--why-not` assignment for `{subj}.{field}`"),
            ));
        }
        let vexpr = crate::cmd_record::parse_value_expr_str(val_raw.trim())?;
        let canon_repr = format!("{subj}.{field}={}", val_raw.trim());
        out.push((subj.to_owned(), field.to_owned(), vexpr, canon_repr));
    }
    Ok(out)
}

fn typecheck_why_not_assignments(
    parsed: &[(
        String,
        String,
        archsig_lang::ast::archmap::ValueExpr,
        String,
    )],
    snap_opt: Option<&str>,
    ir: &UnifiedIr,
    catalog: &archsig_lang::check::schema::CheckedSchemaCatalog,
) -> IrResult<Vec<WhyNotAssignment>> {
    let snap_id = archsig_compiler::resolve_target_snapshot_for_ir(ir, snap_opt)?;
    let snap = ir.object_model.snapshots.get(&snap_id).ok_or_else(|| {
        IrError::invalid("unknown_snapshot", format!("unknown snapshot `{snap_id}`"))
    })?;

    let snapshot_subjects: BTreeMap<String, String> = snap
        .subjects
        .iter()
        .map(|(k, s)| (k.clone(), s.type_qname.clone()))
        .collect();
    let subject_owners: BTreeMap<String, Option<String>> = snap
        .subjects
        .iter()
        .map(|(k, s)| (k.clone(), s.owned_by.clone()))
        .collect();
    let mut all_snapshot_subjects = HashMap::new();
    let mut all_snapshot_owners = HashMap::new();
    for (sid, s) in &ir.object_model.snapshots {
        for (sub_id, subj) in &s.subjects {
            all_snapshot_subjects.insert((sid.clone(), sub_id.clone()), subj.type_qname.clone());
            all_snapshot_owners.insert((sid.clone(), sub_id.clone()), subj.owned_by.clone());
        }
    }
    let empty_branch_params = HashMap::new();
    let vctx = ValueTypeCtx {
        using_schemas: &snap.using_schemas,
        catalog,
        snapshot_subjects: &snapshot_subjects,
        all_snapshot_subjects: &all_snapshot_subjects,
        branch_params: &empty_branch_params,
        subject_owners: &subject_owners,
        all_snapshot_owners: &all_snapshot_owners,
        expected_owner_subject: None,
    };

    let mut out = Vec::with_capacity(parsed.len());
    for (subj_id, field_name, vexpr, raw_repr) in parsed {
        let subj = snap.subjects.get(subj_id).ok_or_else(|| {
            IrError::invalid(
                "unknown_subject",
                format!("unknown subject `{subj_id}` in snapshot `{snap_id}`"),
            )
        })?;
        let field_ty = subj
            .fields
            .get(field_name)
            .map(|fs| match fs {
                FieldState::Known { ty, .. } | FieldState::Missing { ty } => ty.clone(),
            })
            .or_else(|| {
                catalog
                    .entities
                    .get(&subj.type_qname)
                    .and_then(|e| {
                        e.fields
                            .iter()
                            .find(|f| &f.name == field_name)
                            .map(|f| f.ty.clone())
                    })
                    .or_else(|| {
                        catalog.arrows.get(&subj.type_qname).and_then(|a| {
                            a.fields
                                .iter()
                                .find(|f| &f.name == field_name)
                                .map(|f| f.ty.clone())
                        })
                    })
            })
            .ok_or_else(|| {
                IrError::invalid(
                    "unknown_field",
                    format!(
                        "unknown field `{field_name}` on `{}` (`{subj_id}`)",
                        subj.type_qname
                    ),
                )
            })?;
        check_value_expr(vexpr, &field_ty, &vctx, &[])?;
        let lowered = try_lower_value_expr_with_type(
            vexpr,
            Some(&field_ty),
            &snap.using_schemas,
            &ir.object_model.data_types,
        )?;
        out.push(WhyNotAssignment {
            subject: subj_id.clone(),
            field: field_name.clone(),
            value: lowered,
            raw_repr: raw_repr.clone(),
        });
    }
    Ok(out)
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
        targets: opts.targets.clone(),
        aliases: opts.aliases,
        correspondence: opts.correspondence.clone(),
        exposes: opts.exposes.clone(),
        context_closed: opts.context_closed,
    };
    run_ir_compute("triage", global, cwd, control, stderr, |_ir, cctx| {
        compile_and_run_triage_with_jobs(cctx, &req, global.jobs)
    })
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
        opts.interpretation.is_some(),
        opts.from_trace.is_some(),
        opts.check_fibers,
    ]
    .into_iter()
    .filter(|b| *b)
    .count();
    if mode_flags > 1 {
        return Err(IrError::usage(
            "conflicting_flags",
            "`archsig plan-obs` accepts only one of --from, --interpretation, --from-trace, --check-fibers",
        ));
    }

    let mode = if opts.from_handle.is_some() {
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
    };
    run_ir_compute("plan-obs", global, cwd, control, stderr, |_ir, cctx| {
        compile_and_run_plan_obs(cctx, &req)
    })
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
        let changed = if !opts.changed.is_empty() {
            opts.changed.clone()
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

    let ir = ctx_loaded.lower_ir()?;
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
