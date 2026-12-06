//! `compose --visibility`（モード 3: 複数 `--expose` / `optional_reads` / 偽一致反例 / 最小公開補完）。

use crate::compose::{
    ComposeRequest, ComposeUndetArgs, ShigureComposeArgs, eval_err_to_compose_interrupted_or_ir,
    extend_inv_params, finalize_compose_undet, handle_compose_shigure_outcome, resolve_change_ir,
    resolve_expose,
};
use crate::poly_lower::{PolyLowerEnv, detect_coeff_domain, scalar_from_typed_ir_value};
use crate::shigure_bridge::{
    CompileCtx, build_shigure_provenance, eval_err_to_ir, finalize_interrupted,
    run_shigure_guarded, shigure_json_to_wire,
};
use archsig_common::control::{Checkpoint, Signal};
use archsig_eval::EvalError;
use archsig_eval::expr::{EvalCtx, eval_expr};
use archsig_eval::value_ops::{EvalTrace, EvalVal, format_ir_value};
use archsig_eval::verify_eval::{enumerate_domain_values, resolve_target_snapshot};
use archsig_ir::model::IrExpose;
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    BackendKind, CandidateEntry, EvidenceDoc, FieldState, IrError, IrInvariant, IrResult,
    IrSnapshot, IrValue, ProofScopeKind, ResponseEnvelope, UndeterminedCode, UnifiedIr, WireJson,
};
use archsig_lang::ast::expr::Expr;
use archsig_lang::ast::law::{ChangeClause, InvariantRole};
use archsig_shigure::algebra::poly::VarOrder;
use archsig_shigure::algebra::scalar::Rat;
use archsig_shigure::algebra::{ExprBindings, Poly};
use archsig_shigure::ir::provenance::MathClause;
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use archsig_shigure::ir::visibility::{
    VisibilityAffineCandidateKind, VisibilityAffineCandidateSpec, VisibilityAffinePatchSpec,
    VisibilityAffineSharedSpec, VisibilityAffineSpec, VisibilityTableCandidateKind,
    VisibilityTableCandidateSpec, VisibilityTablePatchSpec, VisibilityTableRowSpec,
    VisibilityTableSharedSpec, VisibilityTableSpec, VisibilityTaskSpec, validate_visibility_task,
};
use archsig_shigure::solve_visibility_task;
use num_bigint::BigInt;
use std::collections::{BTreeMap, BTreeSet};

pub fn run_visibility(
    ctx: &CompileCtx<'_>,
    canon: &str,
    cache_key: Option<&CommandCacheKey>,
    req: &ComposeRequest,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let backends = vec![BackendKind::Visibility];
    let inputs_doc = WireJson::obj([
        ("mode", WireJson::Str("visibility".to_owned())),
        (
            "exposes",
            WireJson::Arr(req.exposes.iter().cloned().map(WireJson::Str).collect()),
        ),
        (
            "change",
            req.change
                .as_ref()
                .map_or(WireJson::Null, |c| WireJson::Str(c.clone())),
        ),
    ]);
    if req.exposes.is_empty() {
        return Err(IrError::usage(
            "missing_flag",
            "`compose --visibility` requires at least one `--expose <ExposeDecl>`",
        ));
    }
    let ch_name = req.change.as_deref().ok_or_else(|| {
        IrError::usage(
            "missing_flag",
            "`compose --visibility` requires `--change <ChangeDecl>`",
        )
    })?;
    let ch = resolve_change_ir(ctx.ir, ch_name)?;
    let snap_id = resolve_target_snapshot(ctx.ir, req.snapshots.first().map(String::as_str))
        .map_err(eval_err_to_ir)?;
    let snap = &ctx.ir.object_model.snapshots[&snap_id];

    let mut exposes = Vec::with_capacity(req.exposes.len());
    for en in &req.exposes {
        exposes.push(resolve_expose(ctx.ir, en)?);
    }

    let req_invs: Vec<&IrInvariant> = ctx
        .ir
        .constraint_system
        .invariants
        .values()
        .filter(|i| i.role == InvariantRole::Required)
        .collect();
    let inv_bodies: Vec<&Expr> = req_invs.iter().map(|i| &i.raw_ast.body).collect();
    let mut read_exprs: Vec<&Expr> = inv_bodies.clone();
    for ex in &exposes {
        for cl in &ex.raw_ast.clauses {
            match cl {
                archsig_lang::ast::law::ExposeClause::Reads { exprs, .. } => {
                    read_exprs.extend(exprs.iter());
                }
                archsig_lang::ast::law::ExposeClause::OptionalReads { expr, .. } => {
                    read_exprs.push(expr);
                }
                archsig_lang::ast::law::ExposeClause::ObserveCost { .. } => {}
            }
        }
    }

    // 変数スロット・未観測スロット・型を特定
    let mut slot_coords: Vec<(String, String, String)> = Vec::new();
    let mut unobserved_slots: Vec<String> = Vec::new();
    let mut is_numeric_only = true;
    for (sid, subj) in &snap.subjects {
        for (fname, fstate) in &subj.fields {
            if fstate.is_missing() {
                let in_scope = exposes.iter().any(|e| {
                    e.reads_fields
                        .contains(&(subj.type_qname.clone(), fname.clone()))
                }) || ch
                    .target_fields
                    .contains(&(subj.type_qname.clone(), fname.clone()));
                if in_scope {
                    unobserved_slots.push(format!("{}.{sid}.{fname}", snap.id));
                }
            }
            if let FieldState::Known { ty, value, .. } = fstate {
                if *value == IrValue::Missing {
                    let in_scope = ch
                        .target_fields
                        .contains(&(subj.type_qname.clone(), fname.clone()));
                    if in_scope {
                        unobserved_slots.push(format!("{}.{sid}.{fname}", snap.id));
                    }
                }
                if matches!(
                    value,
                    IrValue::Bool(_) | IrValue::Ctor { .. } | IrValue::Unit
                ) {
                    is_numeric_only = false;
                }
                let _ = ty;
                slot_coords.push((sid.clone(), fname.clone(), format!("{sid}_{fname}")));
            }
        }
    }
    if slot_coords.is_empty() {
        slot_coords.push(("_dummy".to_owned(), "_v".to_owned(), "_dummy".to_owned()));
    }
    let global_coords: Vec<String> = slot_coords.iter().map(|(_, _, c)| c.clone()).collect();

    let mut dom_params = ch.params.clone();
    extend_inv_params(&req_invs, &mut dom_params);
    for ex in &exposes {
        for p in &ex.params {
            if !dom_params.iter().any(|(n, _)| n == &p.0) {
                dom_params.push(p.clone());
            }
        }
    }
    let domain = detect_coeff_domain(&read_exprs, &dom_params, ctx.ir, &ch.module)
        .ok()
        .unwrap_or(CoeffDomain::Q);
    let mut prov = build_shigure_provenance(ctx.ir, vec![MathClause::AatCh20Set20Dot18]);
    if prov.origins.is_empty() {
        prov = archsig_shigure::ir::provenance::Provenance::default();
    }

    let task_spec = if !unobserved_slots.is_empty() {
        // 未観測依存はそのまま SHIGURE タスクへ渡して UnobservedDependency 規律を貫徹
        VisibilityTaskSpec {
            name: format!("vis:{}", ch.qname),
            coeff_domain: domain,
            provenance: prov,
            nonlinear_out_of_scope: false,
            unobserved_slots,
            finite_table: Some(VisibilityTableSpec {
                coords: global_coords.clone(),
                patches: vec![VisibilityTablePatchSpec {
                    id: exposes[0].qname.clone(),
                    coords: global_coords,
                    rows: vec![VisibilityTableRowSpec {
                        id: "r0".to_owned(),
                        values: vec!["0".to_owned(); slot_coords.len()],
                        eval: vec!["true".to_owned()],
                        ok: true,
                        pub_vals: vec!["0".to_owned()],
                    }],
                }],
                supports: Vec::new(),
                shared_readouts: Vec::new(),
                candidates: Vec::new(),
            }),
            affine: None,
        }
    } else if !is_numeric_only {
        match build_finite_visibility_task(
            ctx,
            BuildVisTaskArgs {
                snap,
                ch,
                exposes: &exposes,
                req_invs: &req_invs,
                slot_coords: &slot_coords,
                global_coords: &global_coords,
                domain: &domain,
                prov,
            },
        )? {
            FiniteVisBuild::Ready(spec) => *spec,
            FiniteVisBuild::Interrupted(sig, detail) => {
                return finalize_interrupted(
                    ctx, "compose", canon, sig, detail, backends, inputs_doc,
                );
            }
            FiniteVisBuild::LimitExceeded(detail) => {
                return finalize_compose_undet(
                    ctx,
                    ComposeUndetArgs {
                        canon,
                        cache_key,
                        backends,
                        scope_kind: ProofScopeKind::ExactAlgebraicModel,
                        code: UndeterminedCode::ResourceLimitExceeded,
                        detail,
                        locations: Vec::new(),
                        next_actions: Vec::new(),
                        inputs_doc,
                    },
                );
            }
        }
    } else {
        build_affine_visibility_task(
            ctx.ir,
            BuildVisTaskArgs {
                snap,
                ch,
                exposes: &exposes,
                req_invs: &req_invs,
                slot_coords: &slot_coords,
                global_coords: &global_coords,
                domain: &domain,
                prov,
            },
        )?
    };

    let checked = validate_visibility_task(task_spec)
        .map_err(|e| IrError::invalid("visibility_validation", e.to_string()))?;
    let sh_out = match run_shigure_guarded(ctx.ir, ctx.control, || solve_visibility_task(&checked))
    {
        Ok(o) => o,
        Err(e) => {
            return eval_err_to_compose_interrupted_or_ir(ctx, canon, backends, inputs_doc, e);
        }
    };

    let mut cands = Vec::new();
    let mut certs = BTreeMap::new();
    if let Some(vd) = &sh_out.visibility {
        certs.insert(
            "visibility_detail".to_owned(),
            shigure_json_to_wire(&vd.to_json()),
        );
        for (idx, mset) in vd.min_cost_completions.iter().enumerate() {
            cands.push(CandidateEntry {
                index: idx,
                kind: "visibility_completion".to_owned(),
                label: format!(
                    "minimal additional reads: {} (cost {})",
                    mset.candidates.join(", "),
                    mset.total_cost
                ),
                cost: Some(mset.total_cost.clone()),
                payload: shigure_json_to_wire(&mset.to_json()),
            });
        }
        if cands.is_empty() && vd.initial_shared_faithful && vd.initial_locally_visible {
            cands.push(CandidateEntry {
                index: 0,
                kind: "visibility_completion".to_owned(),
                label: "initial expose reads already suffice".to_owned(),
                cost: Some("0".to_owned()),
                payload: WireJson::obj([("candidates", WireJson::Arr(Vec::new()))]),
            });
        }
    }
    let summary = format!(
        "visibility analysis for `{}`: {:?}",
        ch.qname, sh_out.verdict
    );
    handle_compose_shigure_outcome(
        ctx,
        ShigureComposeArgs {
            canon,
            cache_key,
            backends,
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            summary,
            candidates: cands,
            findings: Vec::new(),
            next_actions: Vec::new(),
            extra_certs: certs,
            inputs_doc,
            snap_id: Some(&snap.id),
            bounded: true,
            reevaluation_verified: matches!(
                sh_out.verdict,
                archsig_shigure::ir::result::Verdict::Established
            ),
        },
        &sh_out,
    )
}

struct BuildVisTaskArgs<'a> {
    snap: &'a IrSnapshot,
    ch: &'a archsig_ir::IrChange,
    exposes: &'a [&'a IrExpose],
    req_invs: &'a [&'a IrInvariant],
    slot_coords: &'a [(String, String, String)],
    global_coords: &'a [String],
    domain: &'a CoeffDomain,
    prov: archsig_shigure::ir::provenance::Provenance,
}

enum FiniteVisBuild {
    Ready(Box<VisibilityTaskSpec>),
    Interrupted(Signal, String),
    LimitExceeded(String),
}

fn build_finite_visibility_task(
    ctx: &CompileCtx<'_>,
    args: BuildVisTaskArgs<'_>,
) -> IrResult<FiniteVisBuild> {
    let BuildVisTaskArgs {
        snap,
        ch,
        exposes,
        req_invs,
        slot_coords,
        global_coords,
        domain,
        prov,
    } = args;
    let ir = ctx.ir;
    // 有限変更候補の直積を列挙
    let mut param_domains: Vec<(String, Vec<IrValue>)> = Vec::new();
    let max_pts = ir.limits.max_enum_points.max(1);
    for (pname, pty) in &ch.params {
        if matches!(
            pty,
            archsig_lang::check::schema::ResolvedType::Entity(_)
                | archsig_lang::check::schema::ResolvedType::Arrow(_)
        ) {
            continue;
        }
        let vals = match enumerate_domain_values(ir, &snap.id, pty, Some(ctx.control)) {
            Ok(v) => v,
            Err(EvalError::Interrupted { signal, detail }) => {
                return Ok(FiniteVisBuild::Interrupted(signal, detail));
            }
            Err(e) => return Err(eval_err_to_ir(e)),
        };
        if vals.len() > max_pts {
            return Ok(FiniteVisBuild::LimitExceeded(format!(
                "visibility parameter `{pname}` domain size {} exceeds max_enum_points={max_pts}",
                vals.len()
            )));
        }
        param_domains.push((pname.clone(), vals));
    }

    let mut param_tuples: Vec<BTreeMap<String, IrValue>> = vec![BTreeMap::new()];
    for (pn, vals) in &param_domains {
        let mut next = Vec::new();
        for cur in &param_tuples {
            for v in vals {
                if let Err(sig) = ctx.control.checkpoint(Checkpoint::FiniteIteration) {
                    return Ok(FiniteVisBuild::Interrupted(
                        sig,
                        "finite visibility cancelled".to_owned(),
                    ));
                }
                let mut m = cur.clone();
                m.insert(pn.clone(), v.clone());
                next.push(m);
                if next.len() > max_pts {
                    return Ok(FiniteVisBuild::LimitExceeded(format!(
                        "visibility product tuples exceed max_enum_points={max_pts}"
                    )));
                }
            }
        }
        param_tuples = next;
    }

    // 実変更行を生成
    let mut rows = Vec::new();
    for (ri, ptup) in param_tuples.iter().enumerate() {
        let mut ov = archsig_eval::SnapshotOverlay {
            snapshot_id: Some(snap.id.clone()),
            ..Default::default()
        };
        let ectx_base = EvalCtx {
            ir,
            snapshot_id: &snap.id,
            overlay: None,
            post_overlay: None,
            module_name: &ch.module,
            using_schemas: &snap.using_schemas,
            control: Some(ctx.control),
        };
        for cl in &ch.raw_ast.clauses {
            if let ChangeClause::Allow {
                target,
                field,
                value,
                ..
            } = cl
            {
                for (sid, subj) in &snap.subjects {
                    if subj.type_qname.ends_with(target)
                        || ch.params.iter().any(|(p, _)| p == target)
                    {
                        let mut env = BTreeMap::new();
                        env.insert(
                            target.clone(),
                            EvalVal::Known(IrValue::SubjectRef {
                                snapshot: snap.id.clone(),
                                subject: sid.clone(),
                            }),
                        );
                        for (pn, pv) in ptup {
                            env.insert(pn.clone(), EvalVal::Known(pv.clone()));
                        }
                        let mut trace = EvalTrace::default();
                        if let Ok(EvalVal::Known(new_v)) =
                            eval_expr(&ectx_base, value, &env, &mut trace, 0)
                        {
                            ov.overrides.insert((sid.clone(), field.clone()), new_v);
                        }
                    }
                }
            }
        }

        let coord_vals: Vec<String> = slot_coords
            .iter()
            .map(|(sid, fld, _)| {
                ov.get_field(ir, &snap.id, sid, fld)
                    .map_or_else(|| "missing".to_owned(), format_ir_value)
            })
            .collect();

        // 評価ベクトル（全 required invariant）
        let mut eval_vec = Vec::new();
        let mut all_ok = true;
        let eval_res = match archsig_eval::evaluate_invariants(
            ir,
            &archsig_eval::VerifyEvalOptions {
                snapshot: Some(snap.id.clone()),
                overlay: Some(ov.clone()),
                ..Default::default()
            },
            Some(ctx.control),
        ) {
            Ok(r) => r,
            Err(EvalError::Interrupted { signal, detail }) => {
                return Ok(FiniteVisBuild::Interrupted(signal, detail));
            }
            Err(e) => return Err(eval_err_to_ir(e)),
        };
        for inv in &eval_res {
            match &inv.status {
                archsig_eval::InvariantStatus::Established { .. } => {
                    eval_vec.push("true".to_owned());
                }
                archsig_eval::InvariantStatus::Refuted { .. } => {
                    eval_vec.push("false".to_owned());
                    all_ok = false;
                }
                archsig_eval::InvariantStatus::Undetermined { .. } => {
                    eval_vec.push("unknown".to_owned());
                    all_ok = false;
                }
            }
        }
        if eval_vec.is_empty() {
            eval_vec.push(if all_ok { "true" } else { "false" }.to_owned());
        }

        let _ = req_invs;
        let pub_vals = eval_expose_reads(ir, snap, &ov, exposes[0], ctx.control);
        rows.push(VisibilityTableRowSpec {
            id: format!("row_{ri}"),
            values: coord_vals,
            eval: eval_vec,
            ok: all_ok,
            pub_vals,
        });
    }

    let mut patches = Vec::new();
    for (ei, ex) in exposes.iter().enumerate() {
        let p_rows = if ei == 0 {
            rows.clone()
        } else {
            rows.iter()
                .map(|r| {
                    let mut c = r.clone();
                    c.pub_vals = eval_expose_reads_from_row(slot_coords, &r.values, ex);
                    c
                })
                .collect()
        };
        patches.push(VisibilityTablePatchSpec {
            id: ex.qname.clone(),
            coords: global_coords.to_vec(),
            rows: p_rows,
        });
    }

    let mut candidates = Vec::new();
    for ex in exposes {
        for (oi, opt) in ex.optional_reads.iter().enumerate() {
            let mut cand_map: BTreeMap<String, Vec<String>> = BTreeMap::new();
            for r in &rows {
                let extra: Vec<String> = slot_coords
                    .iter()
                    .enumerate()
                    .filter(|(_, (sid, fld, _))| {
                        snap.subjects.get(sid).is_some_and(|s| {
                            opt.fields.contains(&(s.type_qname.clone(), fld.clone()))
                        })
                    })
                    .map(|(ci, _)| r.values[ci].clone())
                    .collect();
                cand_map.insert(r.id.clone(), extra);
            }
            let cost = opt.cost.as_ref().and_then(|c| {
                archsig_shigure::algebra::scalar::Rat::new(c.num.clone(), c.den.clone())
            });
            candidates.push(VisibilityTableCandidateSpec {
                id: format!("{}::opt_{oi}", ex.qname),
                cost,
                origin: prov.clone(),
                kind: VisibilityTableCandidateKind::Local {
                    patch: ex.qname.clone(),
                    map: cand_map,
                },
            });
        }
    }

    let mut shared_readouts = Vec::new();
    if exposes.len() >= 2 {
        for i in 0..exposes.len() {
            for j in (i + 1)..exposes.len() {
                let common: BTreeSet<_> = exposes[i]
                    .reads_fields
                    .intersection(&exposes[j].reads_fields)
                    .cloned()
                    .collect();
                if !common.is_empty() {
                    let mut lm = BTreeMap::new();
                    let mut rm = BTreeMap::new();
                    for r in &rows {
                        let vals: Vec<String> = slot_coords
                            .iter()
                            .enumerate()
                            .filter(|(_, (sid, fld, _))| {
                                snap.subjects.get(sid).is_some_and(|s| {
                                    common.contains(&(s.type_qname.clone(), fld.clone()))
                                })
                            })
                            .map(|(ci, _)| r.values[ci].clone())
                            .collect();
                        lm.insert(r.id.clone(), vals.clone());
                        rm.insert(r.id.clone(), vals);
                    }
                    shared_readouts.push(VisibilityTableSharedSpec {
                        id: format!("shared_{i}_{j}"),
                        p1: exposes[i].qname.clone(),
                        p2: exposes[j].qname.clone(),
                        left_map: lm,
                        right_map: rm,
                    });
                }
            }
        }
    }

    Ok(FiniteVisBuild::Ready(Box::new(VisibilityTaskSpec {
        name: format!("vis:{}", ch.qname),
        coeff_domain: domain.clone(),
        provenance: prov,
        nonlinear_out_of_scope: false,
        unobserved_slots: Vec::new(),
        finite_table: Some(VisibilityTableSpec {
            coords: global_coords.to_vec(),
            patches,
            supports: Vec::new(),
            shared_readouts,
            candidates,
        }),
        affine: None,
    })))
}

fn build_affine_visibility_task(
    ir: &UnifiedIr,
    args: BuildVisTaskArgs<'_>,
) -> IrResult<VisibilityTaskSpec> {
    let BuildVisTaskArgs {
        snap,
        ch,
        exposes,
        req_invs,
        slot_coords,
        global_coords,
        domain,
        prov,
    } = args;
    let n = global_coords.len();
    let (var_order, bindings) = ExprBindings::from_slices(global_coords, &[], &[])
        .map_err(|e| IrError::invalid("visibility_bindings", e.to_string()))?;

    let slot_map: BTreeMap<(String, String), PolyExpr> = slot_coords
        .iter()
        .map(|(s, f, c)| ((s.clone(), f.clone()), PolyExpr::state(c)))
        .collect();

    let base_point: Vec<ScalarLit> = slot_coords
        .iter()
        .map(|(sid, fld, _)| {
            snap.subjects
                .get(sid)
                .and_then(|s| s.fields.get(fld))
                .and_then(|fs| match fs {
                    FieldState::Known { value, ty, .. } => {
                        scalar_from_typed_ir_value(value, ty, domain)
                    }
                    FieldState::Missing { .. } => None,
                })
                .unwrap_or_else(|| zero_lit(domain))
        })
        .collect();

    // 許容変更方向行列 D (n × d)
    let mut dir_cols: Vec<Vec<ScalarLit>> = Vec::new();
    for (ci, (sid, fld, _)) in slot_coords.iter().enumerate() {
        let subj_ty = snap.subjects.get(sid).map(|s| s.type_qname.as_str());
        let allowed = subj_ty.is_some_and(|tq| {
            ch.allows
                .iter()
                .any(|a| a.type_field == (tq.to_owned(), fld.clone()))
        });
        if allowed {
            let mut col = vec![zero_lit(domain); n];
            col[ci] = one_lit(domain);
            dir_cols.push(col);
        }
    }
    if dir_cols.is_empty() {
        dir_cols.push(vec![zero_lit(domain); n]);
    }
    let d_cols = dir_cols.len();
    let mut direction_matrix = vec![vec![zero_lit(domain); d_cols]; n];
    for (c_idx, col) in dir_cols.iter().enumerate() {
        for r_idx in 0..n {
            direction_matrix[r_idx][c_idx] = col[r_idx].clone();
        }
    }

    // 評価行列 E と定数 e0（非線形検知付き）
    let mut eval_matrix = Vec::new();
    let mut eval_offset = Vec::new();
    let mut nonlinear = false;

    for inv in req_invs {
        if inv.entity_params.len() != 1 {
            continue;
        }
        let (ep, _) = &inv.entity_params[0];
        for sid in snap.subjects.keys() {
            let mut fvars = BTreeMap::new();
            for ((s, f), pe) in &slot_map {
                if s == sid {
                    fvars.insert((ep.clone(), f.clone()), pe.clone());
                }
            }
            let penv = PolyLowerEnv {
                ir,
                snapshot_id: Some(&snap.id),
                module_name: &inv.module,
                domain: domain.clone(),
                var_polys: BTreeMap::new(),
                entity_params: BTreeSet::from([ep.clone()]),
                field_vars: fvars,
                post_field_vars: BTreeMap::new(),
                arg_vars: BTreeMap::new(),
            };
            let Ok(polys) = crate::poly_lower::formula_to_poly_equations(&inv.raw_ast.body, &penv)
            else {
                continue;
            };
            for pe in polys {
                let Some(row) = polyexpr_to_affine_row(&pe, &bindings, &var_order, domain) else {
                    nonlinear = true;
                    break;
                };
                eval_matrix.push(row.0);
                eval_offset.push(row.1);
            }
        }
    }
    if eval_matrix.is_empty() {
        eval_matrix.push(vec![zero_lit(domain); n]);
        eval_offset.push(zero_lit(domain));
    }

    let make_pub_mat = |fields: &BTreeSet<(String, String)>| -> Vec<Vec<ScalarLit>> {
        let mut rows = Vec::new();
        for (ci, (sid, fld, _)) in slot_coords.iter().enumerate() {
            if snap
                .subjects
                .get(sid)
                .is_some_and(|s| fields.contains(&(s.type_qname.clone(), fld.clone())))
            {
                let mut r = vec![zero_lit(domain); n];
                r[ci] = one_lit(domain);
                rows.push(r);
            }
        }
        if rows.is_empty() {
            rows.push(vec![zero_lit(domain); n]);
        }
        rows
    };

    let mut patches = Vec::new();
    let mut candidates = Vec::new();
    for ex in exposes {
        patches.push(VisibilityAffinePatchSpec {
            id: ex.qname.clone(),
            coords: global_coords.to_vec(),
            base_point: base_point.clone(),
            direction_matrix: direction_matrix.clone(),
            eval_matrix: eval_matrix.clone(),
            eval_offset: eval_offset.clone(),
            pub_matrix: make_pub_mat(&ex.reads_fields),
        });
        for (oi, opt) in ex.optional_reads.iter().enumerate() {
            let cost = opt
                .cost
                .as_ref()
                .and_then(|c| Rat::new(c.num.clone(), c.den.clone()));
            candidates.push(VisibilityAffineCandidateSpec {
                id: format!("{}::opt_{oi}", ex.qname),
                cost,
                origin: prov.clone(),
                kind: VisibilityAffineCandidateKind::Local {
                    patch: ex.qname.clone(),
                    matrix: make_pub_mat(&opt.fields),
                },
            });
        }
    }

    let mut shared_readouts = Vec::new();
    for i in 0..exposes.len() {
        for j in (i + 1)..exposes.len() {
            let common: BTreeSet<_> = exposes[i]
                .reads_fields
                .intersection(&exposes[j].reads_fields)
                .cloned()
                .collect();
            if !common.is_empty() {
                shared_readouts.push(VisibilityAffineSharedSpec {
                    id: format!("shared_{i}_{j}"),
                    p1: exposes[i].qname.clone(),
                    p2: exposes[j].qname.clone(),
                    on_coords: global_coords.to_vec(),
                    matrix: make_pub_mat(&common),
                });
            }
        }
    }

    Ok(VisibilityTaskSpec {
        name: format!("vis:{}", ch.qname),
        coeff_domain: domain.clone(),
        provenance: prov,
        nonlinear_out_of_scope: nonlinear,
        unobserved_slots: Vec::new(),
        finite_table: None,
        affine: Some(VisibilityAffineSpec {
            coords: global_coords.to_vec(),
            patches,
            supports: Vec::new(),
            shared_readouts,
            candidates,
        }),
    })
}

fn eval_expose_reads(
    ir: &UnifiedIr,
    snap: &IrSnapshot,
    ov: &archsig_eval::SnapshotOverlay,
    ex: &IrExpose,
    control: &archsig_common::control::Control,
) -> Vec<String> {
    let ectx = EvalCtx {
        ir,
        snapshot_id: &snap.id,
        overlay: Some(ov),
        post_overlay: None,
        module_name: &ex.module,
        using_schemas: &snap.using_schemas,
        control: Some(control),
    };
    let mut vals = Vec::new();
    if let Some((pname, _)) = ex.params.first() {
        for sid in snap.subjects.keys() {
            let mut env = BTreeMap::new();
            env.insert(
                pname.clone(),
                EvalVal::Known(IrValue::SubjectRef {
                    snapshot: snap.id.clone(),
                    subject: sid.clone(),
                }),
            );
            let mut tr = EvalTrace::default();
            for cl in &ex.raw_ast.clauses {
                if let archsig_lang::ast::law::ExposeClause::Reads { exprs, .. } = cl {
                    for expr in exprs {
                        if let Ok(EvalVal::Known(v)) = eval_expr(&ectx, expr, &env, &mut tr, 0) {
                            vals.push(format_ir_value(&v));
                        }
                    }
                }
            }
        }
    }
    if vals.is_empty() {
        vals.push("0".to_owned());
    }
    vals
}

fn eval_expose_reads_from_row(
    slot_coords: &[(String, String, String)],
    values: &[String],
    ex: &IrExpose,
) -> Vec<String> {
    let mut out: Vec<String> = slot_coords
        .iter()
        .enumerate()
        .filter(|(_, (_, fld, _))| ex.reads_fields.iter().any(|(_, f)| f == fld))
        .map(|(i, _)| values[i].clone())
        .collect();
    if out.is_empty() {
        out.push("0".to_owned());
    }
    out
}

fn polyexpr_to_affine_row(
    pe: &PolyExpr,
    bindings: &ExprBindings,
    var_order: &VarOrder,
    domain: &CoeffDomain,
) -> Option<(Vec<ScalarLit>, ScalarLit)> {
    let n = var_order.len();
    match domain {
        CoeffDomain::Q => {
            let poly = Poly::from_expr_q(pe, bindings).ok()?;
            if !poly.is_affine() {
                return None;
            }
            let (row, c) = crate::solve_algebraic_finalize::affine_row_from_poly_q(&poly, n);
            let row_lits = row
                .into_iter()
                .map(|r| ScalarLit::rat(r.num().clone(), r.den().clone()))
                .collect::<Option<Vec<_>>>()?;
            let c_lit = ScalarLit::rat((-c.clone()).num().clone(), (-c).den().clone())?;
            Some((row_lits, c_lit))
        }
        CoeffDomain::Z => {
            let poly = Poly::from_expr_z(pe, bindings).ok()?;
            if !poly.is_affine() {
                return None;
            }
            let mut row = vec![zero_lit(domain); n];
            let mut constant = BigInt::from(0);
            for (mono, coeff) in poly.terms() {
                if mono.is_one() {
                    constant = coeff.clone();
                } else if let Some((idx, _)) =
                    mono.exps().iter().enumerate().find(|(_, e)| **e == 1)
                {
                    row[idx] = ScalarLit::Z(coeff.clone());
                }
            }
            Some((row, ScalarLit::Z(constant)))
        }
        CoeffDomain::Fp(m) => {
            let poly = Poly::from_expr_fp(pe, bindings, m).ok()?;
            if !poly.is_affine() {
                return None;
            }
            let mut row = vec![zero_lit(domain); n];
            let mut c_lit = zero_lit(domain);
            for (mono, coeff) in poly.terms() {
                let lit = ScalarLit::fp(BigInt::from(coeff.value().clone()), m.clone())?;
                if mono.is_one() {
                    c_lit = lit;
                } else if let Some((idx, _)) =
                    mono.exps().iter().enumerate().find(|(_, e)| **e == 1)
                {
                    row[idx] = lit;
                }
            }
            Some((row, c_lit))
        }
    }
}

fn zero_lit(domain: &CoeffDomain) -> ScalarLit {
    match domain {
        CoeffDomain::Z => ScalarLit::Z(BigInt::from(0)),
        CoeffDomain::Q => ScalarLit::Q {
            num: BigInt::from(0),
            den: BigInt::from(1),
        },
        CoeffDomain::Fp(m) => ScalarLit::Fp {
            value: num_bigint::BigUint::from(0u8),
            modulus: m.clone(),
        },
    }
}

fn one_lit(domain: &CoeffDomain) -> ScalarLit {
    match domain {
        CoeffDomain::Z => ScalarLit::Z(BigInt::from(1)),
        CoeffDomain::Q => ScalarLit::Q {
            num: BigInt::from(1),
            den: BigInt::from(1),
        },
        CoeffDomain::Fp(m) => ScalarLit::Fp {
            value: num_bigint::BigUint::from(1u8),
            modulus: m.clone(),
        },
    }
}
