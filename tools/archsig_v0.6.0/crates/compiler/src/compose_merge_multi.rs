//! `compose --merge` 拡張（3 本+ PR `triple_lift` / 3 パッチ+ `nonabelian_overlap` 自動対称群閉包）。

use crate::compose::{
    ComposeRequest, ComposeUndetArgs, ShigureComposeArgs, eval_err_to_compose_interrupted_or_ir,
    extend_inv_params, finalize_compose_undet, handle_compose_shigure_outcome, resolve_change_ir,
    resolve_correspondence_ir, resolve_expose,
};
use crate::compose_merge::load_overlays_from_handles;
use crate::poly_lower::{PolyLowerEnv, detect_coeff_domain, scalar_from_typed_ir_value};
use crate::shigure_bridge::{
    CompileCtx, build_shigure_provenance, eval_err_to_ir, run_shigure_guarded,
};
use crate::solve_lower_expr::{
    MutableScanCtx, WhenEvalResult, entity_or_arrow_qname, eval_fixed_when,
    expr_touches_mutable_or_search,
};
use archsig_common::control::Checkpoint;
use archsig_eval::verify_eval::resolve_target_snapshot;
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    BackendKind, CandidateEntry, EvidenceDoc, FieldState, IrResult, IrValue, ProofScopeKind,
    ResponseEnvelope, UndeterminedCode, WireJson,
};
use archsig_lang::ast::law::{CorrClause, InvariantRole};
use archsig_shigure::ir::multi_lift::{
    MultiLiftLawSpec, MultiLiftNamedVecSpec, MultiLiftOverlapSpec, MultiLiftTaskSpec,
    MultiLiftTripleSpec, validate_multi_lift_task,
};
use archsig_shigure::ir::provenance::{MathClause, Provenance};
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use archsig_shigure::solve_multi_lift_task;
use num_bigint::BigInt;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

pub fn run_merge_triple_lift(
    ctx: &CompileCtx<'_>,
    canon: &str,
    cache_key: Option<&CommandCacheKey>,
    req: &ComposeRequest,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let backends = vec![BackendKind::MultiLift];
    let inputs_doc = WireJson::obj([
        ("mode", WireJson::Str("merge_triple_lift".to_owned())),
        (
            "handles",
            WireJson::Arr(req.handles.iter().cloned().map(WireJson::Str).collect()),
        ),
    ]);
    let (overlays, auto_snap) = load_overlays_from_handles(ctx, &req.handles)?;
    let snap_id = if let Some(explicit) = req.snapshots.first() {
        resolve_target_snapshot(ctx.ir, Some(explicit)).map_err(eval_err_to_ir)?
    } else {
        auto_snap
    };
    let snap = &ctx.ir.object_model.snapshots[&snap_id];

    // 周囲調整空間: --change があれば its allows 対象、無ければ全 PR の変更フィールド和集合
    let mut ambient_type_fields: BTreeSet<(String, String)> = BTreeSet::new();
    let mut ambient_slots: BTreeSet<(String, String)> = BTreeSet::new();
    if let Some(ch_name) = &req.change {
        let ch = resolve_change_ir(ctx.ir, ch_name)?;
        for a in &ch.allows {
            ambient_type_fields.insert(a.type_field.clone());
        }
        for (sid, subj) in &snap.subjects {
            for fname in subj.fields.keys() {
                if ambient_type_fields.contains(&(subj.type_qname.clone(), fname.clone())) {
                    ambient_slots.insert((sid.clone(), fname.clone()));
                }
            }
        }
    }
    for ov in &overlays {
        for (sid, fld) in ov.overrides.keys() {
            ambient_slots.insert((sid.clone(), fld.clone()));
            if let Some(s) = snap.subjects.get(sid) {
                ambient_type_fields.insert((s.type_qname.clone(), fld.clone()));
            }
        }
    }
    if ambient_slots.is_empty() {
        return finalize_compose_undet(
            ctx,
            ComposeUndetArgs {
                canon,
                cache_key,
                backends,
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                detail: "no adjustable field slots found for triple_lift merge".to_owned(),
                locations: Vec::new(),
                next_actions: Vec::new(),
                inputs_doc,
            },
        );
    }

    let req_invs: Vec<_> = ctx
        .ir
        .constraint_system
        .invariants
        .values()
        .filter(|i| i.role == InvariantRole::Required && i.scalar_params.is_empty())
        .collect();
    let inv_bodies: Vec<_> = req_invs.iter().map(|i| &i.raw_ast.body).collect();
    let mut inv_params = Vec::new();
    extend_inv_params(&req_invs, &mut inv_params);
    let mod_name = req_invs.first().map_or("", |i| i.module.as_str());
    let domain = detect_coeff_domain(&inv_bodies, &inv_params, ctx.ir, mod_name)
        .ok()
        .unwrap_or(CoeffDomain::Q);
    if matches!(domain, CoeffDomain::Z) {
        return finalize_compose_undet(
            ctx,
            ComposeUndetArgs {
                canon,
                cache_key,
                backends,
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                code: UndeterminedCode::UnsupportedCoeffRing,
                detail: "triple_lift requires field coefficients (Q or Fp(p)), got Z".to_owned(),
                locations: Vec::new(),
                next_actions: Vec::new(),
                inputs_doc,
            },
        );
    }

    let mut vars = Vec::new();
    let mut slot_to_var = BTreeMap::new();
    let mut base_point = BTreeMap::new();
    let mut slot_tys = BTreeMap::new();
    let mut unobserved = Vec::new();

    for (idx, (sid, fld)) in ambient_slots.iter().enumerate() {
        let vname = format!("x_{idx}");
        let Some(subj) = snap.subjects.get(sid) else {
            continue;
        };
        let Some(fstate) = subj.fields.get(fld) else {
            continue;
        };
        match fstate {
            FieldState::Known { value, ty, .. } if *value != IrValue::Missing => {
                let Some(lit) = scalar_from_typed_ir_value(value, ty, &domain) else {
                    return finalize_compose_undet(
                        ctx,
                        ComposeUndetArgs {
                            canon,
                            cache_key,
                            backends,
                            scope_kind: ProofScopeKind::ExactAlgebraicModel,
                            code: UndeterminedCode::UnsupportedCoeffRing,
                            detail: format!("slot `{sid}.{fld}` is not scalar in `{domain:?}`"),
                            locations: Vec::new(),
                            next_actions: Vec::new(),
                            inputs_doc,
                        },
                    );
                };
                vars.push(vname.clone());
                slot_to_var.insert((sid.clone(), fld.clone()), vname.clone());
                base_point.insert(vname, lit);
                slot_tys.insert((sid.clone(), fld.clone()), ty.clone());
            }
            _ => {
                unobserved.push(format!("{snap_id}.{sid}.{fld}"));
            }
        }
    }

    let mut laws = Vec::new();
    for inv in &req_invs {
        if inv.entity_params.len() != 1 {
            continue;
        }
        let (ep_name, ep_ty) = &inv.entity_params[0];
        let Some(tq) = entity_or_arrow_qname(ep_ty) else {
            continue;
        };
        for (sid, subj) in &snap.subjects {
            if subj.type_qname != tq {
                continue;
            }
            if let Some(wexpr) = &inv.raw_ast.when_expr {
                let tup = BTreeMap::from([(ep_name.clone(), sid.clone())]);
                if !expr_touches_mutable_or_search(
                    wexpr,
                    &MutableScanCtx {
                        ir: ctx.ir,
                        module_name: &inv.module,
                        using_schemas: &snap.using_schemas,
                        entity_params: &inv.entity_params,
                        search_vars: &[],
                        mutable_type_fields: &ambient_type_fields,
                    },
                ) {
                    match eval_fixed_when(
                        ctx.ir,
                        &snap_id,
                        &inv.module,
                        snap,
                        wexpr,
                        &tup,
                        ctx.control,
                    ) {
                        WhenEvalResult::True => {}
                        WhenEvalResult::False => continue,
                        WhenEvalResult::Missing { slots, .. } => {
                            for (_, s, f) in slots {
                                unobserved.push(format!("{snap_id}.{s}.{f}"));
                            }
                            continue;
                        }
                        WhenEvalResult::Interrupted(signal, detail) => {
                            return crate::shigure_bridge::finalize_interrupted(
                                ctx, "compose", canon, signal, detail, backends, inputs_doc,
                            );
                        }
                        WhenEvalResult::Invalid(msg) => {
                            return finalize_compose_undet(
                                ctx,
                                ComposeUndetArgs {
                                    canon,
                                    cache_key,
                                    backends,
                                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                                    detail: msg,
                                    locations: Vec::new(),
                                    next_actions: Vec::new(),
                                    inputs_doc,
                                },
                            );
                        }
                    }
                }
            }
            let mut field_vars = BTreeMap::new();
            for (fname, fstate) in &subj.fields {
                if let Some(vn) = slot_to_var.get(&(sid.clone(), fname.clone())) {
                    field_vars.insert((ep_name.clone(), fname.clone()), PolyExpr::state(vn));
                } else if let FieldState::Known { value, ty, .. } = fstate
                    && *value != IrValue::Missing
                    && let Some(lit) = scalar_from_typed_ir_value(value, ty, &domain)
                {
                    field_vars.insert((ep_name.clone(), fname.clone()), PolyExpr::constant(lit));
                }
            }
            let env = PolyLowerEnv {
                ir: ctx.ir,
                snapshot_id: Some(&snap_id),
                module_name: &inv.module,
                domain: domain.clone(),
                var_polys: BTreeMap::new(),
                entity_params: BTreeSet::from([ep_name.clone()]),
                field_vars,
                post_field_vars: BTreeMap::new(),
                arg_vars: BTreeMap::new(),
            };
            let eqs = match crate::poly_lower::formula_to_poly_equations(&inv.raw_ast.body, &env) {
                Ok(v) => v,
                Err(_) => {
                    return finalize_compose_undet(
                        ctx,
                        ComposeUndetArgs {
                            canon,
                            cache_key,
                            backends,
                            scope_kind: ProofScopeKind::ExactAlgebraicModel,
                            code: UndeterminedCode::ApplicabilityConditionNotMet,
                            detail: format!(
                                "invariant `{}` is not an equality system for triple_lift",
                                inv.qname
                            ),
                            locations: Vec::new(),
                            next_actions: Vec::new(),
                            inputs_doc,
                        },
                    );
                }
            };
            for (ei, poly) in eqs.into_iter().enumerate() {
                laws.push(MultiLiftLawSpec {
                    name: format!("{}_{}_{ei}", inv.qname, sid),
                    poly,
                });
            }
        }
    }

    let mut directions = Vec::with_capacity(overlays.len());
    for (hi, ov) in overlays.iter().enumerate() {
        let mut values = BTreeMap::new();
        for (slot_key, vname) in &slot_to_var {
            let b = base_point[vname].clone();
            let diff = if let Some(val) = ov.overrides.get(slot_key)
                && let Some(ty) = slot_tys.get(slot_key)
                && let Some(lit) = scalar_from_typed_ir_value(val, ty, &domain)
            {
                sub_scalar(&lit, &b, &domain)
            } else {
                zero_scalar(&domain)
            };
            values.insert(vname.clone(), diff);
        }
        directions.push(MultiLiftNamedVecSpec {
            id: format!("pr_{hi}"),
            values,
        });
    }

    let mut prov = build_shigure_provenance(ctx.ir, vec![MathClause::AatCh12Thm12Dot16]);
    if prov.origins.is_empty() {
        prov = Provenance::default();
    }
    let spec = MultiLiftTaskSpec {
        name: "compose_triple_lift".to_owned(),
        coeff_domain: domain,
        provenance: prov,
        triple_lift: Some(MultiLiftTripleSpec {
            vars,
            laws,
            base_point,
            directions,
        }),
        nonabelian_overlap: None,
        future_req: None,
        unobserved_slots: unobserved,
    };
    let checked = validate_multi_lift_task(spec)
        .map_err(|e| archsig_ir::IrError::invalid("multi_lift_validation", e.to_string()))?;
    let sh_out = match run_shigure_guarded(ctx.ir, ctx.control, || solve_multi_lift_task(&checked))
    {
        Ok(o) => o,
        Err(e) => {
            return eval_err_to_compose_interrupted_or_ir(ctx, canon, backends, inputs_doc, e);
        }
    };
    let cand_payload = crate::shigure_bridge::shigure_json_to_wire(&sh_out.to_json());
    let summary = format!(
        "triple_lift merge across {} PR handle(s): {:?}",
        req.handles.len(),
        sh_out.verdict
    );
    let cands = if matches!(
        sh_out.verdict,
        archsig_shigure::ir::result::Verdict::Established
    ) {
        vec![CandidateEntry {
            index: 0,
            kind: "triple_lift_solution".to_owned(),
            label: summary.clone(),
            cost: None,
            payload: cand_payload,
        }]
    } else {
        Vec::new()
    };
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
            extra_certs: BTreeMap::new(),
            inputs_doc,
            snap_id: Some(&snap_id),
            bounded: true,
            reevaluation_verified: matches!(
                sh_out.verdict,
                archsig_shigure::ir::result::Verdict::Established
            ),
        },
        &sh_out,
    )
}

pub fn run_merge_nonabelian_overlap(
    ctx: &CompileCtx<'_>,
    canon: &str,
    cache_key: Option<&CommandCacheKey>,
    req: &ComposeRequest,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let backends = vec![BackendKind::MultiLift];
    let inputs_doc = WireJson::obj([
        ("mode", WireJson::Str("merge_nonabelian_overlap".to_owned())),
        (
            "exposes",
            WireJson::Arr(req.exposes.iter().cloned().map(WireJson::Str).collect()),
        ),
        (
            "correspondences",
            WireJson::Arr(
                req.correspondences
                    .iter()
                    .cloned()
                    .map(WireJson::Str)
                    .collect(),
            ),
        ),
    ]);
    if req.correspondences.is_empty() {
        return Err(archsig_ir::IrError::usage(
            "missing_flag",
            "`compose --merge` on 3+ `--expose` patches requires `--correspondence`",
        ));
    }

    let mut patches = Vec::with_capacity(req.exposes.len());
    for en in &req.exposes {
        patches.push(resolve_expose(ctx.ir, en)?.qname.clone());
    }
    let mut corrs = Vec::with_capacity(req.correspondences.len());
    for cn in &req.correspondences {
        corrs.push(resolve_correspondence_ir(ctx.ir, cn)?);
    }

    // 生成元から対称群を自動構成（BFS 閉包、max_enum_points・Control 検査を厳守）
    let mut carrier_set = BTreeSet::new();
    let mut gen_maps: Vec<(String, BTreeMap<String, String>)> = Vec::new();
    let mut raw_transitions: Vec<String> = Vec::new();
    let mut raw_allowed: BTreeSet<String> = BTreeSet::new();

    for c in &corrs {
        for cl in &c.raw_ast.clauses {
            match cl {
                CorrClause::Symmetry { name, rules, .. } => {
                    let mut map = BTreeMap::new();
                    for r in rules {
                        carrier_set.insert(r.lhs.clone());
                        carrier_set.insert(r.rhs.clone());
                        map.insert(r.lhs.clone(), r.rhs.clone());
                    }
                    gen_maps.push((name.clone(), map));
                }
                CorrClause::Transition { name, .. } => raw_transitions.push(name.clone()),
                CorrClause::AllowSymmetry { names, .. } => {
                    raw_allowed.extend(names.iter().cloned());
                }
                _ => {}
            }
        }
    }

    if gen_maps.is_empty() || carrier_set.is_empty() {
        return finalize_compose_undet(
            ctx,
            ComposeUndetArgs {
                canon,
                cache_key,
                backends,
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                detail: "3+-patch nonabelian overlap merge requires `symmetry` generators on correspondence(s)".to_owned(),
                locations: Vec::new(),
                next_actions: Vec::new(),
                inputs_doc,
            },
        );
    }

    let carrier: Vec<String> = carrier_set.into_iter().collect();
    let m = carrier.len();
    let c_idx: BTreeMap<&str, usize> = carrier
        .iter()
        .enumerate()
        .map(|(i, s)| (s.as_str(), i))
        .collect();

    let mut generators: Vec<(String, Vec<usize>)> = Vec::with_capacity(gen_maps.len());
    for (gname, map) in &gen_maps {
        let mut perm: Vec<usize> = (0..m).collect();
        for (src, dst) in map {
            perm[c_idx[src.as_str()]] = c_idx[dst.as_str()];
        }
        let unique: BTreeSet<usize> = perm.iter().copied().collect();
        if unique.len() != m {
            return finalize_compose_undet(
                ctx,
                ComposeUndetArgs {
                    canon,
                    cache_key,
                    backends,
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    detail: format!("symmetry generator `{gname}` is not a bijection"),
                    locations: Vec::new(),
                    next_actions: Vec::new(),
                    inputs_doc,
                },
            );
        }
        generators.push((gname.clone(), perm));
    }

    let id_perm: Vec<usize> = (0..m).collect();
    let max_group = ctx.ir.limits.max_enum_points.max(1);
    let mut perms: Vec<Vec<usize>> = vec![id_perm.clone()];
    let mut perm_names: Vec<String> = vec!["id".to_owned()];
    let mut perm_to_idx: BTreeMap<Vec<usize>, usize> = BTreeMap::from([(id_perm, 0usize)]);
    let mut queue = VecDeque::from([0usize]);

    while let Some(u_idx) = queue.pop_front() {
        if let Err(sig) = ctx.control.checkpoint(Checkpoint::FiniteIteration) {
            return crate::shigure_bridge::finalize_interrupted(
                ctx,
                "compose",
                canon,
                sig,
                "group closure cancelled".to_owned(),
                backends,
                inputs_doc,
            );
        }
        let cur = perms[u_idx].clone();
        for (gname, gen_perm) in &generators {
            for (prod, prod_name) in [
                (
                    compose_perm(&cur, gen_perm),
                    format!("{}_{}", perm_names[u_idx], gname),
                ),
                (
                    compose_perm(gen_perm, &cur),
                    format!("{gname}_{}", perm_names[u_idx]),
                ),
            ] {
                if !perm_to_idx.contains_key(&prod) {
                    if perms.len() >= max_group {
                        return finalize_compose_undet(
                            ctx,
                            ComposeUndetArgs {
                                canon,
                                cache_key,
                                backends,
                                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                                code: UndeterminedCode::ResourceLimitExceeded,
                                detail: format!(
                                    "generated symmetry group exceeds max_enum_points={max_group}"
                                ),
                                locations: Vec::new(),
                                next_actions: Vec::new(),
                                inputs_doc,
                            },
                        );
                    }
                    let new_idx = perms.len();
                    let label = if let Some((idx, _)) = generators
                        .iter()
                        .enumerate()
                        .find(|(_, (_, gp))| *gp == prod)
                    {
                        generators[idx].0.clone()
                    } else {
                        prod_name
                    };
                    perm_to_idx.insert(prod.clone(), new_idx);
                    perms.push(prod);
                    perm_names.push(label);
                    queue.push_back(new_idx);
                }
            }
        }
    }
    // 生成元単体の代表名が合成名と一致している場合は生成元名に優先整形
    for (gname, gp) in &generators {
        if let Some(&idx) = perm_to_idx.get(gp) {
            perm_names[idx] = gname.clone();
        }
    }

    let g_size = perms.len();
    let mut mul_table = vec![vec![0usize; g_size]; g_size];
    let mut inv_idx = vec![0usize; g_size];
    for i in 0..g_size {
        for j in 0..g_size {
            let prod = compose_perm(&perms[i], &perms[j]);
            let p_idx = perm_to_idx[&prod];
            mul_table[i][j] = p_idx;
            if p_idx == 0 {
                inv_idx[i] = j;
            }
        }
    }

    let lookup_elem = |name: &str| -> usize {
        if let Some(i) = perm_names.iter().position(|n| n == name) {
            return i;
        }
        if let Some((_, gp)) = generators.iter().find(|(n, _)| n == name) {
            return perm_to_idx[gp];
        }
        0
    };

    let mut pairs = Vec::new();
    for i in 0..patches.len() {
        for j in (i + 1)..patches.len() {
            pairs.push((patches[i].clone(), patches[j].clone()));
        }
    }
    let mut transitions = Vec::with_capacity(pairs.len());
    for (idx, (p1, p2)) in pairs.iter().enumerate() {
        let g = raw_transitions.get(idx).map_or(0usize, |n| lookup_elem(n));
        transitions.push((p1.clone(), p2.clone(), g));
    }

    let allowed_elems: Vec<usize> = if raw_allowed.is_empty() {
        (0..g_size).collect()
    } else {
        let mut xs: Vec<usize> = raw_allowed.iter().map(|n| lookup_elem(n)).collect();
        xs.sort_unstable();
        xs.dedup();
        xs
    };
    let allowed: Vec<(String, String, Vec<usize>)> = pairs
        .iter()
        .map(|(p1, p2)| (p1.clone(), p2.clone(), allowed_elems.clone()))
        .collect();

    let mut psis = Vec::with_capacity(transitions.len());
    let mut tr_map = BTreeMap::new();
    for (p1, p2, g) in &transitions {
        tr_map.insert((p1.clone(), p2.clone()), *g);
        let conj_row: Vec<usize> = (0..g_size)
            .map(|a| mul_table[mul_table[*g][a]][inv_idx[*g]])
            .collect();
        psis.push((p1.clone(), p2.clone(), conj_row));
    }

    let mut cocycles = Vec::new();
    for i in 0..patches.len() {
        for j in (i + 1)..patches.len() {
            for k in (j + 1)..patches.len() {
                let g_ij = tr_map[&(patches[i].clone(), patches[j].clone())];
                let g_jk = tr_map[&(patches[j].clone(), patches[k].clone())];
                let g_ik = tr_map[&(patches[i].clone(), patches[k].clone())];
                let c_ijk = mul_table[mul_table[g_ij][g_jk]][inv_idx[g_ik]];
                cocycles.push((
                    patches[i].clone(),
                    patches[j].clone(),
                    patches[k].clone(),
                    c_ijk,
                ));
            }
        }
    }

    let mut prov = build_shigure_provenance(ctx.ir, vec![MathClause::AatCh12Prop12Dot18]);
    if prov.origins.is_empty() {
        prov = Provenance::default();
    }
    let spec = MultiLiftTaskSpec {
        name: "compose_nonabelian_overlap".to_owned(),
        coeff_domain: CoeffDomain::Q,
        provenance: prov,
        triple_lift: None,
        nonabelian_overlap: Some(MultiLiftOverlapSpec {
            elements: perm_names,
            identity: 0,
            mul_table,
            patches,
            effective_descent: true,
            transitions,
            allowed,
            psis,
            cocycles,
        }),
        future_req: None,
        unobserved_slots: Vec::new(),
    };
    let checked = validate_multi_lift_task(spec).map_err(|e| {
        archsig_ir::IrError::invalid("nonabelian_overlap_validation", e.to_string())
    })?;
    let sh_out = match run_shigure_guarded(ctx.ir, ctx.control, || solve_multi_lift_task(&checked))
    {
        Ok(o) => o,
        Err(e) => {
            return eval_err_to_compose_interrupted_or_ir(ctx, canon, backends, inputs_doc, e);
        }
    };
    let cand_payload = crate::shigure_bridge::shigure_json_to_wire(&sh_out.to_json());
    let summary = format!(
        "nonabelian overlap descent across {} patch(es) (|G|={g_size}): {:?}",
        req.exposes.len(),
        sh_out.verdict
    );
    let cands = if matches!(
        sh_out.verdict,
        archsig_shigure::ir::result::Verdict::Established
    ) {
        vec![CandidateEntry {
            index: 0,
            kind: "nonabelian_gauge_correction".to_owned(),
            label: summary.clone(),
            cost: None,
            payload: cand_payload,
        }]
    } else {
        Vec::new()
    };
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
            extra_certs: BTreeMap::new(),
            inputs_doc,
            snap_id: None,
            bounded: true,
            reevaluation_verified: matches!(
                sh_out.verdict,
                archsig_shigure::ir::result::Verdict::Established
            ),
        },
        &sh_out,
    )
}

fn compose_perm(a: &[usize], b: &[usize]) -> Vec<usize> {
    (0..a.len()).map(|i| a[b[i]]).collect()
}

fn zero_scalar(domain: &CoeffDomain) -> ScalarLit {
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

fn sub_scalar(a: &ScalarLit, b: &ScalarLit, domain: &CoeffDomain) -> ScalarLit {
    match (a, b, domain) {
        (ScalarLit::Z(x), ScalarLit::Z(y), CoeffDomain::Z) => ScalarLit::Z(x - y),
        (ScalarLit::Q { num: an, den: ad }, ScalarLit::Q { num: bn, den: bd }, CoeffDomain::Q) => {
            ScalarLit::rat(an * bd - bn * ad, ad * bd).unwrap_or_else(|| zero_scalar(domain))
        }
        (ScalarLit::Fp { value: av, .. }, ScalarLit::Fp { value: bv, .. }, CoeffDomain::Fp(p)) => {
            let diff =
                (BigInt::from(av.clone()) - BigInt::from(bv.clone())) % BigInt::from(p.clone());
            let norm = if diff < BigInt::from(0) {
                diff + BigInt::from(p.clone())
            } else {
                diff
            };
            ScalarLit::fp(norm, p.clone()).unwrap_or_else(|| zero_scalar(domain))
        }
        _ => zero_scalar(domain),
    }
}
