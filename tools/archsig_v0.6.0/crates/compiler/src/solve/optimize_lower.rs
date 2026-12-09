//! 経路 6 (`solve --optimize`) 用の統一 IR 記号低下（`D/B/b0/v0`・上書き単体・保存則）。

use crate::poly_lower::{
    PolyLowerEnv, PolyLowerError, expr_to_poly, formula_to_poly_equations, poly_to_affine_row,
    provenance_to_source_ref, scalar_from_typed_ir_value,
};
use crate::shigure_bridge::{CompileCtx, run_shigure_guarded};
use crate::solve::lower::{EntityTupleError, LoweredSolveProblem, resolve_entity_tuples};
use crate::solve::lower_expr::{
    MutableScanCtx, WhenEvalResult, collect_poly_missing, entity_or_arrow_qname, eval_fixed_when,
    expr_touches_mutable_or_search,
};
use archsig_common::control::Signal;
use archsig_eval::{SlotKey, resolve_view_decl};
use archsig_ir::{
    FieldState, IrChange, IrChangeClause, IrInvariant, IrSnapshot, IrView, ResourceLimitInfo,
    UndeterminedCode, UnifiedIr,
};
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::algebra::scalar::Rat;
use archsig_shigure::ir::provenance::SourceRef;
use archsig_shigure::ir::repair_obs::{
    ConservationEdgeSpec, ConservationScopeSpec, ConservationSpec, IntegerQueryKind,
    IntegerQuerySpec, IntegerSufficiencySpec, OverwriteEdgeSpec, OverwriteFaceSpec, OverwriteMode,
    OverwriteParetoSpec, OverwriteQueryKind, OverwriteQuerySpec, OverwriteScopeSpec,
    ParetoWeightQuerySpec,
};
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use num_bigint::BigInt;
use std::collections::{BTreeMap, BTreeSet};

pub(crate) use crate::solve::optimize_math::{
    add_lits, div_lit, is_zero_lit, lit_to_rat_lossless, lit_to_z_lossless, lit_with_fp_ring,
    mul_lits as mul_lits_pub, neg_lit, sanitize_ident, sub_lit, subst_map_lits, zero_lit,
};
use crate::solve::optimize_math::{
    compute_kernel_d0, is_unit_lit, mul_lit_int, mul_lits, one_lit, row_denom_lcm,
    scalar_to_signed_small_int,
};

pub(crate) enum OptimizeLowerErr {
    Interrupted {
        signal: Signal,
        detail: String,
    },
    Undetermined {
        code: UndeterminedCode,
        detail: String,
        missing_slots: BTreeSet<SlotKey>,
        limit_info: Option<ResourceLimitInfo>,
    },
}

impl From<(UndeterminedCode, String)> for OptimizeLowerErr {
    fn from((code, detail): (UndeterminedCode, String)) -> Self {
        Self::Undetermined {
            code,
            detail,
            missing_slots: BTreeSet::new(),
            limit_info: None,
        }
    }
}

pub(crate) struct SymbolicOptimizeModel {
    pub(crate) edge_ids: Vec<String>,
    pub(crate) slot_param_scales: Vec<(String, ScalarLit)>,
    pub(crate) u0_vec: Vec<ScalarLit>,
    pub(crate) u_in_mat: Vec<Vec<ScalarLit>>,
    pub(crate) pareto: OverwriteParetoSpec,
    pub(crate) conservation: Option<ConservationSpec>,
    pub(crate) integer_sufficiency: Option<IntegerSufficiencySpec>,
    pub(crate) eqs_w: Vec<PolyExpr>,
    pub(crate) w_vars: Vec<String>,
    pub(crate) input_slots: Vec<(String, String)>,
    pub(crate) v0_lits: Vec<ScalarLit>,
}

fn map_opt_poly_row_res(
    res: Result<Result<(Vec<ScalarLit>, ScalarLit), PolyLowerError>, archsig_eval::EvalError>,
    prefix: &str,
) -> Result<(Vec<ScalarLit>, ScalarLit), OptimizeLowerErr> {
    match res {
        Ok(Ok(pair)) => Ok(pair),
        Ok(Err(PolyLowerError::Cancelled { signal, detail }))
        | Err(archsig_eval::EvalError::Interrupted { signal, detail }) => {
            Err(OptimizeLowerErr::Interrupted { signal, detail })
        }
        Ok(Err(PolyLowerError::ResourceLimitExceeded { info, detail })) => {
            Err(OptimizeLowerErr::Undetermined {
                code: UndeterminedCode::ResourceLimitExceeded,
                detail,
                missing_slots: BTreeSet::new(),
                limit_info: Some(info),
            })
        }
        Err(archsig_eval::EvalError::Undetermined {
            code,
            limit_info,
            detail,
            missing_slots,
            ..
        }) => Err(OptimizeLowerErr::Undetermined {
            code,
            detail,
            missing_slots,
            limit_info,
        }),
        Ok(Err(e)) => Err((
            UndeterminedCode::ApplicabilityConditionNotMet,
            format!("{prefix}: {}", e.message()),
        )
            .into()),
        Err(e) => Err((
            UndeterminedCode::ApplicabilityConditionNotMet,
            e.to_string(),
        )
            .into()),
    }
}

pub(crate) fn build_symbolic_optimize_model<F>(
    ctx: &CompileCtx<'_>,
    ch: &IrChange,
    prob: &LoweredSolveProblem,
    default_origin: &SourceRef,
    build_queries: F,
) -> Result<SymbolicOptimizeModel, OptimizeLowerErr>
where
    F: FnOnce(
        &[(String, String)],
        &BTreeMap<(String, String), usize>,
        &[String],
        &SourceRef,
    ) -> Result<Vec<OverwriteQuerySpec>, OptimizeLowerErr>,
{
    let snap = &ctx.ir.object_model.snapshots[&prob.snapshot_id];
    let domain = &prob.domain;
    let zero = zero_lit(domain)?;
    let one = one_lit(domain)?;

    let k = prob.allow_slots.len();
    let edge_ids: Vec<String> = prob
        .allow_slots
        .iter()
        .enumerate()
        .map(|(j, slot)| {
            format!(
                "e_{j}_{}_{}",
                sanitize_ident(&slot.subject_id),
                sanitize_ident(&slot.field_name)
            )
        })
        .collect();

    let mut input_slots_set: BTreeSet<(String, String)> = BTreeSet::new();
    let mut input_v0_map: BTreeMap<(String, String), ScalarLit> = BTreeMap::new();
    let mut allow_missing: BTreeSet<SlotKey> = BTreeSet::new();
    for slot in &prob.allow_slots {
        let key = (slot.subject_id.clone(), slot.field_name.clone());
        if slot.baseline.is_some()
            && let Some(subj) = snap.subjects.get(&slot.subject_id)
            && let Some(FieldState::Known { value, ty, .. }) = subj.fields.get(&slot.field_name)
            && let Some(lit) = scalar_from_typed_ir_value(value, ty, domain)
        {
            input_slots_set.insert(key.clone());
            input_v0_map.insert(key, lit);
        } else {
            allow_missing.insert(SlotKey::new(
                prob.snapshot_id.clone(),
                slot.subject_id.clone(),
                slot.field_name.clone(),
            ));
        }
    }
    if !allow_missing.is_empty() {
        return Err(OptimizeLowerErr::Undetermined {
            code: UndeterminedCode::UnobservedDependency,
            detail: format!(
                "change `{}` allow slot(s) depend on {} unobserved slot(s)",
                ch.qname,
                allow_missing.len()
            ),
            missing_slots: allow_missing,
            limit_info: None,
        });
    }

    let mutable_type_fields: BTreeSet<(String, String)> = ch
        .allows
        .iter()
        .filter(|a| !ch.fixed_fields.contains(&a.type_field))
        .map(|a| a.type_field.clone())
        .collect();

    let active_invs: Vec<&IrInvariant> = prob
        .active_targets
        .iter()
        .filter_map(|q| ctx.ir.constraint_system.invariants.get(q))
        .collect();
    let mut inv_tuples_list: Vec<(&IrInvariant, Vec<BTreeMap<String, String>>)> = Vec::new();
    for inv in &active_invs {
        let raw_tuples = map_opt_tuples(
            resolve_entity_tuples(
                &prob.snapshot_id,
                snap,
                &inv.entity_params,
                &prob.explicit_bindings,
                ctx.ir.limits.max_enum_points,
            ),
            &inv.qname,
        )?;
        let mut kept = Vec::new();
        for tup in raw_tuples {
            if let Some(wexpr) = &inv.when_expr {
                if expr_touches_mutable_or_search(
                    wexpr,
                    &MutableScanCtx {
                        ir: ctx.ir,
                        module_name: &inv.module,
                        using_schemas: &snap.using_schemas,
                        entity_params: &inv.entity_params,
                        search_vars: &prob.search_vars,
                        mutable_type_fields: &mutable_type_fields,
                    },
                ) {
                    return Err((
                        UndeterminedCode::ApplicabilityConditionNotMet,
                        format!(
                            "invariant `{}` `when` guard references mutable variable",
                            inv.qname
                        ),
                    )
                        .into());
                }
                match eval_fixed_when(
                    ctx.ir,
                    &prob.snapshot_id,
                    &inv.module,
                    snap,
                    wexpr,
                    &tup,
                    ctx.control,
                ) {
                    WhenEvalResult::True => {}
                    WhenEvalResult::False => continue,
                    WhenEvalResult::Missing { slots, .. } => {
                        return Err(OptimizeLowerErr::Undetermined {
                            code: UndeterminedCode::UnobservedDependency,
                            detail: format!(
                                "invariant `{}` `when` guard has missing slot",
                                inv.qname
                            ),
                            missing_slots: slots,
                            limit_info: None,
                        });
                    }
                    WhenEvalResult::Interrupted(signal, detail) => {
                        return Err(OptimizeLowerErr::Interrupted { signal, detail });
                    }
                    WhenEvalResult::Undetermined {
                        code,
                        limit_info,
                        detail,
                    } => {
                        return Err(OptimizeLowerErr::Undetermined {
                            code,
                            detail,
                            missing_slots: BTreeSet::new(),
                            limit_info,
                        });
                    }
                    WhenEvalResult::Invalid(m) => {
                        return Err((UndeterminedCode::ApplicabilityConditionNotMet, m).into());
                    }
                }
            }
            collect_tuple_numeric_slots(
                snap,
                &tup,
                domain,
                &mut input_slots_set,
                &mut input_v0_map,
            );
            kept.push(tup);
        }
        inv_tuples_list.push((inv, kept));
    }

    let mut fixed_view_tuples_list: Vec<(&IrView, Vec<BTreeMap<String, String>>)> = Vec::new();
    for decl in &ch.fixed_decls {
        if resolve_view_decl(ctx.ir, decl).is_ok()
            && let Ok(vw) = resolve_view_decl(ctx.ir, decl)
        {
            if vw
                .params
                .iter()
                .any(|(_, t)| entity_or_arrow_qname(t).is_none())
            {
                return Err((
                    UndeterminedCode::ApplicabilityConditionNotMet,
                    format!(
                        "fixed view `{}` takes non-entity scalar parameter(s)",
                        vw.qname
                    ),
                )
                    .into());
            }
            let vtuples = map_opt_tuples(
                resolve_entity_tuples(
                    &prob.snapshot_id,
                    snap,
                    &vw.params,
                    &BTreeMap::new(),
                    ctx.ir.limits.max_enum_points,
                ),
                &vw.qname,
            )?;
            for tup in &vtuples {
                collect_tuple_numeric_slots(
                    snap,
                    tup,
                    domain,
                    &mut input_slots_set,
                    &mut input_v0_map,
                );
            }
            fixed_view_tuples_list.push((vw, vtuples));
        }
    }

    let ent_params: Vec<(String, ResolvedType)> = ch
        .params
        .iter()
        .filter(|(_, t)| entity_or_arrow_qname(t).is_some())
        .cloned()
        .collect();
    let ch_raw_tuples = map_opt_tuples(
        resolve_entity_tuples(
            &prob.snapshot_id,
            snap,
            &ent_params,
            &prob.explicit_bindings,
            ctx.ir.limits.max_enum_points,
        ),
        &ch.qname,
    )?;
    let mut ch_tuples = Vec::new();
    for tup in ch_raw_tuples {
        if let Some(wexpr) = &ch.when_expr {
            match eval_fixed_when(
                ctx.ir,
                &prob.snapshot_id,
                &ch.module,
                snap,
                wexpr,
                &tup,
                ctx.control,
            ) {
                WhenEvalResult::True => {}
                WhenEvalResult::False => continue,
                WhenEvalResult::Missing { slots, .. } => {
                    return Err(OptimizeLowerErr::Undetermined {
                        code: UndeterminedCode::UnobservedDependency,
                        detail: format!("change `{}` `when` guard has missing slot", ch.qname),
                        missing_slots: slots,
                        limit_info: None,
                    });
                }
                WhenEvalResult::Interrupted(signal, detail) => {
                    return Err(OptimizeLowerErr::Interrupted { signal, detail });
                }
                WhenEvalResult::Undetermined {
                    code,
                    limit_info,
                    detail,
                } => {
                    return Err(OptimizeLowerErr::Undetermined {
                        code,
                        detail,
                        missing_slots: BTreeSet::new(),
                        limit_info,
                    });
                }
                WhenEvalResult::Invalid(m) => {
                    return Err((UndeterminedCode::ApplicabilityConditionNotMet, m).into());
                }
            }
        }
        collect_tuple_numeric_slots(snap, &tup, domain, &mut input_slots_set, &mut input_v0_map);
        ch_tuples.push(tup);
    }

    let input_slots: Vec<(String, String)> = input_slots_set.into_iter().collect();
    let n = input_slots.len();
    let input_vars: Vec<String> = (0..n).map(|c| format!("__opt_in_{c}")).collect();
    let input_idx_map: BTreeMap<(String, String), usize> = input_slots
        .iter()
        .enumerate()
        .map(|(c, key)| (key.clone(), c))
        .collect();
    let v0_lits: Vec<ScalarLit> = input_slots
        .iter()
        .map(|k| input_v0_map.get(k).cloned().unwrap_or_else(|| zero.clone()))
        .collect();

    let sym_ctx = SymLowerBase {
        ir: ctx.ir,
        prob,
        snap,
        ch,
        ch_tuples: &ch_tuples,
        inv_tuples_list: &inv_tuples_list,
        fixed_view_tuples_list: &fixed_view_tuples_list,
        input_idx_map: &input_idx_map,
        input_vars: &input_vars,
    };

    let sym_allow_posts = lower_sym_allow_posts(&sym_ctx)?;
    let zv_vars: Vec<String> = prob
        .search_vars
        .iter()
        .cloned()
        .chain(input_vars.iter().cloned())
        .collect();
    let p_vars = prob.search_vars.len();

    let mut u0_vec = vec![zero.clone(); k];
    let mut u_in_mat = vec![vec![zero.clone(); n]; k];
    let mut slot_param_scales: Vec<(String, ScalarLit)> = Vec::with_capacity(k);
    let mut claimed_search_vars: BTreeSet<usize> = BTreeSet::new();
    for (j, slot) in prob.allow_slots.iter().enumerate() {
        let key = (slot.subject_id.clone(), slot.field_name.clone());
        let allow_p = sym_allow_posts.get(&key).unwrap_or(&slot.post_poly);
        let prefix = format!("allow `{}.{}`", slot.subject_id, slot.field_name);
        let (a_row, neg_u0) = map_opt_poly_row_res(
            run_shigure_guarded(ctx.ir, ctx.control, || {
                poly_to_affine_row(allow_p, &zv_vars, domain)
            }),
            &prefix,
        )?;
        let s_coeffs = &a_row[..p_vars];
        let nz: Vec<usize> = (0..p_vars)
            .filter(|&r| !is_zero_lit(&s_coeffs[r]))
            .collect();
        let [only_r] = nz.as_slice() else {
            return Err((
                UndeterminedCode::ApplicabilityConditionNotMet,
                format!(
                    "`--optimize` requires each `allow` slot (`{}.{}`) to depend on exactly one dedicated search variable",
                    slot.subject_id, slot.field_name
                ),
            )
            .into());
        };
        if !claimed_search_vars.insert(*only_r) {
            return Err((
                UndeterminedCode::ApplicabilityConditionNotMet,
                format!(
                    "`--optimize` requires independent `allow` parameters, but search variable `{}` is shared across slots",
                    prob.search_vars[*only_r]
                ),
            )
            .into());
        }
        let c_j = s_coeffs[*only_r].clone();
        if !is_unit_lit(&c_j, domain) {
            return Err((
                UndeterminedCode::ApplicabilityConditionNotMet,
                format!(
                    "`--optimize` requires unit search-variable scale for `{}.{}`",
                    slot.subject_id, slot.field_name
                ),
            )
                .into());
        }
        slot_param_scales.push((prob.search_vars[*only_r].clone(), c_j));
        u0_vec[j] = neg_lit(&neg_u0, domain)?;
        u_in_mat[j] = a_row[p_vars..].to_vec();
    }

    let zv_eqs = lower_constraints_symbolic(&sym_ctx, &sym_allow_posts, true)?;
    let mut d_search = Vec::with_capacity(zv_eqs.len());
    let mut b_search = Vec::with_capacity(zv_eqs.len());
    let mut b0_search = Vec::with_capacity(zv_eqs.len());
    for eq in &zv_eqs {
        let (row, rhs) = map_opt_poly_row_res(
            run_shigure_guarded(ctx.ir, ctx.control, || {
                poly_to_affine_row(eq, &zv_vars, domain)
            }),
            "`--optimize` requires affine equality constraints",
        )?;
        d_search.push(row[..p_vars].to_vec());
        let mut neg_m = Vec::with_capacity(n);
        for c_lit in &row[p_vars..] {
            neg_m.push(neg_lit(c_lit, domain)?);
        }
        b_search.push(neg_m);
        b0_search.push(rhs);
    }

    let w_vars: Vec<String> = (0..k).map(|j| format!("__opt_slot_{j}")).collect();
    let slot_post_overrides: BTreeMap<(String, String), PolyExpr> = prob
        .allow_slots
        .iter()
        .enumerate()
        .map(|(j, s)| {
            (
                (s.subject_id.clone(), s.field_name.clone()),
                PolyExpr::param(&w_vars[j]),
            )
        })
        .collect();
    let eqs_w = lower_constraints_symbolic(&sym_ctx, &slot_post_overrides, false)?;
    let wv_vars: Vec<String> = w_vars
        .iter()
        .cloned()
        .chain(input_vars.iter().cloned())
        .collect();
    let m = eqs_w.len();
    if m == 0 {
        return Err((
            UndeterminedCode::ApplicabilityConditionNotMet,
            "`--optimize` requires at least one linear equality constraint".to_owned(),
        )
            .into());
    }

    let mut c_slot_mat = Vec::with_capacity(m);
    let mut r_in_mat = Vec::with_capacity(m);
    let mut c_const_vec = Vec::with_capacity(m);
    for eq in &eqs_w {
        let (row, neg_c) = map_opt_poly_row_res(
            run_shigure_guarded(ctx.ir, ctx.control, || {
                poly_to_affine_row(eq, &wv_vars, domain)
            }),
            "`--optimize` requires affine equality constraints",
        )?;
        c_slot_mat.push(row[..k].to_vec());
        r_in_mat.push(row[k..].to_vec());
        c_const_vec.push(neg_lit(&neg_c, domain)?);
    }

    let mut edges = Vec::with_capacity(k);
    for (j, slot) in prob.allow_slots.iter().enumerate() {
        let mut t_in_row = vec![zero.clone(); n];
        if let Some(&in_c) = input_idx_map.get(&(slot.subject_id.clone(), slot.field_name.clone()))
        {
            t_in_row[in_c] = one.clone();
        }
        for c in 0..n {
            t_in_row[c] = sub_lit(&t_in_row[c], &u_in_mat[j][c], domain)?;
        }
        edges.push(OverwriteEdgeSpec {
            id: edge_ids[j].clone(),
            linear: vec![vec![one.clone()]],
            base_translation: vec![neg_lit(&u0_vec[j], domain)?],
            input_matrix: vec![t_in_row],
        });
    }

    let mut faces = Vec::with_capacity(m);
    for i in 0..m {
        let row_lcm = row_denom_lcm(&c_slot_mat[i], &r_in_mat[i], &c_const_vec[i], domain);
        let mut left = Vec::new();
        let mut right = Vec::new();
        let mut scaled_row = Vec::with_capacity(k);
        for j in 0..k {
            let scaled = mul_lit_int(&c_slot_mat[i][j], &row_lcm, domain)?;
            scaled_row.push(scaled.clone());
            let repeats = scalar_to_signed_small_int(&scaled, domain)?;
            for _ in 0..repeats.abs() {
                if repeats > 0 {
                    left.push(edge_ids[j].clone());
                } else {
                    right.push(edge_ids[j].clone());
                }
            }
        }
        let mut base_comp = mul_lit_int(&c_const_vec[i], &row_lcm, domain)?;
        let mut face_in = vec![zero.clone(); n];
        for c in 0..n {
            face_in[c] = mul_lit_int(&r_in_mat[i][c], &row_lcm, domain)?;
        }
        for j in 0..k {
            let c_ij = &scaled_row[j];
            let term0 = mul_lits(c_ij, &u0_vec[j], domain)?;
            base_comp = add_lits(&base_comp, &term0, domain)?;
            for c in 0..n {
                let tc = mul_lits(c_ij, &u_in_mat[j][c], domain)?;
                face_in[c] = add_lits(&face_in[c], &tc, domain)?;
            }
        }
        faces.push(OverwriteFaceSpec {
            id: format!("f_eq_{i}"),
            left,
            right,
            base_comparison: vec![base_comp],
            input_matrix: vec![face_in],
        });
    }

    let queries = build_queries(&input_slots, &input_idx_map, &input_vars, default_origin)?;

    let scope_limit = ctx.ir.limits.max_pareto_scopes;
    let total_scopes = 1usize.checked_shl(k as u32);
    if k >= 31 || total_scopes.is_none_or(|t| t > scope_limit) {
        let observed = total_scopes.map_or(u64::MAX, |t| t as u64);
        return Err(OptimizeLowerErr::Undetermined {
            code: UndeterminedCode::ResourceLimitExceeded,
            detail: format!(
                "Pareto scope enumeration (2^{k}) exceeds max_pareto_scopes={scope_limit}"
            ),
            missing_slots: BTreeSet::new(),
            limit_info: Some(ResourceLimitInfo::new(
                "max_pareto_scopes",
                scope_limit as u64,
                observed,
            )),
        });
    }
    let mut scopes = Vec::with_capacity(1usize << k);
    for mask in 0..(1usize << k) {
        let mut s_edges = Vec::new();
        let mut names = Vec::new();
        let mut s_cost = Rat::zero();
        for (j, slot) in prob.allow_slots.iter().enumerate() {
            if (mask >> j) & 1 == 1 {
                s_edges.push(edge_ids[j].clone());
                names.push(format!(
                    "{}_{}",
                    sanitize_ident(&slot.subject_id),
                    sanitize_ident(&slot.field_name)
                ));
                let r = Rat::new(slot.cost.num().clone(), slot.cost.den().clone())
                    .unwrap_or_else(Rat::zero);
                s_cost = s_cost + r;
            }
        }
        let sid = if names.is_empty() {
            "scope_empty".to_owned()
        } else {
            format!("scope_{}", names.join("__"))
        };
        scopes.push(OverwriteScopeSpec {
            id: sid,
            edges: s_edges,
            cost: s_cost,
        });
    }

    let mut weight_queries = vec![ParetoWeightQuerySpec {
        id: "w_equal".to_owned(),
        alpha: Rat::from_int(BigInt::from(1)),
        beta: Rat::from_int(BigInt::from(1)),
    }];
    if k > 0 {
        weight_queries.push(ParetoWeightQuerySpec {
            id: "w_obs_heavy".to_owned(),
            alpha: Rat::from_int(BigInt::from(1)),
            beta: Rat::from_int(BigInt::from(4)),
        });
    }

    let pareto = OverwriteParetoSpec {
        mode: OverwriteMode::FixedOverwrite,
        nucleus_dim: 1,
        input_dim: n,
        edges,
        faces,
        v0: Some(v0_lits.clone()),
        lattice_generators: None,
        empty_family: false,
        input_points: Vec::new(),
        queries: queries.clone(),
        scopes: scopes.clone(),
        comparisons: Vec::new(),
        weight_queries,
    };

    let integer_sufficiency = if matches!(domain, CoeffDomain::Z) && !d_search.is_empty() {
        let d_mat: Vec<Vec<BigInt>> = d_search
            .iter()
            .map(|r| r.iter().map(lit_to_z_lossless).collect())
            .collect();
        let b_mat: Vec<Vec<BigInt>> = b_search
            .iter()
            .map(|r| r.iter().map(lit_to_z_lossless).collect())
            .collect();
        let b0_vec: Vec<BigInt> = b0_search.iter().map(lit_to_z_lossless).collect();
        let v0_z: Vec<BigInt> = v0_lits.iter().map(lit_to_z_lossless).collect();
        let int_queries: Vec<IntegerQuerySpec> = queries
            .iter()
            .map(|oq| IntegerQuerySpec {
                id: oq.id.clone(),
                cost: Some(oq.cost.clone()),
                origin: oq.origin.clone(),
                kind: match &oq.kind {
                    OverwriteQueryKind::Linear { coeffs } => IntegerQueryKind::Linear {
                        coeffs: coeffs.iter().map(lit_to_z_lossless).collect(),
                    },
                    OverwriteQueryKind::Residue { coeffs, modulus } => IntegerQueryKind::Residue {
                        coeffs: coeffs.clone(),
                        modulus: modulus.clone(),
                    },
                },
            })
            .collect();
        Some(IntegerSufficiencySpec {
            num_repair_vars: p_vars,
            num_input_vars: n,
            d_matrix: d_mat,
            b_matrix: b_mat,
            b0: b0_vec,
            v0: Some(v0_z),
            lattice_generators: None,
            empty_family: false,
            queries: int_queries,
        })
    } else {
        None
    };

    let conservation = if matches!(domain, CoeffDomain::Q | CoeffDomain::Fp(_)) && k >= 1 {
        let (dim0, d0) = compute_kernel_d0(ctx, &c_slot_mat, k, domain)?;
        let c_edges: Vec<ConservationEdgeSpec> = (0..k)
            .map(|j| ConservationEdgeSpec {
                id: edge_ids[j].clone(),
                coords: vec![j],
            })
            .collect();
        let c_scopes: Vec<ConservationScopeSpec> = scopes
            .iter()
            .map(|s| ConservationScopeSpec {
                id: s.id.clone(),
                edges: s.edges.clone(),
            })
            .collect();
        Some(ConservationSpec {
            finite_exponent: None,
            dim0,
            dim1: k,
            dim2: m,
            d0,
            d1: c_slot_mat,
            always_allowed: Vec::new(),
            edges: c_edges,
            scopes: c_scopes,
        })
    } else {
        None
    };

    Ok(SymbolicOptimizeModel {
        edge_ids,
        slot_param_scales,
        u0_vec,
        u_in_mat,
        pareto,
        conservation,
        integer_sufficiency,
        eqs_w,
        w_vars,
        input_slots,
        v0_lits,
    })
}

fn map_opt_tuples(
    res: Result<Vec<BTreeMap<String, String>>, EntityTupleError>,
    owner: &str,
) -> Result<Vec<BTreeMap<String, String>>, OptimizeLowerErr> {
    match res {
        Ok(t) => Ok(t),
        Err(EntityTupleError::Usage(e)) => {
            Err((UndeterminedCode::ApplicabilityConditionNotMet, e.message).into())
        }
        Err(EntityTupleError::LimitExceeded { max_pts, actual }) => {
            Err(OptimizeLowerErr::Undetermined {
                code: UndeterminedCode::ResourceLimitExceeded,
                detail: format!(
                    "`{owner}` entity tuple count {actual} exceeds max_enum_points={max_pts}"
                ),
                missing_slots: BTreeSet::new(),
                limit_info: Some(ResourceLimitInfo::new(
                    "max_enum_points",
                    max_pts as u64,
                    actual as u64,
                )),
            })
        }
    }
}

struct SymLowerBase<'a> {
    ir: &'a UnifiedIr,
    prob: &'a LoweredSolveProblem,
    snap: &'a IrSnapshot,
    ch: &'a IrChange,
    ch_tuples: &'a [BTreeMap<String, String>],
    inv_tuples_list: &'a [(&'a IrInvariant, Vec<BTreeMap<String, String>>)],
    fixed_view_tuples_list: &'a [(&'a IrView, Vec<BTreeMap<String, String>>)],
    input_idx_map: &'a BTreeMap<(String, String), usize>,
    input_vars: &'a [String],
}

fn collect_tuple_numeric_slots(
    snap: &IrSnapshot,
    tup: &BTreeMap<String, String>,
    domain: &CoeffDomain,
    slots_set: &mut BTreeSet<(String, String)>,
    v0_map: &mut BTreeMap<(String, String), ScalarLit>,
) {
    for sid in tup.values() {
        let Some(subj) = snap.subjects.get(sid) else {
            continue;
        };
        for (fname, fstate) in &subj.fields {
            if let FieldState::Known { value, ty, .. } = fstate
                && let Some(lit) = scalar_from_typed_ir_value(value, ty, domain)
            {
                let key = (sid.clone(), fname.clone());
                slots_set.insert(key.clone());
                v0_map.insert(key, lit);
            }
        }
    }
}

fn lower_sym_allow_posts(
    base: &SymLowerBase<'_>,
) -> Result<BTreeMap<(String, String), PolyExpr>, OptimizeLowerErr> {
    let mut arg_vars = BTreeMap::new();
    for sv in &base.prob.search_vars {
        arg_vars.insert(sv.clone(), PolyExpr::param(sv));
    }
    let mut slot_post_map = BTreeMap::new();
    for tup in base.ch_tuples {
        let env = build_sym_poly_env(
            base,
            &base.ch.module,
            tup,
            &arg_vars,
            &BTreeMap::new(),
            false,
        );
        for cl in &base.ch.clauses {
            if let IrChangeClause::Allow {
                target,
                field,
                value,
                ..
            } = cl
                && let Some(sid) = tup.get(target)
                && let Some(subj) = base.snap.subjects.get(sid)
                && !base
                    .ch
                    .fixed_fields
                    .contains(&(subj.type_qname.clone(), field.clone()))
            {
                let p = expr_to_poly(value, &env, 0).map_err(|e| {
                    (
                        UndeterminedCode::ApplicabilityConditionNotMet,
                        format!("allow `{target}.{field}`: {}", e.message()),
                    )
                })?;
                let mut missing = BTreeSet::new();
                collect_poly_missing(&base.prob.snapshot_id, &p, &mut missing);
                if !missing.is_empty() {
                    return Err(OptimizeLowerErr::Undetermined {
                        code: UndeterminedCode::UnobservedDependency,
                        detail: format!(
                            "allow `{target}.{field}` depends on {} unobserved slot(s)",
                            missing.len()
                        ),
                        missing_slots: missing,
                        limit_info: None,
                    });
                }
                slot_post_map.insert((sid.clone(), field.clone()), p);
            }
        }
    }
    Ok(slot_post_map)
}

fn lower_constraints_symbolic(
    base: &SymLowerBase<'_>,
    post_overrides: &BTreeMap<(String, String), PolyExpr>,
    include_search_vars: bool,
) -> Result<Vec<PolyExpr>, OptimizeLowerErr> {
    let mut arg_vars = BTreeMap::new();
    if include_search_vars {
        for sv in &base.prob.search_vars {
            arg_vars.insert(sv.clone(), PolyExpr::param(sv));
        }
    }
    let mut eqs = Vec::new();
    for tup in base.ch_tuples {
        if !base.ch.goal_exprs.is_empty() {
            let env =
                build_sym_poly_env(base, &base.ch.module, tup, &arg_vars, post_overrides, true);
            for g in &base.ch.goal_exprs {
                let ps = formula_to_poly_equations(g, &env)
                    .map_err(|e| (UndeterminedCode::ApplicabilityConditionNotMet, e.message()))?;
                eqs.extend(ps);
            }
        }
    }
    for (inv, tuples) in base.inv_tuples_list {
        for tup in tuples {
            let env = build_sym_poly_env(base, &inv.module, tup, &arg_vars, post_overrides, false);
            let ps = formula_to_poly_equations(&inv.body, &env)
                .map_err(|e| (UndeterminedCode::ApplicabilityConditionNotMet, e.message()))?;
            eqs.extend(ps);
        }
    }
    for (vw, tuples) in base.fixed_view_tuples_list {
        for tup in tuples {
            let pre_env =
                build_sym_poly_env(base, &vw.module, tup, &arg_vars, &BTreeMap::new(), false);
            let post_env =
                build_sym_poly_env(base, &vw.module, tup, &arg_vars, post_overrides, false);
            let p_post = expr_to_poly(&vw.body, &post_env, 0)
                .map_err(|e| (UndeterminedCode::ApplicabilityConditionNotMet, e.message()))?;
            let p_pre = expr_to_poly(&vw.body, &pre_env, 0)
                .map_err(|e| (UndeterminedCode::ApplicabilityConditionNotMet, e.message()))?;
            eqs.push(PolyExpr::diff(p_post, p_pre));
        }
    }
    let mut missing = BTreeSet::new();
    for p in &eqs {
        collect_poly_missing(&base.prob.snapshot_id, p, &mut missing);
    }
    if !missing.is_empty() {
        return Err(OptimizeLowerErr::Undetermined {
            code: UndeterminedCode::UnobservedDependency,
            detail: format!(
                "optimize constraints depend on {} unobserved slot(s)",
                missing.len()
            ),
            missing_slots: missing,
            limit_info: None,
        });
    }
    Ok(eqs)
}

fn build_sym_poly_env<'a>(
    base: &'a SymLowerBase<'a>,
    module_name: &'a str,
    tup: &BTreeMap<String, String>,
    arg_vars: &BTreeMap<String, PolyExpr>,
    post_overrides: &BTreeMap<(String, String), PolyExpr>,
    separate_pre_post: bool,
) -> PolyLowerEnv<'a> {
    let mut field_vars = BTreeMap::new();
    let mut post_field_vars = BTreeMap::new();
    for (pname, sid) in tup {
        let Some(subj) = base.snap.subjects.get(sid) else {
            continue;
        };
        for (fname, fstate) in &subj.fields {
            let key = (sid.clone(), fname.clone());
            let pre_pe = base
                .input_idx_map
                .get(&key)
                .map(|&c| PolyExpr::param(&base.input_vars[c]))
                .or_else(|| match fstate {
                    FieldState::Missing { .. } => Some(PolyExpr::unobserved(
                        format!("{sid}.{fname}"),
                        Some(provenance_to_source_ref(&subj.provenance)),
                    )),
                    _ => None,
                });
            if let Some(ov) = post_overrides.get(&key) {
                if separate_pre_post {
                    if let Some(pre) = pre_pe {
                        field_vars.insert((pname.clone(), fname.clone()), pre);
                    }
                    post_field_vars.insert((pname.clone(), fname.clone()), ov.clone());
                } else {
                    field_vars.insert((pname.clone(), fname.clone()), ov.clone());
                }
            } else if let Some(pre) = pre_pe {
                field_vars.insert((pname.clone(), fname.clone()), pre);
            }
        }
    }
    PolyLowerEnv {
        ir: base.ir,
        snapshot_id: Some(&base.prob.snapshot_id),
        module_name,
        domain: base.prob.domain.clone(),
        var_polys: BTreeMap::new(),
        entity_params: tup.keys().cloned().collect(),
        field_vars,
        post_field_vars,
        arg_vars: arg_vars.clone(),
    }
}
