//! 経路 6 (`solve --optimize`) 用の統一 IR 記号低下（`D/B/b0/v0`・上書き単体・保存則）。

use crate::poly_lower::{
    PolyLowerEnv, expr_to_poly, formula_to_poly_equations, poly_to_affine_row,
    scalar_from_typed_ir_value,
};
use crate::shigure_bridge::CompileCtx;
use crate::solve_lower::{LoweredSolveProblem, resolve_entity_tuples};
use crate::solve_lower_expr::{
    MutableScanCtx, WhenEvalResult, eval_fixed_when, expr_touches_mutable_or_search,
};
use archsig_ir::{
    FieldState, IrChange, IrInvariant, IrSnapshot, IrValue, UndeterminedCode, UnifiedIr,
};
use archsig_lang::ast::law::ChangeClause;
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

use crate::solve_optimize_math::{
    add_lits, compute_kernel_d0, mul_lit_int, mul_lits, neg_lit, one_lit, row_denom_lcm,
    scalar_to_signed_small_int, sub_lit, subst_vars_zero,
};
pub(crate) use crate::solve_optimize_math::{
    is_zero_lit, lit_to_fp_lossless, lit_to_rat_lossless, lit_to_z_lossless, sanitize_ident,
    subst_map_lits, zero_lit,
};

pub(crate) struct SymbolicOptimizeModel {
    pub(crate) edge_ids: Vec<String>,
    pub(crate) pareto: OverwriteParetoSpec,
    pub(crate) conservation: Option<ConservationSpec>,
    pub(crate) integer_sufficiency: Option<IntegerSufficiencySpec>,
    pub(crate) eqs_w: Vec<PolyExpr>,
    pub(crate) w_vars: Vec<String>,
    pub(crate) input_slots: Vec<(String, String)>,
    pub(crate) v0_lits: Vec<ScalarLit>,
}

pub(crate) fn build_symbolic_optimize_model<F>(
    ctx: &CompileCtx<'_>,
    ch: &IrChange,
    prob: &LoweredSolveProblem,
    default_origin: &SourceRef,
    build_queries: F,
) -> Result<SymbolicOptimizeModel, (UndeterminedCode, String)>
where
    F: FnOnce(
        &[(String, String)],
        &BTreeMap<(String, String), usize>,
        &[String],
        &SourceRef,
        &ScalarLit,
        &ScalarLit,
    ) -> Result<Vec<OverwriteQuerySpec>, (UndeterminedCode, String)>,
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
    for slot in &prob.allow_slots {
        let key = (slot.subject_id.clone(), slot.field_name.clone());
        if let Some(subj) = snap.subjects.get(&slot.subject_id)
            && let Some(FieldState::Known { value, ty, .. }) = subj.fields.get(&slot.field_name)
            && let Some(lit) = scalar_from_typed_ir_value(value, ty, domain)
        {
            input_slots_set.insert(key.clone());
            input_v0_map.insert(key, lit);
        }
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
        let raw_tuples = resolve_entity_tuples(
            &prob.snapshot_id,
            snap,
            &inv.entity_params,
            &prob.explicit_bindings,
            ctx.ir.limits.max_enum_points,
        )
        .map_err(|e| (UndeterminedCode::ApplicabilityConditionNotMet, e.message))?;
        let mut kept = Vec::new();
        for tup in raw_tuples {
            if let Some(wexpr) = &inv.raw_ast.when_expr {
                if expr_touches_mutable_or_search(
                    wexpr,
                    &MutableScanCtx {
                        ir: ctx.ir,
                        module_name: &inv.module,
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
                    ));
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
                    WhenEvalResult::Missing { .. } => {
                        return Err((
                            UndeterminedCode::UnobservedDependency,
                            format!("invariant `{}` `when` guard has missing slot", inv.qname),
                        ));
                    }
                    WhenEvalResult::Invalid(m) | WhenEvalResult::Interrupted(_, m) => {
                        return Err((UndeterminedCode::ApplicabilityConditionNotMet, m));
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

    let ent_params: Vec<(String, ResolvedType)> = ch
        .params
        .iter()
        .filter(|(_, t)| crate::solve_lower_expr::entity_or_arrow_qname(t).is_some())
        .cloned()
        .collect();
    let ch_raw_tuples = resolve_entity_tuples(
        &prob.snapshot_id,
        snap,
        &ent_params,
        &prob.explicit_bindings,
        ctx.ir.limits.max_enum_points,
    )
    .map_err(|e| (UndeterminedCode::ApplicabilityConditionNotMet, e.message))?;
    let mut ch_tuples = Vec::new();
    for tup in ch_raw_tuples {
        if let Some(wexpr) = &ch.raw_ast.when_expr {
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
                WhenEvalResult::Missing { .. } => {
                    return Err((
                        UndeterminedCode::UnobservedDependency,
                        format!("change `{}` `when` guard has missing slot", ch.qname),
                    ));
                }
                WhenEvalResult::Invalid(m) | WhenEvalResult::Interrupted(_, m) => {
                    return Err((UndeterminedCode::ApplicabilityConditionNotMet, m));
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
        input_idx_map: &input_idx_map,
        input_vars: &input_vars,
    };

    let sym_allow_posts = lower_sym_allow_posts(&sym_ctx)?;
    let mut u0_vec = vec![zero.clone(); k];
    let mut u_in_mat = vec![vec![zero.clone(); n]; k];
    for (j, slot) in prob.allow_slots.iter().enumerate() {
        let key = (slot.subject_id.clone(), slot.field_name.clone());
        let allow_p = sym_allow_posts.get(&key).unwrap_or(&slot.post_poly);
        let at_zero = subst_vars_zero(allow_p, &prob.search_vars, &zero);
        let (u_row, neg_u0) = poly_to_affine_row(&at_zero, &input_vars, domain)
            .map_err(|e| (UndeterminedCode::ApplicabilityConditionNotMet, e.message()))?;
        u0_vec[j] = neg_lit(&neg_u0, domain)?;
        u_in_mat[j] = u_row;
    }

    let zv_eqs = lower_constraints_symbolic(&sym_ctx, &sym_allow_posts, true)?;
    let zv_vars: Vec<String> = prob
        .search_vars
        .iter()
        .cloned()
        .chain(input_vars.iter().cloned())
        .collect();
    let p_vars = prob.search_vars.len();
    let mut d_search = Vec::with_capacity(zv_eqs.len());
    let mut b_search = Vec::with_capacity(zv_eqs.len());
    let mut b0_search = Vec::with_capacity(zv_eqs.len());
    for eq in &zv_eqs {
        let (row, rhs) = poly_to_affine_row(eq, &zv_vars, domain).map_err(|e| {
            (
                UndeterminedCode::ApplicabilityConditionNotMet,
                format!(
                    "`--optimize` requires affine equality constraints: {}",
                    e.message()
                ),
            )
        })?;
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
        ));
    }

    let mut c_slot_mat = Vec::with_capacity(m);
    let mut r_in_mat = Vec::with_capacity(m);
    let mut c_const_vec = Vec::with_capacity(m);
    for eq in &eqs_w {
        let (row, neg_c) = poly_to_affine_row(eq, &wv_vars, domain).map_err(|e| {
            (
                UndeterminedCode::ApplicabilityConditionNotMet,
                format!(
                    "`--optimize` requires affine equality constraints: {}",
                    e.message()
                ),
            )
        })?;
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

    let queries = build_queries(
        &input_slots,
        &input_idx_map,
        &input_vars,
        default_origin,
        &zero,
        &one,
    )?;

    let scope_limit = ctx.ir.limits.max_pareto_scopes;
    let mut scopes = Vec::new();
    let max_mask = if k <= 6 { 1usize << k } else { k + 1 };
    for mask in 0..max_mask {
        if scopes.len() >= scope_limit {
            break;
        }
        let mut s_edges = Vec::new();
        let mut names = Vec::new();
        let mut s_cost = Rat::zero();
        for (j, slot) in prob.allow_slots.iter().enumerate() {
            let pick = if k <= 6 {
                (mask >> j) & 1 == 1
            } else {
                j + 1 == mask
            };
            if pick {
                s_edges.push(edge_ids[j].clone());
                names.push(format!(
                    "{}_{}",
                    sanitize_ident(&slot.subject_id),
                    sanitize_ident(&slot.field_name)
                ));
                let r = Rat::new(slot.cost.num.clone(), slot.cost.den.clone())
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
        let (dim0, d0) = compute_kernel_d0(&c_slot_mat, k, domain)?;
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
        pareto,
        conservation,
        integer_sufficiency,
        eqs_w,
        w_vars,
        input_slots,
        v0_lits,
    })
}

struct SymLowerBase<'a> {
    ir: &'a UnifiedIr,
    prob: &'a LoweredSolveProblem,
    snap: &'a IrSnapshot,
    ch: &'a IrChange,
    ch_tuples: &'a [BTreeMap<String, String>],
    inv_tuples_list: &'a [(&'a IrInvariant, Vec<BTreeMap<String, String>>)],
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
                && *value != IrValue::Missing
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
) -> Result<BTreeMap<(String, String), PolyExpr>, (UndeterminedCode, String)> {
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
        for cl in &base.ch.raw_ast.clauses {
            if let ChangeClause::Allow {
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
) -> Result<Vec<PolyExpr>, (UndeterminedCode, String)> {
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
            let ps = formula_to_poly_equations(&inv.raw_ast.body, &env)
                .map_err(|e| (UndeterminedCode::ApplicabilityConditionNotMet, e.message()))?;
            eqs.extend(ps);
        }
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
        for fname in subj.fields.keys() {
            let key = (sid.clone(), fname.clone());
            let pre_pe = base
                .input_idx_map
                .get(&key)
                .map(|&c| PolyExpr::param(&base.input_vars[c]));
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
