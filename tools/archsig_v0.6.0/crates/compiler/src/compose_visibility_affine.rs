//! `compose --visibility` 用アフィンモード構築・結合 `allow` 方向行列・複合 `reads` 行列低下。

use crate::compose::{one_lit_domain, polyexpr_to_affine_row, rat_or_int_to_rat, zero_lit_domain};
use crate::poly_lower::{
    PolyLowerEnv, PolyLowerError, entity_or_arrow_qname, expr_to_poly, formula_to_poly_equations,
    scalar_from_typed_ir_value,
};
use crate::solve_lower_expr::{WhenEvalResult, eval_fixed_when};
use crate::solve_lower_scan::{MutableScanCtx, expr_touches_mutable_or_search};
use archsig_common::control::{Control, Signal};
use archsig_ir::model::IrExpose;
use archsig_ir::{
    FieldState, IrChange, IrInvariant, IrResult, IrSnapshot, UndeterminedCode, UnifiedIr,
};
use archsig_lang::ast::expr::Expr;
use archsig_lang::ast::law::{ChangeClause, ExposeClause};
use archsig_shigure::algebra::ExprBindings;
use archsig_shigure::algebra::poly::VarOrder;
use archsig_shigure::ir::provenance::Provenance;
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use archsig_shigure::ir::visibility::{
    VisibilityAffineCandidateKind, VisibilityAffineCandidateSpec, VisibilityAffinePatchSpec,
    VisibilityAffineSharedSpec, VisibilityAffineSpec, VisibilityTaskSpec,
};
use std::collections::{BTreeMap, BTreeSet};

pub(crate) struct AffineVisArgs<'a> {
    pub(crate) ir: &'a UnifiedIr,
    pub(crate) snap: &'a IrSnapshot,
    pub(crate) ch: &'a IrChange,
    pub(crate) exposes: &'a [&'a IrExpose],
    pub(crate) req_invs: &'a [&'a IrInvariant],
    pub(crate) slot_coords: &'a [(String, String, String)],
    pub(crate) global_coords: &'a [String],
    pub(crate) domain: &'a CoeffDomain,
    pub(crate) prov: Provenance,
    pub(crate) control: &'a Control,
}

pub(crate) enum AffineVisBuild {
    Ready(Box<VisibilityTaskSpec>),
    Interrupted(Signal, String),
    Undetermined(UndeterminedCode, String),
}

pub(crate) fn build_affine_visibility_task(args: AffineVisArgs<'_>) -> IrResult<AffineVisBuild> {
    let AffineVisArgs {
        ir,
        snap,
        ch,
        exposes,
        req_invs,
        slot_coords,
        global_coords,
        domain,
        prov,
        control,
    } = args;
    let n = global_coords.len();
    let (var_order, bindings) = ExprBindings::from_slices(global_coords, &[], &[])
        .map_err(|e| archsig_ir::IrError::invalid("visibility_bindings", e.to_string()))?;

    let slot_map: BTreeMap<(String, String), PolyExpr> = slot_coords
        .iter()
        .map(|(s, f, c)| ((s.clone(), f.clone()), PolyExpr::state(c)))
        .collect();
    let slot_idx_map: BTreeMap<(&str, &str), usize> = slot_coords
        .iter()
        .enumerate()
        .map(|(i, (s, f, _))| ((s.as_str(), f.as_str()), i))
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
                .unwrap_or_else(|| zero_lit_domain(domain))
        })
        .collect();

    let mut nonlinear = false;

    // 許容変更方向行列 D (n × d): allow 右辺式から各パラメータに対する結合方向ベクトルを厳密抽出
    let (direction_matrix, dir_nl) =
        build_coupled_direction_matrix(ir, snap, ch, &slot_idx_map, n, domain);
    if dir_nl {
        nonlinear = true;
    }

    // 評価行列 E と定数 e0（非線形・不等式・多変数検知付き、黙殺なし）
    let mut eval_matrix = Vec::new();
    let mut eval_offset = Vec::new();

    let mutable_tf: BTreeSet<(String, String)> =
        ch.allows.iter().map(|a| a.type_field.clone()).collect();
    for inv in req_invs {
        if inv.entity_params.len() != 1 || !inv.scalar_params.is_empty() {
            return Ok(AffineVisBuild::Undetermined(
                UndeterminedCode::ApplicabilityConditionNotMet,
                format!(
                    "visibility affine analysis requires 1 entity param and 0 scalar params in `{}`",
                    inv.qname
                ),
            ));
        }
        let (ep, ety) = &inv.entity_params[0];
        let Some(ep_tq) = entity_or_arrow_qname(ety) else {
            return Ok(AffineVisBuild::Undetermined(
                UndeterminedCode::ApplicabilityConditionNotMet,
                format!(
                    "invariant `{}` parameter `{ep}` is not an entity/arrow",
                    inv.qname
                ),
            ));
        };
        if let Some(wexpr) = &inv.raw_ast.when_expr
            && expr_touches_mutable_or_search(
                wexpr,
                &MutableScanCtx {
                    ir,
                    module_name: &inv.module,
                    using_schemas: &snap.using_schemas,
                    entity_params: &inv.entity_params,
                    search_vars: &[],
                    mutable_type_fields: &mutable_tf,
                },
            )
        {
            return Ok(AffineVisBuild::Undetermined(
                UndeterminedCode::ApplicabilityConditionNotMet,
                format!(
                    "visibility invariant `{}` `when` guard references mutable slot(s)",
                    inv.qname
                ),
            ));
        }
        for (sid, subj) in &snap.subjects {
            if subj.type_qname != ep_tq {
                continue;
            }
            if let Some(wexpr) = &inv.raw_ast.when_expr {
                let tup = BTreeMap::from([(ep.clone(), sid.clone())]);
                match eval_fixed_when(ir, &snap.id, &inv.module, snap, wexpr, &tup, control) {
                    WhenEvalResult::True => {}
                    WhenEvalResult::False => continue,
                    WhenEvalResult::Missing { slots, .. } => {
                        return Ok(AffineVisBuild::Undetermined(
                            UndeterminedCode::UnobservedDependency,
                            format!(
                                "visibility invariant `{}` `when` guard depends on {} unobserved slot(s)",
                                inv.qname,
                                slots.len()
                            ),
                        ));
                    }
                    WhenEvalResult::Invalid(msg) => {
                        return Ok(AffineVisBuild::Undetermined(
                            UndeterminedCode::ApplicabilityConditionNotMet,
                            msg,
                        ));
                    }
                    WhenEvalResult::Interrupted(sig, detail) => {
                        return Ok(AffineVisBuild::Interrupted(sig, detail));
                    }
                }
            }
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
            let polys = match formula_to_poly_equations(&inv.raw_ast.body, &penv) {
                Ok(v) => v,
                Err(PolyLowerError::Nonlinear(_)) => {
                    nonlinear = true;
                    break;
                }
                Err(e) => {
                    return Ok(AffineVisBuild::Undetermined(
                        UndeterminedCode::ApplicabilityConditionNotMet,
                        format!(
                            "visibility affine analysis requires equality constraints in `{}`: {}",
                            inv.qname,
                            e.message()
                        ),
                    ));
                }
            };
            for pe in polys {
                let Some((row, c)) = polyexpr_to_affine_row(&pe, &bindings, &var_order, domain)
                else {
                    nonlinear = true;
                    break;
                };
                eval_matrix.push(row);
                eval_offset.push(c);
            }
        }
    }
    if eval_matrix.is_empty() {
        eval_matrix.push(vec![zero_lit_domain(domain); n]);
        eval_offset.push(zero_lit_domain(domain));
    }

    // expose / optional_reads の実際の式を複合線形結合のまま低下（成分分解しない）
    let mut patch_rows: Vec<Vec<Vec<ScalarLit>>> = Vec::with_capacity(exposes.len());
    let mut patches = Vec::with_capacity(exposes.len());
    let mut candidates = Vec::new();

    for ex in exposes {
        let mut read_exprs = Vec::new();
        let mut opt_clauses: Vec<(Option<archsig_shigure::algebra::scalar::Rat>, &Expr)> =
            Vec::new();
        for cl in &ex.raw_ast.clauses {
            match cl {
                ExposeClause::Reads { exprs, .. } => read_exprs.extend(exprs.iter()),
                ExposeClause::OptionalReads { expr, cost, .. } => {
                    opt_clauses.push((cost.as_ref().and_then(rat_or_int_to_rat), expr));
                }
                ExposeClause::ObserveCost { .. } => {}
            }
        }
        let pub_mat = match lower_expose_exprs_matrix_ctx(LowerExposeArgs {
            ir,
            snap,
            ex,
            exprs: &read_exprs,
            slot_map: &slot_map,
            bindings: &bindings,
            var_order: &var_order,
            domain,
        }) {
            ExposeMatOutcome::Rows(rows) => rows,
            ExposeMatOutcome::Nonlinear => {
                nonlinear = true;
                vec![vec![zero_lit_domain(domain); n]]
            }
            ExposeMatOutcome::Unsupported(msg) => {
                return Ok(AffineVisBuild::Undetermined(
                    UndeterminedCode::ApplicabilityConditionNotMet,
                    msg,
                ));
            }
        };
        patch_rows.push(pub_mat.clone());
        patches.push(VisibilityAffinePatchSpec {
            id: ex.qname.clone(),
            coords: global_coords.to_vec(),
            base_point: base_point.clone(),
            direction_matrix: direction_matrix.clone(),
            eval_matrix: eval_matrix.clone(),
            eval_offset: eval_offset.clone(),
            pub_matrix: pub_mat,
        });

        for (oi, (cost_opt, opt_expr)) in opt_clauses.into_iter().enumerate() {
            let opt_mat = match lower_expose_exprs_matrix_ctx(LowerExposeArgs {
                ir,
                snap,
                ex,
                exprs: &[opt_expr],
                slot_map: &slot_map,
                bindings: &bindings,
                var_order: &var_order,
                domain,
            }) {
                ExposeMatOutcome::Rows(rows) => rows,
                ExposeMatOutcome::Nonlinear => {
                    nonlinear = true;
                    vec![vec![zero_lit_domain(domain); n]]
                }
                ExposeMatOutcome::Unsupported(msg) => {
                    return Ok(AffineVisBuild::Undetermined(
                        UndeterminedCode::ApplicabilityConditionNotMet,
                        msg,
                    ));
                }
            };
            candidates.push(VisibilityAffineCandidateSpec {
                id: format!("{}::opt_{oi}", ex.qname),
                cost: cost_opt,
                origin: prov.clone(),
                kind: VisibilityAffineCandidateKind::Local {
                    patch: ex.qname.clone(),
                    matrix: opt_mat,
                },
            });
        }
    }

    let mut shared_readouts = Vec::new();
    for i in 0..exposes.len() {
        for j in (i + 1)..exposes.len() {
            let set_j: BTreeSet<&Vec<ScalarLit>> = patch_rows[j].iter().collect();
            let common_rows: Vec<Vec<ScalarLit>> = patch_rows[i]
                .iter()
                .filter(|r| set_j.contains(*r) && r.iter().any(|x| *x != zero_lit_domain(domain)))
                .cloned()
                .collect();
            if !common_rows.is_empty() {
                shared_readouts.push(VisibilityAffineSharedSpec {
                    id: format!("shared_{i}_{j}"),
                    p1: exposes[i].qname.clone(),
                    p2: exposes[j].qname.clone(),
                    on_coords: global_coords.to_vec(),
                    matrix: common_rows,
                });
            }
        }
    }

    Ok(AffineVisBuild::Ready(Box::new(VisibilityTaskSpec {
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
    })))
}

enum ExposeMatOutcome {
    Rows(Vec<Vec<ScalarLit>>),
    Nonlinear,
    Unsupported(String),
}

struct LowerExposeArgs<'a> {
    ir: &'a UnifiedIr,
    snap: &'a IrSnapshot,
    ex: &'a IrExpose,
    exprs: &'a [&'a Expr],
    slot_map: &'a BTreeMap<(String, String), PolyExpr>,
    bindings: &'a ExprBindings,
    var_order: &'a VarOrder,
    domain: &'a CoeffDomain,
}

fn lower_expose_exprs_matrix_ctx(args: LowerExposeArgs<'_>) -> ExposeMatOutcome {
    let LowerExposeArgs {
        ir,
        snap,
        ex,
        exprs,
        slot_map,
        bindings,
        var_order,
        domain,
    } = args;
    let n = var_order.len();
    let Some((ep, ety)) = ex.params.first() else {
        return ExposeMatOutcome::Unsupported(format!(
            "expose `{}` has no entity parameter",
            ex.qname
        ));
    };
    let Some(ep_tq) = entity_or_arrow_qname(ety) else {
        return ExposeMatOutcome::Unsupported(format!(
            "expose `{}` param `{ep}` is not an entity",
            ex.qname
        ));
    };
    let mut rows = Vec::new();
    for (sid, subj) in &snap.subjects {
        if subj.type_qname != ep_tq {
            continue;
        }
        let mut fvars = BTreeMap::new();
        for ((s, f), pe) in slot_map {
            if s == sid {
                fvars.insert((ep.clone(), f.clone()), pe.clone());
            }
        }
        let penv = PolyLowerEnv {
            ir,
            snapshot_id: Some(&snap.id),
            module_name: &ex.module,
            domain: domain.clone(),
            var_polys: BTreeMap::new(),
            entity_params: BTreeSet::from([ep.clone()]),
            field_vars: fvars,
            post_field_vars: BTreeMap::new(),
            arg_vars: BTreeMap::new(),
        };
        for expr in exprs {
            let pe = match expr_to_poly(expr, &penv, 0) {
                Ok(p) => p,
                Err(_) => return ExposeMatOutcome::Nonlinear,
            };
            let Some((row, _)) = polyexpr_to_affine_row(&pe, bindings, var_order, domain) else {
                return ExposeMatOutcome::Nonlinear;
            };
            rows.push(row);
        }
    }
    if rows.is_empty() {
        rows.push(vec![zero_lit_domain(domain); n]);
    }
    ExposeMatOutcome::Rows(rows)
}

fn build_coupled_direction_matrix(
    ir: &UnifiedIr,
    snap: &IrSnapshot,
    ch: &IrChange,
    slot_idx_map: &BTreeMap<(&str, &str), usize>,
    n: usize,
    domain: &CoeffDomain,
) -> (Vec<Vec<ScalarLit>>, bool) {
    let scalar_params: Vec<String> = ch
        .params
        .iter()
        .filter(|(_, ty)| entity_or_arrow_qname(ty).is_none())
        .map(|(p, _)| p.clone())
        .collect();
    let param_type_map: BTreeMap<&str, &str> = ch
        .params
        .iter()
        .filter_map(|(p, ty)| entity_or_arrow_qname(ty).map(|tq| (p.as_str(), tq)))
        .collect();
    let entity_param_set: BTreeSet<String> =
        param_type_map.keys().map(|s| (*s).to_owned()).collect();

    let mut ext_coords: Vec<String> = (0..n).map(|i| format!("__s_{i}")).collect();
    let param_start = ext_coords.len();
    for sp in &scalar_params {
        ext_coords.push(format!("__p_{sp}"));
    }
    let Ok((ext_order, ext_bindings)) = ExprBindings::from_slices(&ext_coords, &[], &[]) else {
        return (vec![vec![zero_lit_domain(domain)]; n], false);
    };

    let mut dir_cols: Vec<Vec<ScalarLit>> =
        vec![vec![zero_lit_domain(domain); n]; scalar_params.len()];
    let mut nonlinear = false;

    for cl in &ch.raw_ast.clauses {
        if let ChangeClause::Allow {
            target,
            field,
            value,
            ..
        } = cl
        {
            let Some(&expected_tq) = param_type_map.get(target.as_str()) else {
                continue;
            };
            for (sid, subj) in &snap.subjects {
                if subj.type_qname != expected_tq {
                    continue;
                }
                let Some(&slot_i) = slot_idx_map.get(&(sid.as_str(), field.as_str())) else {
                    continue;
                };
                let mut fvars = BTreeMap::new();
                for ((s, f), &idx) in slot_idx_map {
                    if *s == sid {
                        fvars.insert(
                            (target.clone(), (*f).to_owned()),
                            PolyExpr::state(&ext_coords[idx]),
                        );
                    }
                }
                let avars: BTreeMap<String, PolyExpr> = scalar_params
                    .iter()
                    .enumerate()
                    .map(|(pi, sp)| (sp.clone(), PolyExpr::state(&ext_coords[param_start + pi])))
                    .collect();
                let penv = PolyLowerEnv {
                    ir,
                    snapshot_id: Some(&snap.id),
                    module_name: &ch.module,
                    domain: domain.clone(),
                    var_polys: BTreeMap::new(),
                    entity_params: entity_param_set.clone(),
                    field_vars: fvars,
                    post_field_vars: BTreeMap::new(),
                    arg_vars: avars,
                };
                let Ok(pe) = expr_to_poly(value, &penv, 0) else {
                    nonlinear = true;
                    continue;
                };
                let Some((ext_row, _)) =
                    polyexpr_to_affine_row(&pe, &ext_bindings, &ext_order, domain)
                else {
                    nonlinear = true;
                    continue;
                };
                for pi in 0..scalar_params.len() {
                    let c = ext_row[param_start + pi].clone();
                    if c != zero_lit_domain(domain) {
                        dir_cols[pi][slot_i] = c;
                    }
                }
            }
        }
    }

    // ゼロでないパラメータ列のみ残し、スカラー無引数時は固定許可フィールド単位方向を使用
    dir_cols.retain(|col| col.iter().any(|x| *x != zero_lit_domain(domain)));
    if dir_cols.is_empty() && scalar_params.is_empty() {
        for ((sid, fld), &slot_i) in slot_idx_map {
            if snap.subjects.get(*sid).is_some_and(|s| {
                ch.allows
                    .iter()
                    .any(|a| a.type_field == (s.type_qname.clone(), (*fld).to_owned()))
            }) {
                let mut col = vec![zero_lit_domain(domain); n];
                col[slot_i] = one_lit_domain(domain);
                dir_cols.push(col);
            }
        }
    }
    if dir_cols.is_empty() {
        dir_cols.push(vec![zero_lit_domain(domain); n]);
    }
    let d_cols = dir_cols.len();
    let mut matrix = vec![vec![zero_lit_domain(domain); d_cols]; n];
    for (ci, col) in dir_cols.iter().enumerate() {
        for ri in 0..n {
            matrix[ri][ci] = col[ri].clone();
        }
    }
    (matrix, nonlinear)
}
