//! `compose --visibility` 用アフィンモード構築・結合 `allow` 方向行列・複合 `reads` 行列低下。

use crate::compose::{one_lit_domain, polyexpr_to_affine_row, rat_or_int_to_rat, zero_lit_domain};
use crate::poly_lower::{
    PolyLowerEnv, PolyLowerError, entity_or_arrow_qname, expr_to_poly, formula_to_poly_equations,
    scalar_from_typed_ir_value,
};
use crate::shigure_bridge::{eval_err_to_ir, run_shigure_guarded};
use crate::solve::lower_expr::{WhenEvalResult, eval_fixed_when};
use crate::solve::lower_scan::{MutableScanCtx, expr_touches_mutable_or_search};
use archsig_common::control::{Control, Signal};
use archsig_eval::expr::{EvalCtx, eval_expr};
use archsig_eval::value_ops::{EvalTrace, EvalVal, format_ir_value};
use archsig_eval::{EvalError, SlotKey};
use archsig_ir::model::IrExpose;
use archsig_ir::{
    FieldState, IrChange, IrChangeClause, IrError, IrExposeClause, IrInvariant, IrResult,
    IrSnapshot, IrValue, ResourceLimitInfo, TypedExpr, UndeterminedCode, UnifiedIr,
};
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
    pub(crate) domain: &'a CoeffDomain,
    pub(crate) prov: Provenance,
    pub(crate) control: &'a Control,
}

pub(crate) enum AffineVisBuild {
    Ready(Box<VisibilityTaskSpec>),
    Interrupted(Signal, String),
    ResourceLimitExceeded(ResourceLimitInfo, String),
    Undetermined(UndeterminedCode, String),
    Unobserved(BTreeSet<SlotKey>, String),
}

fn raw_slots_to_keys(snap_id: &str, slots: BTreeSet<String>) -> BTreeSet<SlotKey> {
    slots
        .into_iter()
        .filter_map(|s| {
            let (sid, fld) = s.split_once('.')?;
            Some(SlotKey::new(snap_id, sid, fld))
        })
        .collect()
}

fn poly_err_to_vis_build(snap_id: &str, err: PolyLowerError, context: &str) -> AffineVisBuild {
    match err {
        PolyLowerError::Cancelled { signal, detail } => AffineVisBuild::Interrupted(signal, detail),
        PolyLowerError::ResourceLimitExceeded { info, detail } => {
            AffineVisBuild::ResourceLimitExceeded(info, detail)
        }
        PolyLowerError::Unobserved(slots) => {
            let detail = format!(
                "{context}: unobserved slot(s): {}",
                slots.iter().cloned().collect::<Vec<_>>().join(", ")
            );
            let keys = raw_slots_to_keys(snap_id, slots);
            if keys.is_empty() {
                AffineVisBuild::Undetermined(UndeterminedCode::UnobservedDependency, detail)
            } else {
                AffineVisBuild::Unobserved(keys, detail)
            }
        }
        PolyLowerError::UnsupportedCoeffDomain(msg) => {
            AffineVisBuild::Undetermined(UndeterminedCode::UnsupportedCoeffRing, msg)
        }
        PolyLowerError::NonPolynomial(msg)
        | PolyLowerError::EqualityExpected(msg)
        | PolyLowerError::Nonlinear(msg) => AffineVisBuild::Undetermined(
            UndeterminedCode::ApplicabilityConditionNotMet,
            format!("{context}: {msg}"),
        ),
    }
}

fn collect_poly_unobserved_slots(pe: &PolyExpr, snap_id: &str, out: &mut BTreeSet<SlotKey>) {
    match pe {
        PolyExpr::Unobserved { slot, .. } => {
            if let Some((sid, fld)) = slot.split_once('.') {
                out.insert(SlotKey::new(snap_id, sid, fld));
            }
        }
        PolyExpr::Neg(a) | PolyExpr::Pow(a, _) => collect_poly_unobserved_slots(a, snap_id, out),
        PolyExpr::Add(a, b) | PolyExpr::Sub(a, b) | PolyExpr::Mul(a, b) => {
            collect_poly_unobserved_slots(a, snap_id, out);
            collect_poly_unobserved_slots(b, snap_id, out);
        }
        PolyExpr::Const(_)
        | PolyExpr::ParamVar(_)
        | PolyExpr::ArgVar(_)
        | PolyExpr::StateVar(_) => {}
    }
}

pub(crate) fn build_affine_visibility_task(args: AffineVisArgs<'_>) -> IrResult<AffineVisBuild> {
    let AffineVisArgs {
        ir,
        snap,
        ch,
        exposes,
        req_invs,
        slot_coords,
        domain,
        prov,
        control,
    } = args;
    let in_scope_fields: BTreeSet<(&str, &str)> = exposes
        .iter()
        .flat_map(|e| {
            e.reads_fields
                .iter()
                .chain(e.optional_reads.iter().flat_map(|o| o.fields.iter()))
        })
        .chain(ch.target_fields.iter())
        .chain(req_invs.iter().flat_map(|inv| inv.support_fields.iter()))
        .map(|(tq, f)| (tq.as_str(), f.as_str()))
        .collect();

    let mut active_coords: Vec<&(String, String, String)> = Vec::with_capacity(slot_coords.len());
    let mut base_point: Vec<ScalarLit> = Vec::with_capacity(slot_coords.len());
    let mut base_missing: BTreeSet<SlotKey> = BTreeSet::new();
    for entry @ (sid, fld, _) in slot_coords {
        let Some(subj) = snap.subjects.get(sid) else {
            if sid == "_dummy" && fld == "_v" {
                continue;
            }
            base_missing.insert(SlotKey::new(&snap.id, sid, fld));
            continue;
        };
        match subj.fields.get(fld) {
            Some(FieldState::Known { value, ty, .. }) => {
                if let Some(lit) = scalar_from_typed_ir_value(value, ty, domain) {
                    active_coords.push(entry);
                    base_point.push(lit);
                } else if in_scope_fields.contains(&(subj.type_qname.as_str(), fld.as_str())) {
                    return Ok(AffineVisBuild::Undetermined(
                        UndeterminedCode::UnsupportedCoeffRing,
                        format!(
                            "slot `{}.{}` has non-scalar value incompatible with visibility affine domain",
                            sid, fld
                        ),
                    ));
                }
            }
            Some(FieldState::Missing { .. }) | None => {
                base_missing.insert(SlotKey::new(&snap.id, sid, fld));
            }
        }
    }
    if !base_missing.is_empty() {
        return Ok(AffineVisBuild::Unobserved(
            base_missing,
            "visibility `base_point` depends on unobserved slot(s)".to_owned(),
        ));
    }
    if active_coords.is_empty() {
        return Ok(AffineVisBuild::Undetermined(
            UndeterminedCode::UnsupportedCoeffRing,
            "visibility affine analysis found no scalar coordinates compatible with coefficient domain"
                .to_owned(),
        ));
    }

    let active_global_coords: Vec<String> = active_coords.iter().map(|(_, _, c)| c.clone()).collect();
    let n = active_global_coords.len();
    let (var_order, bindings) = ExprBindings::from_slices(&active_global_coords, &[], &[])
        .map_err(|e| archsig_ir::IrError::invalid("visibility_bindings", e.to_string()))?;

    let slot_map: BTreeMap<(String, String), PolyExpr> = active_coords
        .iter()
        .map(|(s, f, c)| ((s.clone(), f.clone()), PolyExpr::state(c)))
        .collect();
    let slot_idx_map: BTreeMap<(&str, &str), usize> = active_coords
        .iter()
        .enumerate()
        .map(|(i, (s, f, _))| ((s.as_str(), f.as_str()), i))
        .collect();

    let mut nonlinear = false;

    // 許容変更方向行列 D (n × d): allow 右辺式から各パラメータに対する結合方向ベクトルを厳密抽出
    let (direction_matrix, dir_nl, dir_missing) =
        match build_coupled_direction_matrix(ir, snap, ch, &slot_idx_map, n, domain, control) {
            Ok(v) => v,
            Err(early) => return Ok(early),
        };
    if !dir_missing.is_empty() {
        return Ok(AffineVisBuild::Unobserved(
            dir_missing,
            format!(
                "visibility `change` `{}` depends on unobserved slot(s)",
                ch.qname
            ),
        ));
    }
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
        if let Some(wexpr) = &inv.when_expr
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
            if let Some(wexpr) = &inv.when_expr {
                let tup = BTreeMap::from([(ep.clone(), sid.clone())]);
                match eval_fixed_when(ir, &snap.id, &inv.module, snap, wexpr, &tup, control) {
                    WhenEvalResult::True => {}
                    WhenEvalResult::False => continue,
                    WhenEvalResult::Missing { slots, .. } => {
                        return Ok(AffineVisBuild::Unobserved(
                            slots,
                            format!(
                                "visibility invariant `{}` `when` guard depends on unobserved slot(s)",
                                inv.qname
                            ),
                        ));
                    }
                    WhenEvalResult::Undetermined {
                        code,
                        limit_info,
                        detail,
                    } => {
                        return Ok(if code == UndeterminedCode::ResourceLimitExceeded
                            && let Some(info) = limit_info
                        {
                            AffineVisBuild::ResourceLimitExceeded(info, detail)
                        } else {
                            AffineVisBuild::Undetermined(code, detail)
                        });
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
            let polys = match formula_to_poly_equations(&inv.body, &penv) {
                Ok(v) => v,
                Err(PolyLowerError::Nonlinear(_)) => {
                    nonlinear = true;
                    break;
                }
                Err(e) => {
                    return Ok(poly_err_to_vis_build(
                        &snap.id,
                        e,
                        &format!(
                            "visibility affine analysis requires equality constraints in `{}`",
                            inv.qname
                        ),
                    ));
                }
            };
            for pe in polys {
                let mut miss = BTreeSet::new();
                collect_poly_unobserved_slots(&pe, &snap.id, &mut miss);
                if !miss.is_empty() {
                    return Ok(AffineVisBuild::Unobserved(
                        miss,
                        format!(
                            "visibility invariant `{}` depends on unobserved slot(s)",
                            inv.qname
                        ),
                    ));
                }
                let (row, c) = match try_affine_row_checked(
                    ir, control, &snap.id, &pe, &bindings, &var_order, domain,
                ) {
                    Ok(Some(v)) => v,
                    Ok(None) => {
                        nonlinear = true;
                        break;
                    }
                    Err(early) => return Ok(early),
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
        let mut opt_clauses: Vec<(Option<archsig_shigure::algebra::scalar::Rat>, &TypedExpr)> =
            Vec::new();
        for cl in &ex.clauses {
            match cl {
                IrExposeClause::Reads(exprs) => read_exprs.extend(exprs.iter()),
                IrExposeClause::OptionalReads { expr, cost } => {
                    opt_clauses.push((cost.as_ref().and_then(rat_or_int_to_rat), expr));
                }
                IrExposeClause::ObserveCost { .. } => {}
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
            mutable_type_fields: &mutable_tf,
            control,
        }) {
            ExposeMatOutcome::Rows(rows) => rows,
            ExposeMatOutcome::Nonlinear => {
                nonlinear = true;
                vec![vec![zero_lit_domain(domain); n]]
            }
            ExposeMatOutcome::Unobserved(slots, msg) => {
                return Ok(AffineVisBuild::Unobserved(slots, msg));
            }
            ExposeMatOutcome::Interrupted(sig, msg) => {
                return Ok(AffineVisBuild::Interrupted(sig, msg));
            }
            ExposeMatOutcome::Unsupported(msg) => {
                return Ok(AffineVisBuild::Undetermined(
                    UndeterminedCode::ApplicabilityConditionNotMet,
                    msg,
                ));
            }
            ExposeMatOutcome::Undetermined(code, msg) => {
                return Ok(AffineVisBuild::Undetermined(code, msg));
            }
            ExposeMatOutcome::ResourceLimitExceeded(info, msg) => {
                return Ok(AffineVisBuild::ResourceLimitExceeded(info, msg));
            }
        };
        patch_rows.push(pub_mat.clone());
        patches.push(VisibilityAffinePatchSpec {
            id: ex.qname.clone(),
            coords: active_global_coords.clone(),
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
                mutable_type_fields: &mutable_tf,
                control,
            }) {
                ExposeMatOutcome::Rows(rows) => rows,
                ExposeMatOutcome::Nonlinear => {
                    nonlinear = true;
                    vec![vec![zero_lit_domain(domain); n]]
                }
                ExposeMatOutcome::Unobserved(slots, msg) => {
                    return Ok(AffineVisBuild::Unobserved(slots, msg));
                }
                ExposeMatOutcome::Interrupted(sig, msg) => {
                    return Ok(AffineVisBuild::Interrupted(sig, msg));
                }
                ExposeMatOutcome::Unsupported(msg) => {
                    return Ok(AffineVisBuild::Undetermined(
                        UndeterminedCode::ApplicabilityConditionNotMet,
                        msg,
                    ));
                }
                ExposeMatOutcome::Undetermined(code, msg) => {
                    return Ok(AffineVisBuild::Undetermined(code, msg));
                }
                ExposeMatOutcome::ResourceLimitExceeded(info, msg) => {
                    return Ok(AffineVisBuild::ResourceLimitExceeded(info, msg));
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
                    on_coords: active_global_coords.clone(),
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
            coords: active_global_coords,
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
    Unobserved(BTreeSet<SlotKey>, String),
    Interrupted(Signal, String),
    ResourceLimitExceeded(ResourceLimitInfo, String),
    Undetermined(UndeterminedCode, String),
    Unsupported(String),
}

impl ExposeMatOutcome {
    fn from_vis_build(early: AffineVisBuild) -> Self {
        match early {
            AffineVisBuild::Interrupted(sig, msg) => Self::Interrupted(sig, msg),
            AffineVisBuild::ResourceLimitExceeded(info, msg) => {
                Self::ResourceLimitExceeded(info, msg)
            }
            AffineVisBuild::Unobserved(slots, msg) => Self::Unobserved(slots, msg),
            AffineVisBuild::Undetermined(UndeterminedCode::ApplicabilityConditionNotMet, msg) => {
                Self::Unsupported(msg)
            }
            AffineVisBuild::Undetermined(code, msg) => Self::Undetermined(code, msg),
            AffineVisBuild::Ready(_) => {
                Self::Unsupported("unexpected ready outcome in visibility error path".to_owned())
            }
        }
    }
}

fn try_affine_row_checked(
    ir: &UnifiedIr,
    control: &Control,
    snap_id: &str,
    pe: &PolyExpr,
    bindings: &ExprBindings,
    var_order: &VarOrder,
    domain: &CoeffDomain,
) -> Result<Option<(Vec<ScalarLit>, ScalarLit)>, AffineVisBuild> {
    match run_shigure_guarded(ir, control, || {
        polyexpr_to_affine_row(pe, bindings, var_order, domain)
    }) {
        Ok(Ok(opt)) => Ok(opt),
        Ok(Err(PolyLowerError::Nonlinear(_))) => Ok(None),
        Ok(Err(e)) => Err(poly_err_to_vis_build(snap_id, e, "visibility affine row")),
        Err(EvalError::Interrupted { signal, detail }) => {
            Err(AffineVisBuild::Interrupted(signal, detail))
        }
        Err(EvalError::Undetermined {
            code,
            limit_info,
            detail,
            missing_slots,
            ..
        }) => {
            if code == UndeterminedCode::UnobservedDependency && !missing_slots.is_empty() {
                Err(AffineVisBuild::Unobserved(missing_slots, detail))
            } else if code == UndeterminedCode::ResourceLimitExceeded
                && let Some(info) = limit_info
            {
                Err(AffineVisBuild::ResourceLimitExceeded(info, detail))
            } else {
                Err(AffineVisBuild::Undetermined(code, detail))
            }
        }
        Err(e) => Err(AffineVisBuild::Undetermined(
            UndeterminedCode::ApplicabilityConditionNotMet,
            e.to_string(),
        )),
    }
}

struct LowerExposeArgs<'a> {
    ir: &'a UnifiedIr,
    snap: &'a IrSnapshot,
    ex: &'a IrExpose,
    exprs: &'a [&'a TypedExpr],
    slot_map: &'a BTreeMap<(String, String), PolyExpr>,
    bindings: &'a ExprBindings,
    var_order: &'a VarOrder,
    domain: &'a CoeffDomain,
    mutable_type_fields: &'a BTreeSet<(String, String)>,
    control: &'a Control,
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
        mutable_type_fields,
        control,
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
    if let Some(wexpr) = &ex.when_expr
        && expr_touches_mutable_or_search(
            wexpr,
            &MutableScanCtx {
                ir,
                module_name: &ex.module,
                using_schemas: &snap.using_schemas,
                entity_params: &ex.params,
                search_vars: &[],
                mutable_type_fields,
            },
        )
    {
        return ExposeMatOutcome::Unsupported(format!(
            "expose `{}` `when` guard references mutable slot(s)",
            ex.qname
        ));
    }
    let mut rows = Vec::new();
    for (sid, subj) in &snap.subjects {
        if subj.type_qname != ep_tq {
            continue;
        }
        if let Some(wexpr) = &ex.when_expr {
            let tup = BTreeMap::from([(ep.clone(), sid.clone())]);
            match eval_fixed_when(ir, &snap.id, &ex.module, snap, wexpr, &tup, control) {
                WhenEvalResult::True => {}
                WhenEvalResult::False => continue,
                WhenEvalResult::Missing { slots, .. } => {
                    return ExposeMatOutcome::Unobserved(
                        slots,
                        format!(
                            "expose `{}` `when` guard depends on unobserved slot(s)",
                            ex.qname
                        ),
                    );
                }
                WhenEvalResult::Undetermined {
                    code,
                    limit_info,
                    detail,
                } => {
                    return if code == UndeterminedCode::ResourceLimitExceeded
                        && let Some(info) = limit_info
                    {
                        ExposeMatOutcome::ResourceLimitExceeded(info, detail)
                    } else if code == UndeterminedCode::ApplicabilityConditionNotMet {
                        ExposeMatOutcome::Unsupported(detail)
                    } else {
                        ExposeMatOutcome::Undetermined(code, detail)
                    };
                }
                WhenEvalResult::Invalid(msg) => {
                    return ExposeMatOutcome::Unsupported(msg);
                }
                WhenEvalResult::Interrupted(sig, detail) => {
                    return ExposeMatOutcome::Interrupted(sig, detail);
                }
            }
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
                Err(PolyLowerError::Nonlinear(_)) => return ExposeMatOutcome::Nonlinear,
                Err(e) => {
                    return ExposeMatOutcome::from_vis_build(poly_err_to_vis_build(
                        &snap.id,
                        e,
                        &format!("expose `{}` expression", ex.qname),
                    ));
                }
            };
            let mut miss = BTreeSet::new();
            collect_poly_unobserved_slots(&pe, &snap.id, &mut miss);
            if !miss.is_empty() {
                return ExposeMatOutcome::Unobserved(
                    miss,
                    format!(
                        "expose `{}` expression depends on unobserved slot(s)",
                        ex.qname
                    ),
                );
            }
            let (row, _) =
                match try_affine_row_checked(ir, control, &snap.id, &pe, bindings, var_order, domain)
                {
                    Ok(Some(v)) => v,
                    Ok(None) => return ExposeMatOutcome::Nonlinear,
                    Err(early) => return ExposeMatOutcome::from_vis_build(early),
                };
            rows.push(row);
        }
    }
    if rows.is_empty() {
        rows.push(vec![zero_lit_domain(domain); n]);
    }
    ExposeMatOutcome::Rows(rows)
}

type CoupledDirectionMatrix = (Vec<Vec<ScalarLit>>, bool, BTreeSet<SlotKey>);

fn build_coupled_direction_matrix(
    ir: &UnifiedIr,
    snap: &IrSnapshot,
    ch: &IrChange,
    slot_idx_map: &BTreeMap<(&str, &str), usize>,
    n: usize,
    domain: &CoeffDomain,
    control: &Control,
) -> Result<CoupledDirectionMatrix, AffineVisBuild> {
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
    let (ext_order, ext_bindings) = ExprBindings::from_slices(&ext_coords, &[], &[]).map_err(|e| {
        AffineVisBuild::Undetermined(
            UndeterminedCode::ApplicabilityConditionNotMet,
            format!("invalid visibility direction bindings: {e}"),
        )
    })?;

    let mut dir_cols: Vec<Vec<ScalarLit>> =
        vec![vec![zero_lit_domain(domain); n]; scalar_params.len()];
    let mut nonlinear = false;
    let mut dir_missing = BTreeSet::new();

    for cl in &ch.clauses {
        if let IrChangeClause::Allow {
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
                let pe = match expr_to_poly(value, &penv, 0) {
                    Ok(p) => p,
                    Err(PolyLowerError::Nonlinear(_)) => {
                        nonlinear = true;
                        continue;
                    }
                    Err(e) => {
                        return Err(poly_err_to_vis_build(
                            &snap.id,
                            e,
                            &format!("visibility `change` `{}` allow rhs", ch.qname),
                        ));
                    }
                };
                collect_poly_unobserved_slots(&pe, &snap.id, &mut dir_missing);
                let (ext_row, _) = match try_affine_row_checked(
                    ir,
                    control,
                    &snap.id,
                    &pe,
                    &ext_bindings,
                    &ext_order,
                    domain,
                ) {
                    Ok(Some(v)) => v,
                    Ok(None) => {
                        nonlinear = true;
                        continue;
                    }
                    Err(early) => return Err(early),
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
    Ok((matrix, nonlinear, dir_missing))
}

pub(super) enum FiniteEvalErr {
    Interrupted(Signal, String),
    Unobserved(BTreeSet<SlotKey>, String),
    Undet(UndeterminedCode, Option<ResourceLimitInfo>, String),
    Fatal(IrError),
}

pub(super) fn eval_expose_reads(
    ir: &UnifiedIr,
    snap: &IrSnapshot,
    ov: &archsig_eval::SnapshotOverlay,
    ex: &IrExpose,
    control: &Control,
) -> Result<Vec<String>, FiniteEvalErr> {
    let mut exprs = Vec::new();
    for cl in &ex.clauses {
        if let IrExposeClause::Reads(es) = cl {
            exprs.extend(es.iter());
        }
    }
    eval_expose_exprs(ir, snap, ov, ex, &exprs, control)
}

pub(super) fn eval_expose_exprs(
    ir: &UnifiedIr,
    snap: &IrSnapshot,
    ov: &archsig_eval::SnapshotOverlay,
    ex: &IrExpose,
    exprs: &[&TypedExpr],
    control: &Control,
) -> Result<Vec<String>, FiniteEvalErr> {
    let ectx = EvalCtx {
        ir,
        snapshot_id: &snap.id,
        overlay: Some(ov),
        post_overlay: None,
        module_name: &ex.module,
        using_schemas: &snap.using_schemas,
        control: Some(control),
        excluded_subjects: None,
    };
    let (pname, pty) = ex.params.first().ok_or_else(|| {
        FiniteEvalErr::Undet(
            UndeterminedCode::ApplicabilityConditionNotMet,
            None,
            format!("expose `{}` has no entity parameter", ex.qname),
        )
    })?;
    let expected_tq = entity_or_arrow_qname(pty).ok_or_else(|| {
        FiniteEvalErr::Undet(
            UndeterminedCode::ApplicabilityConditionNotMet,
            None,
            format!("expose `{}` param `{pname}` is not an entity", ex.qname),
        )
    })?;
    let mut vals = Vec::new();
    for (sid, subj) in &snap.subjects {
        if subj.type_qname != expected_tq {
            continue;
        }
        let mut env = BTreeMap::new();
        env.insert(
            pname.clone(),
            EvalVal::Known(IrValue::SubjectRef {
                snapshot: snap.id.clone(),
                subject: sid.clone(),
            }),
        );
        let mut tr = EvalTrace::default();
        if let Some(wexpr) = &ex.when_expr {
            match eval_expr(&ectx, wexpr, &env, &mut tr, 0) {
                Ok(EvalVal::Known(IrValue::Bool(true))) => {}
                Ok(EvalVal::Known(IrValue::Bool(false))) => {
                    vals.push("none".to_owned());
                    continue;
                }
                Ok(EvalVal::Unknown { missing_slots }) => {
                    return Err(FiniteEvalErr::Unobserved(
                        missing_slots,
                        format!("expose `{}` `when` guard observed missing slot", ex.qname),
                    ));
                }
                Ok(_) => {
                    return Err(FiniteEvalErr::Undet(
                        UndeterminedCode::ApplicabilityConditionNotMet,
                        None,
                        format!(
                            "expose `{}` `when` guard did not evaluate to bool",
                            ex.qname
                        ),
                    ));
                }
                Err(EvalError::Interrupted { signal, detail }) => {
                    return Err(FiniteEvalErr::Interrupted(signal, detail));
                }
                Err(EvalError::Undetermined {
                    code,
                    limit_info,
                    detail,
                    missing_slots,
                    ..
                }) => {
                    if code == UndeterminedCode::UnobservedDependency && !missing_slots.is_empty() {
                        return Err(FiniteEvalErr::Unobserved(missing_slots, detail));
                    }
                    return Err(FiniteEvalErr::Undet(code, limit_info, detail));
                }
                Err(e) => return Err(FiniteEvalErr::Fatal(eval_err_to_ir(e))),
            }
        }
        for expr in exprs {
            match eval_expr(&ectx, expr, &env, &mut tr, 0) {
                Ok(EvalVal::Unknown { missing_slots }) => {
                    return Err(FiniteEvalErr::Unobserved(
                        missing_slots,
                        format!("expose `{}` read observed missing slot", ex.qname),
                    ));
                }
                Ok(v) => match v.into_ir_value() {
                    Some(ir_v) => {
                        vals.push(format_ir_value(&ir_v));
                    }
                    None => {
                        return Err(FiniteEvalErr::Undet(
                            UndeterminedCode::UnobservedDependency,
                            None,
                            format!("expose `{}` read observed missing slot", ex.qname),
                        ));
                    }
                },
                Err(EvalError::Interrupted { signal, detail }) => {
                    return Err(FiniteEvalErr::Interrupted(signal, detail));
                }
                Err(EvalError::Undetermined {
                    code,
                    limit_info,
                    detail,
                    missing_slots,
                    ..
                }) => {
                    if code == UndeterminedCode::UnobservedDependency && !missing_slots.is_empty() {
                        return Err(FiniteEvalErr::Unobserved(missing_slots, detail));
                    }
                    return Err(FiniteEvalErr::Undet(code, limit_info, detail));
                }
                Err(e) => return Err(FiniteEvalErr::Fatal(eval_err_to_ir(e))),
            }
        }
    }
    if vals.is_empty() {
        vals.push("0".to_owned());
    }
    Ok(vals)
}
