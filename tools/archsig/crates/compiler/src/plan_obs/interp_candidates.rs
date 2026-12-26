//! Stage B-4 `plan-obs --interpretation` 候補空間・ターゲット等式・追加観測候補の構築。

use crate::plan_obs::interp_lower::{
    BuildFamilyInput, InterpLowerStop, eval_expr_to_scalar, is_change_param_entity,
    resolve_entity_type_name,
};
use crate::poly_lower::{
    PolyLowerEnv, PolyLowerError, expr_to_poly, formula_to_poly_equations, poly_to_affine_row,
};
use crate::shigure_bridge::{FieldObserveCosts, collect_field_observe_costs};
use archsig_eval::{EvalVal, SlotKey};
use archsig_ir::model::{IrChange, IrSnapshot, IrValue};
use archsig_ir::{IrChangeClause, IrInvariant, UndeterminedCode, UnifiedIr};
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::ir::change::NamedPoly;
use archsig_shigure::ir::family::CandidateMember;
use archsig_shigure::ir::observation::CandidateObservationDecl;
use archsig_shigure::ir::presentation::CoordValue;
use archsig_shigure::ir::provenance::SourceRef;
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use num_bigint::BigInt;
use num_traits::Zero;
use std::collections::{BTreeMap, BTreeSet};

pub(crate) struct BaseAndCandidates {
    pub b_vars: Vec<String>,
    pub base_value: Vec<ScalarLit>,
    pub reading_q: Vec<PolyExpr>,
    pub c_vars: Vec<String>,
    pub pi: Vec<PolyExpr>,
    pub cand_members: Vec<CandidateMember>,
}

pub(crate) type BaseCoordsTuple = (
    Vec<String>,
    Vec<ScalarLit>,
    Vec<PolyExpr>,
    Vec<String>,
    Vec<PolyExpr>,
);

pub(crate) fn build_base_coords_and_pi(
    b_coords: &[(String, ScalarLit)],
    zero: &ScalarLit,
    include_const_cand: bool,
) -> BaseCoordsTuple {
    let (b_vars, base_value, reading_q) = if b_coords.is_empty() {
        (
            vec!["__const_base".to_owned()],
            vec![zero.clone()],
            vec![PolyExpr::Const(zero.clone())],
        )
    } else {
        (
            b_coords.iter().map(|(c, _)| format!("b:{c}")).collect(),
            b_coords.iter().map(|(_, v)| v.clone()).collect(),
            b_coords
                .iter()
                .map(|(c, _)| PolyExpr::ParamVar(c.clone()))
                .collect(),
        )
    };
    let c_vars: Vec<String> = if b_coords.is_empty() && include_const_cand {
        vec!["__cand_const".to_owned()]
    } else {
        b_coords.iter().map(|(c, _)| format!("c:{c}")).collect()
    };
    let pi: Vec<PolyExpr> = if b_coords.is_empty() {
        vec![PolyExpr::Const(zero.clone())]
    } else {
        b_coords
            .iter()
            .map(|(c, _)| PolyExpr::ParamVar(format!("c:{c}")))
            .collect()
    };
    (b_vars, base_value, reading_q, c_vars, pi)
}

pub(crate) fn build_base_and_candidates(
    inp: &BuildFamilyInput<'_>,
    b_coords: &[(String, ScalarLit)],
    known_map: &BTreeMap<String, ScalarLit>,
    missing_in_snap: &BTreeMap<String, (String, String)>,
    field_types: &BTreeMap<String, ResolvedType>,
    zero: &ScalarLit,
    default_origin: &SourceRef,
) -> Result<BaseAndCandidates, InterpLowerStop> {
    let (b_vars, base_value, reading_q, mut c_vars, pi) =
        build_base_coords_and_pi(b_coords, zero, true);

    if let Some(ch) = inp.change {
        if ch.when_expr.is_some()
            || ch.has_goal
            || ch.has_invertible
            || !ch.fixed_decls.is_empty()
            || !ch.fixed_fields.is_empty()
        {
            return Err(InterpLowerStop::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                limit_info: None,
                missing_slots: BTreeSet::new(),
                detail: format!(
                    "change `{}` uses `when`/`fix`/`goal`/`invertible` clauses unsupported in finite interpretation candidate lowering",
                    ch.qname
                ),
            });
        }
        if ch.params.len() != 1 || !is_change_param_entity(&ch.params[0].1) {
            return Err(InterpLowerStop::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                limit_info: None,
                missing_slots: BTreeSet::new(),
                detail: format!(
                    "change `{}` must bind a single entity parameter in finite interpretation lowering",
                    ch.qname
                ),
            });
        }
        let has_allow_clauses = ch
            .clauses
            .iter()
            .any(|c| matches!(c, IrChangeClause::Allow { .. }));
        let mut cands = Vec::new();
        let pt: BTreeMap<String, String> = ch
            .params
            .iter()
            .filter_map(|(n, t)| resolve_entity_type_name(t).map(|q| (n.clone(), q.to_owned())))
            .collect();
        for (cl_idx, cl) in ch.clauses.iter().enumerate() {
            if let IrChangeClause::Allow {
                target,
                field,
                value,
                ..
            } = cl
                && let Some(tq) = pt.get(target)
            {
                for (subj_id, subj) in &inp.snap.subjects {
                    if subj.type_qname != *tq && !subj.type_qname.ends_with(&format!(".{tq}")) {
                        continue;
                    }
                    let coord = format!("{subj_id}.{field}");
                    let cname = format!("c:{coord}");
                    if !c_vars.contains(&cname) {
                        c_vars.push(cname.clone());
                    }
                    let ty = field_types.get(&coord).cloned().unwrap_or(ResolvedType::Z);
                    let mut env = BTreeMap::new();
                    env.insert(
                        target.clone(),
                        EvalVal::Known(IrValue::SubjectRef {
                            snapshot: inp.snap_id.to_owned(),
                            subject: subj_id.clone(),
                        }),
                    );
                    let lit = eval_expr_to_scalar(inp, value, &env, &ty)?;
                    let mut assigns = BTreeMap::new();
                    if b_coords.is_empty() {
                        assigns.insert(
                            "__cand_const".to_owned(),
                            CoordValue::Observed(zero.clone()),
                        );
                    } else {
                        for (bc, bv) in b_coords {
                            assigns.insert(format!("c:{bc}"), CoordValue::Observed(bv.clone()));
                        }
                    }
                    assigns.insert(cname, CoordValue::Observed(lit));
                    cands.push(CandidateMember {
                        id: format!("{}_{subj_id}_{field}_{cl_idx}", ch.name),
                        assignments: assigns,
                        origin: default_origin.clone(),
                    });
                }
            }
        }
        if has_allow_clauses && cands.is_empty() {
            return Err(InterpLowerStop::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                limit_info: None,
                missing_slots: BTreeSet::new(),
                detail: format!(
                    "change `{}` allow clauses matched zero subjects in snapshot `{}`",
                    ch.qname, inp.snap_id
                ),
            });
        }
        let branch_assigned_all: BTreeSet<String> = if inp.interp.branches.is_empty() {
            BTreeSet::new()
        } else {
            let mut iter = inp.interp.branches.iter().map(|br| {
                br.assigns
                    .iter()
                    .filter(|(_, _, bv, _, _)| {
                        !matches!(bv, archsig_ir::CheckedBranchVal::Value(None))
                    })
                    .map(|(s, f, _, _, _)| format!("{s}.{f}"))
                    .collect::<BTreeSet<String>>()
            });
            let first = iter.next().unwrap_or_default();
            iter.fold(first, |acc, set| acc.intersection(&set).cloned().collect())
        };
        for cm in &mut cands {
            for cv in &c_vars {
                if cm.assignments.contains_key(cv) {
                    continue;
                }
                if cv == "__cand_const" {
                    cm.assignments
                        .insert(cv.clone(), CoordValue::Observed(zero.clone()));
                    continue;
                }
                let raw_coord = cv.strip_prefix("c:").unwrap_or(cv.as_str());
                if let Some(known_val) = known_map.get(raw_coord) {
                    cm.assignments
                        .insert(cv.clone(), CoordValue::Observed(known_val.clone()));
                } else if branch_assigned_all.contains(raw_coord) {
                    return Err(InterpLowerStop::Undetermined {
                        code: UndeterminedCode::ApplicabilityConditionNotMet,
                        limit_info: None,
                        missing_slots: BTreeSet::new(),
                        detail: format!(
                            "change `{}` candidate leaves branch-dependent slot `{raw_coord}` unmodified without a base observation; use a parametric change or bind all branch-assigned slots",
                            ch.qname
                        ),
                    });
                } else if let Some((su, fl)) = missing_in_snap.get(raw_coord) {
                    return Err(InterpLowerStop::Undetermined {
                        code: UndeterminedCode::UnobservedDependency,
                        limit_info: None,
                        missing_slots: BTreeSet::from([SlotKey::new(inp.snap_id, su, fl)]),
                        detail: format!(
                            "change `{}` candidate leaves slot `{raw_coord}` unobserved",
                            ch.qname
                        ),
                    });
                } else {
                    return Err(InterpLowerStop::Undetermined {
                        code: UndeterminedCode::ApplicabilityConditionNotMet,
                        limit_info: None,
                        missing_slots: BTreeSet::new(),
                        detail: format!(
                            "change `{}` candidate lacks value for coordinate `{raw_coord}`",
                            ch.qname
                        ),
                    });
                }
            }
        }
        if !cands.is_empty() {
            return Ok(BaseAndCandidates {
                b_vars,
                base_value,
                reading_q,
                c_vars,
                pi,
                cand_members: cands,
            });
        }
    }

    let mut id_assigns = BTreeMap::new();
    if b_coords.is_empty() {
        id_assigns.insert(
            "__cand_const".to_owned(),
            CoordValue::Observed(zero.clone()),
        );
    } else {
        for (bc, bv) in b_coords {
            id_assigns.insert(format!("c:{bc}"), CoordValue::Observed(bv.clone()));
        }
    }
    let cands = vec![CandidateMember {
        id: "identity".to_owned(),
        assignments: id_assigns,
        origin: default_origin.clone(),
    }];
    Ok(BaseAndCandidates {
        b_vars,
        base_value,
        reading_q,
        c_vars,
        pi,
        cand_members: cands,
    })
}

pub(crate) fn collect_allowed_change_coords(
    snap: &IrSnapshot,
    change_opt: Option<&IrChange>,
) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let Some(ch) = change_opt else {
        return out;
    };
    for subj in snap.subjects.values() {
        for rule in &ch.allows {
            let (tq, fld) = &rule.type_field;
            if subj.type_qname == *tq || subj.type_qname.ends_with(&format!(".{tq}")) {
                out.insert(format!("{}.{fld}", subj.id));
            }
        }
    }
    out
}

fn interp_poly_lower_err(snap_id: &str, err: PolyLowerError) -> Result<(), InterpLowerStop> {
    match err {
        PolyLowerError::Cancelled { signal, detail } => Err(InterpLowerStop::Interrupted(
            archsig_eval::EvalError::interrupted(signal, detail),
        )),
        PolyLowerError::ResourceLimitExceeded { info, detail } => {
            Err(InterpLowerStop::Undetermined {
                code: UndeterminedCode::ResourceLimitExceeded,
                limit_info: Some(info),
                missing_slots: BTreeSet::new(),
                detail,
            })
        }
        PolyLowerError::Unobserved(raw) => {
            let missing_slots = crate::shigure_bridge::raw_slots_to_keys(Some(snap_id), &raw);
            Err(InterpLowerStop::Undetermined {
                code: UndeterminedCode::UnobservedDependency,
                limit_info: None,
                missing_slots,
                detail: format!(
                    "unobserved slot(s) in target lowering: {}",
                    raw.into_iter().collect::<Vec<_>>().join(", ")
                ),
            })
        }
        PolyLowerError::UnsupportedCoeffDomain(detail) => Err(InterpLowerStop::Undetermined {
            code: UndeterminedCode::UnsupportedCoeffRing,
            limit_info: None,
            missing_slots: BTreeSet::new(),
            detail,
        }),
        PolyLowerError::NonPolynomial(_)
        | PolyLowerError::EqualityExpected(_)
        | PolyLowerError::Nonlinear(_) => Ok(()),
    }
}

pub(crate) struct TargetEqLowerArgs<'a> {
    pub ir: &'a UnifiedIr,
    pub snap_id: &'a str,
    pub snap: &'a IrSnapshot,
    pub domain: &'a CoeffDomain,
    pub target_invs: &'a [&'a IrInvariant],
    pub branch_coords: &'a BTreeSet<String>,
    pub allowed_change_coords: &'a BTreeSet<String>,
    pub control: &'a archsig_common::control::Control,
}

/// すべてのターゲット不変条件・全該当 subject を記号等式へ完全に低下できたときのみ `Some` を返す。
pub(crate) fn try_lower_target_equations_with_change(
    args: TargetEqLowerArgs<'_>,
) -> Result<Option<Vec<NamedPoly>>, InterpLowerStop> {
    let TargetEqLowerArgs {
        ir,
        snap_id,
        snap,
        domain,
        target_invs,
        branch_coords,
        allowed_change_coords,
        control,
    } = args;
    if target_invs.is_empty() {
        return Ok(Some(Vec::new()));
    }
    let mut allowed_vars: Vec<String> = Vec::new();
    let mut seen_vars = BTreeSet::new();
    for c in branch_coords {
        if seen_vars.insert(c.clone()) {
            allowed_vars.push(c.clone());
        }
    }
    for c in allowed_change_coords {
        let cc = format!("c:{c}");
        if seen_vars.insert(cc.clone()) {
            allowed_vars.push(cc);
        }
    }

    let mut out = Vec::new();
    for inv in target_invs {
        if inv.when_expr.is_some() || !inv.scalar_params.is_empty() || inv.entity_params.len() != 1
        {
            return Ok(None);
        }
        let (pname, pty) = &inv.entity_params[0];
        let target_tq = resolve_entity_type_name(pty);
        let matching_subjects: Vec<_> = snap
            .subjects
            .values()
            .filter(|s| {
                target_tq.is_some_and(|tq| {
                    s.type_qname == tq || s.type_qname.ends_with(&format!(".{tq}"))
                })
            })
            .collect();
        if matching_subjects.is_empty() {
            return Ok(None);
        }
        for subj in matching_subjects {
            let mut field_vars = BTreeMap::new();
            for fname in subj.fields.keys() {
                let coord = format!("{}.{fname}", subj.id);
                let sym = if allowed_change_coords.contains(&coord) {
                    format!("c:{coord}")
                } else {
                    coord.clone()
                };
                if seen_vars.contains(&sym) {
                    field_vars.insert((pname.clone(), fname.clone()), PolyExpr::ParamVar(sym));
                }
            }
            let mut entity_params = BTreeSet::new();
            entity_params.insert(pname.clone());
            let env = PolyLowerEnv {
                ir,
                snapshot_id: Some(snap_id),
                domain: domain.clone(),
                var_polys: BTreeMap::new(),
                entity_params,
                field_vars,
                post_field_vars: BTreeMap::new(),
                arg_vars: BTreeMap::new(),
            };
            let polys = match formula_to_poly_equations(&inv.body, &env) {
                Ok(polys) => polys,
                Err(e) => {
                    interp_poly_lower_err(snap_id, e)?;
                    return Ok(None);
                }
            };
            if polys.is_empty() {
                return Ok(None);
            }
            for (idx, p) in polys.into_iter().enumerate() {
                match crate::shigure_bridge::run_shigure_guarded(ir, control, || {
                    poly_to_affine_row(&p, &allowed_vars, domain)
                }) {
                    Ok(Ok(_)) => {}
                    Ok(Err(e)) => {
                        interp_poly_lower_err(snap_id, e)?;
                        return Ok(None);
                    }
                    Err(archsig_eval::EvalError::Interrupted { signal, detail }) => {
                        return Err(InterpLowerStop::Interrupted(
                            archsig_eval::EvalError::interrupted(signal, detail),
                        ));
                    }
                    Err(archsig_eval::EvalError::Undetermined {
                        code,
                        limit_info,
                        detail,
                        missing_slots,
                        ..
                    }) => {
                        return Err(InterpLowerStop::Undetermined {
                            code,
                            limit_info,
                            missing_slots,
                            detail,
                        });
                    }
                    Err(e) => return Err(InterpLowerStop::Interrupted(e)),
                }
                out.push(NamedPoly::new(
                    format!("{}:{}:{idx}", inv.qname, subj.id),
                    p,
                ));
            }
        }
    }
    Ok(Some(out))
}

pub(crate) fn extract_single_candidate_overrides(
    cand: &CandidateMember,
    field_types: &BTreeMap<String, ResolvedType>,
    allowed_change_coords: &BTreeSet<String>,
) -> archsig_eval::EvalResult<BTreeMap<(String, String), Option<IrValue>>> {
    let mut out = BTreeMap::new();
    for (k, cv) in &cand.assignments {
        let Some(coord) = k.strip_prefix("c:") else {
            continue;
        };
        if !allowed_change_coords.contains(coord) {
            continue;
        }
        let Some((subj, fld)) = coord.split_once('.') else {
            continue;
        };
        let CoordValue::Observed(lit) = cv else {
            continue;
        };
        let ty = field_types.get(coord).cloned().unwrap_or(ResolvedType::Z);
        let iv = crate::poly_lower::scalar_to_ir_value(lit, &ty)?;
        out.insert((subj.to_owned(), fld.to_owned()), Some(iv));
    }
    Ok(out)
}

pub(crate) fn build_candidate_observations(
    ir: &UnifiedIr,
    snap: &IrSnapshot,
    domain: &CoeffDomain,
    branch_coords: &BTreeSet<String>,
    known_map: &BTreeMap<String, ScalarLit>,
    origin: &SourceRef,
) -> Result<Vec<CandidateObservationDecl>, InterpLowerStop> {
    let costs: FieldObserveCosts = collect_field_observe_costs(ir);
    let subj_types: BTreeMap<String, String> = snap
        .subjects
        .iter()
        .map(|(id, s)| (id.clone(), s.type_qname.clone()))
        .collect();

    let mut decls = Vec::new();
    for coord in branch_coords {
        if known_map.contains_key(coord) {
            continue;
        }
        let (subj, fld) = coord.split_once('.').unwrap_or(("", coord.as_str()));
        let tq = subj_types.get(subj).map_or("", String::as_str);
        let cost_val = costs
            .lookup(tq, fld)
            .map(ceil_ir_rat)
            .unwrap_or_else(|| BigInt::from(1));
        decls.push(CandidateObservationDecl {
            id: coord.clone(),
            components: vec![NamedPoly::new(
                coord.clone(),
                PolyExpr::ParamVar(coord.clone()),
            )],
            cost: Some(cost_val),
            origin: origin.clone(),
        });
    }

    for view in ir.visibility_cover.views.values() {
        if view.params.len() != 1 {
            continue;
        }
        let (pname, pty) = &view.params[0];
        let Some(tq) = resolve_entity_type_name(pty) else {
            continue;
        };
        let cost = view
            .observe_cost
            .as_ref()
            .map(ceil_ir_rat)
            .unwrap_or_else(|| BigInt::from(1));
        for subj in snap.subjects.values() {
            if subj.type_qname != tq && !subj.type_qname.ends_with(&format!(".{tq}")) {
                continue;
            }
            let mut field_vars = BTreeMap::new();
            for fname in subj.fields.keys() {
                let coord = format!("{}.{fname}", subj.id);
                if branch_coords.contains(&coord) {
                    field_vars.insert((pname.clone(), fname.clone()), PolyExpr::ParamVar(coord));
                } else if let Some(lit) = known_map.get(&coord) {
                    field_vars.insert((pname.clone(), fname.clone()), PolyExpr::Const(lit.clone()));
                }
            }
            let mut ep = BTreeSet::new();
            ep.insert(pname.clone());
            let env = PolyLowerEnv {
                ir,
                snapshot_id: None,
                domain: domain.clone(),
                var_polys: BTreeMap::new(),
                entity_params: ep,
                field_vars,
                post_field_vars: BTreeMap::new(),
                arg_vars: BTreeMap::new(),
            };
            match expr_to_poly(&view.body, &env, 0) {
                Ok(poly) => {
                    let id = format!("view:{}:{}", view.qname, subj.id);
                    decls.push(CandidateObservationDecl {
                        id: id.clone(),
                        components: vec![NamedPoly::new(id, poly)],
                        cost: Some(cost.clone()),
                        origin: origin.clone(),
                    });
                }
                Err(PolyLowerError::Cancelled { signal, detail }) => {
                    return Err(InterpLowerStop::Interrupted(
                        archsig_eval::EvalError::interrupted(signal, detail),
                    ));
                }
                Err(PolyLowerError::ResourceLimitExceeded { info, detail }) => {
                    return Err(InterpLowerStop::Undetermined {
                        code: UndeterminedCode::ResourceLimitExceeded,
                        limit_info: Some(info),
                        detail,
                        missing_slots: BTreeSet::new(),
                    });
                }
                Err(_) => {}
            }
        }
    }

    Ok(decls)
}

pub(crate) fn ceil_ir_rat(r: &archsig_ir::model::IrRat) -> BigInt {
    if r.den().is_zero() {
        BigInt::from(1)
    } else if r.num().is_zero() {
        BigInt::from(0)
    } else {
        (r.num().clone() + r.den().clone() - BigInt::from(1)) / r.den().clone()
    }
}
