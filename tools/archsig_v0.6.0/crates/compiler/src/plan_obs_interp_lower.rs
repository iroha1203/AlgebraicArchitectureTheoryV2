//! Stage B-4 `plan-obs --interpretation` 低下ヘルパ（Finding 1・2・7 対応）。

use crate::plan_obs::PlanObsRequest;
use crate::poly_lower::{
    PolyLowerEnv, expr_to_poly, formula_to_poly_equations, int_to_scalar, poly_to_affine_row,
    provenance_to_source_ref, scalar_from_typed_ir_value,
};
use crate::shigure_bridge::{FieldObserveCosts, collect_field_observe_costs};
use crate::triage::{resolve_named_decl, scalar_to_ir_value};
use archsig_eval::expr::{EvalCtx, eval_expr};
use archsig_eval::overlay::SnapshotOverlay;
use archsig_eval::value_ops::EvalTrace;
use archsig_eval::{
    EvalError, EvalVal, InvariantStatus, SlotKey, VerifyEvalOptions, evaluate_invariants,
};
use archsig_ir::model::{FieldState, IrChange, IrInterpretation, IrSnapshot, IrValue};
use archsig_ir::{IrInvariant, IrResult, UndeterminedCode, UnifiedIr};
use archsig_lang::ast::archmap::{BranchVal, ValueExpr, ValueExprKind};
use archsig_lang::ast::expr::Expr;
use archsig_lang::ast::law::{ChangeClause, InvariantRole};
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::ir::change::NamedPoly;
use archsig_shigure::ir::family::{
    CandidateFamilySpec, CandidateMember, CandidateSpace, FamilySpec, GoodnessSpec,
    RealizationFamilySpec, RealizationMember, RealizationSpace,
};
use archsig_shigure::ir::observation::CandidateObservationDecl;
use archsig_shigure::ir::presentation::CoordValue;
use archsig_shigure::ir::provenance::{MathClause, Provenance, SourceRef};
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use num_bigint::{BigInt, BigUint};
use num_traits::Zero;
use std::collections::{BTreeMap, BTreeSet};

pub(crate) struct BuiltInterpFamily {
    pub family: FamilySpec,
    pub base_value: Vec<ScalarLit>,
    pub obs_decls: Vec<CandidateObservationDecl>,
    pub provenance: Provenance,
    pub empty_fiber: bool,
}

pub(crate) enum InterpLowerStop {
    EmptyFiber(String),
    Undetermined {
        code: UndeterminedCode,
        missing_slots: BTreeSet<SlotKey>,
        detail: String,
    },
    Interrupted(EvalError),
}

pub(crate) fn infer_interp_coeff_domain(
    snap: &IrSnapshot,
    interp: &IrInterpretation,
) -> Result<CoeffDomain, String> {
    let mut has_q = false;
    let mut has_z = false;
    let mut fps = BTreeSet::new();

    for subj in snap.subjects.values() {
        for fs in subj.fields.values() {
            let ty = match fs {
                FieldState::Known { ty, .. } | FieldState::Missing { ty } => ty,
            };
            record_resolved_ty(ty, &mut has_q, &mut has_z, &mut fps);
        }
    }
    for br in &interp.branches {
        for (_, ty) in &br.params {
            record_resolved_ty(ty, &mut has_q, &mut has_z, &mut fps);
        }
        for (_, _, bv, _) in &br.assigns {
            if let BranchVal::Value(ve) = bv {
                match &ve.kind {
                    ValueExprKind::Rat { .. } => has_q = true,
                    ValueExprKind::Fp(fp) => {
                        fps.insert(fp.modulus.clone());
                    }
                    _ => {}
                }
            }
        }
    }

    if fps.len() > 1 || (!fps.is_empty() && (has_q || has_z)) {
        return Err("mixed finite-field and integer/rational types in interpretation".to_owned());
    }
    if has_q && has_z {
        return Err("mixed Z and Q scalar types across interpretation coordinates".to_owned());
    }
    if let Some(p) = fps.into_iter().next() {
        return Ok(CoeffDomain::Fp(p));
    }
    if has_q {
        return Ok(CoeffDomain::Q);
    }
    Ok(CoeffDomain::Z)
}

fn record_resolved_ty(
    ty: &ResolvedType,
    has_q: &mut bool,
    has_z: &mut bool,
    fps: &mut BTreeSet<BigUint>,
) {
    match ty {
        ResolvedType::Q => *has_q = true,
        ResolvedType::Z => *has_z = true,
        ResolvedType::Fp(p) => {
            fps.insert(p.clone());
        }
        _ => {}
    }
}

pub(crate) fn resolve_interp_targets<'a>(
    ir: &'a UnifiedIr,
    req: &PlanObsRequest,
) -> IrResult<Vec<&'a IrInvariant>> {
    if !req.targets.is_empty() {
        let mut out = Vec::with_capacity(req.targets.len());
        for t in &req.targets {
            let (_, inv) = resolve_named_decl(&ir.constraint_system.invariants, t, "target")?;
            out.push(inv);
        }
        return Ok(out);
    }
    Ok(ir
        .constraint_system
        .invariants
        .values()
        .filter(|inv| inv.role == InvariantRole::Required && inv.scalar_params.is_empty())
        .collect())
}

pub(crate) struct BuildFamilyInput<'a> {
    pub ir: &'a UnifiedIr,
    pub control: &'a archsig_common::control::Control,
    pub interp: &'a IrInterpretation,
    pub snap_id: &'a str,
    pub snap: &'a IrSnapshot,
    pub domain: &'a CoeffDomain,
    pub target_invs: &'a [&'a IrInvariant],
    pub change: Option<&'a IrChange>,
}

pub(crate) fn build_interp_family_spec(
    inp: &BuildFamilyInput<'_>,
) -> Result<BuiltInterpFamily, InterpLowerStop> {
    let mut b_coords: Vec<(String, ScalarLit)> = Vec::new();
    let mut field_types: BTreeMap<String, ResolvedType> = BTreeMap::new();
    let mut known_map: BTreeMap<String, ScalarLit> = BTreeMap::new();
    let mut missing_in_snap: BTreeMap<String, (String, String)> = BTreeMap::new();

    for (subj_id, subj) in &inp.snap.subjects {
        for (fname, fs) in &subj.fields {
            let coord = format!("{subj_id}.{fname}");
            let ty = match fs {
                FieldState::Known { ty, .. } | FieldState::Missing { ty } => ty.clone(),
            };
            if !matches!(
                ty,
                ResolvedType::Z | ResolvedType::Q | ResolvedType::Fp(_) | ResolvedType::Bool
            ) {
                continue;
            }
            field_types.insert(coord.clone(), ty.clone());
            match fs {
                FieldState::Known { value, .. } => {
                    if let Some(lit) = scalar_from_value_or_bool(value, &ty, inp.domain) {
                        known_map.insert(coord.clone(), lit.clone());
                        b_coords.push((coord, lit));
                    }
                }
                FieldState::Missing { .. } => {
                    missing_in_snap.insert(coord, (subj_id.clone(), fname.clone()));
                }
            }
        }
    }

    let mut branch_coords: BTreeSet<String> = b_coords.iter().map(|(c, _)| c.clone()).collect();
    let mut has_parametric = false;
    for br in &inp.interp.branches {
        if !br.params.is_empty() {
            has_parametric = true;
        }
        for (s, f, _, _) in &br.assigns {
            branch_coords.insert(format!("{s}.{f}"));
        }
    }

    let default_origin = inp
        .ir
        .object_model
        .origins
        .values()
        .next()
        .map(provenance_to_source_ref)
        .unwrap_or_else(|| provenance_to_source_ref(&inp.snap.provenance));

    let zero = int_to_scalar(&BigInt::zero(), inp.domain).unwrap_or_else(|_| ScalarLit::int(0));
    let base_cands =
        build_base_and_candidates(inp, &b_coords, &field_types, &zero, &default_origin)?;
    let b_vars = base_cands.b_vars;
    let base_value = base_cands.base_value;
    let reading_q = base_cands.reading_q;
    let mut c_vars = base_cands.c_vars;
    let pi = base_cands.pi;
    let cand_members = base_cands.cand_members;

    if has_parametric {
        return Err(InterpLowerStop::Undetermined {
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            missing_slots: BTreeSet::new(),
            detail: format!(
                "parametric interpretation branches in `{}` require symbolic scheme bounds beyond finite branch enumeration",
                inp.interp.id
            ),
        });
    }

    let allowed_change_coords = collect_allowed_change_coords(inp.snap, inp.change);
    let symbolic_eqs = try_lower_target_equations_with_change(
        inp.ir,
        inp.snap_id,
        inp.snap,
        inp.domain,
        inp.target_invs,
        &allowed_change_coords,
    );
    let can_use_symbolic_eqs = !inp.target_invs.is_empty()
        && symbolic_eqs.len() >= inp.target_invs.len()
        && cand_members.len() > 1;
    let needs_indicator = !inp.target_invs.is_empty() && !can_use_symbolic_eqs;

    if inp.change.is_some() && !can_use_symbolic_eqs && cand_members.len() > 1 {
        return Err(InterpLowerStop::Undetermined {
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            missing_slots: BTreeSet::new(),
            detail: "non-equational target with multi-choice `--change` requires symbolic polynomial lowering".to_owned(),
        });
    }

    let mut u_vars: Vec<String> = branch_coords.iter().cloned().collect();
    if needs_indicator {
        u_vars.push("__target_ok".to_owned());
    }
    if u_vars.is_empty() {
        return Err(InterpLowerStop::EmptyFiber(format!(
            "interpretation `{}` has zero scalar coordinates",
            inp.interp.id
        )));
    }
    for cv in &c_vars {
        if u_vars.contains(cv) {
            return Err(InterpLowerStop::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                missing_slots: BTreeSet::new(),
                detail: format!("variable collision on candidate var `{cv}`"),
            });
        }
    }

    let mut members = Vec::with_capacity(inp.interp.branches.len());
    for (idx, br) in inp.interp.branches.iter().enumerate() {
        let origin = inp
            .interp
            .branch_origins
            .get(idx)
            .map(|(_, p)| provenance_to_source_ref(p))
            .unwrap_or_else(|| default_origin.clone());
        let mut assignments = BTreeMap::new();
        for c in &u_vars {
            if let Some(v) = known_map.get(c) {
                assignments.insert(c.clone(), CoordValue::Observed(v.clone()));
            }
        }
        let mut overlay_overrides = BTreeMap::new();
        for (s, f, bv, _) in &br.assigns {
            let coord = format!("{s}.{f}");
            let ty = field_types.get(&coord).cloned().unwrap_or(ResolvedType::Z);
            let lit = eval_ground_branch_val(inp, bv, &ty, &overlay_overrides)?;
            assignments.insert(coord.clone(), CoordValue::Observed(lit.clone()));
            overlay_overrides.insert((s.clone(), f.clone()), scalar_to_ir_value(&lit, &ty));
        }

        if let Some(where_expr) = &br.where_expr {
            let keep = eval_ground_where(inp, where_expr, &overlay_overrides)?;
            if !keep {
                continue;
            }
        }

        let mut unassigned_missing = BTreeSet::new();
        for c in &u_vars {
            if c == "__target_ok" {
                continue;
            }
            if !assignments.contains_key(c) {
                if let Some((su, fl)) = missing_in_snap.get(c) {
                    unassigned_missing.insert((inp.snap_id.to_owned(), su.clone(), fl.clone()));
                } else {
                    return Err(InterpLowerStop::Undetermined {
                        code: UndeterminedCode::ApplicabilityConditionNotMet,
                        missing_slots: BTreeSet::new(),
                        detail: format!("branch `{}` does not bind coordinate `{c}`", br.id),
                    });
                }
            }
        }
        if !unassigned_missing.is_empty() {
            return Err(InterpLowerStop::Undetermined {
                code: UndeterminedCode::UnobservedDependency,
                missing_slots: unassigned_missing,
                detail: format!("branch `{}` leaves snapshot slots unobserved", br.id),
            });
        }

        if needs_indicator {
            let ok = check_branch_satisfies_targets(inp, overlay_overrides)?;
            let ind = if ok {
                int_to_scalar(&BigInt::zero(), inp.domain).unwrap_or_else(|_| ScalarLit::int(0))
            } else {
                int_to_scalar(&BigInt::from(1), inp.domain).unwrap_or_else(|_| ScalarLit::int(1))
            };
            assignments.insert("__target_ok".to_owned(), CoordValue::Observed(ind));
        }
        members.push(RealizationMember {
            id: br.id.clone(),
            assignments,
            is_raw_candidate: false,
            presentation: None,
            origin,
        });
    }

    if members.is_empty() {
        return Err(InterpLowerStop::EmptyFiber(format!(
            "interpretation `{}` has an empty fiber after `where` filtering",
            inp.interp.id
        )));
    }

    let equations = if needs_indicator {
        vec![NamedPoly::new(
            "target_satisfied",
            PolyExpr::ParamVar("__target_ok".to_owned()),
        )]
    } else if can_use_symbolic_eqs {
        symbolic_eqs
    } else {
        try_lower_target_equations_with_change(
            inp.ir,
            inp.snap_id,
            inp.snap,
            inp.domain,
            inp.target_invs,
            &BTreeSet::new(),
        )
    };

    let obs_decls = build_candidate_observations(
        inp.ir,
        inp.snap,
        inp.domain,
        &branch_coords,
        &known_map,
        &default_origin,
    );

    let mut prov = Provenance::new(
        inp.ir
            .object_model
            .origins
            .values()
            .map(provenance_to_source_ref)
            .collect(),
        vec![MathClause::AatCh18Thm18Dot3, MathClause::AatCh18Prop18Dot9],
    );
    if prov.origins.is_empty() {
        prov.origins.push(default_origin);
    }

    if c_vars.is_empty() {
        c_vars.push("__cand_id".to_owned());
    }
    let family = FamilySpec {
        name: format!("interp_{}", inp.interp.id),
        coeff_domain: inp.domain.clone(),
        realizations: RealizationFamilySpec {
            name: format!("real_{}", inp.interp.id),
            u_vars,
            b_vars,
            reading_q,
            space: RealizationSpace::FiniteMembers(members),
        },
        candidates: CandidateFamilySpec {
            name: format!("cand_{}", inp.interp.id),
            c_vars,
            pi,
            space: CandidateSpace::FiniteMembers(cand_members),
        },
        goodness: GoodnessSpec::Direct {
            equations,
            invertibles: Vec::new(),
            preservation: None,
            raw_sequence: None,
        },
        reading_comparison: None,
        provenance: prov.clone(),
    };

    Ok(BuiltInterpFamily {
        family,
        base_value,
        obs_decls,
        provenance: prov,
        empty_fiber: false,
    })
}

struct BaseAndCandidates {
    b_vars: Vec<String>,
    base_value: Vec<ScalarLit>,
    reading_q: Vec<PolyExpr>,
    c_vars: Vec<String>,
    pi: Vec<PolyExpr>,
    cand_members: Vec<CandidateMember>,
}

fn build_base_and_candidates(
    inp: &BuildFamilyInput<'_>,
    b_coords: &[(String, ScalarLit)],
    field_types: &BTreeMap<String, ResolvedType>,
    zero: &ScalarLit,
    default_origin: &SourceRef,
) -> Result<BaseAndCandidates, InterpLowerStop> {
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

    let mut c_vars: Vec<String> = if b_coords.is_empty() {
        vec!["__cand_const".to_owned()]
    } else {
        b_coords.iter().map(|(c, _)| format!("c:{c}")).collect()
    };
    let pi: Vec<PolyExpr> = if b_coords.is_empty() {
        vec![PolyExpr::Const(zero.clone())]
    } else {
        c_vars
            .iter()
            .map(|c| PolyExpr::ParamVar(c.clone()))
            .collect()
    };

    if let Some(ch) = inp.change {
        if !ch
            .params
            .iter()
            .all(|(_, ty)| matches!(ty, ResolvedType::Entity(_) | ResolvedType::Arrow(_)))
        {
            return Err(InterpLowerStop::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                missing_slots: BTreeSet::new(),
                detail: format!(
                    "change `{}` has free scalar parameters; evaluate finite choices or solve directly",
                    ch.qname
                ),
            });
        }
        let mut cands = Vec::new();
        let pt: BTreeMap<String, String> = ch
            .params
            .iter()
            .filter_map(|(n, t)| match t {
                ResolvedType::Entity(q) | ResolvedType::Arrow(q) => Some((n.clone(), q.clone())),
                _ => None,
            })
            .collect();
        for (cl_idx, cl) in ch.raw_ast.clauses.iter().enumerate() {
            if let ChangeClause::Allow {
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
                    for (bc, bv) in b_coords {
                        assigns.insert(format!("c:{bc}"), CoordValue::Observed(bv.clone()));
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
        for cm in &mut cands {
            for cv in &c_vars {
                cm.assignments
                    .entry(cv.clone())
                    .or_insert_with(|| CoordValue::Observed(zero.clone()));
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

fn collect_allowed_change_coords(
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

fn eval_ground_branch_val(
    inp: &BuildFamilyInput<'_>,
    bv: &BranchVal,
    ty: &ResolvedType,
    overrides: &BTreeMap<(String, String), IrValue>,
) -> Result<ScalarLit, InterpLowerStop> {
    match bv {
        BranchVal::Value(ve) => {
            value_expr_to_scalar(ve, inp.domain).ok_or_else(|| InterpLowerStop::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                missing_slots: BTreeSet::new(),
                detail: "branch assignment value is missing or incompatible with scalar domain"
                    .to_owned(),
            })
        }
        BranchVal::Expr(e) => {
            let ov = SnapshotOverlay {
                snapshot_id: Some(inp.snap_id.to_owned()),
                overrides: overrides.clone(),
                ..Default::default()
            };
            let ev_ctx = EvalCtx {
                ir: inp.ir,
                snapshot_id: inp.snap_id,
                overlay: Some(&ov),
                post_overlay: None,
                module_name: "",
                using_schemas: &inp.snap.using_schemas,
                control: Some(inp.control),
            };
            let mut tr = EvalTrace {
                accessed_provenances: BTreeSet::new(),
            };
            let val = eval_expr(&ev_ctx, e, &BTreeMap::new(), &mut tr, 0)
                .map_err(InterpLowerStop::Interrupted)?;
            match val {
                EvalVal::Known(iv) => {
                    scalar_from_value_or_bool(&iv, ty, inp.domain).ok_or_else(|| {
                        InterpLowerStop::Undetermined {
                            code: UndeterminedCode::UnsupportedCoeffRing,
                            missing_slots: BTreeSet::new(),
                            detail: "branch expression result incompatible with coefficient domain"
                                .to_owned(),
                        }
                    })
                }
                EvalVal::LitInt(n) => {
                    int_to_scalar(&n, inp.domain).map_err(|err| InterpLowerStop::Undetermined {
                        code: UndeterminedCode::UnsupportedCoeffRing,
                        missing_slots: BTreeSet::new(),
                        detail: err.message(),
                    })
                }
                EvalVal::Unknown { missing_slots } => Err(InterpLowerStop::Undetermined {
                    code: UndeterminedCode::UnobservedDependency,
                    missing_slots,
                    detail: "branch assignment expression depends on unobserved slot".to_owned(),
                }),
            }
        }
    }
}

fn eval_expr_to_scalar(
    inp: &BuildFamilyInput<'_>,
    expr: &Expr,
    env: &BTreeMap<String, EvalVal>,
    ty: &ResolvedType,
) -> Result<ScalarLit, InterpLowerStop> {
    let ev_ctx = EvalCtx {
        ir: inp.ir,
        snapshot_id: inp.snap_id,
        overlay: None,
        post_overlay: None,
        module_name: "",
        using_schemas: &inp.snap.using_schemas,
        control: Some(inp.control),
    };
    let mut tr = EvalTrace {
        accessed_provenances: BTreeSet::new(),
    };
    match eval_expr(&ev_ctx, expr, env, &mut tr, 0).map_err(InterpLowerStop::Interrupted)? {
        EvalVal::Known(iv) => scalar_from_value_or_bool(&iv, ty, inp.domain).ok_or_else(|| {
            InterpLowerStop::Undetermined {
                code: UndeterminedCode::UnsupportedCoeffRing,
                missing_slots: BTreeSet::new(),
                detail: "allow rule expression incompatible with scalar domain".to_owned(),
            }
        }),
        EvalVal::LitInt(n) => {
            int_to_scalar(&n, inp.domain).map_err(|err| InterpLowerStop::Undetermined {
                code: UndeterminedCode::UnsupportedCoeffRing,
                missing_slots: BTreeSet::new(),
                detail: err.message(),
            })
        }
        EvalVal::Unknown { missing_slots } => Err(InterpLowerStop::Undetermined {
            code: UndeterminedCode::UnobservedDependency,
            missing_slots,
            detail: "allow rule expression depends on unobserved slot".to_owned(),
        }),
    }
}

fn eval_ground_where(
    inp: &BuildFamilyInput<'_>,
    where_expr: &Expr,
    overrides: &BTreeMap<(String, String), IrValue>,
) -> Result<bool, InterpLowerStop> {
    let ov = SnapshotOverlay {
        snapshot_id: Some(inp.snap_id.to_owned()),
        overrides: overrides.clone(),
        ..Default::default()
    };
    let ev_ctx = EvalCtx {
        ir: inp.ir,
        snapshot_id: inp.snap_id,
        overlay: Some(&ov),
        post_overlay: None,
        module_name: "",
        using_schemas: &inp.snap.using_schemas,
        control: Some(inp.control),
    };
    let mut tr = EvalTrace {
        accessed_provenances: BTreeSet::new(),
    };
    match eval_expr(&ev_ctx, where_expr, &BTreeMap::new(), &mut tr, 0)
        .map_err(InterpLowerStop::Interrupted)?
    {
        EvalVal::Known(IrValue::Bool(b)) => Ok(b),
        EvalVal::Unknown { missing_slots } => Err(InterpLowerStop::Undetermined {
            code: UndeterminedCode::UnobservedDependency,
            missing_slots,
            detail: "branch `where` condition depends on unobserved slot".to_owned(),
        }),
        _ => Err(InterpLowerStop::Undetermined {
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            missing_slots: BTreeSet::new(),
            detail: "branch `where` expression did not evaluate to Bool".to_owned(),
        }),
    }
}

fn check_branch_satisfies_targets(
    inp: &BuildFamilyInput<'_>,
    overrides: BTreeMap<(String, String), IrValue>,
) -> Result<bool, InterpLowerStop> {
    let overlay = SnapshotOverlay {
        snapshot_id: Some(inp.snap_id.to_owned()),
        overrides,
        ..Default::default()
    };
    let opts = VerifyEvalOptions {
        snapshot: Some(inp.snap_id.to_owned()),
        targets: inp.target_invs.iter().map(|i| i.qname.clone()).collect(),
        bindings: BTreeMap::new(),
        overlay: Some(overlay),
    };
    let outcomes = evaluate_invariants(inp.ir, &opts, Some(inp.control))
        .map_err(InterpLowerStop::Interrupted)?;
    for o in &outcomes {
        if let InvariantStatus::Undetermined {
            code,
            missing_slots,
            detail,
            ..
        } = &o.status
        {
            return Err(InterpLowerStop::Undetermined {
                code: *code,
                missing_slots: missing_slots.clone(),
                detail: detail.clone(),
            });
        }
    }
    Ok(outcomes
        .iter()
        .all(|o| matches!(o.status, InvariantStatus::Established { .. })))
}

fn try_lower_target_equations_with_change(
    ir: &UnifiedIr,
    snap_id: &str,
    snap: &IrSnapshot,
    domain: &CoeffDomain,
    target_invs: &[&IrInvariant],
    allowed_change_coords: &BTreeSet<String>,
) -> Vec<NamedPoly> {
    let mut out = Vec::new();
    for inv in target_invs {
        if inv.raw_ast.when_expr.is_some()
            || !inv.scalar_params.is_empty()
            || inv.entity_params.len() != 1
        {
            continue;
        }
        let (pname, _) = &inv.entity_params[0];
        let Some(subj) = snap.subjects.values().find(|s| {
            inv.support_fields
                .iter()
                .any(|(ent, _)| ent == &s.type_qname || s.type_qname.ends_with(&format!(".{ent}")))
        }) else {
            continue;
        };
        let mut field_vars = BTreeMap::new();
        let mut var_names = Vec::new();
        for fname in subj.fields.keys() {
            let coord = format!("{}.{fname}", subj.id);
            let sym = if allowed_change_coords.contains(&coord) {
                format!("c:{coord}")
            } else {
                coord
            };
            field_vars.insert(
                (pname.clone(), fname.clone()),
                PolyExpr::ParamVar(sym.clone()),
            );
            var_names.push(sym);
        }
        let mut entity_params = BTreeSet::new();
        entity_params.insert(pname.clone());
        let env = PolyLowerEnv {
            ir,
            snapshot_id: Some(snap_id),
            module_name: &inv.module,
            domain: domain.clone(),
            var_polys: BTreeMap::new(),
            entity_params,
            field_vars,
            post_field_vars: BTreeMap::new(),
            arg_vars: BTreeMap::new(),
        };
        if let Ok(polys) = formula_to_poly_equations(&inv.raw_ast.body, &env) {
            for (idx, p) in polys.into_iter().enumerate() {
                if poly_to_affine_row(&p, &var_names, domain).is_ok() {
                    out.push(NamedPoly::new(format!("{}:{idx}", inv.qname), p));
                }
            }
        }
    }
    out
}

fn build_candidate_observations(
    ir: &UnifiedIr,
    snap: &IrSnapshot,
    domain: &CoeffDomain,
    branch_coords: &BTreeSet<String>,
    known_map: &BTreeMap<String, ScalarLit>,
    origin: &SourceRef,
) -> Vec<CandidateObservationDecl> {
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
        let ResolvedType::Entity(tq) = pty else {
            continue;
        };
        let Some(subj) = snap
            .subjects
            .values()
            .find(|s| s.type_qname == *tq || s.type_qname.ends_with(&format!(".{tq}")))
        else {
            continue;
        };
        let mut field_vars = BTreeMap::new();
        for fname in subj.fields.keys() {
            let coord = format!("{}.{fname}", subj.id);
            if branch_coords.contains(&coord) {
                field_vars.insert((pname.clone(), fname.clone()), PolyExpr::ParamVar(coord));
            }
        }
        let mut ep = BTreeSet::new();
        ep.insert(pname.clone());
        let env = PolyLowerEnv {
            ir,
            snapshot_id: Some(&snap.id),
            module_name: &view.module,
            domain: domain.clone(),
            var_polys: BTreeMap::new(),
            entity_params: ep,
            field_vars,
            post_field_vars: BTreeMap::new(),
            arg_vars: BTreeMap::new(),
        };
        if let Ok(poly) = expr_to_poly(&view.raw_ast.body, &env, 0) {
            let id = format!("view:{}", view.qname);
            let cost = view
                .observe_cost
                .as_ref()
                .map(ceil_ir_rat)
                .unwrap_or_else(|| BigInt::from(1));
            decls.push(CandidateObservationDecl {
                id: id.clone(),
                components: vec![NamedPoly::new(id, poly)],
                cost: Some(cost),
                origin: origin.clone(),
            });
        }
    }

    decls
}

fn ceil_ir_rat(r: &archsig_ir::model::IrRat) -> BigInt {
    if r.den.is_zero() || r.num.is_zero() {
        BigInt::from(1)
    } else {
        (r.num.clone() + r.den.clone() - BigInt::from(1)) / r.den.clone()
    }
}

fn value_expr_to_scalar(ve: &ValueExpr, domain: &CoeffDomain) -> Option<ScalarLit> {
    match &ve.kind {
        ValueExprKind::Int(n) => int_to_scalar(n, domain).ok(),
        ValueExprKind::Bool(b) => int_to_scalar(&i64::from(*b).into(), domain).ok(),
        ValueExprKind::Rat { num, den } => match domain {
            CoeffDomain::Q => ScalarLit::rat(num.clone(), den.clone()),
            CoeffDomain::Z if *den == BigInt::from(1) => Some(ScalarLit::int(num.clone())),
            _ => None,
        },
        ValueExprKind::Fp(fp) => match domain {
            CoeffDomain::Fp(m) if *m == fp.modulus => ScalarLit::fp(fp.value.clone(), m.clone()),
            _ => None,
        },
        ValueExprKind::Annotated { expr, .. } => value_expr_to_scalar(expr, domain),
        _ => None,
    }
}

fn scalar_from_value_or_bool(
    val: &IrValue,
    ty: &ResolvedType,
    domain: &CoeffDomain,
) -> Option<ScalarLit> {
    if matches!(ty, ResolvedType::Bool)
        && let IrValue::Bool(b) = val
    {
        return int_to_scalar(&i64::from(*b).into(), domain).ok();
    }
    scalar_from_typed_ir_value(val, ty, domain)
}
