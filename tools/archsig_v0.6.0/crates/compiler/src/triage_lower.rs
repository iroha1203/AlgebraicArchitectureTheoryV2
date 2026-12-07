//! Stage B-4 `triage` 制約低下ヘルパ（Finding 4 対応）。

use crate::poly_lower::{
    PolyLowerEnv, formula_to_poly_equations, poly_to_affine_row, scalar_from_typed_ir_value,
};
use archsig_common::control::Control;
use archsig_eval::overlay::SnapshotOverlay;
use archsig_eval::{InvariantStatus, SlotKey, VerifyEvalOptions, evaluate_invariants};
use archsig_ir::model::{FieldState, IrRat, IrSnapshot, IrValue};
use archsig_ir::{
    Finding, FindingKind, IrInvariant, Severity, UndeterminedCode, UnifiedIr, WireJson,
    provenance_to_location,
};
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::ir::revision::{RevisionConstraintSpec, RevisionPredicate};
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use num_bigint::BigInt;
use num_traits::Zero;
use std::collections::{BTreeMap, BTreeSet};

pub(crate) struct TriageLowerCtx<'a> {
    pub ir: &'a UnifiedIr,
    pub snap_id: &'a str,
    pub snap: &'a IrSnapshot,
    pub selected_invs: &'a [&'a IrInvariant],
    pub coeff_domain: &'a CoeffDomain,
    pub coord_domains: &'a BTreeMap<String, BTreeSet<ScalarLit>>,
    pub field_types: &'a BTreeMap<String, ResolvedType>,
    pub covered_missing_coords: &'a BTreeSet<String>,
    pub explicit_targets: bool,
    pub control: &'a Control,
}

pub(crate) struct TriageEvalUndetermined {
    pub code: UndeterminedCode,
    pub missing_slots: BTreeSet<SlotKey>,
    pub detail: String,
}

pub(crate) struct LoweredTriageConstraints {
    pub constraints: Vec<RevisionConstraintSpec>,
    pub missing_slots: BTreeSet<SlotKey>,
    pub non_scalar_violations: Vec<Finding>,
    pub stop: Option<TriageEvalUndetermined>,
}

pub(crate) fn lower_triage_constraints(
    lc: &TriageLowerCtx<'_>,
) -> archsig_eval::EvalResult<LoweredTriageConstraints> {
    let mut constraints = Vec::new();
    let mut missing_slots = BTreeSet::new();
    let mut non_scalar_violations = Vec::new();

    for inv in lc.selected_invs {
        if !inv.scalar_params.is_empty() {
            if lc.explicit_targets {
                return Ok(LoweredTriageConstraints {
                    constraints,
                    missing_slots,
                    non_scalar_violations,
                    stop: Some(TriageEvalUndetermined {
                        code: UndeterminedCode::ApplicabilityConditionNotMet,
                        missing_slots: BTreeSet::new(),
                        detail: format!(
                            "explicit triage target `{}` has scalar parameters",
                            inv.qname
                        ),
                    }),
                });
            }
            continue;
        }

        let mut related_coords = Vec::new();
        let mut has_inv_missing = false;
        for (subj_id, subj) in &lc.snap.subjects {
            for (fname, fstate) in &subj.fields {
                let matches_support = inv.support_fields.iter().any(|(ent, fld)| {
                    fld == fname
                        && (ent == &subj.type_qname
                            || subj.type_qname.ends_with(&format!(".{ent}")))
                });
                if !matches_support {
                    continue;
                }
                let coord = format!("{subj_id}.{fname}");
                if matches!(fstate, FieldState::Missing { .. })
                    && !lc.covered_missing_coords.contains(&coord)
                {
                    has_inv_missing = true;
                    missing_slots.insert((lc.snap_id.to_owned(), subj_id.clone(), fname.clone()));
                }
                if lc.coord_domains.contains_key(&coord) {
                    related_coords.push((coord, subj_id.clone(), fname.clone()));
                }
            }
        }
        if has_inv_missing || !missing_slots.is_empty() {
            continue;
        }
        if related_coords.is_empty() {
            let opts = VerifyEvalOptions {
                snapshot: Some(lc.snap_id.to_owned()),
                targets: vec![inv.qname.clone()],
                bindings: BTreeMap::new(),
                overlay: None,
            };
            let outcomes = evaluate_invariants(lc.ir, &opts, Some(lc.control))?;
            if let Some(first) = outcomes.first() {
                match &first.status {
                    InvariantStatus::Established { .. } => {}
                    InvariantStatus::Refuted { .. } => {
                        let mut locs: Vec<_> = provenance_to_location(&lc.snap.provenance)
                            .into_iter()
                            .collect();
                        for subj in lc.snap.subjects.values() {
                            let matches_ent = inv.support_fields.iter().any(|(ent, _)| {
                                ent == &subj.type_qname
                                    || subj.type_qname.ends_with(&format!(".{ent}"))
                            });
                            if matches_ent
                                && let Some(sl) = provenance_to_location(&subj.provenance)
                                && !locs.contains(&sl)
                            {
                                locs.push(sl);
                            }
                        }
                        non_scalar_violations.push(Finding {
                            id: format!("triage.non_scalar_violation.{}", inv.qname),
                            kind: FindingKind::Conflict,
                            severity: Severity::Blocking,
                            code: "non_scalar_invariant_violation".to_owned(),
                            title: format!(
                                "invariant `{}` violated on non-scalar snapshot state",
                                inv.qname
                            ),
                            detail: WireJson::obj([(
                                "invariant",
                                WireJson::Str(inv.qname.clone()),
                            )]),
                            locations: locs,
                        });
                    }
                    InvariantStatus::Undetermined {
                        code,
                        missing_slots: ms,
                        detail,
                        ..
                    } => {
                        return Ok(LoweredTriageConstraints {
                            constraints,
                            missing_slots,
                            non_scalar_violations,
                            stop: Some(TriageEvalUndetermined {
                                code: *code,
                                missing_slots: ms.clone(),
                                detail: detail.clone(),
                            }),
                        });
                    }
                }
            }
            continue;
        }

        if let Some(lin_con) = try_lower_homogeneous_linear(lc, inv) {
            constraints.extend(lin_con);
            continue;
        }

        let support_names: Vec<String> = related_coords.iter().map(|(c, _, _)| c.clone()).collect();
        let mut prod = 1usize;
        for name in &support_names {
            let sz = lc.coord_domains.get(name).map_or(0, BTreeSet::len);
            prod = prod.saturating_mul(sz.max(1));
            if prod > lc.ir.limits.max_enum_points {
                return Ok(LoweredTriageConstraints {
                    constraints,
                    missing_slots,
                    non_scalar_violations,
                    stop: Some(TriageEvalUndetermined {
                        code: UndeterminedCode::ResourceLimitExceeded,
                        missing_slots: BTreeSet::new(),
                        detail: format!(
                            "triage finite constraint enumeration exceeds max_enum_points ({})",
                            lc.ir.limits.max_enum_points
                        ),
                    }),
                });
            }
        }

        let mut tuples: Vec<Vec<ScalarLit>> = vec![Vec::new()];
        for name in &support_names {
            let vals: Vec<ScalarLit> = lc
                .coord_domains
                .get(name)
                .map(|s| s.iter().cloned().collect())
                .unwrap_or_default();
            let mut next = Vec::with_capacity(tuples.len().saturating_mul(vals.len().max(1)));
            for base in &tuples {
                for v in &vals {
                    let mut row = base.clone();
                    row.push(v.clone());
                    next.push(row);
                }
            }
            tuples = next;
        }

        let mut valid_tuples = Vec::new();
        for tup in tuples {
            let mut overrides = BTreeMap::new();
            for ((_, subj_id, fname), lit) in related_coords.iter().zip(&tup) {
                let coord = format!("{subj_id}.{fname}");
                let ty = lc
                    .field_types
                    .get(&coord)
                    .cloned()
                    .unwrap_or(ResolvedType::Z);
                overrides.insert(
                    (subj_id.clone(), fname.clone()),
                    scalar_to_ir_value(lit, &ty),
                );
            }
            let overlay = SnapshotOverlay {
                snapshot_id: Some(lc.snap_id.to_owned()),
                overrides,
                ..Default::default()
            };
            let opts = VerifyEvalOptions {
                snapshot: Some(lc.snap_id.to_owned()),
                targets: vec![inv.qname.clone()],
                bindings: BTreeMap::new(),
                overlay: Some(overlay),
            };
            let outcomes = evaluate_invariants(lc.ir, &opts, Some(lc.control))?;
            if let Some(first) = outcomes.first() {
                match &first.status {
                    InvariantStatus::Established { .. } => valid_tuples.push(tup),
                    InvariantStatus::Refuted { .. } => {}
                    InvariantStatus::Undetermined {
                        code,
                        missing_slots: ms,
                        detail,
                        ..
                    } => {
                        return Ok(LoweredTriageConstraints {
                            constraints,
                            missing_slots,
                            non_scalar_violations,
                            stop: Some(TriageEvalUndetermined {
                                code: *code,
                                missing_slots: ms.clone(),
                                detail: detail.clone(),
                            }),
                        });
                    }
                }
            }
        }

        constraints.push(RevisionConstraintSpec {
            id: format!("inv:{}", inv.qname),
            support: support_names.clone(),
            predicate: RevisionPredicate::AllowedTuples {
                coords: support_names,
                tuples: valid_tuples,
            },
        });
    }

    Ok(LoweredTriageConstraints {
        constraints,
        missing_slots,
        non_scalar_violations,
        stop: None,
    })
}

fn try_lower_homogeneous_linear(
    lc: &TriageLowerCtx<'_>,
    inv: &IrInvariant,
) -> Option<Vec<RevisionConstraintSpec>> {
    if inv.raw_ast.when_expr.is_some() || inv.entity_params.len() != 1 {
        return None;
    }
    let (param_name, _) = &inv.entity_params[0];
    let matching_subjects: Vec<&archsig_ir::model::IrSubject> = lc
        .snap
        .subjects
        .values()
        .filter(|s| {
            inv.support_fields
                .iter()
                .any(|(ent, _)| ent == &s.type_qname || s.type_qname.ends_with(&format!(".{ent}")))
        })
        .collect();
    if matching_subjects.len() != 1 {
        return None;
    }
    let subj = matching_subjects[0];
    let mut field_vars = BTreeMap::new();
    let mut var_names = Vec::new();
    for fname in subj.fields.keys() {
        let coord = format!("{}.{fname}", subj.id);
        if lc.coord_domains.contains_key(&coord) {
            field_vars.insert(
                (param_name.clone(), fname.clone()),
                PolyExpr::StateVar(coord.clone()),
            );
            var_names.push(coord);
        }
    }
    let mut entity_params = BTreeSet::new();
    entity_params.insert(param_name.clone());
    let env = PolyLowerEnv {
        ir: lc.ir,
        snapshot_id: Some(lc.snap_id),
        module_name: &inv.module,
        domain: lc.coeff_domain.clone(),
        var_polys: BTreeMap::new(),
        entity_params,
        field_vars,
        post_field_vars: BTreeMap::new(),
        arg_vars: BTreeMap::new(),
    };
    let eqs = formula_to_poly_equations(&inv.raw_ast.body, &env).ok()?;
    let mut out = Vec::with_capacity(eqs.len());
    for (idx, poly) in eqs.iter().enumerate() {
        let (coeffs, rhs) = poly_to_affine_row(poly, &var_names, lc.coeff_domain).ok()?;
        if !scalar_is_zero(&rhs) {
            return None;
        }
        let mut terms = Vec::new();
        let mut support = Vec::new();
        for (c, v) in coeffs.into_iter().zip(&var_names) {
            if !scalar_is_zero(&c) {
                terms.push((c, v.clone()));
                support.push(v.clone());
            }
        }
        if !terms.is_empty() {
            out.push(RevisionConstraintSpec {
                id: format!("lin:{}:{idx}", inv.qname),
                support,
                predicate: RevisionPredicate::LinearZero { terms },
            });
        }
    }
    Some(out)
}

pub(crate) fn is_scalar_coord_ty(ty: &ResolvedType) -> bool {
    matches!(
        ty,
        ResolvedType::Z | ResolvedType::Q | ResolvedType::Fp(_) | ResolvedType::Bool
    )
}

pub(crate) fn scalar_from_value_or_bool(
    val: &IrValue,
    ty: &ResolvedType,
    domain: &CoeffDomain,
) -> Option<ScalarLit> {
    if matches!(ty, ResolvedType::Bool)
        && let IrValue::Bool(b) = val
    {
        return crate::poly_lower::int_to_scalar(&i64::from(*b).into(), domain).ok();
    }
    scalar_from_typed_ir_value(val, ty, domain)
}

pub(crate) fn ir_rat_to_cost_lit(rat: &IrRat, domain: &CoeffDomain) -> Option<ScalarLit> {
    match domain {
        CoeffDomain::Z => Some(ScalarLit::int(if rat.den.is_zero() {
            BigInt::from(1)
        } else if rat.num.is_zero() {
            BigInt::from(0)
        } else {
            (rat.num.clone() + rat.den.clone() - BigInt::from(1)) / rat.den.clone()
        })),
        CoeffDomain::Q => ScalarLit::rat(rat.num.clone(), rat.den.clone()),
        CoeffDomain::Fp(_) => None,
    }
}

fn scalar_is_zero(lit: &ScalarLit) -> bool {
    match lit {
        ScalarLit::Z(n) => n.is_zero(),
        ScalarLit::Q { num, .. } => num.is_zero(),
        ScalarLit::Fp { value, .. } => value.is_zero(),
    }
}

pub(crate) fn scalar_to_ir_value(lit: &ScalarLit, ty: &ResolvedType) -> IrValue {
    match (lit, ty) {
        (ScalarLit::Z(n), ResolvedType::Bool) => IrValue::Bool(!n.is_zero()),
        (ScalarLit::Q { num, .. }, ResolvedType::Bool) => IrValue::Bool(!num.is_zero()),
        (ScalarLit::Fp { value, .. }, ResolvedType::Bool) => IrValue::Bool(!value.is_zero()),
        (ScalarLit::Z(n), _) => IrValue::Int(n.clone()),
        (ScalarLit::Q { num, den }, _) => IrValue::Rat(IrRat::new(num.clone(), den.clone())),
        (ScalarLit::Fp { value, modulus }, _) => IrValue::Fp {
            value: BigInt::from(value.clone()),
            modulus: modulus.clone(),
        },
    }
}
