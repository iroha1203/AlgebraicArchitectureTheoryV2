//! `CheckedInputs` から `CheckedRepairObsTask` への lowering（AAT 第21章後半 #6835）。

use super::lower::lower_coeff_domain;
use super::lower_expr::{conv_err, lower_scalar_lit};
use super::lower_family::lower_shigure_origin;
use super::lower_morphism::{ensure_snapshot_exists, select_named_decl};
use super::lower_phase3::convert_observation_task;
use super::lower_phase4_lift_artin::lower_p4_origins;
use super::lower_phase5_occ::lower_symbolic_value;
use crate::algebra::scalar::Rat;
use crate::ir::presentation::CoordValue;
use crate::ir::provenance::{Provenance, SourceRef};
use crate::ir::repair_obs::{
    AdaptiveCandidateSpec, AdaptiveQuerySpec, AdaptiveSpec, CheckedRepairObsTask,
    ConservationEdgeSpec, ConservationScopeSpec, ConservationSpec, IntegerQueryKind,
    IntegerQuerySpec, IntegerSufficiencySpec, OverwriteEdgeSpec, OverwriteFaceSpec,
    OverwriteInputPointSpec, OverwriteMode, OverwriteParetoSpec, OverwriteQueryKind,
    OverwriteQuerySpec, OverwriteScopeSpec, ParetoWeightQuerySpec, RepairObsTaskSpec,
    validate_repair_obs_task,
};
use crate::ir::term::{CoeffDomain, ScalarLit};
use crate::ir::validate::ValidationError;
use archsig_input::archmap::CheckedArchMap;
use archsig_input::input::CheckedInputs;
use archsig_input::law::shigure::ast_ch21::{
    ShigureAdaptiveSpec, ShigureConservationSpec, ShigureIntegerQueryKind,
    ShigureIntegerSufficiencySpec, ShigureOverwriteMode, ShigureOverwriteParetoSpec,
    ShigureOverwriteQueryKind,
};
use archsig_input::law::shigure::{ShigureMemberCoordValue, ShigureOriginRef, ShigureScalarLit};
use num_bigint::BigInt;
use num_traits::{One, Zero};
use std::collections::{BTreeMap, BTreeSet};

fn domain_zero_lit(domain: &CoeffDomain) -> ScalarLit {
    match domain {
        CoeffDomain::Z => ScalarLit::Z(BigInt::zero()),
        CoeffDomain::Q => ScalarLit::Q {
            num: BigInt::zero(),
            den: BigInt::one(),
        },
        CoeffDomain::Fp(p) => ScalarLit::Fp {
            value: num_bigint::BigUint::zero(),
            modulus: p.clone(),
        },
    }
}

fn lower_rat_lit(lit: &ShigureScalarLit, context: &str) -> Result<Rat, ValidationError> {
    match lit {
        ShigureScalarLit::Int(n) => Ok(Rat::from_int(n.clone())),
        ShigureScalarLit::Rat { num, den } => {
            Rat::new(num.clone(), den.clone()).ok_or_else(|| ValidationError::InvalidRational {
                context: context.to_owned(),
            })
        }
        ShigureScalarLit::Fp { .. } => Err(conv_err(format!(
            "{context}: rational/integer cost or weight cannot be Fp literal"
        ))),
    }
}

#[allow(clippy::too_many_arguments)]
fn lower_coord_scalar_or_missing(
    val: &ShigureMemberCoordValue,
    archmap: &CheckedArchMap,
    snapshot_id: Option<&str>,
    bindings: &super::ShigureBindings,
    coord_name: Option<&str>,
    coeff_domain: &CoeffDomain,
    fallback_ref: &SourceRef,
    context: &str,
    origins: &mut BTreeSet<SourceRef>,
    missing_slots: &mut Vec<String>,
) -> Result<ScalarLit, ValidationError> {
    match super::lower_observed::resolve_member_coord_val(
        val,
        archmap,
        snapshot_id,
        bindings,
        coord_name,
        coeff_domain,
        fallback_ref,
        context,
        origins,
    )? {
        (CoordValue::Observed(lit), _) => Ok(lit),
        (CoordValue::Missing | CoordValue::Symbolic, label) => {
            missing_slots.push(label);
            Ok(domain_zero_lit(coeff_domain))
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn lower_coord_bigint_or_missing(
    val: &ShigureMemberCoordValue,
    archmap: &CheckedArchMap,
    snapshot_id: Option<&str>,
    bindings: &super::ShigureBindings,
    coord_name: Option<&str>,
    fallback_ref: &SourceRef,
    context: &str,
    origins: &mut BTreeSet<SourceRef>,
    missing_slots: &mut Vec<String>,
) -> Result<BigInt, ValidationError> {
    let lit = lower_coord_scalar_or_missing(
        val,
        archmap,
        snapshot_id,
        bindings,
        coord_name,
        &CoeffDomain::Z,
        fallback_ref,
        context,
        origins,
        missing_slots,
    )?;
    match lit {
        ScalarLit::Z(n) => Ok(n),
        other => Err(conv_err(format!(
            "{context}: expected integer Z value, got {other:?}"
        ))),
    }
}

fn lower_lit_matrix(
    rows: &[Vec<ShigureScalarLit>],
    domain: &CoeffDomain,
    context: &str,
) -> Result<Vec<Vec<ScalarLit>>, ValidationError> {
    rows.iter()
        .map(|row| {
            row.iter()
                .map(|l| lower_scalar_lit(l, domain, context))
                .collect::<Result<Vec<_>, _>>()
        })
        .collect()
}

fn lower_origin(
    origin: &ShigureOriginRef,
    archmap: &CheckedArchMap,
    decl_name: &str,
    context: &str,
    origins: &mut BTreeSet<SourceRef>,
) -> Result<SourceRef, ValidationError> {
    let refs = lower_shigure_origin(origin, archmap, decl_name, context)?;
    let first = refs
        .first()
        .cloned()
        .unwrap_or_else(|| SourceRef::new("law_decl", crate::ir::OriginKind::HumanAdopted));
    origins.extend(refs);
    Ok(first)
}

#[allow(clippy::too_many_arguments)]
fn lower_adaptive(
    raw: &ShigureAdaptiveSpec,
    decl_name: &str,
    inputs: &CheckedInputs,
    archmap: &CheckedArchMap,
    snapshot_id: Option<&str>,
    bindings: &super::ShigureBindings,
    fallback_ref: &SourceRef,
    origins: &mut BTreeSet<SourceRef>,
    missing_slots: &mut Vec<String>,
) -> Result<AdaptiveSpec, ValidationError> {
    match raw {
        ShigureAdaptiveSpec::FromObservations {
            observations_task, ..
        } => {
            let obs = convert_observation_task(
                inputs,
                Some(observations_task.as_str()),
                snapshot_id,
                bindings,
            )?;
            for s in &obs.provenance().origins {
                origins.insert(s.clone());
            }
            Ok(AdaptiveSpec::FromObservations(Box::new(obs)))
        }
        ShigureAdaptiveSpec::Direct {
            queries,
            candidates,
            ..
        } => {
            let mut l_queries = Vec::with_capacity(queries.len());
            for q in queries {
                let cost = q
                    .cost
                    .as_ref()
                    .map(|c| lower_rat_lit(c, &format!("adaptive.query.{}", q.id)))
                    .transpose()?;
                let src = lower_origin(&q.origin, archmap, decl_name, "adaptive.query", origins)?;
                l_queries.push(AdaptiveQuerySpec {
                    id: q.id.clone(),
                    cost,
                    origin: src,
                });
            }
            let mut l_cands = Vec::with_capacity(candidates.len());
            for c in candidates {
                let mut responses = BTreeMap::new();
                for (qid, sym_val) in &c.responses {
                    let slot_label = format!("adaptive.{}.{qid}", c.id);
                    let resolved = lower_symbolic_value(
                        sym_val,
                        archmap,
                        snapshot_id,
                        bindings,
                        fallback_ref,
                        &slot_label,
                        origins,
                        missing_slots,
                    )?;
                    responses.insert(qid.clone(), resolved.unwrap_or_default());
                }
                l_cands.push(AdaptiveCandidateSpec {
                    id: c.id.clone(),
                    output: c.output.clone(),
                    responses,
                });
            }
            Ok(AdaptiveSpec::Direct {
                queries: l_queries,
                candidates: l_cands,
            })
        }
    }
}

fn lower_conservation(
    raw: &ShigureConservationSpec,
    domain: &CoeffDomain,
) -> Result<ConservationSpec, ValidationError> {
    Ok(ConservationSpec {
        finite_exponent: raw.finite_exponent.clone(),
        dim0: raw.dim0,
        dim1: raw.dim1,
        dim2: raw.dim2,
        d0: lower_lit_matrix(&raw.d0, domain, "conservation.d0")?,
        d1: lower_lit_matrix(&raw.d1, domain, "conservation.d1")?,
        always_allowed: raw.always_allowed.clone(),
        edges: raw
            .edges
            .iter()
            .map(|e| ConservationEdgeSpec {
                id: e.id.clone(),
                coords: e.coords.clone(),
            })
            .collect(),
        scopes: raw
            .scopes
            .iter()
            .map(|s| ConservationScopeSpec {
                id: s.id.clone(),
                edges: s.edges.clone(),
            })
            .collect(),
    })
}

#[allow(clippy::too_many_arguments)]
fn lower_integer_sufficiency(
    raw: &ShigureIntegerSufficiencySpec,
    decl_name: &str,
    archmap: &CheckedArchMap,
    snapshot_id: Option<&str>,
    bindings: &super::ShigureBindings,
    fallback_ref: &SourceRef,
    origins: &mut BTreeSet<SourceRef>,
    missing_slots: &mut Vec<String>,
) -> Result<IntegerSufficiencySpec, ValidationError> {
    let b0 = raw
        .b0
        .iter()
        .enumerate()
        .map(|(i, v)| {
            lower_coord_bigint_or_missing(
                v,
                archmap,
                snapshot_id,
                bindings,
                None,
                fallback_ref,
                &format!("integer_sufficiency.b0[{i}]"),
                origins,
                missing_slots,
            )
        })
        .collect::<Result<Vec<_>, _>>()?;
    let v0 = raw
        .v0
        .as_ref()
        .map(|vals| {
            vals.iter()
                .enumerate()
                .map(|(i, v)| {
                    lower_coord_bigint_or_missing(
                        v,
                        archmap,
                        snapshot_id,
                        bindings,
                        None,
                        fallback_ref,
                        &format!("integer_sufficiency.v0[{i}]"),
                        origins,
                        missing_slots,
                    )
                })
                .collect::<Result<Vec<_>, _>>()
        })
        .transpose()?;
    let mut queries = Vec::with_capacity(raw.queries.len());
    for q in &raw.queries {
        let kind = match &q.kind {
            ShigureIntegerQueryKind::Linear { coeffs } => IntegerQueryKind::Linear {
                coeffs: coeffs.clone(),
            },
            ShigureIntegerQueryKind::Residue { coeffs, modulus } => IntegerQueryKind::Residue {
                coeffs: coeffs.clone(),
                modulus: modulus.clone(),
            },
        };
        let cost = q
            .cost
            .as_ref()
            .map(|c| lower_rat_lit(c, &format!("integer_sufficiency.query.{}", q.id)))
            .transpose()?;
        let src = lower_origin(
            &q.origin,
            archmap,
            decl_name,
            "integer_sufficiency.query",
            origins,
        )?;
        queries.push(IntegerQuerySpec {
            id: q.id.clone(),
            kind,
            cost,
            origin: src,
        });
    }
    Ok(IntegerSufficiencySpec {
        num_repair_vars: raw.num_repair_vars,
        num_input_vars: raw.num_input_vars,
        d_matrix: raw.d_matrix.clone(),
        b_matrix: raw.b_matrix.clone(),
        b0,
        v0,
        lattice_generators: raw.lattice_generators.clone(),
        empty_family: raw.empty_family,
        queries,
    })
}

#[allow(clippy::too_many_arguments)]
fn lower_overwrite_pareto(
    raw: &ShigureOverwriteParetoSpec,
    decl_name: &str,
    domain: &CoeffDomain,
    archmap: &CheckedArchMap,
    snapshot_id: Option<&str>,
    bindings: &super::ShigureBindings,
    fallback_ref: &SourceRef,
    origins: &mut BTreeSet<SourceRef>,
    missing_slots: &mut Vec<String>,
) -> Result<OverwriteParetoSpec, ValidationError> {
    let mode = match raw.mode {
        ShigureOverwriteMode::FixedOverwrite => OverwriteMode::FixedOverwrite,
        ShigureOverwriteMode::ChooseWithinScope => OverwriteMode::ChooseWithinScope,
    };
    let mut edges = Vec::with_capacity(raw.edges.len());
    for e in &raw.edges {
        let linear = lower_lit_matrix(&e.linear, domain, &format!("edge.{}.linear", e.id))?;
        let base_translation = e
            .base_translation
            .iter()
            .enumerate()
            .map(|(i, v)| {
                lower_coord_scalar_or_missing(
                    v,
                    archmap,
                    snapshot_id,
                    bindings,
                    None,
                    domain,
                    fallback_ref,
                    &format!("edge.{}.base_translation[{i}]", e.id),
                    origins,
                    missing_slots,
                )
            })
            .collect::<Result<Vec<_>, _>>()?;
        let input_matrix = lower_lit_matrix(
            &e.input_matrix,
            domain,
            &format!("edge.{}.input_matrix", e.id),
        )?;
        edges.push(OverwriteEdgeSpec {
            id: e.id.clone(),
            linear,
            base_translation,
            input_matrix,
        });
    }

    let mut faces = Vec::with_capacity(raw.faces.len());
    for f in &raw.faces {
        let base_comparison = f
            .base_comparison
            .iter()
            .enumerate()
            .map(|(i, v)| {
                lower_coord_scalar_or_missing(
                    v,
                    archmap,
                    snapshot_id,
                    bindings,
                    None,
                    domain,
                    fallback_ref,
                    &format!("face.{}.base_comparison[{i}]", f.id),
                    origins,
                    missing_slots,
                )
            })
            .collect::<Result<Vec<_>, _>>()?;
        let input_matrix = lower_lit_matrix(
            &f.input_matrix,
            domain,
            &format!("face.{}.input_matrix", f.id),
        )?;
        faces.push(OverwriteFaceSpec {
            id: f.id.clone(),
            left: f.left.clone(),
            right: f.right.clone(),
            base_comparison,
            input_matrix,
        });
    }

    let v0 = raw
        .v0
        .as_ref()
        .map(|vals| {
            vals.iter()
                .enumerate()
                .map(|(i, v)| {
                    lower_coord_scalar_or_missing(
                        v,
                        archmap,
                        snapshot_id,
                        bindings,
                        None,
                        domain,
                        fallback_ref,
                        &format!("overwrite_pareto.v0[{i}]"),
                        origins,
                        missing_slots,
                    )
                })
                .collect::<Result<Vec<_>, _>>()
        })
        .transpose()?;

    let mut input_points = Vec::with_capacity(raw.input_points.len());
    for pt in &raw.input_points {
        let values = pt
            .values
            .iter()
            .enumerate()
            .map(|(i, v)| {
                lower_coord_scalar_or_missing(
                    v,
                    archmap,
                    snapshot_id,
                    bindings,
                    None,
                    domain,
                    fallback_ref,
                    &format!("input_point.{}[{i}]", pt.id),
                    origins,
                    missing_slots,
                )
            })
            .collect::<Result<Vec<_>, _>>()?;
        input_points.push(OverwriteInputPointSpec {
            id: pt.id.clone(),
            values,
        });
    }

    let mut queries = Vec::with_capacity(raw.queries.len());
    for q in &raw.queries {
        let kind = match &q.kind {
            ShigureOverwriteQueryKind::Linear { coeffs } => OverwriteQueryKind::Linear {
                coeffs: coeffs
                    .iter()
                    .map(|l| lower_scalar_lit(l, domain, &format!("query.{}", q.id)))
                    .collect::<Result<Vec<_>, _>>()?,
            },
            ShigureOverwriteQueryKind::Residue { coeffs, modulus } => OverwriteQueryKind::Residue {
                coeffs: coeffs.clone(),
                modulus: modulus.clone(),
            },
        };
        let cost = lower_rat_lit(&q.cost, &format!("query.{}.cost", q.id))?;
        let src = lower_origin(
            &q.origin,
            archmap,
            decl_name,
            "overwrite_pareto.query",
            origins,
        )?;
        queries.push(OverwriteQuerySpec {
            id: q.id.clone(),
            kind,
            cost,
            origin: src,
        });
    }

    let mut scopes = Vec::with_capacity(raw.scopes.len());
    for s in &raw.scopes {
        scopes.push(OverwriteScopeSpec {
            id: s.id.clone(),
            edges: s.edges.clone(),
            cost: lower_rat_lit(&s.cost, &format!("scope.{}.cost", s.id))?,
        });
    }

    let mut weight_queries = Vec::with_capacity(raw.weight_queries.len());
    for w in &raw.weight_queries {
        weight_queries.push(ParetoWeightQuerySpec {
            id: w.id.clone(),
            alpha: lower_rat_lit(&w.alpha, &format!("weight.{}.alpha", w.id))?,
            beta: lower_rat_lit(&w.beta, &format!("weight.{}.beta", w.id))?,
        });
    }

    Ok(OverwriteParetoSpec {
        mode,
        nucleus_dim: raw.nucleus_dim,
        input_dim: raw.input_dim,
        edges,
        faces,
        v0,
        lattice_generators: raw.lattice_generators.clone(),
        empty_family: raw.empty_family,
        input_points,
        queries,
        scopes,
        comparisons: raw.comparisons.clone(),
        weight_queries,
    })
}

pub(super) fn convert_repair_obs_task(
    inputs: &CheckedInputs,
    task_name: Option<&str>,
    snapshot_id: Option<&str>,
    bindings: &super::ShigureBindings,
) -> Result<CheckedRepairObsTask, ValidationError> {
    let shigure = inputs.law().shigure();
    if shigure.is_empty() {
        return Err(conv_err(
            "no `shigure` declarations found in CheckedLaw input",
        ));
    }
    let archmap = inputs.archmap();
    ensure_snapshot_exists(archmap, snapshot_id, "ShigureConverter::with_snapshot")?;

    let (_, decl) = select_named_decl(&shigure.repair_obs_tasks, task_name, "shigure repair_obs")?;
    let coeff_domain = lower_coeff_domain(&decl.coeff_domain);
    let (mut origins, fallback_ref) =
        lower_p4_origins(&decl.origins, archmap, &decl.name, "shigure repair_obs")?;
    let mut missing_slots = Vec::new();

    let adaptive = decl
        .adaptive
        .as_ref()
        .map(|a| {
            lower_adaptive(
                a,
                &decl.name,
                inputs,
                archmap,
                snapshot_id,
                bindings,
                &fallback_ref,
                &mut origins,
                &mut missing_slots,
            )
        })
        .transpose()?;
    let conservation = decl
        .conservation
        .as_ref()
        .map(|c| lower_conservation(c, &coeff_domain))
        .transpose()?;
    let integer_sufficiency = decl
        .integer_sufficiency
        .as_ref()
        .map(|i| {
            lower_integer_sufficiency(
                i,
                &decl.name,
                archmap,
                snapshot_id,
                bindings,
                &fallback_ref,
                &mut origins,
                &mut missing_slots,
            )
        })
        .transpose()?;
    let overwrite_pareto = decl
        .overwrite_pareto
        .as_ref()
        .map(|o| {
            lower_overwrite_pareto(
                o,
                &decl.name,
                &coeff_domain,
                archmap,
                snapshot_id,
                bindings,
                &fallback_ref,
                &mut origins,
                &mut missing_slots,
            )
        })
        .transpose()?;

    validate_repair_obs_task(RepairObsTaskSpec {
        name: decl.name.clone(),
        coeff_domain,
        adaptive,
        conservation,
        integer_sufficiency,
        overwrite_pareto,
        provenance: Provenance {
            origins: origins.into_iter().collect(),
            clauses: vec![],
        },
        undeclared_unobserved_slots: missing_slots,
    })
}
