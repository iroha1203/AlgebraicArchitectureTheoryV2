//! `CheckedInputs` から `CheckedIntObsTask` への lowering（AAT 第16章 §16.12・付録 C #6842）。

use super::lower::lower_coeff_domain;
use super::lower_morphism::{ensure_snapshot_exists, select_named_decl};
use super::lower_phase4_lift_artin::lower_p4_origins;
use crate::ir::int_obs::{
    CheckedIntObsTask, IntObsComplexSpec, IntObsPeriodBoundSpec, IntObsRepairCheckSpec,
    IntObsTaskSpec, IntObsZeroReflectionSpec, validate_int_obs_task,
};
use crate::ir::presentation::CoordValue;
use crate::ir::provenance::Provenance;
use crate::ir::term::{CoeffDomain, ScalarLit};
use crate::ir::validate::ValidationError;
use archsig_input::input::CheckedInputs;
use archsig_input::law::shigure::ast_ch16::{ShigureIntObsComplexSpec, ShigureIntObsTask};
use archsig_input::law::shigure::ast_phase3::ShigureMemberCoordValue;
use std::collections::{BTreeMap, BTreeSet};

fn zero_lit(dom: &CoeffDomain) -> ScalarLit {
    match dom {
        CoeffDomain::Z => ScalarLit::Z(num_bigint::BigInt::from(0)),
        CoeffDomain::Q => ScalarLit::Q {
            num: num_bigint::BigInt::from(0),
            den: num_bigint::BigInt::from(1),
        },
        CoeffDomain::Fp(p) => ScalarLit::Fp {
            value: num_bigint::BigUint::from(0u32),
            modulus: p.clone(),
        },
    }
}

struct LowerObsCtx<'a> {
    inputs: &'a CheckedInputs,
    snapshot_id: Option<&'a str>,
    bindings: &'a super::ShigureBindings,
    coeff_domain: &'a CoeffDomain,
    fallback_ref: &'a crate::ir::provenance::SourceRef,
    origin_refs: &'a mut BTreeSet<crate::ir::provenance::SourceRef>,
    unobserved_slots: &'a mut Vec<String>,
}

fn resolve_scalar(
    val: &ShigureMemberCoordValue,
    hint: Option<&str>,
    ctx: &mut LowerObsCtx<'_>,
    context: &str,
) -> Result<ScalarLit, ValidationError> {
    let dummy = zero_lit(ctx.coeff_domain);
    let (resolved, label) = super::lower_observed::resolve_member_coord_val(
        val,
        ctx.inputs.archmap(),
        ctx.snapshot_id,
        ctx.bindings,
        hint,
        ctx.coeff_domain,
        ctx.fallback_ref,
        context,
        ctx.origin_refs,
    )?;
    match resolved {
        CoordValue::Observed(lit) => Ok(lit),
        CoordValue::Missing | CoordValue::Symbolic => {
            ctx.unobserved_slots.push(label);
            Ok(dummy)
        }
    }
}

fn lower_vector(
    vec: &[ShigureMemberCoordValue],
    ctx: &mut LowerObsCtx<'_>,
    context: &str,
) -> Result<Vec<ScalarLit>, ValidationError> {
    let mut out = Vec::with_capacity(vec.len());
    for (idx, cell) in vec.iter().enumerate() {
        out.push(resolve_scalar(
            cell,
            None,
            ctx,
            &format!("{context}[{idx}]"),
        )?);
    }
    Ok(out)
}

fn lower_matrix(
    mat: &[Vec<ShigureMemberCoordValue>],
    ctx: &mut LowerObsCtx<'_>,
    context: &str,
) -> Result<Vec<Vec<ScalarLit>>, ValidationError> {
    let mut out = Vec::with_capacity(mat.len());
    for (r_idx, row) in mat.iter().enumerate() {
        out.push(lower_vector(row, ctx, &format!("{context}[{r_idx}]"))?);
    }
    Ok(out)
}

fn lower_complex(
    raw: &ShigureIntObsComplexSpec,
    ctx: &mut LowerObsCtx<'_>,
    context: &str,
) -> Result<IntObsComplexSpec, ValidationError> {
    let mut diffs = BTreeMap::new();
    for (&deg, mat) in &raw.diffs {
        diffs.insert(
            deg,
            lower_matrix(mat, ctx, &format!("{context}.{}.diff[{deg}]", raw.name))?,
        );
    }
    Ok(IntObsComplexSpec {
        name: raw.name.clone(),
        dims: raw.dims.clone(),
        diffs,
    })
}

pub(crate) fn convert_integer_obstruction_task(
    inputs: &CheckedInputs,
    task_name: Option<&str>,
    snapshot_id: Option<&str>,
    bindings: &super::ShigureBindings,
) -> Result<CheckedIntObsTask, ValidationError> {
    let shig = inputs.law().shigure();
    let (_, decl): (&str, &ShigureIntObsTask) = select_named_decl(
        &shig.integer_obstruction_tasks,
        task_name,
        "shigure integer_obstruction",
    )?;

    let coeff_domain = lower_coeff_domain(&decl.coeff_domain);
    let context = format!("shigure_integer_obstruction `{}`", decl.name);
    ensure_snapshot_exists(inputs.archmap(), snapshot_id, &context)?;
    let (mut origin_refs, fallback_ref) =
        lower_p4_origins(&decl.origins, inputs.archmap(), &decl.name, &context)?;

    let mut unobserved_slots = Vec::new();
    let mut ctx = LowerObsCtx {
        inputs,
        snapshot_id,
        bindings,
        coeff_domain: &coeff_domain,
        fallback_ref: &fallback_ref,
        origin_refs: &mut origin_refs,
        unobserved_slots: &mut unobserved_slots,
    };

    for coord in &decl.observed_coords {
        let label = format!("{context}.coord `{}`", coord.id);
        resolve_scalar(&coord.value, Some(&coord.id), &mut ctx, &label)?;
    }

    let complex = lower_complex(&decl.complex, &mut ctx, &format!("{context}.complex"))?;
    let target_complex = match &decl.target_complex {
        Some(tc) => Some(lower_complex(tc, &mut ctx, &format!("{context}.target"))?),
        None => None,
    };
    let repair_check = match &decl.repair_check {
        Some(rc) => Some(IntObsRepairCheckSpec {
            degree: rc.degree,
            cocycle: lower_vector(&rc.cocycle, &mut ctx, &format!("{context}.repair_check"))?,
        }),
        None => None,
    };
    let zero_reflection = match &decl.zero_reflection {
        Some(zr) => {
            let mut maps = BTreeMap::new();
            for (&deg, mat) in &zr.maps {
                maps.insert(
                    deg,
                    lower_matrix(mat, &mut ctx, &format!("{context}.zero_reflection[{deg}]"))?,
                );
            }
            Some(IntObsZeroReflectionSpec {
                degree: zr.degree,
                maps,
            })
        }
        None => None,
    };
    let period_bound = match &decl.period_bound {
        Some(pb) => {
            let cocycle = match &pb.cocycle {
                Some(z) => Some(lower_vector(
                    z,
                    &mut ctx,
                    &format!("{context}.period_cocycle"),
                )?),
                None => None,
            };
            let cycle_basis = match &pb.cycle_basis {
                Some(basis) => {
                    let mut out = Vec::with_capacity(basis.len());
                    for (idx, c) in basis.iter().enumerate() {
                        out.push(lower_vector(
                            c,
                            &mut ctx,
                            &format!("{context}.cycle_basis[{idx}]"),
                        )?);
                    }
                    Some(out)
                }
                None => None,
            };
            Some(IntObsPeriodBoundSpec {
                degree: pb.degree,
                cocycle,
                cycle_basis,
            })
        }
        None => None,
    };

    validate_int_obs_task(
        IntObsTaskSpec {
            name: decl.name.clone(),
            coeff_domain,
            unobserved_slots,
            complex,
            target_complex,
            repair_check,
            zero_reflection,
            period_bound,
        },
        Provenance::new(origin_refs.into_iter().collect(), Vec::new()),
    )
}
