//! `CheckedInputs` から `CheckedVisibilityTask` への lowering（AAT 第20章後半 #6837）。

use super::lower::lower_coeff_domain;
use super::lower_expr::{conv_err, lower_scalar_lit};
use super::lower_family::lower_shigure_origin;
use super::lower_morphism::{ensure_snapshot_exists, select_named_decl};
use super::lower_phase4_lift_artin::lower_p4_origins;
use crate::algebra::scalar::Rat;
use crate::ir::presentation::CoordValue;
use crate::ir::provenance::Provenance;
use crate::ir::term::{CoeffDomain, ScalarLit};
use crate::ir::validate::ValidationError;
use crate::ir::visibility::{
    CheckedVisibilityTask, VisibilityAffineCandidateKind, VisibilityAffineCandidateSpec,
    VisibilityAffinePatchSpec, VisibilityAffineSharedSpec, VisibilityAffineSpec,
    VisibilitySupportSpec, VisibilityTableCandidateKind, VisibilityTableCandidateSpec,
    VisibilityTablePatchSpec, VisibilityTableRowSpec, VisibilityTableSharedSpec,
    VisibilityTableSpec, VisibilityTaskSpec, validate_visibility_task,
};
use archsig_input::archmap::CheckedArchMap;
use archsig_input::input::CheckedInputs;
use archsig_input::law::shigure::ShigureScalarLit;
use archsig_input::law::shigure::ast_ch20::{
    ShigureVisibilityAffineCandidateKind, ShigureVisibilityAffineSpec,
    ShigureVisibilityFiniteTableSpec, ShigureVisibilitySupportDecl,
    ShigureVisibilityTableCandidateKind, ShigureVisibilityTask,
};
use std::collections::BTreeMap;

fn lower_nonneg_rat_lit(lit: &ShigureScalarLit, context: &str) -> Result<Rat, ValidationError> {
    match lit {
        ShigureScalarLit::Int(n) => Ok(Rat::from_int(n.clone())),
        ShigureScalarLit::Rat { num, den } => {
            Rat::new(num.clone(), den.clone()).ok_or_else(|| ValidationError::InvalidRational {
                context: context.to_owned(),
            })
        }
        ShigureScalarLit::Fp { .. } => Err(conv_err(format!(
            "{context}: rational cost cannot be Fp literal"
        ))),
    }
}

fn lower_support_kind(
    kind: archsig_input::law::shigure::ast_ch20::VisibilitySupportKind,
) -> crate::ir::visibility::VisibilitySupportKind {
    match kind {
        archsig_input::law::shigure::ast_ch20::VisibilitySupportKind::PrimitiveCondition => {
            crate::ir::visibility::VisibilitySupportKind::PrimitiveCondition
        }
        archsig_input::law::shigure::ast_ch20::VisibilitySupportKind::LawSupport => {
            crate::ir::visibility::VisibilitySupportKind::LawSupport
        }
    }
}

fn lower_supports(raw: &[ShigureVisibilitySupportDecl]) -> Vec<VisibilitySupportSpec> {
    raw.iter()
        .map(|s| VisibilitySupportSpec {
            kind: lower_support_kind(s.kind),
            id: s.id.clone(),
            support: s.support.clone(),
            patch: s.patch.clone(),
        })
        .collect()
}

fn lower_row_map(entries: &[(String, Vec<String>)]) -> BTreeMap<String, Vec<String>> {
    entries
        .iter()
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect()
}

fn lower_finite_table(
    ft: &ShigureVisibilityFiniteTableSpec,
    archmap: &CheckedArchMap,
    task_name: &str,
    context: &str,
) -> Result<VisibilityTableSpec, ValidationError> {
    let patches = ft
        .patches
        .iter()
        .map(|p| VisibilityTablePatchSpec {
            id: p.id.clone(),
            coords: p.coords.clone(),
            rows: p
                .rows
                .iter()
                .map(|r| VisibilityTableRowSpec {
                    id: r.id.clone(),
                    values: r.values.clone(),
                    eval: r.eval.clone(),
                    ok: r.ok,
                    pub_vals: r.pub_vals.clone(),
                })
                .collect(),
        })
        .collect();
    let shared_readouts = ft
        .shared_readouts
        .iter()
        .map(|sr| VisibilityTableSharedSpec {
            id: sr.id.clone(),
            p1: sr.p1.clone(),
            p2: sr.p2.clone(),
            left_map: lower_row_map(&sr.left_map),
            right_map: lower_row_map(&sr.right_map),
        })
        .collect();
    let mut candidates = Vec::with_capacity(ft.candidates.len());
    for c in &ft.candidates {
        let c_ctx = format!("{context}.finite_table.candidate `{}`", c.id);
        let cost = c
            .cost
            .as_ref()
            .map(|l| lower_nonneg_rat_lit(l, &c_ctx))
            .transpose()?;
        let refs = lower_shigure_origin(&c.origin, archmap, task_name, &c_ctx)?;
        let kind = match &c.kind {
            ShigureVisibilityTableCandidateKind::Local { patch, map } => {
                VisibilityTableCandidateKind::Local {
                    patch: patch.clone(),
                    map: lower_row_map(map),
                }
            }
            ShigureVisibilityTableCandidateKind::Shared {
                p1,
                p2,
                left_map,
                right_map,
            } => VisibilityTableCandidateKind::Shared {
                p1: p1.clone(),
                p2: p2.clone(),
                left_map: lower_row_map(left_map),
                right_map: lower_row_map(right_map),
            },
        };
        candidates.push(VisibilityTableCandidateSpec {
            id: c.id.clone(),
            cost,
            origin: Provenance::new(refs, vec![]),
            kind,
        });
    }
    Ok(VisibilityTableSpec {
        coords: ft.coords.clone(),
        patches,
        supports: lower_supports(&ft.supports),
        shared_readouts,
        candidates,
    })
}

fn lower_lit_vec(
    vec: &[ShigureScalarLit],
    domain: &CoeffDomain,
    context: &str,
) -> Result<Vec<ScalarLit>, ValidationError> {
    vec.iter()
        .map(|l| lower_scalar_lit(l, domain, context))
        .collect()
}

fn lower_lit_matrix(
    mat: &[Vec<ShigureScalarLit>],
    domain: &CoeffDomain,
    context: &str,
) -> Result<Vec<Vec<ScalarLit>>, ValidationError> {
    mat.iter()
        .map(|row| lower_lit_vec(row, domain, context))
        .collect()
}

fn lower_affine(
    af: &ShigureVisibilityAffineSpec,
    domain: &CoeffDomain,
    archmap: &CheckedArchMap,
    task_name: &str,
    context: &str,
) -> Result<VisibilityAffineSpec, ValidationError> {
    let mut patches = Vec::with_capacity(af.patches.len());
    for p in &af.patches {
        let p_ctx = format!("{context}.affine.patch `{}`", p.id);
        patches.push(VisibilityAffinePatchSpec {
            id: p.id.clone(),
            coords: p.coords.clone(),
            base_point: lower_lit_vec(&p.base_point, domain, &format!("{p_ctx}.base_point"))?,
            direction_matrix: lower_lit_matrix(
                &p.direction_matrix,
                domain,
                &format!("{p_ctx}.direction_matrix"),
            )?,
            eval_matrix: lower_lit_matrix(&p.eval_matrix, domain, &format!("{p_ctx}.eval_matrix"))?,
            eval_offset: lower_lit_vec(&p.eval_offset, domain, &format!("{p_ctx}.eval_offset"))?,
            pub_matrix: lower_lit_matrix(&p.pub_matrix, domain, &format!("{p_ctx}.pub_matrix"))?,
        });
    }
    let mut shared_readouts = Vec::with_capacity(af.shared_readouts.len());
    for sr in &af.shared_readouts {
        let sr_ctx = format!("{context}.affine.shared_readout `{}`", sr.id);
        shared_readouts.push(VisibilityAffineSharedSpec {
            id: sr.id.clone(),
            p1: sr.p1.clone(),
            p2: sr.p2.clone(),
            on_coords: sr.on_coords.clone(),
            matrix: lower_lit_matrix(&sr.matrix, domain, &sr_ctx)?,
        });
    }
    let mut candidates = Vec::with_capacity(af.candidates.len());
    for c in &af.candidates {
        let c_ctx = format!("{context}.affine.candidate `{}`", c.id);
        let cost = c
            .cost
            .as_ref()
            .map(|l| lower_nonneg_rat_lit(l, &c_ctx))
            .transpose()?;
        let refs = lower_shigure_origin(&c.origin, archmap, task_name, &c_ctx)?;
        let kind = match &c.kind {
            ShigureVisibilityAffineCandidateKind::Local { patch, matrix } => {
                VisibilityAffineCandidateKind::Local {
                    patch: patch.clone(),
                    matrix: lower_lit_matrix(matrix, domain, &c_ctx)?,
                }
            }
            ShigureVisibilityAffineCandidateKind::Shared {
                p1,
                p2,
                on_coords,
                matrix,
            } => VisibilityAffineCandidateKind::Shared {
                p1: p1.clone(),
                p2: p2.clone(),
                on_coords: on_coords.clone(),
                matrix: lower_lit_matrix(matrix, domain, &c_ctx)?,
            },
        };
        candidates.push(VisibilityAffineCandidateSpec {
            id: c.id.clone(),
            cost,
            origin: Provenance::new(refs, vec![]),
            kind,
        });
    }
    Ok(VisibilityAffineSpec {
        coords: af.coords.clone(),
        patches,
        supports: lower_supports(&af.supports),
        shared_readouts,
        candidates,
    })
}

pub(crate) fn convert_visibility_task(
    inputs: &CheckedInputs,
    task_name: Option<&str>,
    snapshot_id: Option<&str>,
    bindings: &super::ShigureBindings,
) -> Result<CheckedVisibilityTask, ValidationError> {
    let shig = inputs.law().shigure();
    let (_, decl): (&str, &ShigureVisibilityTask) =
        select_named_decl(&shig.visibility_tasks, task_name, "shigure visibility")?;

    let coeff_domain = lower_coeff_domain(&decl.coeff_domain);
    let context = format!("shigure_visibility `{}`", decl.name);
    ensure_snapshot_exists(inputs.archmap(), snapshot_id, &context)?;
    let (mut origin_refs, fallback_ref) =
        lower_p4_origins(&decl.origins, inputs.archmap(), &decl.name, &context)?;

    let mut unobserved_slots = Vec::new();
    for coord in &decl.observed_coords {
        let (val, label) = super::lower_observed::resolve_member_coord_val(
            &coord.value,
            inputs.archmap(),
            snapshot_id,
            bindings,
            Some(&coord.id),
            &coeff_domain,
            &fallback_ref,
            &format!("{context}.coord `{}`", coord.id),
            &mut origin_refs,
        )?;
        if matches!(val, CoordValue::Missing | CoordValue::Symbolic) {
            unobserved_slots.push(label);
        }
    }

    let finite_table = decl
        .finite_table
        .as_ref()
        .map(|ft| lower_finite_table(ft, inputs.archmap(), &decl.name, &context))
        .transpose()?;
    let affine = decl
        .affine
        .as_ref()
        .map(|af| lower_affine(af, &coeff_domain, inputs.archmap(), &decl.name, &context))
        .transpose()?;

    validate_visibility_task(VisibilityTaskSpec {
        name: decl.name.clone(),
        coeff_domain,
        provenance: Provenance::new(origin_refs.into_iter().collect(), vec![]),
        nonlinear_out_of_scope: decl.nonlinear_out_of_scope,
        unobserved_slots,
        finite_table,
        affine,
    })
}
