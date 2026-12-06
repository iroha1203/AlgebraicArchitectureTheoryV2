//! `CheckedInputs` から `CheckedHankelTask` への lowering（AAT 第23章 §23.4 #6841）。

use super::lower::lower_coeff_domain;
use super::lower_morphism::{ensure_snapshot_exists, select_named_decl};
use super::lower_phase4_lift_artin::lower_p4_origins;
use crate::ir::hankel::{
    CheckedHankelTask, HankelCompareSpec, HankelLawSpec, HankelLawTermSpec, HankelOpSpec,
    HankelRealizationBodySpec, HankelSortSpec, HankelTableEntrySpec, HankelTaskSpec,
    validate_hankel_task,
};
use crate::ir::presentation::CoordValue;
use crate::ir::provenance::Provenance;
use crate::ir::term::{CoeffDomain, ScalarLit};
use crate::ir::validate::ValidationError;
use archsig_input::input::CheckedInputs;
use archsig_input::law::shigure::ast_ch23::{
    ShigureHankelRealizationBody, ShigureHankelRealizationTask,
};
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

fn lower_scalar_lit(lit: &archsig_input::law::shigure::ShigureScalarLit) -> ScalarLit {
    match lit {
        archsig_input::law::shigure::ShigureScalarLit::Int(n) => ScalarLit::Z(n.clone()),
        archsig_input::law::shigure::ShigureScalarLit::Rat { num, den } => ScalarLit::Q {
            num: num.clone(),
            den: den.clone(),
        },
        archsig_input::law::shigure::ShigureScalarLit::Fp { value, modulus } => ScalarLit::Fp {
            value: value.clone(),
            modulus: modulus.clone(),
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

fn lower_matrix(
    mat: &[Vec<ShigureMemberCoordValue>],
    ctx: &mut LowerObsCtx<'_>,
    context: &str,
) -> Result<Vec<Vec<ScalarLit>>, ValidationError> {
    let mut out = Vec::with_capacity(mat.len());
    for (r_idx, row) in mat.iter().enumerate() {
        let mut out_row = Vec::with_capacity(row.len());
        for (c_idx, cell) in row.iter().enumerate() {
            out_row.push(resolve_scalar(
                cell,
                None,
                ctx,
                &format!("{context}[{r_idx}][{c_idx}]"),
            )?);
        }
        out.push(out_row);
    }
    Ok(out)
}

fn lower_body(
    body: &ShigureHankelRealizationBody,
    ctx: &mut LowerObsCtx<'_>,
    context: &str,
) -> Result<HankelRealizationBodySpec, ValidationError> {
    let mut inputs = BTreeMap::new();
    for (k, mat) in &body.inputs {
        inputs.insert(
            k.clone(),
            lower_matrix(mat, ctx, &format!("{context}.input `{k}`"))?,
        );
    }
    let mut outputs = BTreeMap::new();
    for (k, mat) in &body.outputs {
        outputs.insert(
            k.clone(),
            lower_matrix(mat, ctx, &format!("{context}.output `{k}`"))?,
        );
    }
    let mut op_matrices = BTreeMap::new();
    for (k, mat) in &body.op_matrices {
        op_matrices.insert(
            k.clone(),
            lower_matrix(mat, ctx, &format!("{context}.op_matrix `{k}`"))?,
        );
    }
    Ok(HankelRealizationBodySpec {
        inputs,
        outputs,
        op_matrices,
    })
}

pub(crate) fn convert_hankel_realization_task(
    inputs: &CheckedInputs,
    task_name: Option<&str>,
    snapshot_id: Option<&str>,
    bindings: &super::ShigureBindings,
) -> Result<CheckedHankelTask, ValidationError> {
    let shig = inputs.law().shigure();
    let (_, decl): (&str, &ShigureHankelRealizationTask) = select_named_decl(
        &shig.hankel_realization_tasks,
        task_name,
        "shigure hankel_realization",
    )?;

    let coeff_domain = lower_coeff_domain(&decl.coeff_domain);
    let context = format!("shigure_hankel_realization `{}`", decl.name);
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

    let sorts = decl
        .sorts
        .iter()
        .map(|s| HankelSortSpec {
            name: s.name.clone(),
            state_dim: s.state_dim,
            input_dim: s.input_dim,
            output_dim: s.output_dim,
        })
        .collect();
    let ops = decl
        .ops
        .iter()
        .map(|o| HankelOpSpec {
            name: o.name.clone(),
            src: o.src.clone(),
            dst: o.dst.clone(),
        })
        .collect();
    let lower_law_kind = |k: archsig_input::law::shigure::ast_ch23::HankelLawKind| match k {
        archsig_input::law::shigure::ast_ch23::HankelLawKind::State => {
            crate::ir::hankel::HankelLawKind::State
        }
        archsig_input::law::shigure::ast_ch23::HankelLawKind::Input => {
            crate::ir::hankel::HankelLawKind::Input
        }
        archsig_input::law::shigure::ast_ch23::HankelLawKind::Output => {
            crate::ir::hankel::HankelLawKind::Output
        }
        archsig_input::law::shigure::ast_ch23::HankelLawKind::Io => {
            crate::ir::hankel::HankelLawKind::Io
        }
    };
    let laws = decl
        .laws
        .iter()
        .map(|l| HankelLawSpec {
            name: l.name.clone(),
            kind: lower_law_kind(l.kind),
            src: l.src.clone(),
            dst: l.dst.clone(),
            terms: l
                .terms
                .iter()
                .map(|t| HankelLawTermSpec {
                    negated: t.negated,
                    coeff: lower_scalar_lit(&t.coeff),
                    path: t.path.clone(),
                })
                .collect(),
        })
        .collect();

    let hankel_table = match &decl.hankel_table {
        Some(entries) => {
            let mut out = Vec::with_capacity(entries.len());
            for e in entries {
                let matrix = lower_matrix(
                    &e.matrix,
                    &mut ctx,
                    &format!("{context}.hankel_table [{}]", e.path.join(", ")),
                )?;
                out.push(HankelTableEntrySpec {
                    path: e.path.clone(),
                    src: e.src.clone(),
                    dst: e.dst.clone(),
                    matrix,
                });
            }
            Some(out)
        }
        None => None,
    };

    let minimality_check = match &decl.minimality_check {
        Some(body) => Some(lower_body(
            body,
            &mut ctx,
            &format!("{context}.minimality"),
        )?),
        None => None,
    };

    let compare_realizations = match &decl.compare_realizations {
        Some(cmp) => Some(HankelCompareSpec {
            left: lower_body(&cmp.left, &mut ctx, &format!("{context}.left"))?,
            right: lower_body(&cmp.right, &mut ctx, &format!("{context}.right"))?,
        }),
        None => None,
    };

    validate_hankel_task(
        HankelTaskSpec {
            name: decl.name.clone(),
            coeff_domain,
            unobserved_slots,
            nonlinear_out_of_scope: decl.nonlinear_out_of_scope,
            sorts,
            ops,
            laws,
            hankel_table,
            minimality_check,
            compare_realizations,
        },
        Provenance::new(origin_refs.into_iter().collect(), Vec::new()),
    )
}
