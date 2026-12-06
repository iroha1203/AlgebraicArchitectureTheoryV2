//! `CheckedInputs` から `CheckedMultiLiftTask` への lowering（AAT 第12章 §12.8–12.10 #6839）。

use super::lower::lower_coeff_domain;
use super::lower_expr::lower_poly_expr;
use super::lower_morphism::{ensure_snapshot_exists, select_named_decl};
use super::lower_phase4_lift_artin::lower_p4_origins;
use crate::ir::morphism::substitute_poly_expr_iter;
use crate::ir::multi_lift::{
    CheckedMultiLiftTask, MultiLiftFutureReqSpec, MultiLiftLawSpec, MultiLiftNamedVecSpec,
    MultiLiftOverlapSpec, MultiLiftTaskSpec, MultiLiftTheoryCompSpec, MultiLiftTripleSpec,
    validate_multi_lift_task,
};
use crate::ir::presentation::CoordValue;
use crate::ir::provenance::Provenance;
use crate::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use crate::ir::validate::ValidationError;
use archsig_input::input::CheckedInputs;
use archsig_input::law::shigure::ast_ch12::{
    ShigureMultiLiftLawDecl, ShigureMultiLiftNamedVec, ShigureMultiLiftTask,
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

struct LowerObsCtx<'a> {
    inputs: &'a CheckedInputs,
    snapshot_id: Option<&'a str>,
    bindings: &'a super::ShigureBindings,
    coeff_domain: &'a CoeffDomain,
    fallback_ref: &'a crate::ir::provenance::SourceRef,
    origin_refs: &'a mut BTreeSet<crate::ir::provenance::SourceRef>,
    unobserved_slots: &'a mut Vec<String>,
}

fn lower_named_vec_map(
    entries: &BTreeMap<String, ShigureMemberCoordValue>,
    ctx: &mut LowerObsCtx<'_>,
    context: &str,
) -> Result<BTreeMap<String, ScalarLit>, ValidationError> {
    let dummy = zero_lit(ctx.coeff_domain);
    let mut out = BTreeMap::new();
    for (var, val) in entries {
        let (resolved, label) = super::lower_observed::resolve_member_coord_val(
            val,
            ctx.inputs.archmap(),
            ctx.snapshot_id,
            ctx.bindings,
            Some(var),
            ctx.coeff_domain,
            ctx.fallback_ref,
            &format!("{context}.{var}"),
            ctx.origin_refs,
        )?;
        match resolved {
            CoordValue::Observed(lit) => {
                out.insert(var.clone(), lit);
            }
            CoordValue::Missing | CoordValue::Symbolic => {
                ctx.unobserved_slots.push(label);
                out.insert(var.clone(), dummy.clone());
            }
        }
    }
    Ok(out)
}

fn lower_laws(
    laws: &[ShigureMultiLiftLawDecl],
    coeff_domain: &CoeffDomain,
    var_set: &BTreeSet<String>,
    param_vars: &BTreeSet<String>,
    coord_subs: &BTreeMap<String, PolyExpr>,
    context: &str,
) -> Result<Vec<MultiLiftLawSpec>, ValidationError> {
    let empty_vars = BTreeSet::new();
    let empty_subs = BTreeMap::new();
    let mut out = Vec::with_capacity(laws.len());
    for l in laws {
        let raw = lower_poly_expr(
            &l.poly,
            coeff_domain,
            var_set,
            &empty_vars,
            param_vars,
            None,
            &format!("{context}.law `{}`", l.name),
        )?;
        let poly = substitute_poly_expr_iter(&raw, coord_subs, &empty_subs, coord_subs);
        out.push(MultiLiftLawSpec {
            name: l.name.clone(),
            poly,
        });
    }
    Ok(out)
}

fn lower_named_vecs(
    vecs: &[ShigureMultiLiftNamedVec],
    ctx: &mut LowerObsCtx<'_>,
    context: &str,
) -> Result<Vec<MultiLiftNamedVecSpec>, ValidationError> {
    let mut out = Vec::with_capacity(vecs.len());
    for v in vecs {
        let values = lower_named_vec_map(&v.values, ctx, &format!("{context}.`{}`", v.id))?;
        out.push(MultiLiftNamedVecSpec {
            id: v.id.clone(),
            values,
        });
    }
    Ok(out)
}

pub(crate) fn convert_multi_lift_task(
    inputs: &CheckedInputs,
    task_name: Option<&str>,
    snapshot_id: Option<&str>,
    bindings: &super::ShigureBindings,
) -> Result<CheckedMultiLiftTask, ValidationError> {
    let shig = inputs.law().shigure();
    let (_, decl): (&str, &ShigureMultiLiftTask) =
        select_named_decl(&shig.multi_lift_tasks, task_name, "shigure multi_lift")?;

    let coeff_domain = lower_coeff_domain(&decl.coeff_domain);
    let context = format!("shigure_multi_lift `{}`", decl.name);
    ensure_snapshot_exists(inputs.archmap(), snapshot_id, &context)?;
    let (mut origin_refs, fallback_ref) =
        lower_p4_origins(&decl.origins, inputs.archmap(), &decl.name, &context)?;

    let mut unobserved_slots = Vec::new();
    let mut coord_subs = BTreeMap::new();
    let mut param_vars = BTreeSet::new();
    for coord in &decl.observed_coords {
        param_vars.insert(coord.id.clone());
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
        match val {
            CoordValue::Observed(lit) => {
                coord_subs.insert(coord.id.clone(), PolyExpr::Const(lit));
            }
            CoordValue::Missing | CoordValue::Symbolic => {
                unobserved_slots.push(label);
            }
        }
    }

    let mut ctx = LowerObsCtx {
        inputs,
        snapshot_id,
        bindings,
        coeff_domain: &coeff_domain,
        fallback_ref: &fallback_ref,
        origin_refs: &mut origin_refs,
        unobserved_slots: &mut unobserved_slots,
    };

    let triple_lift = if let Some(tl) = &decl.triple_lift {
        let var_set: BTreeSet<String> = tl.vars.iter().cloned().collect();
        let laws = lower_laws(
            &tl.laws,
            &coeff_domain,
            &var_set,
            &param_vars,
            &coord_subs,
            &format!("{context}.triple_lift"),
        )?;
        let base_point = lower_named_vec_map(
            &tl.base_point,
            &mut ctx,
            &format!("{context}.triple_lift.base_point"),
        )?;
        let directions = lower_named_vecs(
            &tl.directions,
            &mut ctx,
            &format!("{context}.triple_lift.direction"),
        )?;
        Some(MultiLiftTripleSpec {
            vars: tl.vars.clone(),
            laws,
            base_point,
            directions,
        })
    } else {
        None
    };

    let nonabelian_overlap = decl
        .nonabelian_overlap
        .as_ref()
        .map(|ov| MultiLiftOverlapSpec {
            elements: ov.elements.clone(),
            identity: ov.identity,
            mul_table: ov.mul_table.clone(),
            patches: ov.patches.clone(),
            effective_descent: ov.effective_descent,
            transitions: ov
                .transitions
                .iter()
                .map(|t| (t.i.clone(), t.j.clone(), t.elem))
                .collect(),
            allowed: ov
                .allowed
                .iter()
                .map(|a| (a.i.clone(), a.j.clone(), a.elems.clone()))
                .collect(),
            psis: ov
                .psis
                .iter()
                .map(|p| (p.i.clone(), p.j.clone(), p.map.clone()))
                .collect(),
            cocycles: ov
                .cocycles
                .iter()
                .map(|c| (c.i.clone(), c.j.clone(), c.k.clone(), c.elem))
                .collect(),
        });

    let future_req = if let Some(fr) = &decl.future_req {
        let mut var_set: BTreeSet<String> = fr.req_vars.iter().cloned().collect();
        var_set.extend(fr.internal_vars.iter().cloned());
        let laws = lower_laws(
            &fr.laws,
            &coeff_domain,
            &var_set,
            &param_vars,
            &coord_subs,
            &format!("{context}.future_req"),
        )?;
        let candidates = lower_named_vecs(
            &fr.candidates,
            &mut ctx,
            &format!("{context}.future_req.candidate"),
        )?;
        let requirements = lower_named_vecs(
            &fr.requirements,
            &mut ctx,
            &format!("{context}.future_req.requirement"),
        )?;
        let mut theory_comparisons = Vec::with_capacity(fr.theory_comparisons.len());
        for tc in &fr.theory_comparisons {
            let extra_laws = lower_laws(
                &tc.extra_laws,
                &coeff_domain,
                &var_set,
                &param_vars,
                &coord_subs,
                &format!("{context}.future_req.theory_comparison `{}`", tc.name),
            )?;
            theory_comparisons.push(MultiLiftTheoryCompSpec {
                name: tc.name.clone(),
                extra_laws,
            });
        }
        Some(MultiLiftFutureReqSpec {
            req_vars: fr.req_vars.clone(),
            internal_vars: fr.internal_vars.clone(),
            laws,
            base_ring_contrast: fr.base_ring_contrast.clone(),
            candidates,
            requirements,
            theory_comparisons,
        })
    } else {
        None
    };

    validate_multi_lift_task(MultiLiftTaskSpec {
        name: decl.name.clone(),
        coeff_domain,
        provenance: Provenance::new(origin_refs.into_iter().collect(), vec![]),
        triple_lift,
        nonabelian_overlap,
        future_req,
        unobserved_slots,
    })
}
