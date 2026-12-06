//! `CheckedInputs` から `CheckedOpenRepairTask` への lowering（AAT 第11章 §11.12 #6840）。

use super::lower::lower_coeff_domain;
use super::lower_expr::lower_poly_expr;
use super::lower_morphism::{ensure_snapshot_exists, select_named_decl};
use super::lower_phase4_lift_artin::lower_p4_origins;
use crate::ir::morphism::substitute_poly_expr_iter;
use crate::ir::open_repair::{
    AmbientExtensionSpec, CheckedOpenRepairTask, ClosedImpossibilitySpec, InternalReplaceSpec,
    InternalSideSpec, OpenRepairEdgeRole, OpenRepairEdgeSpec, OpenRepairFaceSpec,
    OpenRepairLawSpec, OpenRepairScopeSpec, OpenRepairTaskSpec, StrictIsoWitnessSpec,
    SubdivisionWitnessSpec, validate_open_repair_task,
};
use crate::ir::presentation::CoordValue;
use crate::ir::provenance::Provenance;
use crate::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use crate::ir::validate::ValidationError;
use archsig_input::input::CheckedInputs;
use archsig_input::law::shigure::ast_ch11::{
    OpenRepairEdgeRole as AstEdgeRole, ShigureInternalSideSpec, ShigureOpenRepairEdge,
    ShigureOpenRepairFace, ShigureOpenRepairLawDecl, ShigureOpenRepairTask,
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

fn lower_role(r: AstEdgeRole) -> OpenRepairEdgeRole {
    match r {
        AstEdgeRole::Fixed => OpenRepairEdgeRole::Fixed,
        AstEdgeRole::AlwaysAllowed => OpenRepairEdgeRole::AlwaysAllowed,
        AstEdgeRole::Candidate => OpenRepairEdgeRole::Candidate,
    }
}

fn lower_edges(
    edges: &[ShigureOpenRepairEdge],
    ctx: &mut LowerObsCtx<'_>,
    context: &str,
) -> Result<Vec<OpenRepairEdgeSpec>, ValidationError> {
    let mut out = Vec::with_capacity(edges.len());
    for e in edges {
        let transport = match &e.transport {
            Some(rows) => {
                let mut mat = Vec::with_capacity(rows.len());
                for (r_idx, row) in rows.iter().enumerate() {
                    let mut out_row = Vec::with_capacity(row.len());
                    for (c_idx, val) in row.iter().enumerate() {
                        out_row.push(resolve_scalar(
                            val,
                            None,
                            ctx,
                            &format!("{context}.edge `{}`.transport[{r_idx}][{c_idx}]", e.name),
                        )?);
                    }
                    mat.push(out_row);
                }
                Some(mat)
            }
            None => None,
        };
        out.push(OpenRepairEdgeSpec {
            name: e.name.clone(),
            src: e.src.clone(),
            dst: e.dst.clone(),
            role: lower_role(e.role),
            allowed_local: e.allowed_local,
            allowed_ambient: e.allowed_ambient,
            transport,
        });
    }
    Ok(out)
}

fn lower_faces(
    faces: &[ShigureOpenRepairFace],
    ctx: &mut LowerObsCtx<'_>,
    context: &str,
) -> Result<Vec<OpenRepairFaceSpec>, ValidationError> {
    let mut out = Vec::with_capacity(faces.len());
    for f in faces {
        let mut defect = Vec::with_capacity(f.defect.len());
        for (idx, val) in f.defect.iter().enumerate() {
            defect.push(resolve_scalar(
                val,
                None,
                ctx,
                &format!("{context}.face `{}`.defect[{idx}]", f.name),
            )?);
        }
        out.push(OpenRepairFaceSpec {
            name: f.name.clone(),
            lhs_path: f.lhs_path.clone(),
            rhs_path: f.rhs_path.clone(),
            fixed: f.fixed,
            defect,
        });
    }
    Ok(out)
}

struct PolyLowerCtx<'a> {
    coeff_domain: &'a CoeffDomain,
    param_vars: &'a BTreeSet<String>,
    coord_subs: &'a BTreeMap<String, PolyExpr>,
}

fn lower_laws(
    laws: &[ShigureOpenRepairLawDecl],
    pctx: &PolyLowerCtx<'_>,
    var_set: &BTreeSet<String>,
    context: &str,
) -> Result<Vec<OpenRepairLawSpec>, ValidationError> {
    let empty_vars = BTreeSet::new();
    let empty_subs = BTreeMap::new();
    let mut out = Vec::with_capacity(laws.len());
    for l in laws {
        let raw = lower_poly_expr(
            &l.poly,
            pctx.coeff_domain,
            var_set,
            &empty_vars,
            pctx.param_vars,
            None,
            &format!("{context}.law `{}`", l.name),
        )?;
        let poly = substitute_poly_expr_iter(&raw, pctx.coord_subs, &empty_subs, pctx.coord_subs);
        out.push(OpenRepairLawSpec {
            name: l.name.clone(),
            poly,
        });
    }
    Ok(out)
}

fn lower_side(
    side: &ShigureInternalSideSpec,
    shared_and_ext: &BTreeSet<String>,
    pctx: &PolyLowerCtx<'_>,
    context: &str,
) -> Result<InternalSideSpec, ValidationError> {
    let mut var_set = shared_and_ext.clone();
    var_set.extend(side.internal_vars.iter().cloned());
    let laws = lower_laws(&side.laws, pctx, &var_set, context)?;
    Ok(InternalSideSpec {
        internal_vars: side.internal_vars.clone(),
        internal_candidates: side.internal_candidates.clone(),
        laws,
    })
}

fn lower_iso_map(
    map: &BTreeMap<String, archsig_input::law::shigure::ShigurePolyExpr>,
    pctx: &PolyLowerCtx<'_>,
    src_vars: &BTreeSet<String>,
    context: &str,
) -> Result<BTreeMap<String, PolyExpr>, ValidationError> {
    let empty_vars = BTreeSet::new();
    let empty_subs = BTreeMap::new();
    let mut out = BTreeMap::new();
    for (k, expr) in map {
        let raw = lower_poly_expr(
            expr,
            pctx.coeff_domain,
            src_vars,
            &empty_vars,
            pctx.param_vars,
            None,
            &format!("{context}.`{k}`"),
        )?;
        let sub = substitute_poly_expr_iter(&raw, pctx.coord_subs, &empty_subs, pctx.coord_subs);
        out.insert(k.clone(), sub);
    }
    Ok(out)
}

pub(crate) fn convert_open_repair_task(
    inputs: &CheckedInputs,
    task_name: Option<&str>,
    snapshot_id: Option<&str>,
    bindings: &super::ShigureBindings,
) -> Result<CheckedOpenRepairTask, ValidationError> {
    let shig = inputs.law().shigure();
    let (_, decl): (&str, &ShigureOpenRepairTask) =
        select_named_decl(&shig.open_repair_tasks, task_name, "shigure open_repair")?;

    let coeff_domain = lower_coeff_domain(&decl.coeff_domain);
    let context = format!("shigure_open_repair `{}`", decl.name);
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

    let closed_impossibility = if let Some(ci) = &decl.closed_impossibility {
        let edges = lower_edges(
            &ci.edges,
            &mut ctx,
            &format!("{context}.closed_impossibility"),
        )?;
        let faces = lower_faces(
            &ci.faces,
            &mut ctx,
            &format!("{context}.closed_impossibility"),
        )?;
        let ambient_extension = if let Some(ext) = &ci.ambient_extension {
            let extra_edges = lower_edges(
                &ext.extra_edges,
                &mut ctx,
                &format!("{context}.ambient_extension"),
            )?;
            let extra_faces = lower_faces(
                &ext.extra_faces,
                &mut ctx,
                &format!("{context}.ambient_extension"),
            )?;
            Some(AmbientExtensionSpec {
                extra_vertices: ext.extra_vertices.clone(),
                extra_fixed_vertices: ext.extra_fixed_vertices.clone(),
                extra_edges,
                extra_faces,
            })
        } else {
            None
        };
        Some(ClosedImpossibilitySpec {
            kernel_dim: ci.kernel_dim,
            vertices: ci.vertices.clone(),
            fixed_vertices: ci.fixed_vertices.clone(),
            permission_inclusion: ci.permission_inclusion,
            edges,
            faces,
            ambient_extension,
        })
    } else {
        None
    };

    let internal_replace = if let Some(ir) = &decl.internal_replace {
        let pctx = PolyLowerCtx {
            coeff_domain: &coeff_domain,
            param_vars: &param_vars,
            coord_subs: &coord_subs,
        };
        let mut shared_and_ext: BTreeSet<String> = ir.shared_vars.iter().cloned().collect();
        shared_and_ext.extend(ir.external_vars.iter().cloned());
        let before_side = lower_side(
            &ir.before_side,
            &shared_and_ext,
            &pctx,
            &format!("{context}.internal_replace.before"),
        )?;
        let after_side = lower_side(
            &ir.after_side,
            &shared_and_ext,
            &pctx,
            &format!("{context}.internal_replace.after"),
        )?;
        let scopes = ir
            .scopes
            .iter()
            .map(|sc| OpenRepairScopeSpec {
                name: sc.name.clone(),
                shared_allowed: sc.shared_allowed.clone(),
                before_allowed: sc.before_allowed.clone(),
                after_allowed: sc.after_allowed.clone(),
            })
            .collect();
        let subdivision = if let Some(sub) = &ir.subdivision {
            let tf = resolve_scalar(
                &sub.transport_factor,
                None,
                &mut ctx,
                &format!("{context}.subdivision.transport_factor"),
            )?;
            Some(SubdivisionWitnessSpec {
                replaced_edge: sub.replaced_edge.clone(),
                split_edges: sub.split_edges.clone(),
                transport_factor: tf,
                new_vertex_fixed: sub.new_vertex_fixed,
            })
        } else {
            None
        };
        let strict_iso = if let Some(iso) = &ir.strict_iso {
            let mut before_and_shared: BTreeSet<String> = ir.shared_vars.iter().cloned().collect();
            before_and_shared.extend(ir.before_side.internal_vars.iter().cloned());
            let mut after_and_shared: BTreeSet<String> = ir.shared_vars.iter().cloned().collect();
            after_and_shared.extend(ir.after_side.internal_vars.iter().cloned());
            let forward = lower_iso_map(
                &iso.forward,
                &pctx,
                &before_and_shared,
                &format!("{context}.strict_iso.forward"),
            )?;
            let backward = lower_iso_map(
                &iso.backward,
                &pctx,
                &after_and_shared,
                &format!("{context}.strict_iso.backward"),
            )?;
            Some(StrictIsoWitnessSpec { forward, backward })
        } else {
            None
        };
        Some(InternalReplaceSpec {
            shared_vars: ir.shared_vars.clone(),
            shared_candidates: ir.shared_candidates.clone(),
            external_vars: ir.external_vars.clone(),
            nonlinear_out_of_scope: ir.nonlinear_out_of_scope,
            before_side,
            after_side,
            scopes,
            subdivision,
            strict_iso,
        })
    } else {
        None
    };

    validate_open_repair_task(OpenRepairTaskSpec {
        name: decl.name.clone(),
        coeff_domain,
        provenance: Provenance::new(origin_refs.into_iter().collect(), vec![]),
        closed_impossibility,
        internal_replace,
        unobserved_slots,
    })
}
