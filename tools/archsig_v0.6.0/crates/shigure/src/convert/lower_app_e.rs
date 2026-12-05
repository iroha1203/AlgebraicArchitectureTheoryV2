//! `CheckedInputs` から `CheckedMigrationPlanTask` への lowering（AAT 付録 E #6836）。

use super::lower::lower_coeff_domain;
use super::lower_expr::conv_err;
use super::lower_morphism::{ensure_snapshot_exists, select_named_decl};
use super::lower_phase4_lift_artin::lower_p4_origins;
use crate::algebra::scalar::Rat;
use crate::ir::migration_plan::{
    CheckedMigrationPlanTask, GroupoidStateIsoSpec, GroupoidStepMorSpec, MigrationPlanTaskSpec,
    NamedBridgeEdgeSpec, NamedBridgesSpec, StateGraphEdgeSpec, StateGraphSpec, StateGraphStateSpec,
    TreeBagSpec, TreeCostEntrySpec, TreeCostFnSpec, TreeEdgeSpec, TreeGroupoidAlgoSpec,
    TreeGroupoidSpec, TreeRelationSpec, TreeVarSpec, validate_migration_plan_task,
};
use crate::ir::presentation::CoordValue;
use crate::ir::provenance::Provenance;
use crate::ir::validate::ValidationError;
use archsig_input::input::CheckedInputs;
use archsig_input::law::shigure::ShigureScalarLit;
use archsig_input::law::shigure::ast_app_e::{
    ShigureMigrationPlanTask, ShigureNamedBridgesSpec, ShigureStateGraphSpec,
    ShigureTreeGroupoidSpec,
};

fn lower_nonneg_rat_lit(lit: &ShigureScalarLit, context: &str) -> Result<Rat, ValidationError> {
    match lit {
        ShigureScalarLit::Int(n) => Ok(Rat::from_int(n.clone())),
        ShigureScalarLit::Rat { num, den } => {
            Rat::new(num.clone(), den.clone()).ok_or_else(|| ValidationError::InvalidRational {
                context: context.to_owned(),
            })
        }
        ShigureScalarLit::Fp { .. } => Err(conv_err(format!(
            "{context}: rational/integer cost cannot be Fp literal"
        ))),
    }
}

pub(crate) fn convert_migration_plan_task(
    inputs: &CheckedInputs,
    task_name: Option<&str>,
    snapshot_id: Option<&str>,
    bindings: &super::ShigureBindings,
) -> Result<CheckedMigrationPlanTask, ValidationError> {
    let shig = inputs.law().shigure();
    let (_, decl): (&str, &ShigureMigrationPlanTask) = select_named_decl(
        &shig.migration_plan_tasks,
        task_name,
        "shigure migration_plan",
    )?;

    let coeff_domain = lower_coeff_domain(&decl.coeff_domain);
    let context = format!("shigure_migration_plan `{}`", decl.name);
    ensure_snapshot_exists(inputs.archmap(), snapshot_id, &context)?;
    let (mut origin_refs, fallback_ref) =
        lower_p4_origins(&decl.origins, inputs.archmap(), &decl.name, &context)?;

    let mut missing_slots = Vec::new();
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
            missing_slots.push(label);
        }
    }

    let named_bridges = decl.named_bridges.as_ref().map(lower_named_bridges);
    let state_graph = decl
        .state_graph
        .as_ref()
        .map(lower_state_graph)
        .transpose()?;
    let tree_groupoid = decl
        .tree_groupoid
        .as_ref()
        .map(lower_tree_groupoid)
        .transpose()?;

    validate_migration_plan_task(MigrationPlanTaskSpec {
        name: decl.name.clone(),
        coeff_domain,
        named_bridges,
        state_graph,
        tree_groupoid,
        unbounded_paths: decl.unbounded_paths,
        infinite_candidates: decl.infinite_candidates,
        provenance: Provenance::new(origin_refs.into_iter().collect(), Vec::new()),
        undeclared_unobserved_slots: missing_slots,
    })
}

fn lower_named_bridges(s: &ShigureNamedBridgesSpec) -> NamedBridgesSpec {
    NamedBridgesSpec {
        vertices: s.vertices.clone(),
        edges: s
            .edges
            .iter()
            .map(|e| NamedBridgeEdgeSpec {
                id: e.id.clone(),
                u: e.u.clone(),
                v: e.v.clone(),
            })
            .collect(),
        max_width: s.max_width,
        bridge_budget: s.bridge_budget,
        fixed_stages: s.fixed_stages.clone(),
    }
}

fn lower_state_graph(s: &ShigureStateGraphSpec) -> Result<StateGraphSpec, ValidationError> {
    let mut edges = Vec::with_capacity(s.edges.len());
    for e in &s.edges {
        edges.push(StateGraphEdgeSpec {
            id: e.id.clone(),
            from: e.from.clone(),
            to: e.to.clone(),
            cost: lower_nonneg_rat_lit(&e.cost, &format!("state_graph edge `{}`", e.id))?,
            width: e.width,
        });
    }
    Ok(StateGraphSpec {
        states: s
            .states
            .iter()
            .map(|st| StateGraphStateSpec {
                id: st.id.clone(),
                resource: st.resource,
            })
            .collect(),
        edges,
        start: s.start.clone(),
        goal: s.goal.clone(),
        max_width: s.max_width,
    })
}

fn lower_tree_groupoid(s: &ShigureTreeGroupoidSpec) -> Result<TreeGroupoidSpec, ValidationError> {
    let mut cost_fns = Vec::with_capacity(s.cost_fns.len());
    for cf in &s.cost_fns {
        let default_cost = cf
            .default_cost
            .as_ref()
            .map(|lit| lower_nonneg_rat_lit(lit, &format!("cost_fn `{}` default", cf.id)))
            .transpose()?;
        let mut entries = Vec::with_capacity(cf.entries.len());
        for ent in &cf.entries {
            entries.push(TreeCostEntrySpec {
                tuple: ent.tuple.clone(),
                cost: lower_nonneg_rat_lit(&ent.cost, &format!("cost_fn `{}`", cf.id))?,
            });
        }
        cost_fns.push(TreeCostFnSpec {
            id: cf.id.clone(),
            vars: cf.vars.clone(),
            default_cost,
            entries,
        });
    }

    let groupoid = s.groupoid.as_ref().map(|g| TreeGroupoidAlgoSpec {
        state_isos: g
            .state_isos
            .iter()
            .map(|iso| GroupoidStateIsoSpec {
                id: iso.id.clone(),
                from: iso.from.clone(),
                to: iso.to.clone(),
            })
            .collect(),
        state_identities: g.state_identities.clone(),
        state_compositions: g.state_compositions.clone(),
        state_var: g.state_var.clone(),
        alpha_var: g.alpha_var.clone(),
        beta_var: g.beta_var.clone(),
        step_vars: g.step_vars.clone(),
        conn_vars: g.conn_vars.clone(),
        fixed_vars: g.fixed_vars.clone(),
        step_mors: g
            .step_mors
            .iter()
            .map(|m| GroupoidStepMorSpec {
                id: m.id.clone(),
                from: m.from.clone(),
                to: m.to.clone(),
                src_iso: m.src_iso.clone(),
                dst_iso: m.dst_iso.clone(),
            })
            .collect(),
        step_identities: g.step_identities.clone(),
        step_compositions: g.step_compositions.clone(),
    });

    Ok(TreeGroupoidSpec {
        steps: s.steps,
        vars: s
            .vars
            .iter()
            .map(|v| TreeVarSpec {
                id: v.id.clone(),
                domain: v.domain.clone(),
            })
            .collect(),
        relations: s
            .relations
            .iter()
            .map(|r| TreeRelationSpec {
                id: r.id.clone(),
                vars: r.vars.clone(),
                tuples: r.tuples.clone(),
            })
            .collect(),
        cost_fns,
        bags: s
            .bags
            .iter()
            .map(|b| TreeBagSpec {
                id: b.id.clone(),
                vars: b.vars.clone(),
            })
            .collect(),
        tree_edges: s
            .tree_edges
            .iter()
            .map(|e| TreeEdgeSpec {
                a: e.a.clone(),
                b: e.b.clone(),
            })
            .collect(),
        groupoid,
    })
}
