//! `shigure migration_plan` 検査済みモデルの `ControlledEq` 実装（#6836）。

use super::BundleError;
use super::comparison::{Comparison, ControlledEq};
use crate::law::shigure::ast_app_e::{
    ShigureGroupoidSpec, ShigureGroupoidStateIso, ShigureGroupoidStepMor,
    ShigureMigrationCoordSpec, ShigureMigrationPlanTask, ShigureNamedBridgeEdge,
    ShigureNamedBridgesSpec, ShigureStateGraphEdge, ShigureStateGraphSpec, ShigureStateGraphState,
    ShigureTreeBagDecl, ShigureTreeCostEntry, ShigureTreeCostFnDecl, ShigureTreeEdgeDecl,
    ShigureTreeGroupoidSpec, ShigureTreeRelationDecl, ShigureTreeVarDecl,
};

impl ControlledEq for ShigureMigrationCoordSpec {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.id, &other.id)?;
        c.eq(&self.value, &other.value)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureNamedBridgeEdge {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.id, &other.id)?;
        c.eq(&self.u, &other.u)?;
        c.eq(&self.v, &other.v)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureNamedBridgesSpec {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.vertices, &other.vertices)?;
        c.eq(&self.edges, &other.edges)?;
        c.eq(&self.max_width, &other.max_width)?;
        c.eq(&self.bridge_budget, &other.bridge_budget)?;
        c.eq(&self.fixed_stages, &other.fixed_stages)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureStateGraphState {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.id, &other.id)?;
        c.eq(&self.resource, &other.resource)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureStateGraphEdge {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.id, &other.id)?;
        c.eq(&self.from, &other.from)?;
        c.eq(&self.to, &other.to)?;
        c.eq(&self.cost, &other.cost)?;
        c.eq(&self.width, &other.width)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureStateGraphSpec {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.states, &other.states)?;
        c.eq(&self.edges, &other.edges)?;
        c.eq(&self.start, &other.start)?;
        c.eq(&self.goal, &other.goal)?;
        c.eq(&self.max_width, &other.max_width)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureTreeVarDecl {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.id, &other.id)?;
        c.eq(&self.domain, &other.domain)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureTreeRelationDecl {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.id, &other.id)?;
        c.eq(&self.vars, &other.vars)?;
        c.eq(&self.tuples, &other.tuples)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureTreeCostEntry {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.tuple, &other.tuple)?;
        c.eq(&self.cost, &other.cost)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureTreeCostFnDecl {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.id, &other.id)?;
        c.eq(&self.vars, &other.vars)?;
        c.eq(&self.default_cost, &other.default_cost)?;
        c.eq(&self.entries, &other.entries)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureTreeBagDecl {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.id, &other.id)?;
        c.eq(&self.vars, &other.vars)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureTreeEdgeDecl {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.a, &other.a)?;
        c.eq(&self.b, &other.b)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureGroupoidStateIso {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.id, &other.id)?;
        c.eq(&self.from, &other.from)?;
        c.eq(&self.to, &other.to)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureGroupoidStepMor {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.id, &other.id)?;
        c.eq(&self.from, &other.from)?;
        c.eq(&self.to, &other.to)?;
        c.eq(&self.src_iso, &other.src_iso)?;
        c.eq(&self.dst_iso, &other.dst_iso)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureGroupoidSpec {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.state_isos, &other.state_isos)?;
        c.eq(&self.state_identities, &other.state_identities)?;
        c.eq(&self.state_compositions, &other.state_compositions)?;
        c.eq(&self.state_var, &other.state_var)?;
        c.eq(&self.alpha_var, &other.alpha_var)?;
        c.eq(&self.beta_var, &other.beta_var)?;
        c.eq(&self.step_vars, &other.step_vars)?;
        c.eq(&self.conn_vars, &other.conn_vars)?;
        c.eq(&self.fixed_vars, &other.fixed_vars)?;
        c.eq(&self.step_mors, &other.step_mors)?;
        c.eq(&self.step_identities, &other.step_identities)?;
        c.eq(&self.step_compositions, &other.step_compositions)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureTreeGroupoidSpec {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.steps, &other.steps)?;
        c.eq(&self.vars, &other.vars)?;
        c.eq(&self.relations, &other.relations)?;
        c.eq(&self.cost_fns, &other.cost_fns)?;
        c.eq(&self.bags, &other.bags)?;
        c.eq(&self.tree_edges, &other.tree_edges)?;
        c.eq(&self.groupoid, &other.groupoid)?;
        c.eq(&self.span, &other.span)
    }
}

impl ControlledEq for ShigureMigrationPlanTask {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.name, &other.name)?;
        c.eq(&self.reading, &other.reading)?;
        c.eq(&self.coeff_domain, &other.coeff_domain)?;
        c.eq(&self.origins, &other.origins)?;
        c.eq(&self.observed_coords, &other.observed_coords)?;
        c.eq(&self.unbounded_paths, &other.unbounded_paths)?;
        c.eq(&self.infinite_candidates, &other.infinite_candidates)?;
        c.eq(&self.named_bridges, &other.named_bridges)?;
        c.eq(&self.state_graph, &other.state_graph)?;
        c.eq(&self.tree_groupoid, &other.tree_groupoid)?;
        c.eq(&self.span, &other.span)
    }
}
