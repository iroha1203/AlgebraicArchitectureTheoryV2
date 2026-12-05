//! `shigure migration_plan` 宣言（AAT 付録 E §E.1–E.5）の構文解析。

use super::ast_app_e::*;
use super::ast_ext::ShigureScalarLit;
use super::parser::PResult;
use super::*;
use crate::law::ast::{Ident, Span};
use crate::law::parser::Parser;
use archsig_common::issue::{Code, Issue};
use archsig_common::json::InputError;
use num_bigint::BigInt;

impl<E: InputError> Parser<E> {
    pub(super) fn parse_shigure_migration_plan(
        &mut self,
        start: usize,
    ) -> PResult<RawMigrationPlanTask, E> {
        let context = "`shigure migration_plan`";
        self.expect_kw("migration_plan")?;
        let name = self.ident()?;
        self.reject_forbidden_ident(&name, context)?;
        self.expect_sym("{")?;

        let mut domain: Option<RawCoeffDomain> = None;
        let mut origins = Vec::new();
        let mut observed_coords = Vec::new();
        let mut unbounded_paths = false;
        let mut infinite_candidates = false;
        let mut named_bridges: Option<RawNamedBridgesSpec> = None;
        let mut state_graph: Option<RawStateGraphSpec> = None;
        let mut tree_groupoid: Option<RawTreeGroupoidSpec> = None;

        while !self.is_sym("}") {
            self.checkpoint_here()?;
            if self.eat_kw("domain") {
                if domain.is_some() {
                    return self.err("duplicate `domain` clause in `shigure migration_plan`");
                }
                domain = Some(self.parse_shigure_coeff_domain()?);
                self.expect_sym(";")?;
            } else if self.eat_kw("origin") {
                origins.push(self.parse_shigure_origin(context)?);
            } else if self.eat_kw("coord") {
                let c_start = self.prev_span().0;
                let id = self.ident()?;
                self.reject_forbidden_ident(&id, context)?;
                let value = self.parse_p4_coord_value()?;
                self.expect_sym(";")?;
                observed_coords.push(RawMigrationCoordSpec {
                    id,
                    value,
                    span: (c_start, self.prev_end()),
                });
            } else if self.eat_kw("unbounded_paths") {
                if unbounded_paths {
                    return self.err("duplicate `unbounded_paths` flag in `migration_plan`");
                }
                unbounded_paths = true;
                self.expect_sym(";")?;
            } else if self.eat_kw("infinite_candidates") {
                if infinite_candidates {
                    return self.err("duplicate `infinite_candidates` flag in `migration_plan`");
                }
                infinite_candidates = true;
                self.expect_sym(";")?;
            } else if self.eat_kw("named_bridges") {
                if named_bridges.is_some() {
                    return self.err("duplicate `named_bridges` block in `migration_plan`");
                }
                named_bridges = Some(self.parse_app_e_named_bridges(self.prev_span().0)?);
            } else if self.eat_kw("state_graph") {
                if state_graph.is_some() {
                    return self.err("duplicate `state_graph` block in `migration_plan`");
                }
                state_graph = Some(self.parse_app_e_state_graph(self.prev_span().0)?);
            } else if self.eat_kw("tree_groupoid") {
                if tree_groupoid.is_some() {
                    return self.err("duplicate `tree_groupoid` block in `migration_plan`");
                }
                tree_groupoid = Some(self.parse_app_e_tree_groupoid(self.prev_span().0)?);
            } else {
                self.reject_conclusion_or_unknown(context)?;
            }
        }
        self.expect_sym("}")?;
        let span = (start, self.prev_end());
        if origins.is_empty() {
            return self.p4_syntax_err(
                span,
                "`shigure migration_plan` requires at least one `origin` clause",
            );
        }
        if !unbounded_paths
            && !infinite_candidates
            && named_bridges.is_none()
            && state_graph.is_none()
            && tree_groupoid.is_none()
        {
            return self.p4_syntax_err(
                span,
                "`shigure migration_plan` requires at least one block (`named_bridges`, `state_graph`, `tree_groupoid`) or scope flag",
            );
        }
        Ok(RawMigrationPlanTask {
            name,
            domain,
            origins,
            observed_coords,
            unbounded_paths,
            infinite_candidates,
            named_bridges,
            state_graph,
            tree_groupoid,
            span,
        })
    }

    fn parse_app_e_signed_int(&mut self, context: &str) -> PResult<(BigInt, Span), E> {
        let start = self.here().0;
        let neg = self.eat_sym("-");
        let raw = self.expect_int_token()?;
        let span = (start, self.prev_end());
        let mut val = raw.parse::<BigInt>().map_err(|_| {
            Box::new(Issue::law(
                Code::Syntax,
                span,
                format!("invalid integer literal in {context}"),
            ))
        })?;
        if neg {
            val = -val;
        }
        Ok((val, span))
    }

    fn parse_app_e_named_bridges(&mut self, start: usize) -> PResult<RawNamedBridgesSpec, E> {
        let context = "`shigure migration_plan` named_bridges";
        self.expect_sym("{")?;
        let mut vertices: Option<Vec<Ident>> = None;
        let mut edges = Vec::new();
        let mut max_width: Option<(BigInt, Span)> = None;
        let mut bridge_budget: Option<(BigInt, Span)> = None;
        let mut fixed_stages: Option<Vec<Vec<Ident>>> = None;

        while !self.is_sym("}") {
            self.checkpoint_here()?;
            if self.eat_kw("vertices") {
                if vertices.is_some() {
                    return self.err("duplicate `vertices` in `named_bridges`");
                }
                vertices = Some(self.parse_p4_ident_list(context)?);
                self.expect_sym(";")?;
            } else if self.eat_kw("edge") {
                let e_start = self.prev_span().0;
                let id = self.ident()?;
                self.reject_forbidden_ident(&id, context)?;
                self.expect_kw("between")?;
                let u = self.ident()?;
                self.reject_forbidden_ident(&u, context)?;
                self.expect_sym(",")?;
                let v = self.ident()?;
                self.reject_forbidden_ident(&v, context)?;
                self.expect_sym(";")?;
                edges.push(RawNamedBridgeEdge {
                    id,
                    u,
                    v,
                    span: (e_start, self.prev_end()),
                });
            } else if self.eat_kw("max_width") {
                if max_width.is_some() {
                    return self.err("duplicate `max_width` in `named_bridges`");
                }
                let val = self.parse_app_e_signed_int(context)?;
                self.expect_sym(";")?;
                max_width = Some(val);
            } else if self.eat_kw("bridge_budget") {
                if bridge_budget.is_some() {
                    return self.err("duplicate `bridge_budget` in `named_bridges`");
                }
                let val = self.parse_app_e_signed_int(context)?;
                self.expect_sym(";")?;
                bridge_budget = Some(val);
            } else if self.eat_kw("fixed_stages") {
                if fixed_stages.is_some() {
                    return self.err("duplicate `fixed_stages` in `named_bridges`");
                }
                self.expect_sym("[")?;
                let mut stages = Vec::new();
                if !self.is_sym("]") {
                    loop {
                        self.checkpoint_here()?;
                        stages.push(self.parse_p4_ident_list(context)?);
                        if !self.eat_sym(",") {
                            break;
                        }
                    }
                }
                self.expect_sym("]")?;
                self.expect_sym(";")?;
                fixed_stages = Some(stages);
            } else {
                self.reject_conclusion_or_unknown(context)?;
            }
        }
        self.expect_sym("}")?;
        let span = (start, self.prev_end());
        let Some(vertices) = vertices else {
            return self.p4_syntax_err(span, "`named_bridges` requires `vertices [...]`");
        };
        Ok(RawNamedBridgesSpec {
            vertices,
            edges,
            max_width,
            bridge_budget,
            fixed_stages,
            span,
        })
    }

    fn parse_app_e_state_graph(&mut self, start: usize) -> PResult<RawStateGraphSpec, E> {
        let context = "`shigure migration_plan` state_graph";
        self.expect_sym("{")?;
        let mut states = Vec::new();
        let mut edges = Vec::new();
        let mut start_state: Option<Ident> = None;
        let mut goal_state: Option<Ident> = None;
        let mut max_width: Option<(BigInt, Span)> = None;

        while !self.is_sym("}") {
            self.checkpoint_here()?;
            if self.eat_kw("state") {
                let s_start = self.prev_span().0;
                let id = self.ident()?;
                self.reject_forbidden_ident(&id, context)?;
                self.expect_kw("resource")?;
                let (resource, _) = self.parse_app_e_signed_int(context)?;
                self.expect_sym(";")?;
                states.push(RawStateGraphState {
                    id,
                    resource,
                    span: (s_start, self.prev_end()),
                });
            } else if self.eat_kw("edge") {
                let e_start = self.prev_span().0;
                let id = self.ident()?;
                self.reject_forbidden_ident(&id, context)?;
                self.expect_kw("from")?;
                let from = self.ident()?;
                self.reject_forbidden_ident(&from, context)?;
                self.expect_kw("to")?;
                let to = self.ident()?;
                self.reject_forbidden_ident(&to, context)?;
                self.expect_kw("cost")?;
                let cost = self.parse_shigure_scalar_lit()?;
                self.expect_kw("width")?;
                let (width, _) = self.parse_app_e_signed_int(context)?;
                self.expect_sym(";")?;
                edges.push(RawStateGraphEdge {
                    id,
                    from,
                    to,
                    cost,
                    width,
                    span: (e_start, self.prev_end()),
                });
            } else if self.eat_kw("start") {
                if start_state.is_some() {
                    return self.err("duplicate `start` in `state_graph`");
                }
                let id = self.ident()?;
                self.reject_forbidden_ident(&id, context)?;
                self.expect_sym(";")?;
                start_state = Some(id);
            } else if self.eat_kw("goal") {
                if goal_state.is_some() {
                    return self.err("duplicate `goal` in `state_graph`");
                }
                let id = self.ident()?;
                self.reject_forbidden_ident(&id, context)?;
                self.expect_sym(";")?;
                goal_state = Some(id);
            } else if self.eat_kw("max_width") {
                if max_width.is_some() {
                    return self.err("duplicate `max_width` in `state_graph`");
                }
                let val = self.parse_app_e_signed_int(context)?;
                self.expect_sym(";")?;
                max_width = Some(val);
            } else {
                self.reject_conclusion_or_unknown(context)?;
            }
        }
        self.expect_sym("}")?;
        let span = (start, self.prev_end());
        let Some(start) = start_state else {
            return self.p4_syntax_err(span, "`state_graph` requires `start`");
        };
        let Some(goal) = goal_state else {
            return self.p4_syntax_err(span, "`state_graph` requires `goal`");
        };
        let Some(max_width) = max_width else {
            return self.p4_syntax_err(span, "`state_graph` requires `max_width`");
        };
        Ok(RawStateGraphSpec {
            states,
            edges,
            start,
            goal,
            max_width,
            span,
        })
    }

    fn parse_app_e_tree_groupoid(&mut self, start: usize) -> PResult<RawTreeGroupoidSpec, E> {
        let context = "`shigure migration_plan` tree_groupoid";
        self.expect_sym("{")?;
        let mut steps: Option<(BigInt, Span)> = None;
        let mut vars = Vec::new();
        let mut relations = Vec::new();
        let mut cost_fns = Vec::new();
        let mut bags = Vec::new();
        let mut tree_edges = Vec::new();
        let mut groupoid: Option<RawGroupoidSpec> = None;

        while !self.is_sym("}") {
            self.checkpoint_here()?;
            if self.eat_kw("steps") {
                if steps.is_some() {
                    return self.err("duplicate `steps` in `tree_groupoid`");
                }
                let val = self.parse_app_e_signed_int(context)?;
                self.expect_sym(";")?;
                steps = Some(val);
            } else if self.eat_kw("var") {
                let v_start = self.prev_span().0;
                let id = self.ident()?;
                self.reject_forbidden_ident(&id, context)?;
                self.expect_kw("domain")?;
                let domain = self.parse_p5_symbol_list(context)?;
                self.expect_sym(";")?;
                vars.push(RawTreeVarDecl {
                    id,
                    domain,
                    span: (v_start, self.prev_end()),
                });
            } else if self.eat_kw("relation") {
                let r_start = self.prev_span().0;
                let id = self.ident()?;
                self.reject_forbidden_ident(&id, context)?;
                self.expect_kw("on")?;
                let r_vars = self.parse_p4_ident_list(context)?;
                self.expect_kw("tuples")?;
                self.expect_sym("[")?;
                let mut tuples = Vec::new();
                if !self.is_sym("]") {
                    loop {
                        self.checkpoint_here()?;
                        tuples.push(self.parse_p5_symbol_list(context)?);
                        if !self.eat_sym(",") {
                            break;
                        }
                    }
                }
                self.expect_sym("]")?;
                self.expect_sym(";")?;
                relations.push(RawTreeRelationDecl {
                    id,
                    vars: r_vars,
                    tuples,
                    span: (r_start, self.prev_end()),
                });
            } else if self.eat_kw("cost_fn") {
                cost_fns.push(self.parse_app_e_cost_fn(self.prev_span().0, context)?);
            } else if self.eat_kw("bag") {
                let b_start = self.prev_span().0;
                let id = self.ident()?;
                self.reject_forbidden_ident(&id, context)?;
                self.expect_kw("vars")?;
                let b_vars = self.parse_p4_ident_list(context)?;
                self.expect_sym(";")?;
                bags.push(RawTreeBagDecl {
                    id,
                    vars: b_vars,
                    span: (b_start, self.prev_end()),
                });
            } else if self.eat_kw("tree_edge") {
                let e_start = self.prev_span().0;
                let a = self.ident()?;
                self.reject_forbidden_ident(&a, context)?;
                self.expect_sym("-")?;
                self.expect_sym("-")?;
                let b = self.ident()?;
                self.reject_forbidden_ident(&b, context)?;
                self.expect_sym(";")?;
                tree_edges.push(RawTreeEdgeDecl {
                    a,
                    b,
                    span: (e_start, self.prev_end()),
                });
            } else if self.eat_kw("groupoid") {
                if groupoid.is_some() {
                    return self.err("duplicate `groupoid` block in `tree_groupoid`");
                }
                groupoid = Some(self.parse_app_e_groupoid(self.prev_span().0)?);
            } else {
                self.reject_conclusion_or_unknown(context)?;
            }
        }
        self.expect_sym("}")?;
        let span = (start, self.prev_end());
        let Some(steps) = steps else {
            return self.p4_syntax_err(span, "`tree_groupoid` requires `steps`");
        };
        Ok(RawTreeGroupoidSpec {
            steps,
            vars,
            relations,
            cost_fns,
            bags,
            tree_edges,
            groupoid,
            span,
        })
    }

    fn parse_app_e_cost_fn(
        &mut self,
        start: usize,
        context: &str,
    ) -> PResult<RawTreeCostFnDecl, E> {
        let id = self.ident()?;
        self.reject_forbidden_ident(&id, context)?;
        self.expect_kw("on")?;
        let cf_vars = self.parse_p4_ident_list(context)?;
        let mut default_cost: Option<(ShigureScalarLit, Span)> = None;
        if self.eat_kw("default") {
            let d_start = self.prev_span().0;
            let lit = self.parse_shigure_scalar_lit()?;
            default_cost = Some((lit, (d_start, self.prev_end())));
            let _ = self.eat_sym(";");
        }
        let mut entries = Vec::new();
        if self.is_sym("{") || default_cost.is_none() {
            self.expect_sym("{")?;
            while !self.is_sym("}") {
                self.checkpoint_here()?;
                if self.eat_kw("default") {
                    if default_cost.is_some() {
                        return self.err("duplicate `default` in `cost_fn`");
                    }
                    let d_start = self.prev_span().0;
                    let lit = self.parse_shigure_scalar_lit()?;
                    self.expect_sym(";")?;
                    default_cost = Some((lit, (d_start, self.prev_end())));
                } else if self.eat_kw("entry") {
                    let e_start = self.prev_span().0;
                    let tuple = self.parse_p5_symbol_list(context)?;
                    self.expect_kw("cost")?;
                    let cost = self.parse_shigure_scalar_lit()?;
                    self.expect_sym(";")?;
                    entries.push(RawTreeCostEntry {
                        tuple,
                        cost,
                        span: (e_start, self.prev_end()),
                    });
                } else {
                    self.reject_conclusion_or_unknown(context)?;
                }
            }
            self.expect_sym("}")?;
        }
        Ok(RawTreeCostFnDecl {
            id,
            vars: cf_vars,
            default_cost,
            entries,
            span: (start, self.prev_end()),
        })
    }

    fn parse_app_e_groupoid(&mut self, start: usize) -> PResult<RawGroupoidSpec, E> {
        let context = "`shigure migration_plan` tree_groupoid.groupoid";
        self.expect_sym("{")?;
        let mut state_isos = Vec::new();
        let mut state_identities = Vec::new();
        let mut state_compositions = Vec::new();
        let mut state_var: Option<Ident> = None;
        let mut alpha_var: Option<Ident> = None;
        let mut beta_var: Option<Ident> = None;
        let mut step_vars: Option<Vec<Ident>> = None;
        let mut conn_vars: Option<Vec<Ident>> = None;
        let mut fixed_vars: Option<Vec<Ident>> = None;
        let mut step_mors = Vec::new();
        let mut step_identities = Vec::new();
        let mut step_compositions = Vec::new();

        while !self.is_sym("}") {
            self.checkpoint_here()?;
            if self.eat_kw("state_iso") {
                let i_start = self.prev_span().0;
                let id = self.ident()?;
                self.reject_forbidden_ident(&id, context)?;
                self.expect_kw("from")?;
                let from = self.parse_p5_symbol(context)?;
                self.expect_kw("to")?;
                let to = self.parse_p5_symbol(context)?;
                self.expect_sym(";")?;
                state_isos.push(RawGroupoidStateIso {
                    id,
                    from,
                    to,
                    span: (i_start, self.prev_end()),
                });
            } else if self.eat_kw("state_identity") {
                let s_start = self.prev_span().0;
                let obj = self.parse_p5_symbol(context)?;
                self.expect_sym("=")?;
                let iso = self.ident()?;
                self.reject_forbidden_ident(&iso, context)?;
                self.expect_sym(";")?;
                state_identities.push((obj, iso, (s_start, self.prev_end())));
            } else if self.eat_kw("state_compose") {
                let c_start = self.prev_span().0;
                let g = self.ident()?;
                self.reject_forbidden_ident(&g, context)?;
                self.expect_sym("*")?;
                let f = self.ident()?;
                self.reject_forbidden_ident(&f, context)?;
                self.expect_sym("=")?;
                let h = self.ident()?;
                self.reject_forbidden_ident(&h, context)?;
                self.expect_sym(";")?;
                state_compositions.push((g, f, h, (c_start, self.prev_end())));
            } else if self.eat_kw("state_var") {
                if state_var.is_some() {
                    return self.err("duplicate `state_var` in `groupoid`");
                }
                let id = self.ident()?;
                self.reject_forbidden_ident(&id, context)?;
                self.expect_sym(";")?;
                state_var = Some(id);
            } else if self.eat_kw("alpha_var") {
                if alpha_var.is_some() {
                    return self.err("duplicate `alpha_var` in `groupoid`");
                }
                let id = self.ident()?;
                self.reject_forbidden_ident(&id, context)?;
                self.expect_sym(";")?;
                alpha_var = Some(id);
            } else if self.eat_kw("beta_var") {
                if beta_var.is_some() {
                    return self.err("duplicate `beta_var` in `groupoid`");
                }
                let id = self.ident()?;
                self.reject_forbidden_ident(&id, context)?;
                self.expect_sym(";")?;
                beta_var = Some(id);
            } else if self.eat_kw("step_vars") {
                if step_vars.is_some() {
                    return self.err("duplicate `step_vars` in `groupoid`");
                }
                step_vars = Some(self.parse_p4_ident_list(context)?);
                self.expect_sym(";")?;
            } else if self.eat_kw("conn_vars") {
                if conn_vars.is_some() {
                    return self.err("duplicate `conn_vars` in `groupoid`");
                }
                conn_vars = Some(self.parse_p4_ident_list(context)?);
                self.expect_sym(";")?;
            } else if self.eat_kw("fixed_vars") {
                if fixed_vars.is_some() {
                    return self.err("duplicate `fixed_vars` in `groupoid`");
                }
                fixed_vars = Some(self.parse_p4_ident_list(context)?);
                self.expect_sym(";")?;
            } else if self.eat_kw("step_mor") {
                let m_start = self.prev_span().0;
                let id = self.ident()?;
                self.reject_forbidden_ident(&id, context)?;
                self.expect_kw("from")?;
                let from = self.parse_p5_symbol(context)?;
                self.expect_kw("to")?;
                let to = self.parse_p5_symbol(context)?;
                self.expect_kw("src_iso")?;
                let src_iso = self.ident()?;
                self.reject_forbidden_ident(&src_iso, context)?;
                self.expect_kw("dst_iso")?;
                let dst_iso = self.ident()?;
                self.reject_forbidden_ident(&dst_iso, context)?;
                self.expect_sym(";")?;
                step_mors.push(RawGroupoidStepMor {
                    id,
                    from,
                    to,
                    src_iso,
                    dst_iso,
                    span: (m_start, self.prev_end()),
                });
            } else if self.eat_kw("step_identity") {
                let s_start = self.prev_span().0;
                let obj = self.parse_p5_symbol(context)?;
                self.expect_sym("=")?;
                let mor = self.ident()?;
                self.reject_forbidden_ident(&mor, context)?;
                self.expect_sym(";")?;
                step_identities.push((obj, mor, (s_start, self.prev_end())));
            } else if self.eat_kw("step_compose") {
                let c_start = self.prev_span().0;
                let g = self.ident()?;
                self.reject_forbidden_ident(&g, context)?;
                self.expect_sym("*")?;
                let f = self.ident()?;
                self.reject_forbidden_ident(&f, context)?;
                self.expect_sym("=")?;
                let h = self.ident()?;
                self.reject_forbidden_ident(&h, context)?;
                self.expect_sym(";")?;
                step_compositions.push((g, f, h, (c_start, self.prev_end())));
            } else {
                self.reject_conclusion_or_unknown(context)?;
            }
        }
        self.expect_sym("}")?;
        Ok(RawGroupoidSpec {
            state_isos,
            state_identities,
            state_compositions,
            state_var,
            alpha_var,
            beta_var,
            step_vars: step_vars.unwrap_or_default(),
            conn_vars: conn_vars.unwrap_or_default(),
            fixed_vars: fixed_vars.unwrap_or_default(),
            step_mors,
            step_identities,
            step_compositions,
            span: (start, self.prev_end()),
        })
    }
}
