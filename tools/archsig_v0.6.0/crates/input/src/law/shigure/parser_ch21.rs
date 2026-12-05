//! `shigure repair_obs` 宣言（AAT 第21章後半 §21.8–21.14）の構文解析。

use super::ast_ch21::*;
use super::ast_ext::ShigureScalarLit;
use super::ast_phase3::RawMemberCoordValue;
use super::parser::PResult;
use super::*;
use crate::law::ast::Span;
use crate::law::parser::Parser;
use archsig_common::issue::{Code, Issue};
use archsig_common::json::InputError;
use num_bigint::BigInt;

impl<E: InputError> Parser<E> {
    pub(super) fn parse_shigure_repair_obs(
        &mut self,
        start: usize,
    ) -> PResult<RawRepairObsTask, E> {
        let context = "`shigure repair_obs`";
        self.expect_kw("repair_obs")?;
        let name = self.ident()?;
        self.reject_forbidden_ident(&name, context)?;
        self.expect_sym("{")?;

        let mut domain: Option<RawCoeffDomain> = None;
        let mut origins = Vec::new();
        let mut adaptive: Option<RawAdaptiveSpec> = None;
        let mut conservation: Option<RawConservationSpec> = None;
        let mut integer_sufficiency: Option<RawIntegerSufficiencySpec> = None;
        let mut overwrite_pareto: Option<RawOverwriteParetoSpec> = None;

        while !self.is_sym("}") {
            self.checkpoint_here()?;
            if self.eat_kw("domain") {
                if domain.is_some() {
                    return self.err("duplicate `domain` clause in `shigure repair_obs`");
                }
                domain = Some(self.parse_shigure_coeff_domain()?);
                self.expect_sym(";")?;
            } else if self.eat_kw("origin") {
                origins.push(self.parse_shigure_origin(context)?);
            } else if self.eat_kw("adaptive") {
                if adaptive.is_some() {
                    return self.err("duplicate `adaptive` block in `shigure repair_obs`");
                }
                adaptive = Some(self.parse_ch21_adaptive(self.prev_span().0)?);
            } else if self.eat_kw("conservation") {
                if conservation.is_some() {
                    return self.err("duplicate `conservation` block in `shigure repair_obs`");
                }
                conservation = Some(self.parse_ch21_conservation(self.prev_span().0)?);
            } else if self.eat_kw("integer_sufficiency") {
                if integer_sufficiency.is_some() {
                    return self
                        .err("duplicate `integer_sufficiency` block in `shigure repair_obs`");
                }
                integer_sufficiency =
                    Some(self.parse_ch21_integer_sufficiency(self.prev_span().0)?);
            } else if self.eat_kw("overwrite_pareto") {
                if overwrite_pareto.is_some() {
                    return self.err("duplicate `overwrite_pareto` block in `shigure repair_obs`");
                }
                overwrite_pareto = Some(self.parse_ch21_overwrite_pareto(self.prev_span().0)?);
            } else {
                self.reject_conclusion_or_unknown(context)?;
            }
        }
        self.expect_sym("}")?;
        let span = (start, self.prev_end());
        let Some(domain) = domain else {
            return self.p4_syntax_err(span, "`shigure repair_obs` requires a `domain` clause");
        };
        if origins.is_empty() {
            return self.p4_syntax_err(
                span,
                "`shigure repair_obs` requires at least one `origin` clause",
            );
        }
        if adaptive.is_none()
            && conservation.is_none()
            && integer_sufficiency.is_none()
            && overwrite_pareto.is_none()
        {
            return self.p4_syntax_err(
                span,
                "`shigure repair_obs` requires at least one analysis block (`adaptive`, `conservation`, `integer_sufficiency`, or `overwrite_pareto`)",
            );
        }
        Ok(RawRepairObsTask {
            name,
            domain,
            origins,
            adaptive,
            conservation,
            integer_sufficiency,
            overwrite_pareto,
            span,
        })
    }

    fn parse_usize_bracket_list(&mut self, context: &str) -> PResult<Vec<usize>, E> {
        self.expect_sym("[")?;
        let mut items = Vec::new();
        if !self.is_sym("]") {
            loop {
                self.checkpoint_here()?;
                items.push(self.parse_usize_token(context)?);
                if !self.eat_sym(",") {
                    break;
                }
            }
        }
        self.expect_sym("]")?;
        Ok(items)
    }

    fn parse_ch21_int_lit(&mut self, context: &str) -> PResult<(BigInt, Span), E> {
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

    fn parse_ch21_adaptive(&mut self, start: usize) -> PResult<RawAdaptiveSpec, E> {
        let context = "`shigure repair_obs` adaptive";
        self.expect_sym("{")?;
        let mut from_obs: Option<crate::law::ast::QName> = None;
        let mut queries = Vec::new();
        let mut candidates = Vec::new();

        while !self.is_sym("}") {
            self.checkpoint_here()?;
            if self.eat_kw("from_observations") {
                if from_obs.is_some() {
                    return self.err("duplicate `from_observations` clause in `adaptive`");
                }
                from_obs = Some(self.qname()?);
                self.expect_sym(";")?;
            } else if self.eat_kw("query") {
                let q_start = self.prev_span().0;
                let id = self.ident()?;
                self.reject_forbidden_ident(&id, context)?;
                let cost = if self.eat_kw("cost") {
                    Some(self.parse_shigure_scalar_lit()?)
                } else {
                    None
                };
                self.expect_kw("origin")?;
                let origin = self.parse_shigure_origin(context)?;
                queries.push(RawAdaptiveQuery {
                    id,
                    cost,
                    origin,
                    span: (q_start, self.prev_end()),
                });
            } else if self.eat_kw("candidate") {
                let c_start = self.prev_span().0;
                let id = self.ident()?;
                self.reject_forbidden_ident(&id, context)?;
                self.expect_kw("output")?;
                let (output, _) = self.parse_p5_symbol(context)?;
                self.expect_sym("{")?;
                let mut responses = Vec::new();
                while !self.is_sym("}") {
                    self.checkpoint_here()?;
                    let r_start = self.here().0;
                    self.reject_peek_forbidden(context)?;
                    let qid = self.ident()?;
                    self.reject_forbidden_ident(&qid, context)?;
                    self.expect_sym("=")?;
                    let val = self.parse_p5_symbolic_value(context)?;
                    self.expect_sym(";")?;
                    responses.push((qid, val, (r_start, self.prev_end())));
                }
                self.expect_sym("}")?;
                candidates.push(RawAdaptiveCandidate {
                    id,
                    output,
                    responses,
                    span: (c_start, self.prev_end()),
                });
            } else {
                self.reject_conclusion_or_unknown(context)?;
            }
        }
        self.expect_sym("}")?;
        let span = (start, self.prev_end());
        if let Some(obs) = from_obs {
            if !queries.is_empty() || !candidates.is_empty() {
                return self.p4_syntax_err(
                    span,
                    "`adaptive` block cannot mix `from_observations` with `query`/`candidate`",
                );
            }
            return Ok(RawAdaptiveSpec::FromObservations {
                observations_task: obs,
                span,
            });
        }
        if queries.is_empty() {
            return self.p4_syntax_err(
                span,
                "`adaptive` block requires at least one `query` or `from_observations`",
            );
        }
        Ok(RawAdaptiveSpec::Direct {
            queries,
            candidates,
            span,
        })
    }

    fn parse_ch21_conservation(&mut self, start: usize) -> PResult<RawConservationSpec, E> {
        let context = "`shigure repair_obs` conservation";
        self.expect_sym("{")?;
        let mut finite_exponent: Option<(BigInt, Span)> = None;
        let mut dim0: Option<usize> = None;
        let mut dim1: Option<usize> = None;
        let mut dim2: Option<usize> = None;
        let mut d0: Option<Vec<Vec<ShigureScalarLit>>> = None;
        let mut d1: Option<Vec<Vec<ShigureScalarLit>>> = None;
        let mut always_allowed: Option<Vec<usize>> = None;
        let mut edges = Vec::new();
        let mut scopes = Vec::new();

        while !self.is_sym("}") {
            self.checkpoint_here()?;
            if self.eat_kw("finite_exponent") {
                if finite_exponent.is_some() {
                    return self.err("duplicate `finite_exponent` in `conservation`");
                }
                let val = self.parse_ch21_int_lit(context)?;
                self.expect_sym(";")?;
                finite_exponent = Some(val);
            } else if self.eat_kw("dim0") {
                if dim0.is_some() {
                    return self.err("duplicate `dim0` in `conservation`");
                }
                dim0 = Some(self.parse_usize_token(context)?);
                self.expect_sym(";")?;
            } else if self.eat_kw("dim1") {
                if dim1.is_some() {
                    return self.err("duplicate `dim1` in `conservation`");
                }
                dim1 = Some(self.parse_usize_token(context)?);
                self.expect_sym(";")?;
            } else if self.eat_kw("dim2") {
                if dim2.is_some() {
                    return self.err("duplicate `dim2` in `conservation`");
                }
                dim2 = Some(self.parse_usize_token(context)?);
                self.expect_sym(";")?;
            } else if self.eat_kw("d0") {
                if d0.is_some() {
                    return self.err("duplicate `d0` in `conservation`");
                }
                d0 = Some(self.parse_lit_matrix()?);
                self.expect_sym(";")?;
            } else if self.eat_kw("d1") {
                if d1.is_some() {
                    return self.err("duplicate `d1` in `conservation`");
                }
                d1 = Some(self.parse_lit_matrix()?);
                self.expect_sym(";")?;
            } else if self.eat_kw("always_allowed") {
                if always_allowed.is_some() {
                    return self.err("duplicate `always_allowed` in `conservation`");
                }
                always_allowed = Some(self.parse_usize_bracket_list(context)?);
                self.expect_sym(";")?;
            } else if self.eat_kw("edge") {
                let e_start = self.prev_span().0;
                let id = self.ident()?;
                self.reject_forbidden_ident(&id, context)?;
                self.expect_kw("coords")?;
                let coords = self.parse_usize_bracket_list(context)?;
                self.expect_sym(";")?;
                edges.push(RawConservationEdge {
                    id,
                    coords,
                    span: (e_start, self.prev_end()),
                });
            } else if self.eat_kw("scope") {
                let s_start = self.prev_span().0;
                let id = self.ident()?;
                self.reject_forbidden_ident(&id, context)?;
                let scope_edges = self.parse_p4_ident_list(context)?;
                self.expect_sym(";")?;
                scopes.push(RawConservationScope {
                    id,
                    edges: scope_edges,
                    span: (s_start, self.prev_end()),
                });
            } else {
                self.reject_conclusion_or_unknown(context)?;
            }
        }
        self.expect_sym("}")?;
        let span = (start, self.prev_end());
        let Some(dim0) = dim0 else {
            return self.p4_syntax_err(span, "`conservation` requires `dim0`");
        };
        let Some(dim1) = dim1 else {
            return self.p4_syntax_err(span, "`conservation` requires `dim1`");
        };
        let Some(dim2) = dim2 else {
            return self.p4_syntax_err(span, "`conservation` requires `dim2`");
        };
        if scopes.is_empty() {
            return self.p4_syntax_err(span, "`conservation` requires at least one `scope`");
        }
        Ok(RawConservationSpec {
            finite_exponent,
            dim0,
            dim1,
            dim2,
            d0: d0.unwrap_or_default(),
            d1: d1.unwrap_or_default(),
            always_allowed: always_allowed.unwrap_or_default(),
            edges,
            scopes,
            span,
        })
    }

    fn parse_ch21_integer_sufficiency(
        &mut self,
        start: usize,
    ) -> PResult<RawIntegerSufficiencySpec, E> {
        let context = "`shigure repair_obs` integer_sufficiency";
        self.expect_sym("{")?;
        let mut num_repair_vars: Option<usize> = None;
        let mut num_input_vars: Option<usize> = None;
        let mut d_matrix: Option<Vec<Vec<ShigureScalarLit>>> = None;
        let mut b_matrix: Option<Vec<Vec<ShigureScalarLit>>> = None;
        let mut b0: Option<Vec<RawMemberCoordValue>> = None;
        let mut v0: Option<Vec<RawMemberCoordValue>> = None;
        let mut lattice_generators: Option<Vec<Vec<ShigureScalarLit>>> = None;
        let mut empty_family = false;
        let mut queries = Vec::new();

        while !self.is_sym("}") {
            self.checkpoint_here()?;
            if self.eat_kw("num_repair_vars") {
                if num_repair_vars.is_some() {
                    return self.err("duplicate `num_repair_vars` in `integer_sufficiency`");
                }
                num_repair_vars = Some(self.parse_usize_token(context)?);
                self.expect_sym(";")?;
            } else if self.eat_kw("num_input_vars") {
                if num_input_vars.is_some() {
                    return self.err("duplicate `num_input_vars` in `integer_sufficiency`");
                }
                num_input_vars = Some(self.parse_usize_token(context)?);
                self.expect_sym(";")?;
            } else if self.eat_kw("d_matrix") {
                if d_matrix.is_some() {
                    return self.err("duplicate `d_matrix` in `integer_sufficiency`");
                }
                d_matrix = Some(self.parse_lit_matrix()?);
                self.expect_sym(";")?;
            } else if self.eat_kw("b_matrix") {
                if b_matrix.is_some() {
                    return self.err("duplicate `b_matrix` in `integer_sufficiency`");
                }
                b_matrix = Some(self.parse_lit_matrix()?);
                self.expect_sym(";")?;
            } else if self.eat_kw("b0") {
                if b0.is_some() {
                    return self.err("duplicate `b0` in `integer_sufficiency`");
                }
                b0 = Some(self.parse_p4_coord_value_list()?);
                self.expect_sym(";")?;
            } else if self.eat_kw("v0") {
                if v0.is_some() {
                    return self.err("duplicate `v0` in `integer_sufficiency`");
                }
                v0 = Some(self.parse_p4_coord_value_list()?);
                self.expect_sym(";")?;
            } else if self.eat_kw("lattice_generators") {
                if lattice_generators.is_some() {
                    return self.err("duplicate `lattice_generators` in `integer_sufficiency`");
                }
                lattice_generators = Some(self.parse_lit_matrix()?);
                self.expect_sym(";")?;
            } else if self.eat_kw("empty_family") {
                if empty_family {
                    return self.err("duplicate `empty_family` in `integer_sufficiency`");
                }
                empty_family = true;
                self.expect_sym(";")?;
            } else if self.eat_kw("query") {
                let q_start = self.prev_span().0;
                let id = self.ident()?;
                self.reject_forbidden_ident(&id, context)?;
                let kind = if self.eat_kw("linear") {
                    RawIntegerQueryKind::Linear {
                        coeffs: self.parse_shigure_lit_bracket_list()?,
                    }
                } else if self.eat_kw("residue") {
                    let coeffs = self.parse_shigure_lit_bracket_list()?;
                    self.expect_kw("mod")?;
                    let (modulus, _) = self.parse_ch21_int_lit(context)?;
                    RawIntegerQueryKind::Residue { coeffs, modulus }
                } else {
                    return self.err(
                        "expected `linear [...]` or `residue [...] mod <int>` in `integer_sufficiency` query",
                    );
                };
                let cost = if self.eat_kw("cost") {
                    Some(self.parse_shigure_scalar_lit()?)
                } else {
                    None
                };
                self.expect_kw("origin")?;
                let origin = self.parse_shigure_origin(context)?;
                queries.push(RawIntegerQuery {
                    id,
                    kind,
                    cost,
                    origin,
                    span: (q_start, self.prev_end()),
                });
            } else {
                self.reject_conclusion_or_unknown(context)?;
            }
        }
        self.expect_sym("}")?;
        let span = (start, self.prev_end());
        let Some(num_repair_vars) = num_repair_vars else {
            return self.p4_syntax_err(span, "`integer_sufficiency` requires `num_repair_vars`");
        };
        let Some(num_input_vars) = num_input_vars else {
            return self.p4_syntax_err(span, "`integer_sufficiency` requires `num_input_vars`");
        };
        let Some(d_matrix) = d_matrix else {
            return self.p4_syntax_err(span, "`integer_sufficiency` requires `d_matrix`");
        };
        let Some(b_matrix) = b_matrix else {
            return self.p4_syntax_err(span, "`integer_sufficiency` requires `b_matrix`");
        };
        let Some(b0) = b0 else {
            return self.p4_syntax_err(span, "`integer_sufficiency` requires `b0`");
        };
        Ok(RawIntegerSufficiencySpec {
            num_repair_vars,
            num_input_vars,
            d_matrix,
            b_matrix,
            b0,
            v0,
            lattice_generators,
            empty_family,
            queries,
            span,
        })
    }

    fn parse_ch21_overwrite_pareto(&mut self, start: usize) -> PResult<RawOverwriteParetoSpec, E> {
        let context = "`shigure repair_obs` overwrite_pareto";
        self.expect_sym("{")?;
        let mut mode: Option<ShigureOverwriteMode> = None;
        let mut nucleus_dim: Option<usize> = None;
        let mut input_dim: Option<usize> = None;
        let mut edges = Vec::new();
        let mut faces = Vec::new();
        let mut v0: Option<Vec<RawMemberCoordValue>> = None;
        let mut lattice_generators: Option<Vec<Vec<ShigureScalarLit>>> = None;
        let mut empty_family = false;
        let mut input_points = Vec::new();
        let mut queries = Vec::new();
        let mut scopes = Vec::new();
        let mut comparisons = Vec::new();
        let mut weight_queries = Vec::new();

        while !self.is_sym("}") {
            self.checkpoint_here()?;
            if self.eat_kw("mode") {
                if mode.is_some() {
                    return self.err("duplicate `mode` in `overwrite_pareto`");
                }
                mode = Some(if self.eat_kw("fixed_overwrite") {
                    ShigureOverwriteMode::FixedOverwrite
                } else if self.eat_kw("choose_within_scope") {
                    ShigureOverwriteMode::ChooseWithinScope
                } else {
                    return self
                        .err("expected `fixed_overwrite` or `choose_within_scope` after `mode`");
                });
                self.expect_sym(";")?;
            } else if self.eat_kw("nucleus_dim") {
                if nucleus_dim.is_some() {
                    return self.err("duplicate `nucleus_dim` in `overwrite_pareto`");
                }
                nucleus_dim = Some(self.parse_usize_token(context)?);
                self.expect_sym(";")?;
            } else if self.eat_kw("input_dim") {
                if input_dim.is_some() {
                    return self.err("duplicate `input_dim` in `overwrite_pareto`");
                }
                input_dim = Some(self.parse_usize_token(context)?);
                self.expect_sym(";")?;
            } else if self.eat_kw("edge") {
                edges.push(self.parse_ch21_overwrite_edge(self.prev_span().0, context)?);
            } else if self.eat_kw("face") {
                faces.push(self.parse_ch21_overwrite_face(self.prev_span().0, context)?);
            } else if self.eat_kw("v0") {
                if v0.is_some() {
                    return self.err("duplicate `v0` in `overwrite_pareto`");
                }
                v0 = Some(self.parse_p4_coord_value_list()?);
                self.expect_sym(";")?;
            } else if self.eat_kw("lattice_generators") {
                if lattice_generators.is_some() {
                    return self.err("duplicate `lattice_generators` in `overwrite_pareto`");
                }
                lattice_generators = Some(self.parse_lit_matrix()?);
                self.expect_sym(";")?;
            } else if self.eat_kw("empty_family") {
                if empty_family {
                    return self.err("duplicate `empty_family` in `overwrite_pareto`");
                }
                empty_family = true;
                self.expect_sym(";")?;
            } else if self.eat_kw("input_point") {
                let p_start = self.prev_span().0;
                let id = self.ident()?;
                self.reject_forbidden_ident(&id, context)?;
                let values = self.parse_p4_coord_value_list()?;
                self.expect_sym(";")?;
                input_points.push(RawOverwriteInputPoint {
                    id,
                    values,
                    span: (p_start, self.prev_end()),
                });
            } else if self.eat_kw("query") {
                let q_start = self.prev_span().0;
                let id = self.ident()?;
                self.reject_forbidden_ident(&id, context)?;
                let kind = if self.eat_kw("linear") {
                    RawOverwriteQueryKind::Linear {
                        coeffs: self.parse_shigure_lit_bracket_list()?,
                    }
                } else if self.eat_kw("residue") {
                    let coeffs = self.parse_shigure_lit_bracket_list()?;
                    self.expect_kw("mod")?;
                    let (modulus, _) = self.parse_ch21_int_lit(context)?;
                    RawOverwriteQueryKind::Residue { coeffs, modulus }
                } else {
                    return self.err(
                        "expected `linear [...]` or `residue [...] mod <int>` in `overwrite_pareto` query",
                    );
                };
                self.expect_kw("cost")?;
                let cost = self.parse_shigure_scalar_lit()?;
                self.expect_kw("origin")?;
                let origin = self.parse_shigure_origin(context)?;
                queries.push(RawOverwriteQuery {
                    id,
                    kind,
                    cost,
                    origin,
                    span: (q_start, self.prev_end()),
                });
            } else if self.eat_kw("scope") {
                let s_start = self.prev_span().0;
                let id = self.ident()?;
                self.reject_forbidden_ident(&id, context)?;
                self.expect_kw("edges")?;
                let scope_edges = self.parse_p4_ident_list(context)?;
                self.expect_kw("cost")?;
                let cost = self.parse_shigure_scalar_lit()?;
                self.expect_sym(";")?;
                scopes.push(RawOverwriteScope {
                    id,
                    edges: scope_edges,
                    cost,
                    span: (s_start, self.prev_end()),
                });
            } else if self.eat_kw("compare_overwrites") {
                let c_start = self.prev_span().0;
                self.expect_sym("(")?;
                let a = self.ident()?;
                self.reject_forbidden_ident(&a, context)?;
                self.expect_sym(",")?;
                let b = self.ident()?;
                self.reject_forbidden_ident(&b, context)?;
                self.expect_sym(")")?;
                self.expect_sym(";")?;
                comparisons.push((a, b, (c_start, self.prev_end())));
            } else if self.eat_kw("weight_query") {
                let w_start = self.prev_span().0;
                let id = self.ident()?;
                self.reject_forbidden_ident(&id, context)?;
                self.expect_kw("alpha")?;
                let alpha = self.parse_shigure_scalar_lit()?;
                self.expect_kw("beta")?;
                let beta = self.parse_shigure_scalar_lit()?;
                self.expect_sym(";")?;
                weight_queries.push(RawParetoWeightQuery {
                    id,
                    alpha,
                    beta,
                    span: (w_start, self.prev_end()),
                });
            } else {
                self.reject_conclusion_or_unknown(context)?;
            }
        }
        self.expect_sym("}")?;
        let span = (start, self.prev_end());
        let Some(mode) = mode else {
            return self.p4_syntax_err(span, "`overwrite_pareto` requires a `mode` clause");
        };
        let Some(nucleus_dim) = nucleus_dim else {
            return self.p4_syntax_err(span, "`overwrite_pareto` requires `nucleus_dim`");
        };
        let Some(input_dim) = input_dim else {
            return self.p4_syntax_err(span, "`overwrite_pareto` requires `input_dim`");
        };
        if scopes.is_empty() {
            return self.p4_syntax_err(span, "`overwrite_pareto` requires at least one `scope`");
        }
        Ok(RawOverwriteParetoSpec {
            mode,
            nucleus_dim,
            input_dim,
            edges,
            faces,
            v0,
            lattice_generators,
            empty_family,
            input_points,
            queries,
            scopes,
            comparisons,
            weight_queries,
            span,
        })
    }

    fn parse_ch21_overwrite_edge(
        &mut self,
        start: usize,
        context: &str,
    ) -> PResult<RawOverwriteEdge, E> {
        let id = self.ident()?;
        self.reject_forbidden_ident(&id, context)?;
        self.expect_sym("{")?;
        let mut linear = None;
        let mut base_translation = None;
        let mut input_matrix = None;
        while !self.is_sym("}") {
            self.checkpoint_here()?;
            if self.eat_kw("linear") {
                if linear.is_some() {
                    return self.err("duplicate `linear` in `overwrite_pareto` edge");
                }
                linear = Some(self.parse_lit_matrix()?);
                self.expect_sym(";")?;
            } else if self.eat_kw("base_translation") {
                if base_translation.is_some() {
                    return self.err("duplicate `base_translation` in `overwrite_pareto` edge");
                }
                base_translation = Some(self.parse_p4_coord_value_list()?);
                self.expect_sym(";")?;
            } else if self.eat_kw("input_matrix") {
                if input_matrix.is_some() {
                    return self.err("duplicate `input_matrix` in `overwrite_pareto` edge");
                }
                input_matrix = Some(self.parse_lit_matrix()?);
                self.expect_sym(";")?;
            } else {
                self.reject_conclusion_or_unknown(context)?;
            }
        }
        self.expect_sym("}")?;
        let span = (start, self.prev_end());
        Ok(RawOverwriteEdge {
            id,
            linear: linear.ok_or_else(|| {
                Box::new(Issue::law(
                    Code::Syntax,
                    span,
                    "overwrite edge requires `linear`",
                ))
            })?,
            base_translation: base_translation.ok_or_else(|| {
                Box::new(Issue::law(
                    Code::Syntax,
                    span,
                    "overwrite edge requires `base_translation`",
                ))
            })?,
            input_matrix: input_matrix.ok_or_else(|| {
                Box::new(Issue::law(
                    Code::Syntax,
                    span,
                    "overwrite edge requires `input_matrix`",
                ))
            })?,
            span,
        })
    }

    fn parse_ch21_overwrite_face(
        &mut self,
        start: usize,
        context: &str,
    ) -> PResult<RawOverwriteFace, E> {
        let id = self.ident()?;
        self.reject_forbidden_ident(&id, context)?;
        self.expect_sym("{")?;
        let mut left = None;
        let mut right = None;
        let mut base_comparison = None;
        let mut input_matrix = None;
        while !self.is_sym("}") {
            self.checkpoint_here()?;
            if self.eat_kw("left") {
                if left.is_some() {
                    return self.err("duplicate `left` in `overwrite_pareto` face");
                }
                left = Some(self.parse_p4_ident_list(context)?);
                self.expect_sym(";")?;
            } else if self.eat_kw("right") {
                if right.is_some() {
                    return self.err("duplicate `right` in `overwrite_pareto` face");
                }
                right = Some(self.parse_p4_ident_list(context)?);
                self.expect_sym(";")?;
            } else if self.eat_kw("base_comparison") {
                if base_comparison.is_some() {
                    return self.err("duplicate `base_comparison` in `overwrite_pareto` face");
                }
                base_comparison = Some(self.parse_p4_coord_value_list()?);
                self.expect_sym(";")?;
            } else if self.eat_kw("input_matrix") {
                if input_matrix.is_some() {
                    return self.err("duplicate `input_matrix` in `overwrite_pareto` face");
                }
                input_matrix = Some(self.parse_lit_matrix()?);
                self.expect_sym(";")?;
            } else {
                self.reject_conclusion_or_unknown(context)?;
            }
        }
        self.expect_sym("}")?;
        let span = (start, self.prev_end());
        Ok(RawOverwriteFace {
            id,
            left: left.ok_or_else(|| {
                Box::new(Issue::law(
                    Code::Syntax,
                    span,
                    "overwrite face requires `left`",
                ))
            })?,
            right: right.ok_or_else(|| {
                Box::new(Issue::law(
                    Code::Syntax,
                    span,
                    "overwrite face requires `right`",
                ))
            })?,
            base_comparison: base_comparison.ok_or_else(|| {
                Box::new(Issue::law(
                    Code::Syntax,
                    span,
                    "overwrite face requires `base_comparison`",
                ))
            })?,
            input_matrix: input_matrix.ok_or_else(|| {
                Box::new(Issue::law(
                    Code::Syntax,
                    span,
                    "overwrite face requires `input_matrix`",
                ))
            })?,
            span,
        })
    }
}
