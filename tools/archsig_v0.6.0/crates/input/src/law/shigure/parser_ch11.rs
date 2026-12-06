//! `shigure open_repair` 宣言（AAT 第11章 §11.12）の構文解析。

use super::ast_ch11::*;
use super::parser::PResult;
use super::*;
use crate::law::parser::Parser;
use archsig_common::json::InputError;
use num_traits::Zero;

impl<E: InputError> Parser<E> {
    pub(super) fn parse_shigure_open_repair(
        &mut self,
        start: usize,
    ) -> PResult<RawOpenRepairTask, E> {
        let context = "`shigure open_repair`";
        self.expect_kw("open_repair")?;
        let name = self.ident()?;
        self.reject_forbidden_ident(&name, context)?;
        self.expect_sym("{")?;

        let mut domain: Option<RawCoeffDomain> = None;
        let mut origins = Vec::new();
        let mut observed_coords = Vec::new();
        let mut closed_impossibility = None;
        let mut internal_replace = None;

        while !self.is_sym("}") {
            self.checkpoint_here()?;
            if self.eat_kw("domain") {
                if domain.is_some() {
                    return self.err("duplicate `domain` clause in `shigure open_repair`");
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
                observed_coords.push(RawOpenRepairCoordSpec {
                    id,
                    value,
                    span: (c_start, self.prev_end()),
                });
            } else if self.eat_kw("closed_impossibility") {
                if closed_impossibility.is_some() {
                    return self
                        .err("duplicate `closed_impossibility` block in `shigure open_repair`");
                }
                closed_impossibility =
                    Some(self.parse_ch11_closed_impossibility(self.prev_span().0)?);
            } else if self.eat_kw("internal_replace") {
                if internal_replace.is_some() {
                    return self.err("duplicate `internal_replace` block in `shigure open_repair`");
                }
                internal_replace = Some(self.parse_ch11_internal_replace(self.prev_span().0)?);
            } else {
                self.reject_conclusion_or_unknown(context)?;
            }
        }
        self.expect_sym("}")?;
        let span = (start, self.prev_end());
        if origins.is_empty() {
            return self.p4_syntax_err(
                span,
                "`shigure open_repair` requires at least one `origin` clause",
            );
        }
        if closed_impossibility.is_none() && internal_replace.is_none() {
            return self.p4_syntax_err(
                span,
                "`shigure open_repair` requires `closed_impossibility` or `internal_replace`",
            );
        }
        Ok(RawOpenRepairTask {
            name,
            domain,
            origins,
            observed_coords,
            closed_impossibility,
            internal_replace,
            span,
        })
    }

    fn parse_ch11_law_decl(
        &mut self,
        start: usize,
        context: &str,
    ) -> PResult<RawOpenRepairLawDecl, E> {
        let name = self.ident()?;
        self.reject_forbidden_ident(&name, context)?;
        self.expect_sym(":")?;
        let lhs = self.parse_shigure_poly_expr()?;
        let poly = if self.eat_sym("=") {
            let rhs = self.parse_shigure_poly_expr()?;
            if matches!(&rhs, ShigurePolyExpr::Int(n) if n.is_zero()) {
                lhs
            } else {
                ShigurePolyExpr::Sub(Box::new(lhs), Box::new(rhs))
            }
        } else {
            lhs
        };
        self.expect_sym(";")?;
        Ok(RawOpenRepairLawDecl {
            name,
            poly,
            span: (start, self.prev_end()),
        })
    }

    fn parse_ch11_bool_eq(&mut self, label: &str) -> PResult<bool, E> {
        self.expect_sym("=")?;
        if self.eat_kw("true") {
            Ok(true)
        } else if self.eat_kw("false") {
            Ok(false)
        } else {
            self.err(format!("expected `true` or `false` for `{label}`"))
        }
    }

    fn parse_ch11_edge(&mut self, start: usize, context: &str) -> PResult<RawOpenRepairEdge, E> {
        let name = self.ident()?;
        self.reject_forbidden_ident(&name, context)?;
        self.expect_sym(":")?;
        let src = self.ident()?;
        self.reject_forbidden_ident(&src, context)?;
        self.expect_sym("->")?;
        let dst = self.ident()?;
        self.reject_forbidden_ident(&dst, context)?;
        let role = if self.eat_kw("fixed") {
            OpenRepairEdgeRole::Fixed
        } else if self.eat_kw("always_allowed") {
            OpenRepairEdgeRole::AlwaysAllowed
        } else if self.eat_kw("candidate") {
            OpenRepairEdgeRole::Candidate
        } else {
            return self.err(format!(
                "expected `fixed`, `always_allowed`, or `candidate` for edge `{}`",
                name.name
            ));
        };
        let mut allowed_local = None;
        let mut allowed_ambient = None;
        let mut transport = None;
        while !self.is_sym(";") {
            self.checkpoint_here()?;
            if self.eat_kw("local_allowed") {
                if allowed_local.is_some() {
                    return self.err("duplicate `local_allowed` in `edge`");
                }
                allowed_local = Some(self.parse_ch11_bool_eq("local_allowed")?);
            } else if self.eat_kw("ambient_allowed") {
                if allowed_ambient.is_some() {
                    return self.err("duplicate `ambient_allowed` in `edge`");
                }
                allowed_ambient = Some(self.parse_ch11_bool_eq("ambient_allowed")?);
            } else if self.eat_kw("transport") {
                if transport.is_some() {
                    return self.err("duplicate `transport` in `edge`");
                }
                self.expect_sym("[")?;
                let mut rows = Vec::new();
                if !self.is_sym("]") {
                    loop {
                        self.checkpoint_here()?;
                        rows.push(self.parse_p4_coord_value_list()?);
                        if !self.eat_sym(",") {
                            break;
                        }
                    }
                }
                self.expect_sym("]")?;
                transport = Some(rows);
            } else {
                self.reject_conclusion_or_unknown(context)?;
            }
        }
        self.expect_sym(";")?;
        Ok(RawOpenRepairEdge {
            name,
            src,
            dst,
            role,
            allowed_local,
            allowed_ambient,
            transport,
            span: (start, self.prev_end()),
        })
    }

    fn parse_ch11_face(&mut self, start: usize, context: &str) -> PResult<RawOpenRepairFace, E> {
        let name = self.ident()?;
        self.reject_forbidden_ident(&name, context)?;
        self.expect_sym(":")?;
        let lhs_path = self.parse_p4_ident_list(context)?;
        self.expect_sym("=")?;
        let rhs_path = self.parse_p4_ident_list(context)?;
        let fixed = self.eat_kw("fixed");
        self.expect_kw("defect")?;
        let defect = self.parse_p4_coord_value_list()?;
        self.expect_sym(";")?;
        Ok(RawOpenRepairFace {
            name,
            lhs_path,
            rhs_path,
            fixed,
            defect,
            span: (start, self.prev_end()),
        })
    }

    fn parse_ch11_ambient_extension(&mut self, start: usize) -> PResult<RawAmbientExtension, E> {
        let context = "`open_repair` `ambient_extension`";
        self.expect_sym("{")?;
        let mut extra_vertices = Vec::new();
        let mut extra_fixed_vertices = Vec::new();
        let mut extra_edges = Vec::new();
        let mut extra_faces = Vec::new();
        while !self.is_sym("}") {
            self.checkpoint_here()?;
            if self.eat_kw("extra_vertices") {
                extra_vertices.extend(self.parse_p4_ident_list(context)?);
                self.expect_sym(";")?;
            } else if self.eat_kw("extra_fixed_vertices") {
                extra_fixed_vertices.extend(self.parse_p4_ident_list(context)?);
                self.expect_sym(";")?;
            } else if self.eat_kw("edge") {
                extra_edges.push(self.parse_ch11_edge(self.prev_span().0, context)?);
            } else if self.eat_kw("face") {
                extra_faces.push(self.parse_ch11_face(self.prev_span().0, context)?);
            } else {
                self.reject_conclusion_or_unknown(context)?;
            }
        }
        self.expect_sym("}")?;
        Ok(RawAmbientExtension {
            extra_vertices,
            extra_fixed_vertices,
            extra_edges,
            extra_faces,
            span: (start, self.prev_end()),
        })
    }

    fn parse_ch11_closed_impossibility(
        &mut self,
        start: usize,
    ) -> PResult<RawClosedImpossibilitySpec, E> {
        let context = "`open_repair` `closed_impossibility`";
        self.expect_sym("{")?;
        let mut kernel_dim = None;
        let mut vertices = None;
        let mut fixed_vertices = Vec::new();
        let mut permission_inclusion = None;
        let mut edges = Vec::new();
        let mut faces = Vec::new();
        let mut ambient_extension = None;

        while !self.is_sym("}") {
            self.checkpoint_here()?;
            if self.eat_kw("kernel_dim") {
                if kernel_dim.is_some() {
                    return self.err("duplicate `kernel_dim` in `closed_impossibility`");
                }
                let ks = self.prev_span().0;
                let n = self.parse_u32_token(context)?;
                self.expect_sym(";")?;
                kernel_dim = Some((n, (ks, self.prev_end())));
            } else if self.eat_kw("vertices") {
                if vertices.is_some() {
                    return self.err("duplicate `vertices` in `closed_impossibility`");
                }
                let vs = self.prev_span().0;
                let list = self.parse_p4_ident_list(context)?;
                self.expect_sym(";")?;
                vertices = Some((list, (vs, self.prev_end())));
            } else if self.eat_kw("fixed_vertices") {
                fixed_vertices.extend(self.parse_p4_ident_list(context)?);
                self.expect_sym(";")?;
            } else if self.eat_kw("permission_inclusion") {
                if permission_inclusion.is_some() {
                    return self.err("duplicate `permission_inclusion` in `closed_impossibility`");
                }
                let b = self.parse_ch11_bool_eq("permission_inclusion")?;
                self.expect_sym(";")?;
                permission_inclusion = Some(b);
            } else if self.eat_kw("edge") {
                edges.push(self.parse_ch11_edge(self.prev_span().0, context)?);
            } else if self.eat_kw("face") {
                faces.push(self.parse_ch11_face(self.prev_span().0, context)?);
            } else if self.eat_kw("ambient_extension") {
                if ambient_extension.is_some() {
                    return self.err("duplicate `ambient_extension` in `closed_impossibility`");
                }
                ambient_extension = Some(self.parse_ch11_ambient_extension(self.prev_span().0)?);
            } else {
                self.reject_conclusion_or_unknown(context)?;
            }
        }
        self.expect_sym("}")?;
        Ok(RawClosedImpossibilitySpec {
            kernel_dim,
            vertices,
            fixed_vertices,
            permission_inclusion,
            edges,
            faces,
            ambient_extension,
            span: (start, self.prev_end()),
        })
    }

    fn parse_ch11_side(&mut self, start: usize, context: &str) -> PResult<RawInternalSideSpec, E> {
        self.expect_sym("{")?;
        let mut internal_vars = Vec::new();
        let mut internal_candidates = Vec::new();
        let mut laws = Vec::new();
        while !self.is_sym("}") {
            self.checkpoint_here()?;
            if self.eat_kw("internal_vars") {
                internal_vars.extend(self.parse_p4_ident_list(context)?);
                self.expect_sym(";")?;
            } else if self.eat_kw("internal_candidates") {
                internal_candidates.extend(self.parse_p4_ident_list(context)?);
                self.expect_sym(";")?;
            } else if self.eat_kw("law") {
                laws.push(self.parse_ch11_law_decl(self.prev_span().0, context)?);
            } else {
                self.reject_conclusion_or_unknown(context)?;
            }
        }
        self.expect_sym("}")?;
        Ok(RawInternalSideSpec {
            internal_vars,
            internal_candidates,
            laws,
            span: (start, self.prev_end()),
        })
    }

    fn parse_ch11_scope(&mut self, start: usize) -> PResult<RawOpenRepairScopeSpec, E> {
        let context = "`internal_replace` `scope`";
        let name = self.ident()?;
        self.reject_forbidden_ident(&name, context)?;
        self.expect_sym("{")?;
        let mut shared_allowed = Vec::new();
        let mut before_allowed = Vec::new();
        let mut after_allowed = Vec::new();
        while !self.is_sym("}") {
            self.checkpoint_here()?;
            if self.eat_kw("shared_allowed") {
                shared_allowed.extend(self.parse_p4_ident_list(context)?);
                self.expect_sym(";")?;
            } else if self.eat_kw("before_allowed") {
                before_allowed.extend(self.parse_p4_ident_list(context)?);
                self.expect_sym(";")?;
            } else if self.eat_kw("after_allowed") {
                after_allowed.extend(self.parse_p4_ident_list(context)?);
                self.expect_sym(";")?;
            } else {
                self.reject_conclusion_or_unknown(context)?;
            }
        }
        self.expect_sym("}")?;
        Ok(RawOpenRepairScopeSpec {
            name,
            shared_allowed,
            before_allowed,
            after_allowed,
            span: (start, self.prev_end()),
        })
    }

    fn parse_ch11_subdivision(&mut self, start: usize) -> PResult<RawSubdivisionWitness, E> {
        let context = "`internal_replace` `subdivision`";
        self.expect_sym("{")?;
        let mut replaced_edge = None;
        let mut split_edges = None;
        let mut transport_factor = None;
        let mut new_vertex_fixed = None;
        while !self.is_sym("}") {
            self.checkpoint_here()?;
            if self.eat_kw("replaced_edge") {
                let id = self.ident()?;
                self.reject_forbidden_ident(&id, context)?;
                self.expect_sym(";")?;
                replaced_edge = Some(id);
            } else if self.eat_kw("split_edges") {
                let list = self.parse_p4_ident_list(context)?;
                self.expect_sym(";")?;
                split_edges = Some(list);
            } else if self.eat_kw("transport_factor") {
                let val = self.parse_p4_coord_value()?;
                self.expect_sym(";")?;
                transport_factor = Some(val);
            } else if self.eat_kw("new_vertex_fixed") {
                let b = self.parse_ch11_bool_eq("new_vertex_fixed")?;
                self.expect_sym(";")?;
                new_vertex_fixed = Some(b);
            } else {
                self.reject_conclusion_or_unknown(context)?;
            }
        }
        self.expect_sym("}")?;
        let span = (start, self.prev_end());
        let Some(re) = replaced_edge else {
            return self.p4_syntax_err(span, "`subdivision` requires `replaced_edge`");
        };
        let Some(se) = split_edges else {
            return self.p4_syntax_err(span, "`subdivision` requires `split_edges`");
        };
        let Ok([e1, e2]) = <[crate::law::ast::Ident; 2]>::try_from(se) else {
            return self.p4_syntax_err(span, "`split_edges` must contain exactly two edge names");
        };
        let Some(tf) = transport_factor else {
            return self.p4_syntax_err(span, "`subdivision` requires `transport_factor`");
        };
        Ok(RawSubdivisionWitness {
            replaced_edge: re,
            split_edges: [e1, e2],
            transport_factor: tf,
            new_vertex_fixed: new_vertex_fixed.unwrap_or(false),
            span,
        })
    }

    fn parse_ch11_strict_iso(&mut self, start: usize) -> PResult<RawStrictIsoWitness, E> {
        let context = "`internal_replace` `strict_iso`";
        self.expect_sym("{")?;
        let mut forward = None;
        let mut backward = None;
        while !self.is_sym("}") {
            self.checkpoint_here()?;
            if self.eat_kw("forward") {
                if forward.is_some() {
                    return self.err("duplicate `forward` in `strict_iso`");
                }
                forward = Some(self.parse_p4_poly_assign_block(context)?);
            } else if self.eat_kw("backward") {
                if backward.is_some() {
                    return self.err("duplicate `backward` in `strict_iso`");
                }
                backward = Some(self.parse_p4_poly_assign_block(context)?);
            } else {
                self.reject_conclusion_or_unknown(context)?;
            }
        }
        self.expect_sym("}")?;
        let span = (start, self.prev_end());
        let (Some(fwd), Some(bwd)) = (forward, backward) else {
            return self.p4_syntax_err(span, "`strict_iso` requires both `forward` and `backward`");
        };
        Ok(RawStrictIsoWitness {
            forward: fwd,
            backward: bwd,
            span,
        })
    }

    fn parse_ch11_internal_replace(&mut self, start: usize) -> PResult<RawInternalReplaceSpec, E> {
        let context = "`open_repair` `internal_replace`";
        self.expect_sym("{")?;
        let mut shared_vars = Vec::new();
        let mut shared_candidates = Vec::new();
        let mut external_vars = Vec::new();
        let mut nonlinear_out_of_scope = false;
        let mut before_side = None;
        let mut after_side = None;
        let mut scopes = Vec::new();
        let mut subdivision = None;
        let mut strict_iso = None;

        while !self.is_sym("}") {
            self.checkpoint_here()?;
            if self.eat_kw("shared_vars") {
                shared_vars.extend(self.parse_p4_ident_list(context)?);
                self.expect_sym(";")?;
            } else if self.eat_kw("shared_candidates") {
                shared_candidates.extend(self.parse_p4_ident_list(context)?);
                self.expect_sym(";")?;
            } else if self.eat_kw("external_vars") {
                external_vars.extend(self.parse_p4_ident_list(context)?);
                self.expect_sym(";")?;
            } else if self.eat_kw("nonlinear_out_of_scope") {
                self.expect_sym(";")?;
                nonlinear_out_of_scope = true;
            } else if self.eat_kw("before") {
                if before_side.is_some() {
                    return self.err("duplicate `before` block in `internal_replace`");
                }
                before_side =
                    Some(self.parse_ch11_side(self.prev_span().0, "`internal_replace` `before`")?);
            } else if self.eat_kw("after") {
                if after_side.is_some() {
                    return self.err("duplicate `after` block in `internal_replace`");
                }
                after_side =
                    Some(self.parse_ch11_side(self.prev_span().0, "`internal_replace` `after`")?);
            } else if self.eat_kw("scope") {
                scopes.push(self.parse_ch11_scope(self.prev_span().0)?);
            } else if self.eat_kw("subdivision") {
                if subdivision.is_some() {
                    return self.err("duplicate `subdivision` in `internal_replace`");
                }
                subdivision = Some(self.parse_ch11_subdivision(self.prev_span().0)?);
            } else if self.eat_kw("strict_iso") {
                if strict_iso.is_some() {
                    return self.err("duplicate `strict_iso` in `internal_replace`");
                }
                strict_iso = Some(self.parse_ch11_strict_iso(self.prev_span().0)?);
            } else {
                self.reject_conclusion_or_unknown(context)?;
            }
        }
        self.expect_sym("}")?;
        Ok(RawInternalReplaceSpec {
            shared_vars,
            shared_candidates,
            external_vars,
            nonlinear_out_of_scope,
            before_side,
            after_side,
            scopes,
            subdivision,
            strict_iso,
            span: (start, self.prev_end()),
        })
    }
}
