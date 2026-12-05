//! `shigure visibility` 宣言（AAT 第20章後半 §20.9–20.11）の構文解析。

use super::ast_ch20::*;
use super::ast_ext::ShigureScalarLit;
use super::parser::PResult;
use super::*;
use crate::law::ast::{Ident, Span};
use crate::law::parser::Parser;
use archsig_common::json::InputError;

impl<E: InputError> Parser<E> {
    pub(super) fn parse_shigure_visibility(
        &mut self,
        start: usize,
    ) -> PResult<RawVisibilityTask, E> {
        let context = "`shigure visibility`";
        self.expect_kw("visibility")?;
        let name = self.ident()?;
        self.reject_forbidden_ident(&name, context)?;
        self.expect_sym("{")?;

        let mut domain: Option<RawCoeffDomain> = None;
        let mut origins = Vec::new();
        let mut observed_coords = Vec::new();
        let mut nonlinear_out_of_scope = false;
        let mut finite_table: Option<RawVisibilityFiniteTableSpec> = None;
        let mut affine: Option<RawVisibilityAffineSpec> = None;

        while !self.is_sym("}") {
            self.checkpoint_here()?;
            if self.eat_kw("domain") {
                if domain.is_some() {
                    return self.err("duplicate `domain` clause in `shigure visibility`");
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
                observed_coords.push(RawVisibilityCoordSpec {
                    id,
                    value,
                    span: (c_start, self.prev_end()),
                });
            } else if self.eat_kw("nonlinear_out_of_scope") {
                if nonlinear_out_of_scope {
                    return self.err("duplicate `nonlinear_out_of_scope` flag in `visibility`");
                }
                nonlinear_out_of_scope = true;
                self.expect_sym(";")?;
            } else if self.eat_kw("finite_table") {
                if finite_table.is_some() {
                    return self.err("duplicate `finite_table` block in `shigure visibility`");
                }
                finite_table = Some(self.parse_ch20_finite_table(self.prev_span().0)?);
            } else if self.eat_kw("affine") {
                if affine.is_some() {
                    return self.err("duplicate `affine` block in `shigure visibility`");
                }
                affine = Some(self.parse_ch20_affine(self.prev_span().0)?);
            } else {
                self.reject_conclusion_or_unknown(context)?;
            }
        }
        self.expect_sym("}")?;
        let span = (start, self.prev_end());
        if origins.is_empty() {
            return self.p4_syntax_err(
                span,
                "`shigure visibility` requires at least one `origin` clause",
            );
        }
        if !nonlinear_out_of_scope && finite_table.is_none() && affine.is_none() {
            return self.p4_syntax_err(
                span,
                "`shigure visibility` requires `finite_table`, `affine`, or `nonlinear_out_of_scope`",
            );
        }
        if finite_table.is_some() && affine.is_some() {
            return self.p4_syntax_err(
                span,
                "`shigure visibility` cannot specify both `finite_table` and `affine`",
            );
        }
        Ok(RawVisibilityTask {
            name,
            domain,
            origins,
            observed_coords,
            nonlinear_out_of_scope,
            finite_table,
            affine,
            span,
        })
    }

    fn parse_ch20_support_decl(
        &mut self,
        kind: VisibilitySupportKind,
        start: usize,
        context: &str,
    ) -> PResult<RawVisibilitySupportDecl, E> {
        let id = self.ident()?;
        self.reject_forbidden_ident(&id, context)?;
        self.expect_kw("support")?;
        let support = self.parse_p4_ident_list(context)?;
        self.expect_kw("patch")?;
        let patch = self.ident()?;
        self.reject_forbidden_ident(&patch, context)?;
        self.expect_sym(";")?;
        Ok(RawVisibilitySupportDecl {
            kind,
            id,
            support,
            patch,
            span: (start, self.prev_end()),
        })
    }

    fn parse_ch20_finite_table(
        &mut self,
        start: usize,
    ) -> PResult<RawVisibilityFiniteTableSpec, E> {
        let context = "`shigure visibility` finite_table";
        self.expect_sym("{")?;
        let mut coords: Option<Vec<Ident>> = None;
        let mut patches = Vec::new();
        let mut supports = Vec::new();
        let mut shared_readouts = Vec::new();
        let mut candidates = Vec::new();

        while !self.is_sym("}") {
            self.checkpoint_here()?;
            if self.eat_kw("coords") {
                if coords.is_some() {
                    return self.err("duplicate `coords` in `finite_table`");
                }
                coords = Some(self.parse_p4_ident_list(context)?);
                self.expect_sym(";")?;
            } else if self.eat_kw("patch") {
                patches.push(self.parse_ch20_table_patch(self.prev_span().0)?);
            } else if self.eat_kw("primitive_condition") {
                supports.push(self.parse_ch20_support_decl(
                    VisibilitySupportKind::PrimitiveCondition,
                    self.prev_span().0,
                    context,
                )?);
            } else if self.eat_kw("law_support") {
                supports.push(self.parse_ch20_support_decl(
                    VisibilitySupportKind::LawSupport,
                    self.prev_span().0,
                    context,
                )?);
            } else if self.eat_kw("shared_readout") {
                shared_readouts.push(self.parse_ch20_table_shared_readout(self.prev_span().0)?);
            } else if self.eat_kw("candidate") {
                candidates.push(self.parse_ch20_table_candidate(self.prev_span().0)?);
            } else {
                self.reject_conclusion_or_unknown(context)?;
            }
        }
        self.expect_sym("}")?;
        let span = (start, self.prev_end());
        let Some(coords) = coords else {
            return self.p4_syntax_err(span, "`finite_table` requires `coords`");
        };
        Ok(RawVisibilityFiniteTableSpec {
            coords,
            patches,
            supports,
            shared_readouts,
            candidates,
            span,
        })
    }

    fn parse_ch20_table_patch(&mut self, start: usize) -> PResult<RawVisibilityTablePatch, E> {
        let context = "`shigure visibility` finite_table.patch";
        let id = self.ident()?;
        self.reject_forbidden_ident(&id, context)?;
        self.expect_sym("{")?;
        let mut coords: Option<Vec<Ident>> = None;
        let mut rows = Vec::new();
        while !self.is_sym("}") {
            self.checkpoint_here()?;
            if self.eat_kw("coords") {
                if coords.is_some() {
                    return self.err("duplicate `coords` in `finite_table.patch`");
                }
                coords = Some(self.parse_p4_ident_list(context)?);
                self.expect_sym(";")?;
            } else if self.eat_kw("row") {
                rows.push(self.parse_ch20_table_row(self.prev_span().0)?);
            } else {
                self.reject_conclusion_or_unknown(context)?;
            }
        }
        self.expect_sym("}")?;
        let span = (start, self.prev_end());
        let Some(coords) = coords else {
            return self.p4_syntax_err(span, "`finite_table.patch` requires `coords`");
        };
        Ok(RawVisibilityTablePatch {
            id,
            coords,
            rows,
            span,
        })
    }

    fn parse_ch20_table_row(&mut self, start: usize) -> PResult<RawVisibilityTableRow, E> {
        let context = "`shigure visibility` finite_table.patch.row";
        let id = self.ident()?;
        self.reject_forbidden_ident(&id, context)?;
        self.expect_sym("{")?;
        let mut values: Option<Vec<(String, Span)>> = None;
        let mut eval: Option<Vec<(String, Span)>> = None;
        let mut ok: Option<bool> = None;
        let mut pub_vals: Option<Vec<(String, Span)>> = None;
        while !self.is_sym("}") {
            self.checkpoint_here()?;
            if self.eat_kw("values") {
                if values.is_some() {
                    return self.err("duplicate `values` in `row`");
                }
                values = Some(self.parse_p5_symbol_list(context)?);
                self.expect_sym(";")?;
            } else if self.eat_kw("eval") {
                if eval.is_some() {
                    return self.err("duplicate `eval` in `row`");
                }
                eval = Some(self.parse_p5_symbol_list(context)?);
                self.expect_sym(";")?;
            } else if self.eat_kw("ok") {
                if ok.is_some() {
                    return self.err("duplicate `ok` in `row`");
                }
                let b = if self.eat_kw("true") {
                    true
                } else if self.eat_kw("false") {
                    false
                } else {
                    return self.err("expected `true` or `false` after `ok` in `row`");
                };
                self.expect_sym(";")?;
                ok = Some(b);
            } else if self.eat_kw("pub") {
                if pub_vals.is_some() {
                    return self.err("duplicate `pub` in `row`");
                }
                pub_vals = Some(self.parse_p5_symbol_list(context)?);
                self.expect_sym(";")?;
            } else {
                self.reject_conclusion_or_unknown(context)?;
            }
        }
        self.expect_sym("}")?;
        let span = (start, self.prev_end());
        let Some(values) = values else {
            return self.p4_syntax_err(span, "`row` requires `values`");
        };
        let Some(eval) = eval else {
            return self.p4_syntax_err(span, "`row` requires `eval`");
        };
        let Some(ok) = ok else {
            return self.p4_syntax_err(span, "`row` requires `ok`");
        };
        Ok(RawVisibilityTableRow {
            id,
            values,
            eval,
            ok,
            pub_vals: pub_vals.unwrap_or_default(),
            span,
        })
    }

    fn parse_ch20_row_map_block(&mut self, context: &str) -> PResult<Vec<RawRowOutputEntry>, E> {
        self.expect_sym("{")?;
        let mut rows = Vec::new();
        while !self.is_sym("}") {
            self.checkpoint_here()?;
            if self.eat_kw("row") {
                let r_start = self.prev_span().0;
                let rid = self.ident()?;
                self.reject_forbidden_ident(&rid, context)?;
                self.expect_sym("->")?;
                let vals = self.parse_p5_symbol_list(context)?;
                self.expect_sym(";")?;
                rows.push((rid, vals, (r_start, self.prev_end())));
            } else {
                self.reject_conclusion_or_unknown(context)?;
            }
        }
        self.expect_sym("}")?;
        Ok(rows)
    }

    fn parse_ch20_table_shared_body(&mut self, context: &str) -> PResult<SharedTableSides, E> {
        self.expect_sym("{")?;
        let mut left_patch: Option<Ident> = None;
        let mut left_map = Vec::new();
        let mut right_patch: Option<Ident> = None;
        let mut right_map = Vec::new();
        while !self.is_sym("}") {
            self.checkpoint_here()?;
            if self.eat_kw("left") {
                if left_patch.is_some() {
                    return self.err(format!("duplicate `left` side in {context}"));
                }
                let p = self.ident()?;
                self.reject_forbidden_ident(&p, context)?;
                left_patch = Some(p);
                left_map = self.parse_ch20_row_map_block(context)?;
            } else if self.eat_kw("right") {
                if right_patch.is_some() {
                    return self.err(format!("duplicate `right` side in {context}"));
                }
                let p = self.ident()?;
                self.reject_forbidden_ident(&p, context)?;
                right_patch = Some(p);
                right_map = self.parse_ch20_row_map_block(context)?;
            } else {
                self.reject_conclusion_or_unknown(context)?;
            }
        }
        self.expect_sym("}")?;
        Ok(SharedTableSides {
            left_patch,
            left_map,
            right_patch,
            right_map,
        })
    }

    fn parse_ch20_table_shared_readout(
        &mut self,
        start: usize,
    ) -> PResult<RawVisibilityTableSharedReadout, E> {
        let context = "`shigure visibility` finite_table.shared_readout";
        let id = self.ident()?;
        self.reject_forbidden_ident(&id, context)?;
        self.expect_kw("between")?;
        let p1 = self.ident()?;
        self.reject_forbidden_ident(&p1, context)?;
        self.expect_sym(",")?;
        let p2 = self.ident()?;
        self.reject_forbidden_ident(&p2, context)?;
        let SharedTableSides {
            left_patch,
            left_map,
            right_patch,
            right_map,
        } = self.parse_ch20_table_shared_body(context)?;
        Ok(RawVisibilityTableSharedReadout {
            id,
            p1,
            p2,
            left_patch,
            left_map,
            right_patch,
            right_map,
            span: (start, self.prev_end()),
        })
    }

    fn parse_ch20_table_candidate(
        &mut self,
        start: usize,
    ) -> PResult<RawVisibilityTableCandidate, E> {
        let context = "`shigure visibility` finite_table.candidate";
        let id = self.ident()?;
        self.reject_forbidden_ident(&id, context)?;
        let cost = if self.eat_kw("cost") {
            let c_start = self.prev_span().0;
            let lit = self.parse_shigure_scalar_lit()?;
            Some((lit, (c_start, self.prev_end())))
        } else {
            None
        };
        let origin = if self.eat_kw("origin") {
            Some(self.parse_shigure_origin(context)?)
        } else {
            None
        };
        self.expect_sym("{")?;
        let mut kind: Option<RawVisibilityTableCandidateKind> = None;
        while !self.is_sym("}") {
            self.checkpoint_here()?;
            if self.eat_kw("local") {
                if kind.is_some() {
                    return self.err("duplicate candidate body in `finite_table.candidate`");
                }
                let patch = self.ident()?;
                self.reject_forbidden_ident(&patch, context)?;
                let map = self.parse_ch20_row_map_block(context)?;
                kind = Some(RawVisibilityTableCandidateKind::Local { patch, map });
            } else if self.eat_kw("shared") {
                if kind.is_some() {
                    return self.err("duplicate candidate body in `finite_table.candidate`");
                }
                self.expect_kw("between")?;
                let p1 = self.ident()?;
                self.reject_forbidden_ident(&p1, context)?;
                self.expect_sym(",")?;
                let p2 = self.ident()?;
                self.reject_forbidden_ident(&p2, context)?;
                let SharedTableSides {
                    left_patch,
                    left_map,
                    right_patch,
                    right_map,
                } = self.parse_ch20_table_shared_body(context)?;
                kind = Some(RawVisibilityTableCandidateKind::Shared {
                    p1,
                    p2,
                    left_patch,
                    left_map,
                    right_patch,
                    right_map,
                });
            } else {
                self.reject_conclusion_or_unknown(context)?;
            }
        }
        self.expect_sym("}")?;
        let span = (start, self.prev_end());
        let Some(kind) = kind else {
            return self.p4_syntax_err(
                span,
                "`finite_table.candidate` requires `local` or `shared`",
            );
        };
        Ok(RawVisibilityTableCandidate {
            id,
            cost,
            origin,
            kind,
            span,
        })
    }

    fn parse_ch20_affine(&mut self, start: usize) -> PResult<RawVisibilityAffineSpec, E> {
        let context = "`shigure visibility` affine";
        self.expect_sym("{")?;
        let mut coords: Option<Vec<Ident>> = None;
        let mut patches = Vec::new();
        let mut supports = Vec::new();
        let mut shared_readouts = Vec::new();
        let mut candidates = Vec::new();

        while !self.is_sym("}") {
            self.checkpoint_here()?;
            if self.eat_kw("coords") {
                if coords.is_some() {
                    return self.err("duplicate `coords` in `affine`");
                }
                coords = Some(self.parse_p4_ident_list(context)?);
                self.expect_sym(";")?;
            } else if self.eat_kw("patch") {
                patches.push(self.parse_ch20_affine_patch(self.prev_span().0)?);
            } else if self.eat_kw("primitive_condition") {
                supports.push(self.parse_ch20_support_decl(
                    VisibilitySupportKind::PrimitiveCondition,
                    self.prev_span().0,
                    context,
                )?);
            } else if self.eat_kw("law_support") {
                supports.push(self.parse_ch20_support_decl(
                    VisibilitySupportKind::LawSupport,
                    self.prev_span().0,
                    context,
                )?);
            } else if self.eat_kw("shared_readout") {
                shared_readouts.push(self.parse_ch20_affine_shared_readout(self.prev_span().0)?);
            } else if self.eat_kw("candidate") {
                candidates.push(self.parse_ch20_affine_candidate(self.prev_span().0)?);
            } else {
                self.reject_conclusion_or_unknown(context)?;
            }
        }
        self.expect_sym("}")?;
        let span = (start, self.prev_end());
        let Some(coords) = coords else {
            return self.p4_syntax_err(span, "`affine` requires `coords`");
        };
        Ok(RawVisibilityAffineSpec {
            coords,
            patches,
            supports,
            shared_readouts,
            candidates,
            span,
        })
    }

    fn parse_ch20_affine_patch(&mut self, start: usize) -> PResult<RawVisibilityAffinePatch, E> {
        let context = "`shigure visibility` affine.patch";
        let id = self.ident()?;
        self.reject_forbidden_ident(&id, context)?;
        self.expect_sym("{")?;
        let mut coords: Option<Vec<Ident>> = None;
        let mut base_point: Option<Vec<ShigureScalarLit>> = None;
        let mut direction_matrix: Option<Vec<Vec<ShigureScalarLit>>> = None;
        let mut eval_matrix: Option<Vec<Vec<ShigureScalarLit>>> = None;
        let mut eval_offset: Option<Vec<ShigureScalarLit>> = None;
        let mut pub_matrix: Option<Vec<Vec<ShigureScalarLit>>> = None;

        while !self.is_sym("}") {
            self.checkpoint_here()?;
            if self.eat_kw("coords") {
                if coords.is_some() {
                    return self.err("duplicate `coords` in `affine.patch`");
                }
                coords = Some(self.parse_p4_ident_list(context)?);
                self.expect_sym(";")?;
            } else if self.eat_kw("base_point") {
                if base_point.is_some() {
                    return self.err("duplicate `base_point` in `affine.patch`");
                }
                base_point = Some(self.parse_shigure_lit_bracket_list()?);
                self.expect_sym(";")?;
            } else if self.eat_kw("direction_matrix") {
                if direction_matrix.is_some() {
                    return self.err("duplicate `direction_matrix` in `affine.patch`");
                }
                direction_matrix = Some(self.parse_lit_matrix()?);
                self.expect_sym(";")?;
            } else if self.eat_kw("eval_matrix") {
                if eval_matrix.is_some() {
                    return self.err("duplicate `eval_matrix` in `affine.patch`");
                }
                eval_matrix = Some(self.parse_lit_matrix()?);
                self.expect_sym(";")?;
            } else if self.eat_kw("eval_offset") {
                if eval_offset.is_some() {
                    return self.err("duplicate `eval_offset` in `affine.patch`");
                }
                eval_offset = Some(self.parse_shigure_lit_bracket_list()?);
                self.expect_sym(";")?;
            } else if self.eat_kw("pub_matrix") {
                if pub_matrix.is_some() {
                    return self.err("duplicate `pub_matrix` in `affine.patch`");
                }
                pub_matrix = Some(self.parse_lit_matrix()?);
                self.expect_sym(";")?;
            } else {
                self.reject_conclusion_or_unknown(context)?;
            }
        }
        self.expect_sym("}")?;
        let span = (start, self.prev_end());
        let Some(coords) = coords else {
            return self.p4_syntax_err(span, "`affine.patch` requires `coords`");
        };
        let Some(base_point) = base_point else {
            return self.p4_syntax_err(span, "`affine.patch` requires `base_point`");
        };
        let Some(direction_matrix) = direction_matrix else {
            return self.p4_syntax_err(span, "`affine.patch` requires `direction_matrix`");
        };
        let Some(eval_matrix) = eval_matrix else {
            return self.p4_syntax_err(span, "`affine.patch` requires `eval_matrix`");
        };
        let Some(eval_offset) = eval_offset else {
            return self.p4_syntax_err(span, "`affine.patch` requires `eval_offset`");
        };
        Ok(RawVisibilityAffinePatch {
            id,
            coords,
            base_point,
            direction_matrix,
            eval_matrix,
            eval_offset,
            pub_matrix: pub_matrix.unwrap_or_default(),
            span,
        })
    }

    fn parse_ch20_affine_shared_body(&mut self, context: &str) -> PResult<SharedAffineSides, E> {
        self.expect_sym("{")?;
        let mut left_patch: Option<Ident> = None;
        let mut left_matrix = Vec::new();
        let mut right_patch: Option<Ident> = None;
        let mut right_matrix = Vec::new();
        while !self.is_sym("}") {
            self.checkpoint_here()?;
            if self.eat_kw("left") {
                if left_patch.is_some() {
                    return self.err(format!("duplicate `left` side in {context}"));
                }
                let p = self.ident()?;
                self.reject_forbidden_ident(&p, context)?;
                left_patch = Some(p);
                left_matrix = self.parse_lit_matrix()?;
                self.expect_sym(";")?;
            } else if self.eat_kw("right") {
                if right_patch.is_some() {
                    return self.err(format!("duplicate `right` side in {context}"));
                }
                let p = self.ident()?;
                self.reject_forbidden_ident(&p, context)?;
                right_patch = Some(p);
                right_matrix = self.parse_lit_matrix()?;
                self.expect_sym(";")?;
            } else {
                self.reject_conclusion_or_unknown(context)?;
            }
        }
        self.expect_sym("}")?;
        Ok(SharedAffineSides {
            left_patch,
            left_matrix,
            right_patch,
            right_matrix,
        })
    }

    fn parse_ch20_affine_shared_readout(
        &mut self,
        start: usize,
    ) -> PResult<RawVisibilityAffineSharedReadout, E> {
        let context = "`shigure visibility` affine.shared_readout";
        let id = self.ident()?;
        self.reject_forbidden_ident(&id, context)?;
        self.expect_kw("between")?;
        let p1 = self.ident()?;
        self.reject_forbidden_ident(&p1, context)?;
        self.expect_sym(",")?;
        let p2 = self.ident()?;
        self.reject_forbidden_ident(&p2, context)?;
        self.expect_kw("on")?;
        let on_coords = self.parse_p4_ident_list(context)?;
        let SharedAffineSides {
            left_patch,
            left_matrix,
            right_patch,
            right_matrix,
        } = self.parse_ch20_affine_shared_body(context)?;
        Ok(RawVisibilityAffineSharedReadout {
            id,
            p1,
            p2,
            on_coords,
            left_patch,
            left_matrix,
            right_patch,
            right_matrix,
            span: (start, self.prev_end()),
        })
    }

    fn parse_ch20_affine_candidate(
        &mut self,
        start: usize,
    ) -> PResult<RawVisibilityAffineCandidate, E> {
        let context = "`shigure visibility` affine.candidate";
        let id = self.ident()?;
        self.reject_forbidden_ident(&id, context)?;
        let cost = if self.eat_kw("cost") {
            let c_start = self.prev_span().0;
            let lit = self.parse_shigure_scalar_lit()?;
            Some((lit, (c_start, self.prev_end())))
        } else {
            None
        };
        let origin = if self.eat_kw("origin") {
            Some(self.parse_shigure_origin(context)?)
        } else {
            None
        };
        self.expect_sym("{")?;
        let mut kind: Option<RawVisibilityAffineCandidateKind> = None;
        while !self.is_sym("}") {
            self.checkpoint_here()?;
            if self.eat_kw("local") {
                if kind.is_some() {
                    return self.err("duplicate candidate body in `affine.candidate`");
                }
                let patch = self.ident()?;
                self.reject_forbidden_ident(&patch, context)?;
                let matrix = self.parse_lit_matrix()?;
                self.expect_sym(";")?;
                kind = Some(RawVisibilityAffineCandidateKind::Local { patch, matrix });
            } else if self.eat_kw("shared") {
                if kind.is_some() {
                    return self.err("duplicate candidate body in `affine.candidate`");
                }
                self.expect_kw("between")?;
                let p1 = self.ident()?;
                self.reject_forbidden_ident(&p1, context)?;
                self.expect_sym(",")?;
                let p2 = self.ident()?;
                self.reject_forbidden_ident(&p2, context)?;
                self.expect_kw("on")?;
                let on_coords = self.parse_p4_ident_list(context)?;
                let SharedAffineSides {
                    left_patch,
                    left_matrix,
                    right_patch,
                    right_matrix,
                } = self.parse_ch20_affine_shared_body(context)?;
                kind = Some(RawVisibilityAffineCandidateKind::Shared {
                    p1,
                    p2,
                    on_coords,
                    left_patch,
                    left_matrix,
                    right_patch,
                    right_matrix,
                });
            } else {
                self.reject_conclusion_or_unknown(context)?;
            }
        }
        self.expect_sym("}")?;
        let span = (start, self.prev_end());
        let Some(kind) = kind else {
            return self.p4_syntax_err(span, "`affine.candidate` requires `local` or `shared`");
        };
        Ok(RawVisibilityAffineCandidate {
            id,
            cost,
            origin,
            kind,
            span,
        })
    }
}

struct SharedTableSides {
    left_patch: Option<Ident>,
    left_map: Vec<RawRowOutputEntry>,
    right_patch: Option<Ident>,
    right_map: Vec<RawRowOutputEntry>,
}

struct SharedAffineSides {
    left_patch: Option<Ident>,
    left_matrix: Vec<Vec<ShigureScalarLit>>,
    right_patch: Option<Ident>,
    right_matrix: Vec<Vec<ShigureScalarLit>>,
}
