//! `shigure safe_scheme` 宣言（AAT 第24章 §24.1–24.6）の構文解析。

use super::ast_ch24::*;
use super::ast_ext::ShigureScalarLit;
use super::parser::PResult;
use super::*;
use crate::law::ast::{Ident, Span};
use crate::law::parser::Parser;
use archsig_common::json::InputError;
use num_traits::Zero;

impl<E: InputError> Parser<E> {
    pub(super) fn parse_shigure_safe_scheme(
        &mut self,
        start: usize,
    ) -> PResult<RawSafeSchemeTask, E> {
        let context = "`shigure safe_scheme`";
        self.expect_kw("safe_scheme")?;
        let name = self.ident()?;
        self.reject_forbidden_ident(&name, context)?;
        self.expect_sym("{")?;

        let mut domain: Option<RawCoeffDomain> = None;
        let mut origins = Vec::new();
        let mut observed_coords = Vec::new();
        let mut vars: Option<(Vec<Ident>, Span)> = None;
        let mut laws = Vec::new();
        let mut operations = Vec::new();
        let mut initial_states = Vec::new();
        let mut dual_states = Vec::new();

        while !self.is_sym("}") {
            self.checkpoint_here()?;
            if self.eat_kw("domain") {
                if domain.is_some() {
                    return self.err("duplicate `domain` clause in `shigure safe_scheme`");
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
                observed_coords.push(RawSafeSchemeCoordSpec {
                    id,
                    value,
                    span: (c_start, self.prev_end()),
                });
            } else if self.eat_kw("vars") {
                if vars.is_some() {
                    return self.err("duplicate `vars` clause in `shigure safe_scheme`");
                }
                let v_start = self.prev_span().0;
                let list = self.parse_p4_ident_list(context)?;
                self.expect_sym(";")?;
                vars = Some((list, (v_start, self.prev_end())));
            } else if self.eat_kw("law") {
                laws.push(self.parse_ch24_law_decl(self.prev_span().0)?);
            } else if self.eat_kw("operation") {
                operations.push(self.parse_ch24_op_decl(self.prev_span().0)?);
            } else if self.eat_kw("initial_state") {
                initial_states.push(self.parse_ch24_initial_state(self.prev_span().0)?);
            } else if self.eat_kw("dual_state") {
                dual_states.push(self.parse_ch24_dual_state(self.prev_span().0)?);
            } else {
                self.reject_conclusion_or_unknown(context)?;
            }
        }
        self.expect_sym("}")?;
        let span = (start, self.prev_end());
        if origins.is_empty() {
            return self.p4_syntax_err(
                span,
                "`shigure safe_scheme` requires at least one `origin` clause",
            );
        }
        if vars.is_none() {
            return self.p4_syntax_err(span, "`shigure safe_scheme` requires a `vars` clause");
        }
        Ok(RawSafeSchemeTask {
            name,
            domain,
            origins,
            observed_coords,
            vars,
            laws,
            operations,
            initial_states,
            dual_states,
            span,
        })
    }

    fn parse_ch24_law_decl(&mut self, start: usize) -> PResult<RawSafeSchemeLawDecl, E> {
        let context = "`shigure safe_scheme` law";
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
        Ok(RawSafeSchemeLawDecl {
            name,
            poly,
            span: (start, self.prev_end()),
        })
    }

    fn parse_ch24_op_decl(&mut self, start: usize) -> PResult<RawSafeSchemeOpDecl, E> {
        let context = "`shigure safe_scheme` operation";
        let name = self.ident()?;
        self.reject_forbidden_ident(&name, context)?;
        self.expect_sym("{")?;
        let mut guard: Option<(String, Span)> = None;
        let mut updates = Vec::new();
        while !self.is_sym("}") {
            self.checkpoint_here()?;
            if self.eat_kw("guard") {
                if guard.is_some() {
                    return self.err("duplicate `guard` clause in `shigure safe_scheme` operation");
                }
                let g_start = self.prev_span().0;
                let cond = self.string()?;
                self.expect_sym(";")?;
                guard = Some((cond, (g_start, self.prev_end())));
            } else {
                let u_start = self.here().0;
                self.reject_peek_forbidden(context)?;
                let var = self.ident()?;
                self.reject_forbidden_ident(&var, context)?;
                self.expect_sym("=")?;
                let expr = self.parse_shigure_poly_expr()?;
                self.expect_sym(";")?;
                updates.push((var, expr, (u_start, self.prev_end())));
            }
        }
        self.expect_sym("}")?;
        Ok(RawSafeSchemeOpDecl {
            name,
            guard,
            updates,
            span: (start, self.prev_end()),
        })
    }

    fn parse_ch24_initial_state(&mut self, start: usize) -> PResult<RawSafeSchemeInitialState, E> {
        let context = "`shigure safe_scheme` initial_state";
        let id = self.ident()?;
        self.reject_forbidden_ident(&id, context)?;
        let values = self.parse_p4_coord_scalar_block(context)?;
        Ok(RawSafeSchemeInitialState {
            id,
            values,
            span: (start, self.prev_end()),
        })
    }

    fn parse_ch24_dual_state(&mut self, start: usize) -> PResult<RawSafeSchemeDualState, E> {
        let context = "`shigure safe_scheme` dual_state";
        let id = self.ident()?;
        self.reject_forbidden_ident(&id, context)?;
        self.expect_sym("{")?;
        let mut values: Vec<(Ident, ShigureScalarLit, ShigureScalarLit, Span)> = Vec::new();
        while !self.is_sym("}") {
            self.checkpoint_here()?;
            let a_start = self.here().0;
            self.reject_peek_forbidden(context)?;
            let var = self.ident()?;
            self.reject_forbidden_ident(&var, context)?;
            self.expect_sym("=")?;
            self.expect_sym("[")?;
            let c_part = self.parse_shigure_scalar_lit()?;
            self.expect_sym(",")?;
            let e_part = self.parse_shigure_scalar_lit()?;
            self.expect_sym("]")?;
            self.expect_sym(";")?;
            values.push((var, c_part, e_part, (a_start, self.prev_end())));
        }
        self.expect_sym("}")?;
        Ok(RawSafeSchemeDualState {
            id,
            values,
            span: (start, self.prev_end()),
        })
    }
}
