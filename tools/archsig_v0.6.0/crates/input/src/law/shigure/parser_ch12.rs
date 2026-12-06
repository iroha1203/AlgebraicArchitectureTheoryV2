//! `shigure multi_lift` 宣言（AAT 第12章 §12.8–12.10）の構文解析。

use super::ast_ch12::*;
use super::parser::PResult;
use super::*;
use crate::law::ast::Ident;
use crate::law::parser::Parser;
use archsig_common::json::InputError;
use num_traits::Zero;

impl<E: InputError> Parser<E> {
    pub(super) fn parse_shigure_multi_lift(
        &mut self,
        start: usize,
    ) -> PResult<RawMultiLiftTask, E> {
        let context = "`shigure multi_lift`";
        self.expect_kw("multi_lift")?;
        let name = self.ident()?;
        self.reject_forbidden_ident(&name, context)?;
        self.expect_sym("{")?;

        let mut domain: Option<RawCoeffDomain> = None;
        let mut origins = Vec::new();
        let mut observed_coords = Vec::new();
        let mut triple_lift = None;
        let mut nonabelian_overlap = None;
        let mut future_req = None;

        while !self.is_sym("}") {
            self.checkpoint_here()?;
            if self.eat_kw("domain") {
                if domain.is_some() {
                    return self.err("duplicate `domain` clause in `shigure multi_lift`");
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
                observed_coords.push(RawMultiLiftCoordSpec {
                    id,
                    value,
                    span: (c_start, self.prev_end()),
                });
            } else if self.eat_kw("triple_lift") {
                if triple_lift.is_some() {
                    return self.err("duplicate `triple_lift` block in `shigure multi_lift`");
                }
                triple_lift = Some(self.parse_ch12_triple_lift(self.prev_span().0)?);
            } else if self.eat_kw("nonabelian_overlap") {
                if nonabelian_overlap.is_some() {
                    return self
                        .err("duplicate `nonabelian_overlap` block in `shigure multi_lift`");
                }
                nonabelian_overlap = Some(self.parse_ch12_overlap(self.prev_span().0)?);
            } else if self.eat_kw("future_req") {
                if future_req.is_some() {
                    return self.err("duplicate `future_req` block in `shigure multi_lift`");
                }
                future_req = Some(self.parse_ch12_future_req(self.prev_span().0)?);
            } else {
                self.reject_conclusion_or_unknown(context)?;
            }
        }
        self.expect_sym("}")?;
        let span = (start, self.prev_end());
        if origins.is_empty() {
            return self.p4_syntax_err(
                span,
                "`shigure multi_lift` requires at least one `origin` clause",
            );
        }
        if triple_lift.is_none() && nonabelian_overlap.is_none() && future_req.is_none() {
            return self.p4_syntax_err(
                span,
                "`shigure multi_lift` requires at least one of `triple_lift`, `nonabelian_overlap`, or `future_req`",
            );
        }
        Ok(RawMultiLiftTask {
            name,
            domain,
            origins,
            observed_coords,
            triple_lift,
            nonabelian_overlap,
            future_req,
            span,
        })
    }

    fn parse_ch12_law_decl(
        &mut self,
        start: usize,
        context: &str,
    ) -> PResult<RawMultiLiftLawDecl, E> {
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
        Ok(RawMultiLiftLawDecl {
            name,
            poly,
            span: (start, self.prev_end()),
        })
    }

    fn parse_ch12_triple_lift(&mut self, start: usize) -> PResult<RawMultiLiftTripleSpec, E> {
        let context = "`shigure multi_lift` `triple_lift`";
        self.expect_sym("{")?;
        let mut vars = None;
        let mut laws = Vec::new();
        let mut base_point = None;
        let mut directions = Vec::new();

        while !self.is_sym("}") {
            self.checkpoint_here()?;
            if self.eat_kw("vars") {
                if vars.is_some() {
                    return self.err("duplicate `vars` in `triple_lift`");
                }
                let vs = self.prev_span().0;
                let list = self.parse_p4_ident_list(context)?;
                self.expect_sym(";")?;
                vars = Some((list, (vs, self.prev_end())));
            } else if self.eat_kw("law") {
                laws.push(self.parse_ch12_law_decl(self.prev_span().0, context)?);
            } else if self.eat_kw("base_point") {
                if base_point.is_some() {
                    return self.err("duplicate `base_point` in `triple_lift`");
                }
                let bs = self.prev_span().0;
                let block = self.parse_p4_coord_scalar_block(context)?;
                base_point = Some((block, (bs, self.prev_end())));
            } else if self.eat_kw("direction") {
                let ds = self.prev_span().0;
                let id = self.ident()?;
                self.reject_forbidden_ident(&id, context)?;
                let values = self.parse_p4_coord_scalar_block(context)?;
                directions.push(RawMultiLiftNamedVec {
                    id,
                    values,
                    span: (ds, self.prev_end()),
                });
            } else {
                self.reject_conclusion_or_unknown(context)?;
            }
        }
        self.expect_sym("}")?;
        Ok(RawMultiLiftTripleSpec {
            vars,
            laws,
            base_point,
            directions,
            span: (start, self.prev_end()),
        })
    }

    fn parse_ch12_overlap(&mut self, start: usize) -> PResult<RawMultiLiftOverlapSpec, E> {
        let context = "`shigure multi_lift` `nonabelian_overlap`";
        self.expect_sym("{")?;
        let mut elements = None;
        let mut identity = None;
        let mut mul_table = None;
        let mut patches = None;
        let mut effective_descent = None;
        let mut transitions = Vec::new();
        let mut allowed = Vec::new();
        let mut psis = Vec::new();
        let mut cocycles = Vec::new();

        while !self.is_sym("}") {
            self.checkpoint_here()?;
            if self.eat_kw("elements") {
                if elements.is_some() {
                    return self.err("duplicate `elements` in `nonabelian_overlap`");
                }
                let es = self.prev_span().0;
                let list = self.parse_p4_ident_list(context)?;
                self.expect_sym(";")?;
                elements = Some((list, (es, self.prev_end())));
            } else if self.eat_kw("identity") {
                if identity.is_some() {
                    return self.err("duplicate `identity` in `nonabelian_overlap`");
                }
                let is = self.prev_span().0;
                let id = self.ident()?;
                self.reject_forbidden_ident(&id, context)?;
                self.expect_sym(";")?;
                identity = Some((id, (is, self.prev_end())));
            } else if self.eat_kw("mul_table") {
                if mul_table.is_some() {
                    return self.err("duplicate `mul_table` in `nonabelian_overlap`");
                }
                let ms = self.prev_span().0;
                self.expect_sym("[")?;
                let mut rows = Vec::new();
                if !self.is_sym("]") {
                    loop {
                        self.checkpoint_here()?;
                        let rs = self.here().0;
                        let row = self.parse_p4_ident_list(context)?;
                        rows.push((row, (rs, self.prev_end())));
                        if !self.eat_sym(",") {
                            break;
                        }
                    }
                }
                self.expect_sym("]")?;
                self.expect_sym(";")?;
                mul_table = Some((rows, (ms, self.prev_end())));
            } else if self.eat_kw("patches") {
                if patches.is_some() {
                    return self.err("duplicate `patches` in `nonabelian_overlap`");
                }
                let ps = self.prev_span().0;
                let list = self.parse_p4_ident_list(context)?;
                self.expect_sym(";")?;
                patches = Some((list, (ps, self.prev_end())));
            } else if self.eat_kw("effective_descent") {
                if effective_descent.is_some() {
                    return self.err("duplicate `effective_descent` in `nonabelian_overlap`");
                }
                self.expect_sym("=")?;
                let b = if self.eat_kw("true") {
                    true
                } else if self.eat_kw("false") {
                    false
                } else {
                    return self.err("expected `true` or `false` for `effective_descent`");
                };
                self.expect_sym(";")?;
                effective_descent = Some(b);
            } else if self.eat_kw("transition") {
                let ts = self.prev_span().0;
                let (i, j) = self.parse_ch12_pair(context)?;
                self.expect_sym("=")?;
                let elem = self.ident()?;
                self.reject_forbidden_ident(&elem, context)?;
                self.expect_sym(";")?;
                transitions.push(RawMultiLiftTransition {
                    i,
                    j,
                    elem,
                    span: (ts, self.prev_end()),
                });
            } else if self.eat_kw("allowed") {
                let als = self.prev_span().0;
                let (i, j) = self.parse_ch12_pair(context)?;
                let elems = self.parse_p4_ident_list(context)?;
                self.expect_sym(";")?;
                allowed.push(RawMultiLiftAllowed {
                    i,
                    j,
                    elems,
                    span: (als, self.prev_end()),
                });
            } else if self.eat_kw("psi") {
                let ps = self.prev_span().0;
                let (i, j) = self.parse_ch12_pair(context)?;
                let map = self.parse_p4_ident_arrow_block(context)?;
                psis.push(RawMultiLiftPsi {
                    i,
                    j,
                    map,
                    span: (ps, self.prev_end()),
                });
            } else if self.eat_kw("cocycle") {
                let cs = self.prev_span().0;
                self.expect_sym("(")?;
                let i = self.ident()?;
                self.reject_forbidden_ident(&i, context)?;
                self.expect_sym(",")?;
                let j = self.ident()?;
                self.reject_forbidden_ident(&j, context)?;
                self.expect_sym(",")?;
                let k = self.ident()?;
                self.reject_forbidden_ident(&k, context)?;
                self.expect_sym(")")?;
                self.expect_sym("=")?;
                let elem = self.ident()?;
                self.reject_forbidden_ident(&elem, context)?;
                self.expect_sym(";")?;
                cocycles.push(RawMultiLiftCocycle {
                    i,
                    j,
                    k,
                    elem,
                    span: (cs, self.prev_end()),
                });
            } else {
                self.reject_conclusion_or_unknown(context)?;
            }
        }
        self.expect_sym("}")?;
        Ok(RawMultiLiftOverlapSpec {
            elements,
            identity,
            mul_table,
            patches,
            effective_descent,
            transitions,
            allowed,
            psis,
            cocycles,
            span: (start, self.prev_end()),
        })
    }

    fn parse_ch12_pair(&mut self, context: &str) -> PResult<(Ident, Ident), E> {
        self.expect_sym("(")?;
        let i = self.ident()?;
        self.reject_forbidden_ident(&i, context)?;
        self.expect_sym(",")?;
        let j = self.ident()?;
        self.reject_forbidden_ident(&j, context)?;
        self.expect_sym(")")?;
        Ok((i, j))
    }

    fn parse_ch12_future_req(&mut self, start: usize) -> PResult<RawMultiLiftFutureReqSpec, E> {
        let context = "`shigure multi_lift` `future_req`";
        self.expect_sym("{")?;
        let mut req_vars = None;
        let mut internal_vars = None;
        let mut laws = Vec::new();
        let mut base_ring_contrast = None;
        let mut candidates = Vec::new();
        let mut requirements = Vec::new();
        let mut theory_comparisons = Vec::new();

        while !self.is_sym("}") {
            self.checkpoint_here()?;
            if self.eat_kw("req_vars") {
                if req_vars.is_some() {
                    return self.err("duplicate `req_vars` in `future_req`");
                }
                let rs = self.prev_span().0;
                let list = self.parse_p4_ident_list(context)?;
                self.expect_sym(";")?;
                req_vars = Some((list, (rs, self.prev_end())));
            } else if self.eat_kw("internal_vars") {
                if internal_vars.is_some() {
                    return self.err("duplicate `internal_vars` in `future_req`");
                }
                let is = self.prev_span().0;
                let list = self.parse_p4_ident_list(context)?;
                self.expect_sym(";")?;
                internal_vars = Some((list, (is, self.prev_end())));
            } else if self.eat_kw("law") {
                laws.push(self.parse_ch12_law_decl(self.prev_span().0, context)?);
            } else if self.eat_kw("base_ring_contrast") {
                if base_ring_contrast.is_some() {
                    return self.err("duplicate `base_ring_contrast` in `future_req`");
                }
                let s = self.string()?;
                self.expect_sym(";")?;
                base_ring_contrast = Some(s);
            } else if self.eat_kw("candidate") {
                let cs = self.prev_span().0;
                let id = self.ident()?;
                self.reject_forbidden_ident(&id, context)?;
                let values = self.parse_p4_coord_scalar_block(context)?;
                candidates.push(RawMultiLiftNamedVec {
                    id,
                    values,
                    span: (cs, self.prev_end()),
                });
            } else if self.eat_kw("requirement") {
                let rs = self.prev_span().0;
                let id = self.ident()?;
                self.reject_forbidden_ident(&id, context)?;
                let values = self.parse_p4_coord_scalar_block(context)?;
                requirements.push(RawMultiLiftNamedVec {
                    id,
                    values,
                    span: (rs, self.prev_end()),
                });
            } else if self.eat_kw("theory_comparison") {
                let ts = self.prev_span().0;
                let name = self.ident()?;
                self.reject_forbidden_ident(&name, context)?;
                self.expect_sym("{")?;
                let mut extra_laws = Vec::new();
                while !self.is_sym("}") {
                    self.checkpoint_here()?;
                    if self.eat_kw("extra_law") {
                        extra_laws.push(self.parse_ch12_law_decl(self.prev_span().0, context)?);
                    } else {
                        self.reject_conclusion_or_unknown(context)?;
                    }
                }
                self.expect_sym("}")?;
                theory_comparisons.push(RawMultiLiftTheoryComp {
                    name,
                    extra_laws,
                    span: (ts, self.prev_end()),
                });
            } else {
                self.reject_conclusion_or_unknown(context)?;
            }
        }
        self.expect_sym("}")?;
        Ok(RawMultiLiftFutureReqSpec {
            req_vars,
            internal_vars,
            laws,
            base_ring_contrast,
            candidates,
            requirements,
            theory_comparisons,
            span: (start, self.prev_end()),
        })
    }
}
