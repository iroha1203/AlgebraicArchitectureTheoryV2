//! `shigure hankel_realization` 宣言（AAT 第23章 §23.4）の構文解析。

use super::ast_ch23::*;
use super::ast_phase3::RawMemberCoordValue;
use super::parser::PResult;
use super::*;
use crate::law::parser::Parser;
use archsig_common::json::InputError;
use num_bigint::BigInt;
use num_traits::Zero;

impl<E: InputError> Parser<E> {
    pub(super) fn parse_shigure_hankel_realization(
        &mut self,
        start: usize,
    ) -> PResult<RawHankelRealizationTask, E> {
        let context = "`shigure hankel_realization`";
        self.expect_kw("hankel_realization")?;
        let name = self.ident()?;
        self.reject_forbidden_ident(&name, context)?;
        self.expect_sym("{")?;

        let mut domain: Option<RawCoeffDomain> = None;
        let mut origins = Vec::new();
        let mut observed_coords = Vec::new();
        let mut nonlinear_out_of_scope = false;
        let mut sorts = Vec::new();
        let mut ops = Vec::new();
        let mut laws = Vec::new();
        let mut hankel_table = None;
        let mut minimality_check = None;
        let mut compare_realizations = None;

        while !self.is_sym("}") {
            self.checkpoint_here()?;
            if self.eat_kw("domain") {
                if domain.is_some() {
                    return self.err("duplicate `domain` clause in `shigure hankel_realization`");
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
                observed_coords.push(RawHankelCoordSpec {
                    id,
                    value,
                    span: (c_start, self.prev_end()),
                });
            } else if self.eat_kw("nonlinear_out_of_scope") {
                self.expect_sym(";")?;
                nonlinear_out_of_scope = true;
            } else if self.eat_kw("sort") {
                sorts.push(self.parse_ch23_sort(self.prev_span().0)?);
            } else if self.eat_kw("op") {
                ops.push(self.parse_ch23_op(self.prev_span().0, context)?);
            } else if self.eat_kw("law") {
                laws.push(self.parse_ch23_law(self.prev_span().0, context)?);
            } else if self.eat_kw("hankel_table") {
                if hankel_table.is_some() {
                    return self
                        .err("duplicate `hankel_table` block in `shigure hankel_realization`");
                }
                hankel_table = Some(self.parse_ch23_hankel_table()?);
            } else if self.eat_kw("minimality_check") {
                if minimality_check.is_some() {
                    return self
                        .err("duplicate `minimality_check` block in `shigure hankel_realization`");
                }
                minimality_check = Some(self.parse_ch23_body(
                    self.prev_span().0,
                    "`hankel_realization` `minimality_check`",
                )?);
            } else if self.eat_kw("compare_realizations") {
                if compare_realizations.is_some() {
                    return self.err(
                        "duplicate `compare_realizations` block in `shigure hankel_realization`",
                    );
                }
                compare_realizations = Some(self.parse_ch23_compare(self.prev_span().0)?);
            } else {
                self.reject_conclusion_or_unknown(context)?;
            }
        }
        self.expect_sym("}")?;
        let span = (start, self.prev_end());
        if origins.is_empty() {
            return self.p4_syntax_err(
                span,
                "`shigure hankel_realization` requires at least one `origin` clause",
            );
        }
        if sorts.is_empty() {
            return self.p4_syntax_err(
                span,
                "`shigure hankel_realization` requires at least one `sort` declaration",
            );
        }
        if hankel_table.is_none()
            && minimality_check.is_none()
            && compare_realizations.is_none()
            && !nonlinear_out_of_scope
        {
            return self.p4_syntax_err(
                span,
                "`shigure hankel_realization` requires `hankel_table`, `minimality_check`, `compare_realizations`, or `nonlinear_out_of_scope`",
            );
        }

        Ok(RawHankelRealizationTask {
            name,
            domain,
            origins,
            observed_coords,
            nonlinear_out_of_scope,
            sorts,
            ops,
            laws,
            hankel_table,
            minimality_check,
            compare_realizations,
            span,
        })
    }

    fn parse_ch23_sort(&mut self, start: usize) -> PResult<RawHankelSortDecl, E> {
        let context = "`hankel_realization` `sort`";
        let name = self.ident()?;
        self.reject_forbidden_ident(&name, context)?;
        self.expect_sym("{")?;
        let mut state_dim = None;
        let mut input_dim = None;
        let mut output_dim = None;
        while !self.is_sym("}") {
            self.checkpoint_here()?;
            if self.eat_kw("state_dim") {
                if state_dim.is_some() {
                    return self.err("duplicate `state_dim` in `sort`");
                }
                let val = self.parse_u32_token(context)? as usize;
                self.expect_sym(";")?;
                state_dim = Some(val);
            } else if self.eat_kw("input_dim") {
                if input_dim.is_some() {
                    return self.err("duplicate `input_dim` in `sort`");
                }
                let val = self.parse_u32_token(context)? as usize;
                self.expect_sym(";")?;
                input_dim = Some(val);
            } else if self.eat_kw("output_dim") {
                if output_dim.is_some() {
                    return self.err("duplicate `output_dim` in `sort`");
                }
                let val = self.parse_u32_token(context)? as usize;
                self.expect_sym(";")?;
                output_dim = Some(val);
            } else {
                self.reject_conclusion_or_unknown(context)?;
            }
        }
        self.expect_sym("}")?;
        let span = (start, self.prev_end());
        let Some(state_dim) = state_dim else {
            return self.p4_syntax_err(span, "`sort` requires `state_dim`");
        };
        let Some(input_dim) = input_dim else {
            return self.p4_syntax_err(span, "`sort` requires `input_dim`");
        };
        let Some(output_dim) = output_dim else {
            return self.p4_syntax_err(span, "`sort` requires `output_dim`");
        };
        Ok(RawHankelSortDecl {
            name,
            state_dim,
            input_dim,
            output_dim,
            span,
        })
    }

    fn parse_ch23_op(&mut self, start: usize, context: &str) -> PResult<RawHankelOpDecl, E> {
        let name = self.ident()?;
        self.reject_forbidden_ident(&name, context)?;
        self.expect_sym(":")?;
        let src = self.ident()?;
        self.reject_forbidden_ident(&src, context)?;
        self.expect_sym("->")?;
        let dst = self.ident()?;
        self.reject_forbidden_ident(&dst, context)?;
        self.expect_sym(";")?;
        Ok(RawHankelOpDecl {
            name,
            src,
            dst,
            span: (start, self.prev_end()),
        })
    }

    fn parse_ch23_comb(&mut self, context: &str) -> PResult<Vec<RawHankelLawTerm>, E> {
        let mut terms = Vec::new();
        let mut first = true;
        let mut saw_zero = false;
        loop {
            self.checkpoint_here()?;
            let neg = if first {
                first = false;
                self.eat_sym("-")
            } else if self.eat_sym("+") {
                false
            } else if self.eat_sym("-") {
                true
            } else {
                break;
            };
            let t_start = self.here().0;
            if self.is_sym("[") {
                let path = self.parse_p4_ident_list(context)?;
                terms.push(RawHankelLawTerm {
                    negated: neg,
                    coeff: ShigureScalarLit::Int(BigInt::from(1)),
                    path,
                    span: (t_start, self.prev_end()),
                });
            } else {
                let coeff = self.parse_shigure_scalar_lit()?;
                if matches!(&coeff, ShigureScalarLit::Int(n) if n.is_zero()) && !self.is_sym("*") {
                    if !terms.is_empty() || neg || self.is_sym("+") || self.is_sym("-") {
                        return self.err(format!("unexpected standalone `0` in {context}"));
                    }
                    saw_zero = true;
                    break;
                }
                self.expect_sym("*")?;
                let path = self.parse_p4_ident_list(context)?;
                terms.push(RawHankelLawTerm {
                    negated: neg,
                    coeff,
                    path,
                    span: (t_start, self.prev_end()),
                });
            }
        }
        if terms.is_empty() && !saw_zero {
            return self.err(format!(
                "expected path linear combination or `0` in {context}"
            ));
        }
        Ok(terms)
    }

    fn parse_ch23_law(&mut self, start: usize, context: &str) -> PResult<RawHankelLawDecl, E> {
        let name = self.ident()?;
        self.reject_forbidden_ident(&name, context)?;
        self.expect_sym(":")?;
        let kind = if self.eat_kw("state") {
            HankelLawKind::State
        } else if self.eat_kw("input") {
            HankelLawKind::Input
        } else if self.eat_kw("output") {
            HankelLawKind::Output
        } else if self.eat_kw("io") {
            HankelLawKind::Io
        } else {
            return self.err(format!(
                "expected `state`, `input`, `output`, or `io` for law `{}`",
                name.name
            ));
        };
        let src = self.ident()?;
        self.reject_forbidden_ident(&src, context)?;
        self.expect_sym("->")?;
        let dst = self.ident()?;
        self.reject_forbidden_ident(&dst, context)?;
        self.expect_sym(":")?;
        let mut terms = self.parse_ch23_comb(context)?;
        if self.eat_sym("=") {
            let rhs = self.parse_ch23_comb(context)?;
            for mut t in rhs {
                t.negated = !t.negated;
                terms.push(t);
            }
        }
        self.expect_sym(";")?;
        Ok(RawHankelLawDecl {
            name,
            kind,
            src,
            dst,
            terms,
            span: (start, self.prev_end()),
        })
    }

    fn parse_ch23_matrix(&mut self) -> PResult<Vec<Vec<RawMemberCoordValue>>, E> {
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
        Ok(rows)
    }

    fn parse_ch23_hankel_table(&mut self) -> PResult<Vec<RawHankelTableEntry>, E> {
        let context = "`hankel_realization` `hankel_table`";
        self.expect_sym("{")?;
        let mut entries = Vec::new();
        while !self.is_sym("}") {
            self.checkpoint_here()?;
            if self.eat_kw("entry") {
                let e_start = self.prev_span().0;
                let path = self.parse_p4_ident_list(context)?;
                self.expect_sym(":")?;
                let src = self.ident()?;
                self.reject_forbidden_ident(&src, context)?;
                self.expect_sym("->")?;
                let dst = self.ident()?;
                self.reject_forbidden_ident(&dst, context)?;
                self.expect_sym("=")?;
                let matrix = self.parse_ch23_matrix()?;
                self.expect_sym(";")?;
                entries.push(RawHankelTableEntry {
                    path,
                    src,
                    dst,
                    matrix,
                    span: (e_start, self.prev_end()),
                });
            } else {
                self.reject_conclusion_or_unknown(context)?;
            }
        }
        self.expect_sym("}")?;
        Ok(entries)
    }

    fn parse_ch23_body(
        &mut self,
        start: usize,
        context: &str,
    ) -> PResult<RawHankelRealizationBody, E> {
        self.expect_sym("{")?;
        let mut inputs = Vec::new();
        let mut outputs = Vec::new();
        let mut op_matrices = Vec::new();
        while !self.is_sym("}") {
            self.checkpoint_here()?;
            if self.eat_kw("input") {
                let a_start = self.prev_span().0;
                let s = self.ident()?;
                self.reject_forbidden_ident(&s, context)?;
                self.expect_sym("=")?;
                let mat = self.parse_ch23_matrix()?;
                self.expect_sym(";")?;
                inputs.push((s, mat, (a_start, self.prev_end())));
            } else if self.eat_kw("output") {
                let a_start = self.prev_span().0;
                let s = self.ident()?;
                self.reject_forbidden_ident(&s, context)?;
                self.expect_sym("=")?;
                let mat = self.parse_ch23_matrix()?;
                self.expect_sym(";")?;
                outputs.push((s, mat, (a_start, self.prev_end())));
            } else if self.eat_kw("op_matrix") {
                let a_start = self.prev_span().0;
                let op = self.ident()?;
                self.reject_forbidden_ident(&op, context)?;
                self.expect_sym("=")?;
                let mat = self.parse_ch23_matrix()?;
                self.expect_sym(";")?;
                op_matrices.push((op, mat, (a_start, self.prev_end())));
            } else {
                self.reject_conclusion_or_unknown(context)?;
            }
        }
        self.expect_sym("}")?;
        Ok(RawHankelRealizationBody {
            inputs,
            outputs,
            op_matrices,
            span: (start, self.prev_end()),
        })
    }

    fn parse_ch23_compare(&mut self, start: usize) -> PResult<RawHankelCompareSpec, E> {
        let context = "`hankel_realization` `compare_realizations`";
        self.expect_sym("{")?;
        let mut left = None;
        let mut right = None;
        while !self.is_sym("}") {
            self.checkpoint_here()?;
            if self.eat_kw("left") {
                if left.is_some() {
                    return self.err("duplicate `left` block in `compare_realizations`");
                }
                left = Some(
                    self.parse_ch23_body(self.prev_span().0, "`compare_realizations` `left`")?,
                );
            } else if self.eat_kw("right") {
                if right.is_some() {
                    return self.err("duplicate `right` block in `compare_realizations`");
                }
                right = Some(
                    self.parse_ch23_body(self.prev_span().0, "`compare_realizations` `right`")?,
                );
            } else {
                self.reject_conclusion_or_unknown(context)?;
            }
        }
        self.expect_sym("}")?;
        let span = (start, self.prev_end());
        let (Some(left), Some(right)) = (left, right) else {
            return self.p4_syntax_err(
                span,
                "`compare_realizations` requires both `left` and `right`",
            );
        };
        Ok(RawHankelCompareSpec { left, right, span })
    }
}
