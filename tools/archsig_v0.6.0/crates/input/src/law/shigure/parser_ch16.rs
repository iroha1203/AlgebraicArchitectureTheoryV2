//! `shigure integer_obstruction` 宣言（AAT 第16章 §16.12・付録 C §C.5–C.7）の構文解析。

use super::ast_ch16::*;
use super::ast_phase3::RawMemberCoordValue;
use super::parser::PResult;
use super::*;
use crate::law::parser::Parser;
use archsig_common::json::InputError;

impl<E: InputError> Parser<E> {
    pub(super) fn parse_shigure_integer_obstruction(
        &mut self,
        start: usize,
    ) -> PResult<RawIntObsTask, E> {
        let context = "`shigure integer_obstruction`";
        self.expect_kw("integer_obstruction")?;
        let name = self.ident()?;
        self.reject_forbidden_ident(&name, context)?;
        self.expect_sym("{")?;

        let mut domain: Option<RawCoeffDomain> = None;
        let mut origins = Vec::new();
        let mut observed_coords = Vec::new();
        let mut complex: Option<RawIntObsComplexSpec> = None;
        let mut target_complex: Option<RawIntObsComplexSpec> = None;
        let mut repair_check: Option<RawIntObsRepairCheckSpec> = None;
        let mut zero_reflection: Option<RawIntObsZeroReflectionSpec> = None;
        let mut period_bound: Option<RawIntObsPeriodBoundSpec> = None;

        while !self.is_sym("}") {
            self.checkpoint_here()?;
            if self.eat_kw("domain") {
                if domain.is_some() {
                    return self.err("duplicate `domain` clause in `shigure integer_obstruction`");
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
                observed_coords.push(RawIntObsCoordSpec {
                    id,
                    value,
                    span: (c_start, self.prev_end()),
                });
            } else if self.eat_kw("complex") {
                if complex.is_some() {
                    return self.err("duplicate `complex` block in `shigure integer_obstruction`");
                }
                complex = Some(self.parse_ch16_complex(self.prev_span().0, "`complex`")?);
            } else if self.eat_kw("target_complex") {
                if target_complex.is_some() {
                    return self
                        .err("duplicate `target_complex` block in `shigure integer_obstruction`");
                }
                target_complex =
                    Some(self.parse_ch16_complex(self.prev_span().0, "`target_complex`")?);
            } else if self.eat_kw("repair_check") {
                if repair_check.is_some() {
                    return self
                        .err("duplicate `repair_check` block in `shigure integer_obstruction`");
                }
                repair_check = Some(self.parse_ch16_repair_check(self.prev_span().0)?);
            } else if self.eat_kw("zero_reflection") {
                if zero_reflection.is_some() {
                    return self
                        .err("duplicate `zero_reflection` block in `shigure integer_obstruction`");
                }
                zero_reflection = Some(self.parse_ch16_zero_reflection(self.prev_span().0)?);
            } else if self.eat_kw("period_bound") {
                if period_bound.is_some() {
                    return self
                        .err("duplicate `period_bound` block in `shigure integer_obstruction`");
                }
                period_bound = Some(self.parse_ch16_period_bound(self.prev_span().0)?);
            } else {
                self.reject_conclusion_or_unknown(context)?;
            }
        }
        self.expect_sym("}")?;
        let span = (start, self.prev_end());

        if origins.is_empty() {
            return self.p4_syntax_err(
                span,
                "`shigure integer_obstruction` requires at least one `origin` clause",
            );
        }
        let Some(complex) = complex else {
            return self.p4_syntax_err(
                span,
                "`shigure integer_obstruction` requires a `complex` block",
            );
        };
        if repair_check.is_none() && zero_reflection.is_none() && period_bound.is_none() {
            return self.p4_syntax_err(
                span,
                "`shigure integer_obstruction` requires `repair_check`, `zero_reflection`, or `period_bound`",
            );
        }

        Ok(RawIntObsTask {
            name,
            domain,
            origins,
            observed_coords,
            complex,
            target_complex,
            repair_check,
            zero_reflection,
            period_bound,
            span,
        })
    }

    fn parse_ch16_matrix(&mut self) -> PResult<Vec<Vec<RawMemberCoordValue>>, E> {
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

    fn parse_ch16_dims(&mut self, context: &str) -> PResult<Vec<usize>, E> {
        self.expect_sym("[")?;
        let mut dims = Vec::new();
        if !self.is_sym("]") {
            loop {
                self.checkpoint_here()?;
                let d = self.parse_u32_token(context)? as usize;
                dims.push(d);
                if !self.eat_sym(",") {
                    break;
                }
            }
        }
        self.expect_sym("]")?;
        Ok(dims)
    }

    fn parse_ch16_complex(
        &mut self,
        start: usize,
        block_label: &str,
    ) -> PResult<RawIntObsComplexSpec, E> {
        let context = format!("`integer_obstruction` {block_label}");
        let name = self.ident()?;
        self.reject_forbidden_ident(&name, &context)?;
        self.expect_sym("{")?;
        let mut dims: Option<Vec<usize>> = None;
        let mut diffs = Vec::new();
        while !self.is_sym("}") {
            self.checkpoint_here()?;
            if self.eat_kw("dims") {
                if dims.is_some() {
                    return self.err(format!("duplicate `dims` in {context}"));
                }
                let parsed = self.parse_ch16_dims(&context)?;
                self.expect_sym(";")?;
                dims = Some(parsed);
            } else if self.eat_kw("diff") {
                let d_start = self.prev_span().0;
                let degree = self.parse_u32_token(&context)? as usize;
                self.expect_sym("=")?;
                let matrix = self.parse_ch16_matrix()?;
                self.expect_sym(";")?;
                diffs.push(RawIntObsDiffSpec {
                    degree,
                    matrix,
                    span: (d_start, self.prev_end()),
                });
            } else {
                self.reject_conclusion_or_unknown(&context)?;
            }
        }
        self.expect_sym("}")?;
        let span = (start, self.prev_end());
        let Some(dims) = dims else {
            return self.p4_syntax_err(span, &format!("{context} requires `dims`"));
        };
        Ok(RawIntObsComplexSpec {
            name,
            dims,
            diffs,
            span,
        })
    }

    fn parse_ch16_repair_check(&mut self, start: usize) -> PResult<RawIntObsRepairCheckSpec, E> {
        let context = "`integer_obstruction` `repair_check`";
        self.expect_sym("{")?;
        let mut degree: Option<usize> = None;
        let mut cocycle: Option<Vec<RawMemberCoordValue>> = None;
        while !self.is_sym("}") {
            self.checkpoint_here()?;
            if self.eat_kw("degree") {
                if degree.is_some() {
                    return self.err("duplicate `degree` in `repair_check`");
                }
                let val = self.parse_u32_token(context)? as usize;
                self.expect_sym(";")?;
                degree = Some(val);
            } else if self.eat_kw("cocycle") {
                if cocycle.is_some() {
                    return self.err("duplicate `cocycle` in `repair_check`");
                }
                let vec = self.parse_p4_coord_value_list()?;
                self.expect_sym(";")?;
                cocycle = Some(vec);
            } else {
                self.reject_conclusion_or_unknown(context)?;
            }
        }
        self.expect_sym("}")?;
        let span = (start, self.prev_end());
        let Some(degree) = degree else {
            return self.p4_syntax_err(span, "`repair_check` requires `degree`");
        };
        let Some(cocycle) = cocycle else {
            return self.p4_syntax_err(span, "`repair_check` requires `cocycle`");
        };
        Ok(RawIntObsRepairCheckSpec {
            degree,
            cocycle,
            span,
        })
    }

    fn parse_ch16_zero_reflection(
        &mut self,
        start: usize,
    ) -> PResult<RawIntObsZeroReflectionSpec, E> {
        let context = "`integer_obstruction` `zero_reflection`";
        self.expect_sym("{")?;
        let mut degree: Option<usize> = None;
        let mut maps = Vec::new();
        while !self.is_sym("}") {
            self.checkpoint_here()?;
            if self.eat_kw("degree") {
                if degree.is_some() {
                    return self.err("duplicate `degree` in `zero_reflection`");
                }
                let val = self.parse_u32_token(context)? as usize;
                self.expect_sym(";")?;
                degree = Some(val);
            } else if self.eat_kw("map") {
                let m_start = self.prev_span().0;
                let k = self.parse_u32_token(context)? as usize;
                self.expect_sym("=")?;
                let matrix = self.parse_ch16_matrix()?;
                self.expect_sym(";")?;
                maps.push(RawIntObsMapSpec {
                    degree: k,
                    matrix,
                    span: (m_start, self.prev_end()),
                });
            } else {
                self.reject_conclusion_or_unknown(context)?;
            }
        }
        self.expect_sym("}")?;
        let span = (start, self.prev_end());
        let Some(degree) = degree else {
            return self.p4_syntax_err(span, "`zero_reflection` requires `degree`");
        };
        if maps.is_empty() {
            return self.p4_syntax_err(span, "`zero_reflection` requires at least one `map`");
        }
        Ok(RawIntObsZeroReflectionSpec { degree, maps, span })
    }

    fn parse_ch16_period_bound(&mut self, start: usize) -> PResult<RawIntObsPeriodBoundSpec, E> {
        let context = "`integer_obstruction` `period_bound`";
        self.expect_sym("{")?;
        let mut degree: Option<usize> = None;
        let mut cocycle: Option<Vec<RawMemberCoordValue>> = None;
        let mut cycle_basis: Option<Vec<Vec<RawMemberCoordValue>>> = None;
        while !self.is_sym("}") {
            self.checkpoint_here()?;
            if self.eat_kw("degree") {
                if degree.is_some() {
                    return self.err("duplicate `degree` in `period_bound`");
                }
                let val = self.parse_u32_token(context)? as usize;
                self.expect_sym(";")?;
                degree = Some(val);
            } else if self.eat_kw("cocycle") {
                if cocycle.is_some() {
                    return self.err("duplicate `cocycle` in `period_bound`");
                }
                let vec = self.parse_p4_coord_value_list()?;
                self.expect_sym(";")?;
                cocycle = Some(vec);
            } else if self.eat_kw("cycle_basis") {
                if cycle_basis.is_some() {
                    return self.err("duplicate `cycle_basis` in `period_bound`");
                }
                let mat = self.parse_ch16_matrix()?;
                self.expect_sym(";")?;
                cycle_basis = Some(mat);
            } else {
                self.reject_conclusion_or_unknown(context)?;
            }
        }
        self.expect_sym("}")?;
        let span = (start, self.prev_end());
        let Some(degree) = degree else {
            return self.p4_syntax_err(span, "`period_bound` requires `degree`");
        };
        Ok(RawIntObsPeriodBoundSpec {
            degree,
            cocycle,
            cycle_basis,
            span,
        })
    }
}
