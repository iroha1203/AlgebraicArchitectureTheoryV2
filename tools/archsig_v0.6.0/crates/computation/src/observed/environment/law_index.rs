//! CheckedLaw から構築する不変 AST 索引（宣言範囲・enclosing match・lexical binder）。
use super::*;
use archsig_input::law::{
    CheckedLaw,
    ast::{QuantDomain, QuantSplit},
    model::Declaration,
};

pub(super) struct MatchEntry {
    pub(super) id: usize,
    pub(super) span_start: usize,
    pub(super) arms: Vec<(usize, (usize, usize))>,
}

pub(super) enum BinderKind {
    Quant {
        id: usize,
        body_span: (usize, usize),
        type_domain: Option<Type>,
    },
    Comprehension {
        id: usize,
        spans: Vec<(usize, usize)>,
    },
    Let {
        value_id: usize,
        body_span: (usize, usize),
    },
}

pub(super) struct BinderEntry {
    pub(super) span_start: usize,
    pub(super) name: String,
    pub(super) kind: BinderKind,
}

pub(crate) struct LawIndex {
    declarations: Vec<((usize, usize), String)>,
    declarations_disjoint: bool,
    matches: Vec<MatchEntry>,
    binders: Vec<BinderEntry>,
}

impl LawIndex {
    pub(crate) fn new(law: &CheckedLaw, control: &Control) -> Result<Self, Signal> {
        let mut declarations: Vec<((usize, usize), String)> = law
            .declarations()
            .values()
            .map(|d| (d.span, d.name.clone()))
            .collect();
        declarations.sort_by_key(|(span, _)| *span);
        let declarations_disjoint = declarations.windows(2).all(|w| w[0].0.1 < w[1].0.0);

        let exprs = law.exprs();
        let expressions = &law.program().expressions;
        let quant_types = law.quantifier_types();
        let mut matches = Vec::new();
        let mut binders = Vec::new();

        for (id, expression) in exprs.iter().enumerate() {
            control.checkpoint(Checkpoint::FiniteIteration)?;
            let is_registered =
                law.expr_type(id).is_some() && expressions.get(&expression.span) == Some(&id);
            if !is_registered {
                continue;
            }
            match &expression.kind {
                ExprKind::Match { arms, .. } => {
                    let arm_spans = arms
                        .iter()
                        .enumerate()
                        .map(|(arm, branch)| (arm, exprs[branch.body].span))
                        .collect();
                    matches.push(MatchEntry {
                        id,
                        span_start: expression.span.0,
                        arms: arm_spans,
                    });
                }
                ExprKind::Quant {
                    var,
                    split: QuantSplit::Fixed { domain, body },
                    ..
                } => {
                    let type_domain = match domain {
                        QuantDomain::Type(_) => quant_types.get(id).and_then(|ty| ty.clone()),
                        QuantDomain::In(_) => None,
                    };
                    binders.push(BinderEntry {
                        span_start: expression.span.0,
                        name: var.name.clone(),
                        kind: BinderKind::Quant {
                            id,
                            body_span: exprs[*body].span,
                            type_domain,
                        },
                    });
                }
                ExprKind::Comprehension {
                    elem, var, filter, ..
                } => {
                    let spans = std::iter::once(*elem)
                        .chain(*filter)
                        .map(|child| exprs[child].span)
                        .collect();
                    binders.push(BinderEntry {
                        span_start: expression.span.0,
                        name: var.name.clone(),
                        kind: BinderKind::Comprehension { id, spans },
                    });
                }
                ExprKind::Let { name, value, body } => {
                    let body_span = exprs[*body].span;
                    let rhs_span = exprs[*value].span;
                    if law.expr_type(*value).is_some()
                        && law.expr_type(*body).is_some()
                        && expressions.get(&body_span) == Some(body)
                        && expressions.get(&rhs_span) == Some(value)
                    {
                        binders.push(BinderEntry {
                            span_start: expression.span.0,
                            name: name.name.clone(),
                            kind: BinderKind::Let {
                                value_id: *value,
                                body_span,
                            },
                        });
                    }
                }
                _ => {}
            }
        }
        matches.sort_by_key(|entry| entry.span_start);
        Ok(Self {
            declarations,
            declarations_disjoint,
            matches,
            binders,
        })
    }

    pub(super) fn owning_declaration<'a>(
        &self,
        span: (usize, usize),
        law: &'a CheckedLaw,
    ) -> Result<&'a Declaration, ValidationFailure> {
        if self.declarations_disjoint {
            let idx = self
                .declarations
                .partition_point(|(d_span, _)| d_span.0 <= span.0);
            if let Some((d_span, name)) = idx.checked_sub(1).and_then(|i| self.declarations.get(i))
                && d_span.0 <= span.0
                && span.1 <= d_span.1
            {
                return Ok(&law.declarations()[name]);
            }
            return Err(internal!("原式を所有する宣言がない").into());
        }
        let mut found = None;
        for (d_span, name) in &self.declarations {
            if d_span.0 <= span.0 && span.1 <= d_span.1 {
                if found.is_some() {
                    return Err(internal!("原式を所有する宣言が一意でない").into());
                }
                found = Some(&law.declarations()[name]);
            }
        }
        found.ok_or_else(|| internal!("原式を所有する宣言がない").into())
    }

    pub(super) fn enclosing_matches(&self, span: (usize, usize)) -> Vec<(usize, usize)> {
        if self.matches.is_empty() {
            return Vec::new();
        }
        let mut result = Vec::new();
        for entry in &self.matches {
            if entry.span_start > span.0 {
                break;
            }
            for &(arm, body_span) in &entry.arms {
                if body_span.0 <= span.0 && span.1 <= body_span.1 {
                    result.push((entry.id, arm));
                }
            }
        }
        result
    }

    pub(super) fn is_lexical_empty(&self) -> bool {
        self.binders.is_empty() && self.matches.is_empty()
    }

    pub(super) fn binders(&self) -> &[BinderEntry] {
        &self.binders
    }
}
