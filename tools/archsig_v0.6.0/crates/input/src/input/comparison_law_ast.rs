//! Law AST 構文木（`crate::law::ast::*`）の `ControlledEq` 実装。
//!
//! `comparison.rs` の肥大化を避け、全フィールド比較を `Checkpoint::TableComparison` と
//! `stacker::maybe_grow`（`Comparison::eq` 経由）で中断可能かつスタック安全に照合する。

use super::BundleError;
use super::comparison::{Comparison, ControlledEq};

impl ControlledEq for crate::law::ast::Ident {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.name, &other.name)?;
        c.eq(&self.span, &other.span)?;
        c.eq(&self.tok, &other.tok)?;
        Ok(())
    }
}
impl ControlledEq for crate::law::ast::QName {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.parts, &other.parts)?;
        Ok(())
    }
}
impl ControlledEq for crate::law::ast::Field {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.name, &other.name)?;
        c.eq(&self.ty, &other.ty)?;
        Ok(())
    }
}
impl ControlledEq for crate::law::ast::Arm {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.pattern, &other.pattern)?;
        c.eq(&self.body, &other.body)?;
        Ok(())
    }
}
impl ControlledEq for crate::law::ast::Expr {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        c.eq(&self.kind, &other.kind)?;
        c.eq(&self.span, &other.span)?;
        Ok(())
    }
}
impl ControlledEq for crate::law::ast::TypeAst {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        match (self, other) {
            (Self::Builtin(a0, a1), Self::Builtin(b0, b1)) => {
                c.eq(a0, b0)?;
                c.eq(a1, b1)?;
                Ok(())
            }
            (
                Self::Fp {
                    modulus: a0,
                    span: a1,
                },
                Self::Fp {
                    modulus: b0,
                    span: b1,
                },
            ) => {
                c.eq(a0, b0)?;
                c.eq(a1, b1)?;
                Ok(())
            }
            (
                Self::Named {
                    name: a0,
                    index: a1,
                    span: a2,
                },
                Self::Named {
                    name: b0,
                    index: b1,
                    span: b2,
                },
            ) => {
                c.eq(a0, b0)?;
                c.eq(a1, b1)?;
                c.eq(a2, b2)?;
                Ok(())
            }
            (Self::Tuple(a0, a1), Self::Tuple(b0, b1)) => {
                c.eq(a0, b0)?;
                c.eq(a1, b1)?;
                Ok(())
            }
            (Self::List(a0, a1), Self::List(b0, b1)) => {
                c.eq(a0, b0)?;
                c.eq(a1, b1)?;
                Ok(())
            }
            (Self::Set(a0, a1), Self::Set(b0, b1)) => {
                c.eq(a0, b0)?;
                c.eq(a1, b1)?;
                Ok(())
            }
            (Self::Option(a0, a1), Self::Option(b0, b1)) => {
                c.eq(a0, b0)?;
                c.eq(a1, b1)?;
                Ok(())
            }
            (Self::Map(a0, a1, a2), Self::Map(b0, b1, b2)) => {
                c.eq(a0, b0)?;
                c.eq(a1, b1)?;
                c.eq(a2, b2)?;
                Ok(())
            }
            (Self::Term(a0, a1, a2), Self::Term(b0, b1, b2)) => {
                c.eq(a0, b0)?;
                c.eq(a1, b1)?;
                c.eq(a2, b2)?;
                Ok(())
            }
            (Self::Path(a0, a1, a2), Self::Path(b0, b1, b2)) => {
                c.eq(a0, b0)?;
                c.eq(a1, b1)?;
                c.eq(a2, b2)?;
                Ok(())
            }
            _ => c.mismatch(),
        }
    }
}
impl ControlledEq for crate::law::ast::Pattern {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        match (self, other) {
            (Self::Wild(a0), Self::Wild(b0)) => {
                c.eq(a0, b0)?;
                Ok(())
            }
            (Self::Name(a0), Self::Name(b0)) => {
                c.eq(a0, b0)?;
                Ok(())
            }
            (
                Self::Ctor {
                    name: a0,
                    args: a1,
                    span: a2,
                },
                Self::Ctor {
                    name: b0,
                    args: b1,
                    span: b2,
                },
            ) => {
                c.eq(a0, b0)?;
                c.eq(a1, b1)?;
                c.eq(a2, b2)?;
                Ok(())
            }
            _ => c.mismatch(),
        }
    }
}
impl ControlledEq for crate::law::ast::QuantSplit {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        match (self, other) {
            (
                Self::Fixed {
                    domain: a0,
                    body: a1,
                },
                Self::Fixed {
                    domain: b0,
                    body: b1,
                },
            ) => {
                c.eq(a0, b0)?;
                c.eq(a1, b1)?;
                Ok(())
            }
            (Self::Candidates(a0), Self::Candidates(b0)) => {
                c.eq(a0, b0)?;
                Ok(())
            }
            _ => c.mismatch(),
        }
    }
}
impl ControlledEq for crate::law::ast::QuantDomain {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        match (self, other) {
            (Self::In(a0), Self::In(b0)) => {
                c.eq(a0, b0)?;
                Ok(())
            }
            (Self::Type(a0), Self::Type(b0)) => {
                c.eq(a0, b0)?;
                Ok(())
            }
            _ => c.mismatch(),
        }
    }
}
impl ControlledEq for crate::law::ast::ExprKind {
    fn compare(&self, other: &Self, c: &mut Comparison<'_>) -> Result<(), BundleError> {
        match (self, other) {
            (
                Self::Let {
                    name: a0,
                    value: a1,
                    body: a2,
                },
                Self::Let {
                    name: b0,
                    value: b1,
                    body: b2,
                },
            ) => {
                c.eq(a0, b0)?;
                c.eq(a1, b1)?;
                c.eq(a2, b2)?;
                Ok(())
            }
            (
                Self::If {
                    cond: a0,
                    then_branch: a1,
                    else_branch: a2,
                },
                Self::If {
                    cond: b0,
                    then_branch: b1,
                    else_branch: b2,
                },
            ) => {
                c.eq(a0, b0)?;
                c.eq(a1, b1)?;
                c.eq(a2, b2)?;
                Ok(())
            }
            (
                Self::Match {
                    scrutinee: a0,
                    arms: a1,
                },
                Self::Match {
                    scrutinee: b0,
                    arms: b1,
                },
            ) => {
                c.eq(a0, b0)?;
                c.eq(a1, b1)?;
                Ok(())
            }
            (
                Self::Quant {
                    kind: a0,
                    var: a1,
                    split: a2,
                },
                Self::Quant {
                    kind: b0,
                    var: b1,
                    split: b2,
                },
            ) => {
                c.eq(a0, b0)?;
                c.eq(a1, b1)?;
                c.eq(a2, b2)?;
                Ok(())
            }
            (
                Self::Binary {
                    op: a0,
                    lhs: a1,
                    rhs: a2,
                },
                Self::Binary {
                    op: b0,
                    lhs: b1,
                    rhs: b2,
                },
            ) => {
                c.eq(a0, b0)?;
                c.eq(a1, b1)?;
                c.eq(a2, b2)?;
                Ok(())
            }
            (
                Self::Unary {
                    op: a0,
                    operand: a1,
                },
                Self::Unary {
                    op: b0,
                    operand: b1,
                },
            ) => {
                c.eq(a0, b0)?;
                c.eq(a1, b1)?;
                Ok(())
            }
            (Self::Dotted(a0), Self::Dotted(b0)) => {
                c.eq(a0, b0)?;
                Ok(())
            }
            (Self::Field { base: a0, name: a1 }, Self::Field { base: b0, name: b1 }) => {
                c.eq(a0, b0)?;
                c.eq(a1, b1)?;
                Ok(())
            }
            (
                Self::Index {
                    base: a0,
                    index: a1,
                    index_span: a2,
                    dot_tok: a3,
                },
                Self::Index {
                    base: b0,
                    index: b1,
                    index_span: b2,
                    dot_tok: b3,
                },
            ) => {
                c.eq(a0, b0)?;
                c.eq(a1, b1)?;
                c.eq(a2, b2)?;
                c.eq(a3, b3)?;
                Ok(())
            }
            (
                Self::Call {
                    callee: a0,
                    args: a1,
                },
                Self::Call {
                    callee: b0,
                    args: b1,
                },
            ) => {
                c.eq(a0, b0)?;
                c.eq(a1, b1)?;
                Ok(())
            }
            (
                Self::With {
                    base: a0,
                    updates: a1,
                },
                Self::With {
                    base: b0,
                    updates: b1,
                },
            ) => {
                c.eq(a0, b0)?;
                c.eq(a1, b1)?;
                Ok(())
            }
            (Self::ThenOp, Self::ThenOp) => Ok(()),
            (Self::Int(a0), Self::Int(b0)) => {
                c.eq(a0, b0)?;
                Ok(())
            }
            (Self::Str(a0), Self::Str(b0)) => {
                c.eq(a0, b0)?;
                Ok(())
            }
            (Self::Bool(a0), Self::Bool(b0)) => {
                c.eq(a0, b0)?;
                Ok(())
            }
            (Self::Unit, Self::Unit) => Ok(()),
            (Self::Group(a0), Self::Group(b0)) => {
                c.eq(a0, b0)?;
                Ok(())
            }
            (Self::Tuple(a0), Self::Tuple(b0)) => {
                c.eq(a0, b0)?;
                Ok(())
            }
            (Self::ListLit { ty: a0, items: a1 }, Self::ListLit { ty: b0, items: b1 }) => {
                c.eq(a0, b0)?;
                c.eq(a1, b1)?;
                Ok(())
            }
            (Self::SetLit { ty: a0, items: a1 }, Self::SetLit { ty: b0, items: b1 }) => {
                c.eq(a0, b0)?;
                c.eq(a1, b1)?;
                Ok(())
            }
            (
                Self::Comprehension {
                    list: a4,
                    elem: a0,
                    var: a1,
                    domain: a2,
                    filter: a3,
                },
                Self::Comprehension {
                    list: b4,
                    elem: b0,
                    var: b1,
                    domain: b2,
                    filter: b3,
                },
            ) => {
                c.eq(a0, b0)?;
                c.eq(a1, b1)?;
                c.eq(a2, b2)?;
                c.eq(a3, b3)?;
                c.eq(a4, b4)?;
                Ok(())
            }
            (Self::None(a0), Self::None(b0)) => {
                c.eq(a0, b0)?;
                Ok(())
            }
            (Self::Some(a0), Self::Some(b0)) => {
                c.eq(a0, b0)?;
                Ok(())
            }
            (
                Self::Fn {
                    params: a0,
                    body: a1,
                },
                Self::Fn {
                    params: b0,
                    body: b1,
                },
            ) => {
                c.eq(a0, b0)?;
                c.eq(a1, b1)?;
                Ok(())
            }
            (
                Self::Family {
                    name: a0,
                    owner: a1,
                },
                Self::Family {
                    name: b0,
                    owner: b1,
                },
            ) => {
                c.eq(a0, b0)?;
                c.eq(a1, b1)?;
                Ok(())
            }
            _ => c.mismatch(),
        }
    }
}
