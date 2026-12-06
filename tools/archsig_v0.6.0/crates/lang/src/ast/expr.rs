//! 純粋式（`Expr`）およびパターン（`Pattern`）AST（`law.md §3`）。

use crate::ast::types::{DeclRef, FpLit, TypeExpr, TypeRef};
use crate::span::Span;
use num_bigint::{BigInt, BigUint};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinaryOp {
    Implies,
    Or,
    And,
    Eq,
    NotEq,
    Lt,
    LtEq,
    Gt,
    GtEq,
    In,
    Add,
    Sub,
    Mul,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnaryOp {
    Not,
    Neg,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QuantKind {
    Forall,
    Exists,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum QuantDomain {
    Collection(Box<Expr>),
    Type(TypeExpr),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PatternKind {
    Wildcard,
    Unit,
    Bool(bool),
    String(String),
    Int(BigInt),
    Rat { num: BigInt, den: BigInt },
    Fp(FpLit),
    None,
    Some(Box<Pattern>),
    Tuple(Vec<Pattern>),
    Ctor { path: TypeRef, args: Vec<Pattern> },
    Var(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pattern {
    pub kind: PatternKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MatchArm {
    pub pattern: Pattern,
    pub body: Expr,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExprKind {
    Unit,
    Bool(bool),
    String(String),
    Int(BigInt),
    Rat {
        num: BigInt,
        den: BigInt,
    },
    Fp(FpLit),
    None,
    Some(Box<Expr>),
    Var(String),
    Ctor(TypeRef),
    QualDecl(DeclRef),
    Annotated {
        expr: Box<Expr>,
        ty: TypeExpr,
    },
    Tuple(Vec<Expr>),
    ListLit(Vec<Expr>),
    ListComp {
        elem: Box<Expr>,
        var: String,
        iter: Box<Expr>,
        filter: Option<Box<Expr>>,
    },
    SetLit(Vec<Expr>),
    SetComp {
        elem: Box<Expr>,
        var: String,
        iter: Box<Expr>,
        filter: Option<Box<Expr>>,
    },
    OwnedAll {
        target: TypeRef,
        owner: Box<Expr>,
    },
    Count(Box<Expr>),
    Sum(Box<Expr>),
    Rem {
        expr: Box<Expr>,
        modulus: BigUint,
    },
    FieldAccess {
        target: Box<Expr>,
        field: String,
        primed: bool,
    },
    TupleIndex {
        target: Box<Expr>,
        index: usize,
    },
    Call {
        callee: Box<Expr>,
        args: Vec<Expr>,
    },
    Index {
        target: Box<Expr>,
        index: Box<Expr>,
    },
    Pow {
        base: Box<Expr>,
        exp: u32,
    },
    Unary {
        op: UnaryOp,
        expr: Box<Expr>,
    },
    Binary {
        op: BinaryOp,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
    },
    Let {
        name: String,
        value: Box<Expr>,
        body: Box<Expr>,
    },
    If {
        cond: Box<Expr>,
        then_branch: Box<Expr>,
        else_branch: Box<Expr>,
    },
    Match {
        scrutinee: Box<Expr>,
        arms: Vec<MatchArm>,
    },
    Quant {
        kind: QuantKind,
        var: String,
        domain: QuantDomain,
        body: Box<Expr>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}
