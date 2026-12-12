//! 共通識別子・参照・型式 AST（`definitions.md §1.2, §2`）。

use crate::span::Span;
use num_bigint::{BigInt, BigUint};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ident {
    pub name: String,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeRef {
    pub segments: Vec<String>,
    pub span: Span,
}

impl TypeRef {
    pub fn joined(&self) -> String {
        self.segments.join(".")
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeclRef {
    pub module: Option<String>,
    pub name: String,
    pub span: Span,
}

impl DeclRef {
    pub fn joined(&self) -> String {
        match &self.module {
            Some(m) => format!("{m}.{}", self.name),
            None => self.name.clone(),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FieldPath {
    pub type_ref: TypeRef,
    pub field: String,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OwnerVar {
    SelfOwner,
    Ident(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Param {
    pub name: String,
    pub ty: TypeExpr,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PrimitiveType {
    Unit,
    Bool,
    Text,
    Z,
    Q,
    Fp(BigUint),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TypeExprKind {
    Primitive(PrimitiveType),
    Ref(TypeRef),
    Owned {
        target: TypeRef,
        owner: OwnerVar,
    },
    Tuple(Vec<TypeExpr>),
    List(Box<TypeExpr>),
    Set(Box<TypeExpr>),
    Option(Box<TypeExpr>),
    Map(Box<TypeExpr>, Box<TypeExpr>),
    Fn {
        params: Vec<TypeExpr>,
        ret: Box<TypeExpr>,
    },
    Named(TypeRef),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeExpr {
    pub kind: TypeExprKind,
    pub span: Span,
}

/// 統一 DSL で用いる有理数・整数定数（`cost`・`observe_cost`・数値リテラル）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RatOrIntLit {
    Int(BigInt),
    Rat { num: BigInt, den: BigInt },
}

/// 素体元リテラル `value mod modulus`。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FpLit {
    pub value: BigInt,
    pub modulus: BigUint,
}
