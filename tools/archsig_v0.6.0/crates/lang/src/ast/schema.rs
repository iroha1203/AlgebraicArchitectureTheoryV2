//! Schema DSL（`*.atoms`）AST（`definitions.md §3`）。

use crate::ast::types::{FieldPath, TypeExpr, TypeRef};
use crate::span::Span;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SchemaFile {
    pub schemas: Vec<SchemaDecl>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SchemaDecl {
    pub doc_comments: Vec<String>,
    pub name: String,
    pub version: u64,
    pub uses: Vec<SchemaUse>,
    pub items: Vec<SchemaItem>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SchemaUse {
    pub target: String,
    pub alias: Option<String>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SchemaItem {
    Entity(EntityDecl),
    Arrow(ArrowDecl),
    Data(DataDecl),
    Align(AlignDecl),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OwnerClause {
    pub param_name: String,
    pub owner_type: TypeRef,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EntityDecl {
    pub doc_comments: Vec<String>,
    pub name: String,
    pub owned_by: Option<OwnerClause>,
    pub meaning: Option<String>,
    pub fields: Vec<FieldDecl>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ArrowDecl {
    pub doc_comments: Vec<String>,
    pub name: String,
    pub owned_by: OwnerClause,
    pub meaning: Option<String>,
    pub from: TypeRef,
    pub to: TypeRef,
    pub fields: Vec<FieldDecl>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DataDecl {
    pub doc_comments: Vec<String>,
    pub name: String,
    pub meaning: Option<String>,
    pub ctors: Vec<CtorDecl>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CtorDecl {
    pub doc_comments: Vec<String>,
    pub name: String,
    pub args: Vec<TypeExpr>,
    pub meaning: String,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FieldDecl {
    pub doc_comments: Vec<String>,
    pub name: String,
    pub ty: TypeExpr,
    pub meaning: String,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AlignDecl {
    pub doc_comments: Vec<String>,
    pub from: FieldPath,
    pub to: FieldPath,
    pub meaning: String,
    pub span: Span,
}
