//! 統一 Law DSL（`*.law`）AST（`law.md §1, §2`）。

use crate::ast::expr::Expr;
use crate::ast::types::{DeclRef, Param, RatOrIntLit, TypeExpr};
use crate::span::Span;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LawFile {
    pub modules: Vec<LawModule>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LawModule {
    pub doc_comments: Vec<String>,
    pub name: String,
    pub using_schemas: Vec<String>,
    pub uses: Vec<LawUse>,
    pub decls: Vec<LawDecl>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LawUse {
    pub target: String,
    pub alias: Option<String>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LawDecl {
    View(ViewDecl),
    Expose(ExposeDecl),
    Invariant(InvariantDecl),
    Operation(OperationDecl),
    Change(ChangeDecl),
    Correspondence(CorrespondenceDecl),
    Migration(MigrationDecl),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ViewDecl {
    pub doc_comments: Vec<String>,
    pub name: String,
    pub params: Vec<Param>,
    pub ret_ty: TypeExpr,
    pub observe_cost: Option<RatOrIntLit>,
    pub body: Expr,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExposeDecl {
    pub doc_comments: Vec<String>,
    pub name: String,
    pub params: Vec<Param>,
    pub when_expr: Option<Expr>,
    pub clauses: Vec<ExposeClause>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExposeClause {
    Reads {
        exprs: Vec<Expr>,
        span: Span,
    },
    OptionalReads {
        expr: Expr,
        cost: Option<RatOrIntLit>,
        span: Span,
    },
    ObserveCost {
        expr: Expr,
        cost: RatOrIntLit,
        span: Span,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InvariantRole {
    Required,
    Optional,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InvariantDecl {
    pub doc_comments: Vec<String>,
    pub role: InvariantRole,
    pub name: String,
    pub params: Vec<Param>,
    pub when_expr: Option<Expr>,
    pub body: Expr,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OperationDecl {
    pub doc_comments: Vec<String>,
    pub name: String,
    pub params: Vec<Param>,
    pub when_expr: Option<Expr>,
    pub post_assigns: Vec<PostAssign>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PostAssign {
    pub target: String,
    pub field: String,
    pub value: Expr,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChangeDecl {
    pub doc_comments: Vec<String>,
    pub name: String,
    pub params: Vec<Param>,
    pub when_expr: Option<Expr>,
    pub default_cost: Option<RatOrIntLit>,
    pub clauses: Vec<ChangeClause>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FixTarget {
    Decl(DeclRef),
    Field { target: String, field: String },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ChangeClause {
    Fix {
        target: FixTarget,
        span: Span,
    },
    Allow {
        target: String,
        field: String,
        value: Expr,
        cost: Option<RatOrIntLit>,
        span: Span,
    },
    ObserveCost {
        expr: Expr,
        cost: RatOrIntLit,
        span: Span,
    },
    Goal {
        expr: Expr,
        span: Span,
    },
    Invertible {
        expr: Expr,
        span: Span,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CorrespondenceDecl {
    pub doc_comments: Vec<String>,
    pub name: String,
    pub left_params: Vec<Param>,
    pub right_params: Vec<Param>,
    pub clauses: Vec<CorrClause>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WordStep {
    pub op: String,
    pub args: Vec<Expr>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SymRule {
    pub lhs: String,
    pub rhs: String,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CorrClause {
    Map {
        left: Expr,
        right: Expr,
        span: Span,
    },
    Lift {
        target: String,
        field: String,
        expr: Expr,
        span: Span,
    },
    Domain {
        expr: Expr,
        span: Span,
    },
    Preserve {
        target: DeclRef,
        span: Span,
    },
    Translate {
        from_op: String,
        to_ops: Vec<String>,
        span: Span,
    },
    CheckWord {
        name: String,
        params: Vec<Param>,
        steps: Vec<WordStep>,
        span: Span,
    },
    LiftWord {
        name: String,
        params: Vec<Param>,
        steps: Vec<WordStep>,
        max_length: Option<u64>,
        span: Span,
    },
    Symmetry {
        name: String,
        rules: Vec<SymRule>,
        span: Span,
    },
    Transition {
        name: String,
        span: Span,
    },
    AllowSymmetry {
        names: Vec<String>,
        span: Span,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MigrationDecl {
    pub doc_comments: Vec<String>,
    pub name: String,
    pub params: Vec<Param>,
    pub clauses: Vec<MigrationClause>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FieldRef {
    pub target: String,
    pub field: String,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MigrationClause {
    MaxConcurrentChanges {
        value: u64,
        span: Span,
    },
    MaxTemporaryBridges {
        value: u64,
        span: Span,
    },
    MaxSteps {
        value: u64,
        span: Span,
    },
    Bridge {
        id: String,
        left: String,
        right: String,
        span: Span,
    },
    Phase {
        id: String,
        resource: Option<u64>,
        when_expr: Option<Expr>,
        span: Span,
    },
    Step {
        id: String,
        from_phase: Option<String>,
        to_phase: Option<String>,
        via: Option<DeclRef>,
        changes: Vec<FieldRef>,
        cost: Option<RatOrIntLit>,
        width: Option<u64>,
        after: Vec<String>,
        span: Span,
    },
}
