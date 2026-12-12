//! Observation DSL（`*.archmap`）AST（`inputs.md §2`）。

use crate::ast::expr::Expr;
use crate::ast::types::{FpLit, Param, TypeExpr, TypeRef};
use crate::span::Span;
use num_bigint::BigInt;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ArchMapFile {
    pub modules: Vec<ArchMapModule>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ArchMapModule {
    pub doc_comments: Vec<String>,
    pub name: String,
    pub using_schemas: Vec<String>,
    pub items: Vec<ArchMapItem>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ArchMapItem {
    Origin(OriginDecl),
    Snapshot(SnapshotDecl),
    Interpretation(InterpretationDecl),
    Trace(TraceDecl),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum OriginMode {
    Observed,
    Proposed,
    Specification,
}

impl OriginMode {
    pub fn as_str(self) -> &'static str {
        match self {
            OriginMode::Observed => "observed",
            OriginMode::Proposed => "proposed",
            OriginMode::Specification => "specification",
        }
    }

    pub fn parse(s: &str) -> Option<Self> {
        match s {
            "observed" => Some(OriginMode::Observed),
            "proposed" => Some(OriginMode::Proposed),
            "specification" => Some(OriginMode::Specification),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum OriginKind {
    StaticAnalysis,
    RuntimeObservation,
    LlmCandidate,
    HumanAdopted,
}

impl OriginKind {
    pub fn as_str(self) -> &'static str {
        match self {
            OriginKind::StaticAnalysis => "static_analysis",
            OriginKind::RuntimeObservation => "runtime_observation",
            OriginKind::LlmCandidate => "llm_candidate",
            OriginKind::HumanAdopted => "human_adopted",
        }
    }

    pub fn parse(s: &str) -> Option<Self> {
        match s {
            "static_analysis" => Some(OriginKind::StaticAnalysis),
            "runtime_observation" => Some(OriginKind::RuntimeObservation),
            "llm_candidate" => Some(OriginKind::LlmCandidate),
            "human_adopted" => Some(OriginKind::HumanAdopted),
            _ => None,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SourceAnchor {
    pub raw: String,
    pub path: String,
    pub line_start: Option<usize>,
    pub line_end: Option<usize>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OriginDecl {
    pub doc_comments: Vec<String>,
    pub id: String,
    pub mode: OriginMode,
    pub kind: OriginKind,
    pub anchor: Option<SourceAnchor>,
    pub note: Option<String>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SnapshotDecl {
    pub doc_comments: Vec<String>,
    pub id: String,
    pub extends: Option<String>,
    pub by_origin: String,
    pub items: Vec<SnapshotItem>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompleteDecl {
    pub ty: TypeRef,
    pub filter_field: Option<String>,
    pub filter_subject: Option<String>,
    pub by_origin: String,
    pub anchor: Option<SourceAnchor>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SnapshotItem {
    Subject(SubjectDecl),
    Update(UpdateDecl),
    Remove(RemoveDecl),
    Candidate(CandidateDecl),
    Complete(CompleteDecl),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SubjectDecl {
    pub doc_comments: Vec<String>,
    pub id: String,
    pub ty: TypeRef,
    pub owned_by: Option<String>,
    pub by_origin: Option<String>,
    pub anchor: Option<SourceAnchor>,
    pub assigns: Vec<FieldAssign>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UpdateDecl {
    pub subject: String,
    pub by_origin: Option<String>,
    pub anchor: Option<SourceAnchor>,
    pub assigns: Vec<FieldAssign>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RemoveDecl {
    Subject {
        subject: String,
        span: Span,
    },
    Field {
        subject: String,
        field: String,
        span: Span,
    },
    CandidateField {
        subject: String,
        field: String,
        by_origin: Option<String>,
        span: Span,
    },
    CandidateAlias {
        lhs: String,
        rhs: String,
        by_origin: Option<String>,
        span: Span,
    },
    Complete {
        ty: TypeRef,
        filter_field: Option<String>,
        filter_subject: Option<String>,
        span: Span,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FieldAssign {
    pub field: String,
    pub value: ValueExpr,
    pub by_origin: Option<String>,
    pub anchor: Option<SourceAnchor>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CandidateDecl {
    Field {
        subject: String,
        field: String,
        value: Box<ValueExpr>,
        by_origin: String,
        anchor: Option<SourceAnchor>,
        span: Span,
    },
    Alias {
        lhs: String,
        rhs: String,
        by_origin: String,
        anchor: Option<SourceAnchor>,
        span: Span,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InterpretationDecl {
    pub doc_comments: Vec<String>,
    pub id: String,
    pub on_snapshot: String,
    pub branches: Vec<BranchDecl>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BranchDecl {
    pub id: String,
    pub params: Vec<Param>,
    pub where_expr: Option<Expr>,
    pub by_origin: String,
    pub anchor: Option<SourceAnchor>,
    pub assigns: Vec<BranchAssign>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BranchAssign {
    pub subject: String,
    pub field: String,
    pub value: BranchVal,
    pub anchor: Option<SourceAnchor>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BranchVal {
    Value(ValueExpr),
    Expr(Expr),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TraceDecl {
    pub doc_comments: Vec<String>,
    pub id: String,
    pub on_types: Vec<TypeRef>,
    pub subject: Option<String>,
    pub observing: TypeExpr,
    pub by_origin: String,
    pub anchor: Option<SourceAnchor>,
    pub entries: Vec<TraceEntry>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TraceEntry {
    pub steps: Vec<TraceStep>,
    pub output: ValueExpr,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TraceStep {
    pub op: String,
    pub args: Vec<ValueExpr>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ValueExprKind {
    Missing,
    Unit,
    Bool(bool),
    String(String),
    Int(BigInt),
    Rat { num: BigInt, den: BigInt },
    Fp(FpLit),
    SnapRef { snapshot: String, subject: String },
    Ident(String),
    None,
    Some(Box<ValueExpr>),
    Annotated { expr: Box<ValueExpr>, ty: TypeExpr },
    Tuple(Vec<ValueExpr>),
    List(Vec<ValueExpr>),
    Set(Vec<ValueExpr>),
    Map(Vec<(ValueExpr, ValueExpr)>),
    Ctor { path: TypeRef, args: Vec<ValueExpr> },
    Fn { params: Vec<Param>, body: Expr },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ValueExpr {
    pub kind: ValueExprKind,
    pub span: Span,
}
