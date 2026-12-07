//! Workspace DSL（`archsig.workspace`）AST（`inputs.md §1`）。

use crate::span::Span;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WorkspaceFile {
    pub doc_comments: Vec<String>,
    pub name: String,
    pub root: String,
    pub schemas: Vec<String>,
    pub laws: Vec<String>,
    pub maps: Vec<String>,
    pub default_snapshot: Option<String>,
    pub limits: Vec<LimitDecl>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LimitDecl {
    pub key: String,
    pub value: u64,
    pub span: Span,
}
