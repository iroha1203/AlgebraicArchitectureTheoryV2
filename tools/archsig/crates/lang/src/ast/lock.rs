//! `archsig.lock` AST（`inputs.md §4.1`）。

use crate::span::Span;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LockFile {
    pub version: u64,
    pub schemas: Vec<LockSchemaEntry>,
    pub sources: Vec<LockSourceEntry>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LockSchemaEntry {
    pub name: String,
    pub version: u64,
    pub digest: String,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LockSourceEntry {
    pub path: String,
    pub digest: String,
    pub bytes: u64,
    pub anchors: Vec<LockAnchorEntry>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LockAnchorEntry {
    pub range_label: String,
    pub start: usize,
    pub end: usize,
    pub excerpt_digest: String,
    pub span: Span,
}
