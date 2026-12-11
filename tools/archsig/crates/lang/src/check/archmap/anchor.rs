//! Observation DSL 事実単位 `@ SourceAnchor` 継承解決と由来カバレッジ検証。

use crate::ast::archmap::{OriginMode, SourceAnchor};
use crate::check::archmap::CheckedOrigin;
use crate::check::schema::span_err;
use crate::error::LangResult;
use crate::span::{SourceFile, Span};
use std::collections::{BTreeMap, HashSet};

pub(crate) fn check_fact_origin_anchor(
    origin: &CheckedOrigin,
    effective_anchor: Option<&SourceAnchor>,
    span: Span,
    anchored_origins: &mut HashSet<String>,
    files: &[SourceFile],
) -> LangResult<()> {
    match origin.mode {
        OriginMode::Observed => {
            if effective_anchor.is_none() {
                return Err(span_err(
                    files,
                    span,
                    "observed_requires_anchor",
                    format!(
                        "`observed` origin `{}` requires a source anchor `@ \"path:L1-L2\"` on the origin or fact",
                        origin.id
                    ),
                ));
            }
            anchored_origins.insert(origin.id.clone());
        }
        OriginMode::Proposed | OriginMode::Specification => {
            let has_nonempty_note = origin.note.as_ref().is_some_and(|n| !n.trim().is_empty());
            if effective_anchor.is_none() && !has_nonempty_note {
                return Err(span_err(
                    files,
                    span,
                    "origin_requires_anchor_or_note",
                    format!(
                        "`{}` origin `{}` requires either `@ \"path...\"` (on origin or fact) or a non-empty `note`",
                        origin.mode.as_str(),
                        origin.id
                    ),
                ));
            }
            if effective_anchor.is_some() {
                anchored_origins.insert(origin.id.clone());
            }
        }
    }
    Ok(())
}

pub(crate) fn verify_origin_anchor_coverage(
    origins: &BTreeMap<String, CheckedOrigin>,
    anchored_origins: &HashSet<String>,
    files: &[SourceFile],
) -> LangResult<()> {
    for o in origins.values() {
        match o.mode {
            OriginMode::Observed => {
                if o.anchor.is_none() && !anchored_origins.contains(&o.id) {
                    return Err(span_err(
                        files,
                        o.span,
                        "observed_requires_anchor",
                        format!(
                            "`observed` origin `{}` must specify a source anchor `@ \"path:L1-L2\"` (on the origin or at least one fact)",
                            o.id
                        ),
                    ));
                }
            }
            OriginMode::Proposed | OriginMode::Specification => {
                let has_nonempty_note = o.note.as_ref().is_some_and(|n| !n.trim().is_empty());
                if o.anchor.is_none() && !has_nonempty_note && !anchored_origins.contains(&o.id) {
                    return Err(span_err(
                        files,
                        o.span,
                        "origin_requires_anchor_or_note",
                        format!(
                            "`{}` origin `{}` must specify either `@ \"path...\"` or a non-empty `note`",
                            o.mode.as_str(),
                            o.id
                        ),
                    ));
                }
            }
        }
    }
    Ok(())
}
