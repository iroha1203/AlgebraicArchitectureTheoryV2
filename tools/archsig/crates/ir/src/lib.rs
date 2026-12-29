//! ArchSig v0.6.0 統一 IR・出力封筒（`archsig.response/1`）・監査証跡・型付きハンドルストア。

pub mod classify;
pub mod codes;
pub mod dep_graph;
pub mod envelope;
pub mod error;
pub mod explain_facts;
pub mod finalize;
pub mod finding_codes;
pub mod finding_detail;
pub(crate) mod ir_digest;
pub mod json_wire;
pub mod lower;
pub mod lower_laws;
pub mod minimal_realization;
pub mod model;
pub mod overlay;
pub mod provenance;
pub mod resolve;
pub mod status_findings;
pub mod store;
pub mod subgraph_cache;
pub mod typed;
pub mod typed_subst;
pub mod typed_walk;

pub use archsig_lang::check::archmap::{
    CheckedBranch, CheckedBranchVal, DefaultSnapshotResolution,
};
pub use codes::{
    BackendKind, FindingKind, HumanGate, InterruptKind, ProofScopeKind, ResourceLimitInfo,
    Severity, SourceFreshness, UndeterminedCode, Verdict, resolve_exit_code,
};
pub use dep_graph::{MAX_CECH_SIMPLICES, build_cech_cover, build_cech_cover_with_control};
pub use envelope::{
    ApplicabilityCheck, CandidateEntry, EvidenceDoc, Finding, IssueItem, MissingSlot, NextAction,
    ProofScope, RESPONSE_FORMAT, RESPONSE_SEMANTICS, ResponseEnvelope,
};
pub use error::{IrError, IrResult};
pub use finalize::{
    FinalizeOutcomeArgs, InterruptedOutcomeArgs, finalize_and_persist_outcome,
    finalize_interrupted_outcome,
};
pub use finding_codes::{DomainFindingCode, FindingCode};
pub use finding_detail::validate_finding_detail;
pub use json_wire::{WireJson, WireJsonExt, WireJsonObject, parse_wire_json};
pub use lower::{
    LowerOptions, lower_bundle, lower_bundle_with_cache, lower_bundle_with_control,
    lower_bundle_with_options,
};
pub use minimal_realization::{
    PersistedMinimalRealization, PersistedRealizationOp, PersistedRealizationSort,
    load_minimal_realization_opt, try_extract_minimal_realization,
};
pub use model::{
    CandidateFamily, CechCover, CechSimplex, ChangeModel, CheckedTraceEntry, CheckedTraceStep,
    ConstraintSystem, CorrespondenceModel, DependencyGraph, ExprClass, FieldState,
    IrAliasCandidate, IrAllowRule, IrCandidate, IrChange, IrCorrespondence, IrDeclKind,
    IrInterpretation, IrInvariant, IrMigration, IrNode, IrOperation, IrOptionalRead, IrRat,
    IrSnapshot, IrStatusSummary, IrSubject, IrTrace, IrValue, IrView, ObjectModel, OperationClass,
    OperationSystem, UnifiedIr, VisibilityCover, normalize_value_for_type,
};
pub use overlay::{
    HandleAssignments, OverlayEntry, OverlayFieldState, SnapshotOverlay, decode_wire_ir_value,
    decode_wire_opt_ir_value, encode_ir_value, encode_opt_ir_value, extract_handle_assignments,
    extract_overlay_from_handle, extract_subject_overlay_filtered,
};
pub use provenance::{
    ProvenanceRef, SourceLocation, byte_span_to_line_range, provenance_to_location,
};
pub use resolve::{resolve_named_decl, resolve_named_decl_fmt, resolve_named_decl_in_module};
pub use status_findings::{
    lock_drift_next_actions, lock_missing_finding, lock_report_findings, relocate_skipped_findings,
    workspace_status_finding,
};
pub use store::{
    CommandCacheKey, HandleRef, LoadedHandle, StoredHandle, compute_handle_id,
    load_cached_response, load_evidence, load_handle, load_handle_checked, save_cached_response,
    save_evidence, save_evidence_opts, save_handle, save_handle_opts, validate_handle_id,
};
pub use subgraph_cache::{SubgraphCacheKey, load_subgraph_cache, save_subgraph_cache};
pub use typed::{
    BinaryOp, CoeffDomainStats, InvariantRole, IrChangeClause, IrCorrClause, IrExposeClause,
    IrMigrationClause, IrPostAssign, IrSymRule, IrWordStep, OriginKind, OriginMode, QuantKind,
    TypedExpr, TypedExprKind, TypedMatchArm, TypedPattern, TypedPatternKind, TypedQuantDomain,
    UnaryOp, collect_typed_coeff_stats, escape_canonical_str, format_resolved_type,
    format_typed_expr, format_typed_expr_surface, visit_typed_expr,
};
