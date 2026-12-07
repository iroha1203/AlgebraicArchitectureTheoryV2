//! ArchSig v0.6.0 統一 IR・出力封筒（`archsig.response/1`）・監査証跡・型付きハンドルストア。

pub mod classify;
pub mod codes;
pub mod dep_graph;
pub mod envelope;
pub mod error;
pub(crate) mod ir_digest;
pub mod json_wire;
pub mod lower;
pub mod lower_laws;
pub mod model;
pub mod provenance;
pub mod store;

pub use codes::{
    BackendKind, FindingKind, HumanGate, InterruptKind, ProofScopeKind, Severity, SourceFreshness,
    UndeterminedCode, Verdict, resolve_exit_code,
};
pub use envelope::{
    ApplicabilityCheck, CandidateEntry, EvidenceDoc, Finding, IssueItem, MissingSlot, NextAction,
    ProofScope, RESPONSE_FORMAT, RESPONSE_SEMANTICS, ResponseEnvelope,
};
pub use error::{IrError, IrResult};
pub use json_wire::{WireJson, parse_wire_json};
pub use lower::{lower_bundle, lower_bundle_with_cache, lower_value_expr};
pub use model::{
    CandidateFamily, CechCover, CechSimplex, ChangeModel, ConstraintSystem, CorrespondenceModel,
    DependencyGraph, ExprClass, FieldState, IrAliasCandidate, IrAllowRule, IrCandidate, IrChange,
    IrCorrespondence, IrDeclKind, IrInterpretation, IrInvariant, IrMigration, IrNode, IrOperation,
    IrOptionalRead, IrRat, IrSnapshot, IrSubject, IrTrace, IrValue, IrView, ObjectModel,
    OperationClass, OperationSystem, UnifiedIr, VisibilityCover,
};
pub use provenance::{
    ProvenanceRef, SourceLocation, byte_span_to_line_range, provenance_to_location,
};
pub use store::{
    CommandCacheKey, HandleRef, LoadedHandle, StoredHandle, compute_handle_id,
    load_cached_response, load_evidence, load_handle, load_handle_checked, save_cached_response,
    save_evidence, save_evidence_opts, save_handle, save_handle_opts, validate_handle_id,
};
