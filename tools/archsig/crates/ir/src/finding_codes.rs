//! `findings[].code` の正規型定義（P-5: 文字列リテラル散在と検証漏れを型で防止）。

use crate::codes::UndeterminedCode;

/// `UndeterminedCode` 26 種を除く全ドメイン・保守系 `findings[].code` の網羅列挙。
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum DomainFindingCode {
    InvariantViolated,
    PartialRefuted,
    SafeSchemeCounterexampleWord,
    SafeSchemeDualCounterexampleWord,
    SyzygyLiftDiagnosis,
    ArtinDetectionOrder,
    RationalRelaxationComparison,
    FarkasHalfspaceInfeasible,
    InteractionAnalysis,
    IntegerPrimePowerUnsolvable,
    HenselLocalObstruction,
    TowerLim1Obstruction,
    GuardedOpDomainConflict,
    NormalizationSectionMissing,
    NormalizationInfoLoss,
    SymmetryLiftH2Obstruction,
    ModularDomainExpansionLeak,
    DerivedIntersectionTor1Nonzero,
    SpectralModeMismatch,
    SpectralMonodromyObstruction,
    FutureReqLiftObstructed,
    FutureReqLostTangentDirections,
    IntegerObservationInsufficient,
    SlotChanged,
    ImpactedLawDecl,
    InvariantRegression,
    InvariantStillRefuted,
    InvariantDegradedToUndetermined,
    InvariantFixed,
    GlobalLawViolated,
    NonScalarInvariantViolation,
    FiniteRepairUnsatisfiable,
    OperationNaturalityConflict,
    MergeSlotConflict,
    DiagramCommutativityRefuted,
    MergedInvariantViolated,
    InconsistentTraceEntries,
    CechOverlapConflict,
    MigrateMigrationPlanRefuted,
    MigratePathRefuted,
    MigrateTransferRefuted,
    ComposeRefuted,
    InternalReplaceRefuted,
    CompareReadingDiagnosticsRefuted,
    CompareReadingAtlasRefuted,
    CompareReadingIntegerObstructionRefuted,
    AliasSortMismatch,
    AliasUnknownSubject,
    AliasCollision,
    SeparatingContext,
    MultisourceConflict,
    ConflictSet,
    SupportCandidate,
    InsufficientCandidates,
    FiberSeparationCounterexample,
    FiberCheckScopeWarning,
    FalseMatchCounterexample,
    HankelLongWordRefutation,
    ReconstructedLinearOperator,
    NonIsomorphicRealizations,
    HankelRealizationRefuted,
    ObservationsNonFiniteScheme,
    InterpretationBranchAmbiguity,
    AdaptiveTreeRefuted,
    TlaInvariantViolated,
    TlaDeadlockReached,
    TlaLivenessViolated,
    TlaBoundExceeded,
    HandleCandidate,
    StoredHandle,
    EvidenceDoc,
    CliHelp,
    VersionInfo,
    WorkspaceInitialized,
    WorkspaceStatus,
    FormatDiff,
    LockMissing,
    SchemaDigestMismatch,
    UnlockedAnchor,
    LineShifted,
    StaleContent,
    MissingFile,
    RelocateSkipped,
    OrphanedLockAnchor,
    ExistingAnchorDriftPreserved,
    ExplainObservedFacts,
    ExplainApplicability,
    ExplainBackendAndEvidence,
    ExplainReevaluation,
    WhyNotFixViolated,
    WhyNotAllowOutOfScope,
    WhyNotGoalViolated,
    WhyNotInvariantViolated,
    ClosedScopeRepairImpossible,
    CompareReadingLawIncompatibility,
    RevisionRefuted,
    InterpretationRobustnessRefuted,
    MigrateProtocolRefuted,
    ProtocolDirectSwitchRejected,
    UnmodeledChangedPath,
    CoverageGap,
    OpGraphSeparationDeficit,
    OpGraphExtensionObstruction,
    GoalReferencesPreStateOfAllowedSlot,
    OutOfScopeSubjectViolations,
}

impl DomainFindingCode {
    /// 全 105 種のドメイン・保守系 `Finding` コード一覧。
    pub const ALL: [Self; 105] = [
        Self::InvariantViolated,
        Self::PartialRefuted,
        Self::SafeSchemeCounterexampleWord,
        Self::SafeSchemeDualCounterexampleWord,
        Self::SyzygyLiftDiagnosis,
        Self::ArtinDetectionOrder,
        Self::RationalRelaxationComparison,
        Self::FarkasHalfspaceInfeasible,
        Self::InteractionAnalysis,
        Self::IntegerPrimePowerUnsolvable,
        Self::HenselLocalObstruction,
        Self::TowerLim1Obstruction,
        Self::GuardedOpDomainConflict,
        Self::NormalizationSectionMissing,
        Self::NormalizationInfoLoss,
        Self::SymmetryLiftH2Obstruction,
        Self::ModularDomainExpansionLeak,
        Self::DerivedIntersectionTor1Nonzero,
        Self::SpectralModeMismatch,
        Self::SpectralMonodromyObstruction,
        Self::FutureReqLiftObstructed,
        Self::FutureReqLostTangentDirections,
        Self::IntegerObservationInsufficient,
        Self::SlotChanged,
        Self::ImpactedLawDecl,
        Self::InvariantRegression,
        Self::InvariantStillRefuted,
        Self::InvariantDegradedToUndetermined,
        Self::InvariantFixed,
        Self::GlobalLawViolated,
        Self::NonScalarInvariantViolation,
        Self::FiniteRepairUnsatisfiable,
        Self::OperationNaturalityConflict,
        Self::MergeSlotConflict,
        Self::DiagramCommutativityRefuted,
        Self::MergedInvariantViolated,
        Self::InconsistentTraceEntries,
        Self::CechOverlapConflict,
        Self::MigrateMigrationPlanRefuted,
        Self::MigratePathRefuted,
        Self::MigrateTransferRefuted,
        Self::ComposeRefuted,
        Self::InternalReplaceRefuted,
        Self::CompareReadingDiagnosticsRefuted,
        Self::CompareReadingAtlasRefuted,
        Self::CompareReadingIntegerObstructionRefuted,
        Self::AliasSortMismatch,
        Self::AliasUnknownSubject,
        Self::AliasCollision,
        Self::SeparatingContext,
        Self::MultisourceConflict,
        Self::ConflictSet,
        Self::SupportCandidate,
        Self::InsufficientCandidates,
        Self::FiberSeparationCounterexample,
        Self::FiberCheckScopeWarning,
        Self::FalseMatchCounterexample,
        Self::HankelLongWordRefutation,
        Self::ReconstructedLinearOperator,
        Self::NonIsomorphicRealizations,
        Self::HankelRealizationRefuted,
        Self::ObservationsNonFiniteScheme,
        Self::InterpretationBranchAmbiguity,
        Self::AdaptiveTreeRefuted,
        Self::TlaInvariantViolated,
        Self::TlaDeadlockReached,
        Self::TlaLivenessViolated,
        Self::TlaBoundExceeded,
        Self::HandleCandidate,
        Self::StoredHandle,
        Self::EvidenceDoc,
        Self::CliHelp,
        Self::VersionInfo,
        Self::WorkspaceInitialized,
        Self::WorkspaceStatus,
        Self::FormatDiff,
        Self::LockMissing,
        Self::SchemaDigestMismatch,
        Self::UnlockedAnchor,
        Self::LineShifted,
        Self::StaleContent,
        Self::MissingFile,
        Self::RelocateSkipped,
        Self::OrphanedLockAnchor,
        Self::ExistingAnchorDriftPreserved,
        Self::ExplainObservedFacts,
        Self::ExplainApplicability,
        Self::ExplainBackendAndEvidence,
        Self::ExplainReevaluation,
        Self::WhyNotFixViolated,
        Self::WhyNotAllowOutOfScope,
        Self::WhyNotGoalViolated,
        Self::WhyNotInvariantViolated,
        Self::ClosedScopeRepairImpossible,
        Self::CompareReadingLawIncompatibility,
        Self::RevisionRefuted,
        Self::InterpretationRobustnessRefuted,
        Self::MigrateProtocolRefuted,
        Self::ProtocolDirectSwitchRejected,
        Self::UnmodeledChangedPath,
        Self::CoverageGap,
        Self::OpGraphSeparationDeficit,
        Self::OpGraphExtensionObstruction,
        Self::GoalReferencesPreStateOfAllowedSlot,
        Self::OutOfScopeSubjectViolations,
    ];

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::InvariantViolated => "invariant_violated",
            Self::PartialRefuted => "partial_refuted",
            Self::SafeSchemeCounterexampleWord => "safe_scheme_counterexample_word",
            Self::SafeSchemeDualCounterexampleWord => "safe_scheme_dual_counterexample_word",
            Self::SyzygyLiftDiagnosis => "syzygy_lift_diagnosis",
            Self::ArtinDetectionOrder => "artin_detection_order",
            Self::RationalRelaxationComparison => "rational_relaxation_comparison",
            Self::FarkasHalfspaceInfeasible => "farkas_halfspace_infeasible",
            Self::InteractionAnalysis => "interaction_analysis",
            Self::IntegerPrimePowerUnsolvable => "integer_prime_power_unsolvable",
            Self::HenselLocalObstruction => "hensel_local_obstruction",
            Self::TowerLim1Obstruction => "tower_lim1_obstruction",
            Self::GuardedOpDomainConflict => "guarded_op_domain_conflict",
            Self::NormalizationSectionMissing => "normalization_section_missing",
            Self::NormalizationInfoLoss => "normalization_info_loss",
            Self::SymmetryLiftH2Obstruction => "symmetry_lift_h2_obstruction",
            Self::ModularDomainExpansionLeak => "modular_domain_expansion_leak",
            Self::DerivedIntersectionTor1Nonzero => "derived_intersection_tor1_nonzero",
            Self::SpectralModeMismatch => "spectral_mode_mismatch",
            Self::SpectralMonodromyObstruction => "spectral_monodromy_obstruction",
            Self::FutureReqLiftObstructed => "future_req_lift_obstructed",
            Self::FutureReqLostTangentDirections => "future_req_lost_tangent_directions",
            Self::IntegerObservationInsufficient => "integer_observation_insufficient",
            Self::SlotChanged => "slot_changed",
            Self::ImpactedLawDecl => "impacted_law_decl",
            Self::InvariantRegression => "invariant_regression",
            Self::InvariantStillRefuted => "invariant_still_refuted",
            Self::InvariantDegradedToUndetermined => "invariant_degraded_to_undetermined",
            Self::InvariantFixed => "invariant_fixed",
            Self::GlobalLawViolated => "global_law_violated",
            Self::NonScalarInvariantViolation => "non_scalar_invariant_violation",
            Self::FiniteRepairUnsatisfiable => "finite_repair_unsatisfiable",
            Self::OperationNaturalityConflict => "operation_naturality_conflict",
            Self::MergeSlotConflict => "merge_slot_conflict",
            Self::DiagramCommutativityRefuted => "diagram_commutativity_refuted",
            Self::MergedInvariantViolated => "merged_invariant_violated",
            Self::InconsistentTraceEntries => "inconsistent_trace_entries",
            Self::CechOverlapConflict => "cech_overlap_conflict",
            Self::MigrateMigrationPlanRefuted => "migrate_migration_plan_refuted",
            Self::MigratePathRefuted => "migrate_path_refuted",
            Self::MigrateTransferRefuted => "migrate_transfer_refuted",
            Self::ComposeRefuted => "compose_refuted",
            Self::InternalReplaceRefuted => "internal_replace_refuted",
            Self::CompareReadingDiagnosticsRefuted => "compare_reading_diagnostics_refuted",
            Self::CompareReadingAtlasRefuted => "compare_reading_atlas_refuted",
            Self::CompareReadingIntegerObstructionRefuted => {
                "compare_reading_integer_obstruction_refuted"
            }
            Self::AliasSortMismatch => "alias_sort_mismatch",
            Self::AliasUnknownSubject => "alias_unknown_subject",
            Self::AliasCollision => "alias_collision",
            Self::SeparatingContext => "separating_context",
            Self::MultisourceConflict => "multisource_conflict",
            Self::ConflictSet => "conflict_set",
            Self::SupportCandidate => "support_candidate",
            Self::InsufficientCandidates => "insufficient_candidates",
            Self::FiberSeparationCounterexample => "fiber_separation_counterexample",
            Self::FiberCheckScopeWarning => "fiber_check_scope_warning",
            Self::FalseMatchCounterexample => "false_match_counterexample",
            Self::HankelLongWordRefutation => "hankel_long_word_refutation",
            Self::ReconstructedLinearOperator => "reconstructed_linear_operator",
            Self::NonIsomorphicRealizations => "non_isomorphic_realizations",
            Self::HankelRealizationRefuted => "hankel_realization_refuted",
            Self::ObservationsNonFiniteScheme => "observations_non_finite_scheme",
            Self::InterpretationBranchAmbiguity => "interpretation_branch_ambiguity",
            Self::AdaptiveTreeRefuted => "adaptive_tree_refuted",
            Self::TlaInvariantViolated => "tla_invariant_violated",
            Self::TlaDeadlockReached => "tla_deadlock_reached",
            Self::TlaLivenessViolated => "tla_liveness_violated",
            Self::TlaBoundExceeded => "tla_bound_exceeded",
            Self::HandleCandidate => "handle_candidate",
            Self::StoredHandle => "stored_handle",
            Self::EvidenceDoc => "evidence_doc",
            Self::CliHelp => "cli_help",
            Self::VersionInfo => "version_info",
            Self::WorkspaceInitialized => "workspace_initialized",
            Self::WorkspaceStatus => "workspace_status",
            Self::FormatDiff => "format_diff",
            Self::LockMissing => "lock_missing",
            Self::SchemaDigestMismatch => "schema_digest_mismatch",
            Self::UnlockedAnchor => "unlocked_anchor",
            Self::LineShifted => "line_shifted",
            Self::StaleContent => "stale_content",
            Self::MissingFile => "missing_file",
            Self::RelocateSkipped => "relocate_skipped",
            Self::OrphanedLockAnchor => "orphaned_lock_anchor",
            Self::ExistingAnchorDriftPreserved => "existing_anchor_drift_preserved",
            Self::ExplainObservedFacts => "explain_observed_facts",
            Self::ExplainApplicability => "explain_applicability",
            Self::ExplainBackendAndEvidence => "explain_backend_and_evidence",
            Self::ExplainReevaluation => "explain_reevaluation",
            Self::WhyNotFixViolated => "why_not_fix_violated",
            Self::WhyNotAllowOutOfScope => "why_not_allow_out_of_scope",
            Self::WhyNotGoalViolated => "why_not_goal_violated",
            Self::WhyNotInvariantViolated => "why_not_invariant_violated",
            Self::ClosedScopeRepairImpossible => "closed_scope_repair_impossible",
            Self::CompareReadingLawIncompatibility => "compare_reading_law_incompatibility",
            Self::RevisionRefuted => "revision_refuted",
            Self::InterpretationRobustnessRefuted => "interpretation_robustness_refuted",
            Self::MigrateProtocolRefuted => "migrate_protocol_refuted",
            Self::ProtocolDirectSwitchRejected => "protocol_direct_switch_rejected",
            Self::UnmodeledChangedPath => "unmodeled_changed_path",
            Self::CoverageGap => "coverage_gap",
            Self::OpGraphSeparationDeficit => "op_graph_separation_deficit",
            Self::OpGraphExtensionObstruction => "op_graph_extension_obstruction",
            Self::GoalReferencesPreStateOfAllowedSlot => {
                "goal_references_pre_state_of_allowed_slot"
            }
            Self::OutOfScopeSubjectViolations => "out_of_scope_subject_violations",
        }
    }

    pub fn parse(s: &str) -> Option<Self> {
        Self::ALL.iter().copied().find(|c| c.as_str() == s)
    }
}

/// 全 `findings[].code` の正規統合型（26 種の `UndeterminedCode` ＋ 105 種の `DomainFindingCode`）。
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum FindingCode {
    Undetermined(UndeterminedCode),
    Domain(DomainFindingCode),
}

impl FindingCode {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Undetermined(u) => u.as_str(),
            Self::Domain(d) => d.as_str(),
        }
    }

    pub fn parse(s: &str) -> Option<Self> {
        if let Some(u) = UndeterminedCode::parse(s) {
            return Some(Self::Undetermined(u));
        }
        DomainFindingCode::parse(s).map(Self::Domain)
    }

    pub fn all_codes() -> Vec<Self> {
        let mut out =
            Vec::with_capacity(UndeterminedCode::ALL.len() + DomainFindingCode::ALL.len());
        for &u in &UndeterminedCode::ALL {
            out.push(Self::Undetermined(u));
        }
        for &d in &DomainFindingCode::ALL {
            out.push(Self::Domain(d));
        }
        out
    }
}

impl std::fmt::Display for FindingCode {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.as_str())
    }
}

impl From<UndeterminedCode> for FindingCode {
    fn from(code: UndeterminedCode) -> Self {
        Self::Undetermined(code)
    }
}

impl From<DomainFindingCode> for FindingCode {
    fn from(code: DomainFindingCode) -> Self {
        Self::Domain(code)
    }
}

impl PartialEq<str> for FindingCode {
    fn eq(&self, other: &str) -> bool {
        self.as_str() == other
    }
}

impl PartialEq<&str> for FindingCode {
    fn eq(&self, other: &&str) -> bool {
        self.as_str() == *other
    }
}

impl PartialEq<FindingCode> for str {
    fn eq(&self, other: &FindingCode) -> bool {
        self == other.as_str()
    }
}

impl PartialEq<FindingCode> for &str {
    fn eq(&self, other: &FindingCode) -> bool {
        *self == other.as_str()
    }
}
