//! 判定コード・全 26 種 `UndeterminedCode`・バックエンド識別子・終了コード規約（`computations.md` / `results.md` / `execution.md`）。

use crate::error::{IrError, IrResult};

/// 判定不能理由コード全 26 種（`computations.md §3.1`）。
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum UndeterminedCode {
    UnobservedDependency,
    GuardedOperationRequiresModelCheck,
    NonlinearPointExistenceOutOfScope,
    IntegerInequalityOutOfScope,
    RationalChangeQuantification,
    InfinitePresentationNotFinitelyReducible,
    UnsupportedCoeffRing,
    QuotientIdealOutOfScope,
    OpenConditionInInteraction,
    UnboundedSearchOutOfScope,
    ConstructibleStratificationOutOfScope,
    FiniteEnumerationOutOfScope,
    UniversalRingOutOfScope,
    NonNoetherianInfinitePresentation,
    SquareZeroConditionViolated,
    SyzygyOutOfScope,
    ArtinOrderOutOfScope,
    DiagnosticsStratificationOutOfScope,
    DisconnectedGraphOutOfScope,
    UnsupportedCompletionClass,
    OperatorNotUniquelyDetermined,
    OperatorRevisionReuseRejected,
    EmptyInterpretationFiber,
    VisibilityInsufficient,
    ResourceLimitExceeded,
    ApplicabilityConditionNotMet,
}

impl UndeterminedCode {
    pub const ALL: [Self; 26] = [
        Self::UnobservedDependency,
        Self::GuardedOperationRequiresModelCheck,
        Self::NonlinearPointExistenceOutOfScope,
        Self::IntegerInequalityOutOfScope,
        Self::RationalChangeQuantification,
        Self::InfinitePresentationNotFinitelyReducible,
        Self::UnsupportedCoeffRing,
        Self::QuotientIdealOutOfScope,
        Self::OpenConditionInInteraction,
        Self::UnboundedSearchOutOfScope,
        Self::ConstructibleStratificationOutOfScope,
        Self::FiniteEnumerationOutOfScope,
        Self::UniversalRingOutOfScope,
        Self::NonNoetherianInfinitePresentation,
        Self::SquareZeroConditionViolated,
        Self::SyzygyOutOfScope,
        Self::ArtinOrderOutOfScope,
        Self::DiagnosticsStratificationOutOfScope,
        Self::DisconnectedGraphOutOfScope,
        Self::UnsupportedCompletionClass,
        Self::OperatorNotUniquelyDetermined,
        Self::OperatorRevisionReuseRejected,
        Self::EmptyInterpretationFiber,
        Self::VisibilityInsufficient,
        Self::ResourceLimitExceeded,
        Self::ApplicabilityConditionNotMet,
    ];

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::UnobservedDependency => "unobserved_dependency",
            Self::GuardedOperationRequiresModelCheck => "guarded_operation_requires_model_check",
            Self::NonlinearPointExistenceOutOfScope => "nonlinear_point_existence_out_of_scope",
            Self::IntegerInequalityOutOfScope => "integer_inequality_out_of_scope",
            Self::RationalChangeQuantification => "rational_change_quantification",
            Self::InfinitePresentationNotFinitelyReducible => {
                "infinite_presentation_not_finitely_reducible"
            }
            Self::UnsupportedCoeffRing => "unsupported_coeff_ring",
            Self::QuotientIdealOutOfScope => "quotient_ideal_out_of_scope",
            Self::OpenConditionInInteraction => "open_condition_in_interaction",
            Self::UnboundedSearchOutOfScope => "unbounded_search_out_of_scope",
            Self::ConstructibleStratificationOutOfScope => {
                "constructible_stratification_out_of_scope"
            }
            Self::FiniteEnumerationOutOfScope => "finite_enumeration_out_of_scope",
            Self::UniversalRingOutOfScope => "universal_ring_out_of_scope",
            Self::NonNoetherianInfinitePresentation => "non_noetherian_infinite_presentation",
            Self::SquareZeroConditionViolated => "square_zero_condition_violated",
            Self::SyzygyOutOfScope => "syzygy_out_of_scope",
            Self::ArtinOrderOutOfScope => "artin_order_out_of_scope",
            Self::DiagnosticsStratificationOutOfScope => "diagnostics_stratification_out_of_scope",
            Self::DisconnectedGraphOutOfScope => "disconnected_graph_out_of_scope",
            Self::UnsupportedCompletionClass => "unsupported_completion_class",
            Self::OperatorNotUniquelyDetermined => "operator_not_uniquely_determined",
            Self::OperatorRevisionReuseRejected => "operator_revision_reuse_rejected",
            Self::EmptyInterpretationFiber => "empty_interpretation_fiber",
            Self::VisibilityInsufficient => "visibility_insufficient",
            Self::ResourceLimitExceeded => "resource_limit_exceeded",
            Self::ApplicabilityConditionNotMet => "applicability_condition_not_met",
        }
    }

    pub fn parse(s: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|c| c.as_str() == s)
    }
}

/// 統一コンパイラが自動選択する内部バックエンド種別（`computations.md §2.1–§2.6`）。
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BackendKind {
    BasicEval,
    Partial,
    SafeScheme,
    OpenRepair,
    FiniteRepair,
    Snf,
    RationalHalfspace,
    ShigureSolve,
    Preservation,
    Interaction,
    IntegerObstruction,
    Lift,
    Artin,
    RepairObs,
    MultiLift,
    Assemble,
    AssembleMap,
    Localize,
    Diagnose,
    Diagram,
    Visibility,
    Path,
    Transfer,
    MigrationPlan,
    TreeGroupoid,
    Diagnostics,
    Atlas,
    Multisource,
    Occurrence,
    Needed,
    Observe,
    Robustness,
    Chevalley,
    Observations,
    HankelRealization,
    CheckFibers,
    Revision,
    TlaBridge,
}

impl BackendKind {
    pub const ALL: [Self; 38] = [
        Self::BasicEval,
        Self::Partial,
        Self::SafeScheme,
        Self::OpenRepair,
        Self::FiniteRepair,
        Self::Snf,
        Self::RationalHalfspace,
        Self::ShigureSolve,
        Self::Preservation,
        Self::Interaction,
        Self::IntegerObstruction,
        Self::Lift,
        Self::Artin,
        Self::RepairObs,
        Self::MultiLift,
        Self::Assemble,
        Self::AssembleMap,
        Self::Localize,
        Self::Diagnose,
        Self::Diagram,
        Self::Visibility,
        Self::Path,
        Self::Transfer,
        Self::MigrationPlan,
        Self::TreeGroupoid,
        Self::Diagnostics,
        Self::Atlas,
        Self::Multisource,
        Self::Occurrence,
        Self::Needed,
        Self::Observe,
        Self::Robustness,
        Self::Chevalley,
        Self::Observations,
        Self::HankelRealization,
        Self::CheckFibers,
        Self::Revision,
        Self::TlaBridge,
    ];

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::BasicEval => "basic_eval",
            Self::Partial => "partial",
            Self::SafeScheme => "safe_scheme",
            Self::OpenRepair => "open_repair",
            Self::FiniteRepair => "finite_repair",
            Self::Snf => "snf",
            Self::RationalHalfspace => "rational_halfspace",
            Self::ShigureSolve => "shigure_solve",
            Self::Preservation => "preservation",
            Self::Interaction => "interaction",
            Self::IntegerObstruction => "integer_obstruction",
            Self::Lift => "lift",
            Self::Artin => "artin",
            Self::RepairObs => "repair_obs",
            Self::MultiLift => "multi_lift",
            Self::Assemble => "assemble",
            Self::AssembleMap => "assemble_map",
            Self::Localize => "localize",
            Self::Diagnose => "diagnose",
            Self::Diagram => "diagram",
            Self::Visibility => "visibility",
            Self::Path => "path",
            Self::Transfer => "transfer",
            Self::MigrationPlan => "migration_plan",
            Self::TreeGroupoid => "tree_groupoid",
            Self::Diagnostics => "diagnostics",
            Self::Atlas => "atlas",
            Self::Multisource => "multisource",
            Self::Occurrence => "occurrence",
            Self::Needed => "needed",
            Self::Observe => "observe",
            Self::Robustness => "robustness",
            Self::Chevalley => "chevalley",
            Self::Observations => "observations",
            Self::HankelRealization => "hankel_realization",
            Self::CheckFibers => "check_fibers",
            Self::Revision => "revision",
            Self::TlaBridge => "tla_bridge",
        }
    }

    pub fn parse(s: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|b| b.as_str() == s)
    }
}

/// 統一出力封筒の 8 種 `verdict`（`results.md §2.1`）。
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Verdict {
    Established,
    Refuted,
    Undetermined,
    Usage,
    Invalid,
    Unsupported,
    Error,
    Interrupted,
}

impl Verdict {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Established => "established",
            Self::Refuted => "refuted",
            Self::Undetermined => "undetermined",
            Self::Usage => "usage",
            Self::Invalid => "invalid",
            Self::Unsupported => "unsupported",
            Self::Error => "error",
            Self::Interrupted => "interrupted",
        }
    }

    pub fn parse(s: &str) -> Option<Self> {
        match s {
            "established" => Some(Self::Established),
            "refuted" => Some(Self::Refuted),
            "undetermined" => Some(Self::Undetermined),
            "usage" => Some(Self::Usage),
            "invalid" => Some(Self::Invalid),
            "unsupported" => Some(Self::Unsupported),
            "error" => Some(Self::Error),
            "interrupted" => Some(Self::Interrupted),
            _ => None,
        }
    }

    /// 正常完了／中断系の計算結果かどうか（`null` 許容規則の判定用）。
    pub const fn is_compute_outcome(self) -> bool {
        matches!(
            self,
            Self::Established | Self::Refuted | Self::Undetermined | Self::Interrupted
        )
    }
}

/// 協調中断種別（`results.md §2.1`）。
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum InterruptKind {
    Timeout,
    Sigint,
    Sigterm,
}

impl InterruptKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Timeout => "timeout",
            Self::Sigint => "SIGINT",
            Self::Sigterm => "SIGTERM",
        }
    }

    pub fn parse(s: &str) -> Option<Self> {
        match s {
            "timeout" => Some(Self::Timeout),
            "SIGINT" => Some(Self::Sigint),
            "SIGTERM" => Some(Self::Sigterm),
            _ => None,
        }
    }
}

impl From<archsig_common::control::Signal> for InterruptKind {
    fn from(sig: archsig_common::control::Signal) -> Self {
        match sig {
            archsig_common::control::Signal::Int => Self::Sigint,
            archsig_common::control::Signal::Term => Self::Sigterm,
            archsig_common::control::Signal::Timeout => Self::Timeout,
        }
    }
}

/// `(verdict, interrupt_kind)` から規定の 10 種終了コードを決定する。
pub fn resolve_exit_code(verdict: Verdict, interrupt_kind: Option<InterruptKind>) -> IrResult<u8> {
    match (verdict, interrupt_kind) {
        (Verdict::Interrupted, Some(InterruptKind::Timeout)) => Ok(124),
        (Verdict::Interrupted, Some(InterruptKind::Sigint)) => Ok(130),
        (Verdict::Interrupted, Some(InterruptKind::Sigterm)) => Ok(143),
        (Verdict::Interrupted, None) => Err(IrError::invalid_envelope(
            "verdict `interrupted` requires non-null `interrupt_kind`",
        )),
        (_, Some(_)) => Err(IrError::invalid_envelope(format!(
            "verdict `{}` must have `interrupt_kind: null`",
            verdict.as_str()
        ))),
        (Verdict::Established, None) => Ok(0),
        (Verdict::Refuted, None) => Ok(1),
        (Verdict::Undetermined, None) => Ok(2),
        (Verdict::Usage, None) => Ok(64),
        (Verdict::Invalid, None) => Ok(65),
        (Verdict::Unsupported, None) => Ok(69),
        (Verdict::Error, None) => Ok(70),
    }
}

/// `findings[]` 要素種別（11 種、`results.md §2.3`）。
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FindingKind {
    Violation,
    Counterexample,
    Obstruction,
    Conflict,
    Missing,
    CandidateSolution,
    MigrationStep,
    VisibilityGap,
    Regression,
    Realization,
    UndeterminedReason,
}

impl FindingKind {
    pub const ALL: [Self; 11] = [
        Self::Violation,
        Self::Counterexample,
        Self::Obstruction,
        Self::Conflict,
        Self::Missing,
        Self::CandidateSolution,
        Self::MigrationStep,
        Self::VisibilityGap,
        Self::Regression,
        Self::Realization,
        Self::UndeterminedReason,
    ];

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Violation => "violation",
            Self::Counterexample => "counterexample",
            Self::Obstruction => "obstruction",
            Self::Conflict => "conflict",
            Self::Missing => "missing",
            Self::CandidateSolution => "candidate_solution",
            Self::MigrationStep => "migration_step",
            Self::VisibilityGap => "visibility_gap",
            Self::Regression => "regression",
            Self::Realization => "realization",
            Self::UndeterminedReason => "undetermined_reason",
        }
    }

    pub fn parse(s: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|k| k.as_str() == s)
    }
}

/// `findings[]` の重大度（`results.md §2.3`）。
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Severity {
    Blocking,
    Warning,
    Info,
}

impl Severity {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Blocking => "blocking",
            Self::Warning => "warning",
            Self::Info => "info",
        }
    }

    pub fn parse(s: &str) -> Option<Self> {
        match s {
            "blocking" => Some(Self::Blocking),
            "warning" => Some(Self::Warning),
            "info" => Some(Self::Info),
            _ => None,
        }
    }
}

/// 人間判断の 4 関門（`results.md §2.4`）。
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum HumanGate {
    AdoptRequiredLaw,
    ConfirmObservation,
    ReviewConstraintsOrScope,
    ChooseAmongSolutions,
}

impl HumanGate {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::AdoptRequiredLaw => "adopt_required_law",
            Self::ConfirmObservation => "confirm_observation",
            Self::ReviewConstraintsOrScope => "review_constraints_or_scope",
            Self::ChooseAmongSolutions => "choose_among_solutions",
        }
    }

    pub fn parse(s: &str) -> Option<Self> {
        match s {
            "adopt_required_law" => Some(Self::AdoptRequiredLaw),
            "confirm_observation" => Some(Self::ConfirmObservation),
            "review_constraints_or_scope" => Some(Self::ReviewConstraintsOrScope),
            "choose_among_solutions" => Some(Self::ChooseAmongSolutions),
            _ => None,
        }
    }
}

/// `proof_scope.scope_kind`（`results.md §2.5`）。
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ProofScopeKind {
    ExactAlgebraicModel,
    BoundedModelCheck,
    PartialEvaluation,
}

impl ProofScopeKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ExactAlgebraicModel => "exact_algebraic_model",
            Self::BoundedModelCheck => "bounded_model_check",
            Self::PartialEvaluation => "partial_evaluation",
        }
    }

    pub fn parse(s: &str) -> Option<Self> {
        match s {
            "exact_algebraic_model" => Some(Self::ExactAlgebraicModel),
            "bounded_model_check" => Some(Self::BoundedModelCheck),
            "partial_evaluation" => Some(Self::PartialEvaluation),
            _ => None,
        }
    }
}

/// `proof_scope.source_freshness`（`results.md §2.5`）。
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SourceFreshness {
    Fresh,
    Stale,
    Unchecked,
}

impl SourceFreshness {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Fresh => "fresh",
            Self::Stale => "stale",
            Self::Unchecked => "unchecked",
        }
    }

    pub fn parse(s: &str) -> Option<Self> {
        match s {
            "fresh" => Some(Self::Fresh),
            "stale" => Some(Self::Stale),
            "unchecked" => Some(Self::Unchecked),
            _ => None,
        }
    }
}

/// 資源上限超過時の構造化メタデータ（文字面逆パースを排し全層で厳密伝播する）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResourceLimitInfo {
    pub limit_name: String,
    pub limit: u64,
    pub observed: u64,
}

impl ResourceLimitInfo {
    pub fn new(limit_name: impl Into<String>, limit: u64, observed: u64) -> Self {
        Self {
            limit_name: limit_name.into(),
            limit,
            observed,
        }
    }
}
