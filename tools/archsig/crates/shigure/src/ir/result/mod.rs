//! SHIGURE 計算結果・適用条件検査・判定不能理由（SilenceReason）・復元と再評価検算型。

pub mod algebra_reports;
pub mod deformation_artin;
pub mod diagnostics_atlas;
pub mod family_robustness;
pub mod hankel;
pub mod int_obs;
pub mod migration;
pub mod morphism_flow;
pub mod multi_lift;
pub mod occurrence_partial;
pub mod open_repair;
pub mod repair_obs;
pub mod revision_multisource;
pub mod safe_scheme;
pub mod visibility;

use crate::ir::change::PointDomain;
use crate::ir::provenance::{MathClause, Provenance};
use crate::ir::result::deformation_artin::{
    ArtinOutcomeDetail, AtlasOutcomeDetail, DiagnosticsOutcomeDetail, LiftOutcomeDetail,
};
use crate::ir::result::family_robustness::{
    ChevalleyOutcomeDetail, ObservationOutcomeDetail, RobustnessOutcomeDetail,
};
use crate::ir::result::hankel::HankelOutcomeDetail;
use crate::ir::result::int_obs::IntObsOutcomeDetail;
use crate::ir::result::migration::MigrationPlanOutcomeDetail;
use crate::ir::result::morphism_flow::{
    DiagramOutcomeDetail, PathOutcomeDetail, TransferOutcomeDetail,
};
use crate::ir::result::multi_lift::MultiLiftOutcomeDetail;
use crate::ir::result::occurrence_partial::{OccurrenceOutcomeDetail, PartialOutcomeDetail};
use crate::ir::result::open_repair::OpenRepairOutcomeDetail;
use crate::ir::result::repair_obs::RepairObsOutcomeDetail;
use crate::ir::result::revision_multisource::{MultisourceOutcomeDetail, RevisionOutcomeDetail};
use crate::ir::result::safe_scheme::SafeSchemeOutcomeDetail;
use crate::ir::result::visibility::VisibilityOutcomeDetail;
use crate::ir::term::CoeffDomain;
use archsig_common::canonical::{Json, JsonObject};
use std::collections::BTreeMap;

pub(super) fn str_map_json(map: &BTreeMap<String, String>) -> Json {
    Json::Obj(map.iter().map(|(k, v)| (k.clone(), Json::str(v))).collect())
}

pub(super) fn str_matrix_json(mat: &[Vec<String>]) -> Json {
    Json::Arr(
        mat.iter()
            .map(|r| Json::Arr(r.iter().map(Json::str).collect()))
            .collect(),
    )
}

/// 紙上証明条項ごとの適用条件検査の記録（R3.2 / Tool guideline 数学対応規律）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ApplicabilityCheck {
    pub condition: String,
    pub clause: MathClause,
    pub satisfied: bool,
    pub detail: Option<String>,
}

impl ApplicabilityCheck {
    pub fn passed(condition: impl Into<String>, clause: MathClause) -> Self {
        Self {
            condition: condition.into(),
            clause,
            satisfied: true,
            detail: None,
        }
    }

    pub fn failed(
        condition: impl Into<String>,
        clause: MathClause,
        detail: impl Into<String>,
    ) -> Self {
        Self {
            condition: condition.into(),
            clause,
            satisfied: false,
            detail: Some(detail.into()),
        }
    }

    pub fn to_json(&self) -> Json {
        let mut obj = JsonObject::from([
            ("condition".into(), Json::str(&self.condition)),
            ("clause".into(), Json::str(self.clause.stable_id())),
            ("satisfied".into(), Json::Bool(self.satisfied)),
        ]);
        if let Some(detail) = &self.detail {
            obj.insert("detail".into(), Json::str(detail));
        }
        Json::Obj(obj)
    }
}

/// 判定不能（`undetermined`）の明示理由。
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SilenceReason {
    /// 未観測の原始値への依存が残る。
    UnobservedDependency { slots: Vec<String> },
    /// 代数閉包では非空だが、Q 点・Z 点存在の一般非線形判定は適用域外（例: `x^2 + 1 = 0`）。
    NonLinearRationalOrIntegerExistence {
        point_domain: PointDomain,
        detail: String,
    },
    /// D8 型の無限表示など、有限還元できない入力。
    InfinitePresentationNotFinitelyReducible { detail: String },
    /// 適用対象外の係数環・演算。
    UnsupportedCoeffRing { domain: CoeffDomain, detail: String },
    /// 商環上の ideal 所属判定の適用域外（ambient 零へ暗黙に強めない）。
    QuotientIdealOutOfScope { detail: String },
    /// 相互作用解析（F10–F12）において開条件が本質的に絡むため閉条件へ丸めない。
    OpenConditionInInteraction { detail: String },
    /// 無界の経路長探索や無界の旧語 lift 探索など有限還元不能な無界探索。
    UnboundedSearchOutOfScope { detail: String },
    /// 構成可能集合・D6 射影層別の構造的適用域外（次元・変数順序不整合等）。
    ConstructibleStratificationOutOfScope { detail: String },
    /// 有限列挙・候補数の構造的適用域外（無限集合・表現上限超過等）。
    FiniteEnumerationOutOfScope { detail: String },
    /// 全係数移送安定性 $\mathcal{R}(R)$ 検査が適用域外（例: 存在型・未対応非線形）。
    UniversalRingOutOfScope { detail: String },
    /// 非 Noetherian 無限表示（例: `T_i = T_{i+1}^2`）により全 Artin 試験から局所同型を主張不能。
    NonNoetherianInfinitePresentation { detail: String },
    /// 平方零条件 `M^2 = 0` または拡大準同型条件の未充足。
    SquareZeroConditionViolated { detail: String },
    /// syzygy 生成族計算の適用域外（未検証 Z 族や非可換・係数の範囲外等）。
    SyzygyOutOfScope { detail: String },
    /// Artin 試験の探索次数不足または理論的適用域外。
    ArtinOrderOutOfScope { detail: String },
    /// 診断層 partition 層別の理論的適用域外（例: `base_domain = Z`）。
    DiagnosticsStratificationOutOfScope { detail: String },
    /// 非連結グラフまたは単純グラフ適用条件外。
    DisconnectedGraphOutOfScope { detail: String },
    /// 有限表でもアフィン表示（Q/F_p/Z）でもない非対応補完クラス。
    UnsupportedCompletionClass { detail: String },
    /// 共通部分 $P_0$ から修復作用素 $M$ が一意に定まらない。
    OperatorNotUniquelyDetermined { detail: String },
    /// 作用素改訂時に既存 SNF 分解の再利用が強制指定された。
    OperatorRevisionReuseRejected { detail: String },
    /// `--shigure-limit` 全 50 キーのリソース上限超過。
    ResourceLimitExceeded {
        limit_name: String,
        limit: u64,
        observed: u64,
        detail: String,
    },
    /// ガード付き操作が存在し、代数的一様語長境界を適用できない（モデル検査必須）。
    GuardedOperationRequiresModelCheck {
        guarded_operations: Vec<String>,
        detail: String,
    },
    /// その他の適用条件未充足。
    ApplicabilityConditionNotMet { condition: String, detail: String },
}

impl SilenceReason {
    /// 協調中断（SIGINT / SIGTERM / --timeout）時の統一理由を構築する。
    pub fn cancelled(signal: archsig_common::control::Signal, detail: impl Into<String>) -> Self {
        Self::ApplicabilityConditionNotMet {
            condition: format!("cancelled:{}", signal.wire()),
            detail: detail.into(),
        }
    }

    /// `AlgebraError` を `SilenceReason` へ変換し、`ResourceLimitExceeded` を常に保持する。
    pub fn from_algebra_with(
        err: crate::algebra::poly::AlgebraError,
        fallback: impl FnOnce(crate::algebra::poly::AlgebraError) -> Self,
    ) -> Self {
        match err {
            crate::algebra::poly::AlgebraError::Cancelled { signal, detail } => {
                Self::cancelled(signal, detail)
            }
            crate::algebra::poly::AlgebraError::ResourceLimitExceeded {
                limit_name,
                limit,
                observed,
                detail,
            } => Self::ResourceLimitExceeded {
                limit_name,
                limit,
                observed,
                detail,
            },
            crate::algebra::poly::AlgebraError::UnobservedDependency { slots } => {
                Self::UnobservedDependency { slots }
            }
            crate::algebra::poly::AlgebraError::InvalidPrimeModulus { modulus } => {
                Self::UnsupportedCoeffRing {
                    domain: crate::ir::term::CoeffDomain::Fp(modulus),
                    detail: "invalid prime modulus Fp".to_owned(),
                }
            }
            other => fallback(other),
        }
    }

    pub fn code(&self) -> &'static str {
        match self {
            SilenceReason::UnobservedDependency { .. } => "unobserved_dependency",
            SilenceReason::NonLinearRationalOrIntegerExistence { .. } => {
                "nonlinear_point_existence_out_of_scope"
            }
            SilenceReason::InfinitePresentationNotFinitelyReducible { .. } => {
                "infinite_presentation_not_finitely_reducible"
            }
            SilenceReason::UnsupportedCoeffRing { .. } => "unsupported_coeff_ring",
            SilenceReason::QuotientIdealOutOfScope { .. } => "quotient_ideal_out_of_scope",
            SilenceReason::OpenConditionInInteraction { .. } => "open_condition_in_interaction",
            SilenceReason::UnboundedSearchOutOfScope { .. } => "unbounded_search_out_of_scope",
            SilenceReason::ConstructibleStratificationOutOfScope { .. } => {
                "constructible_stratification_out_of_scope"
            }
            SilenceReason::FiniteEnumerationOutOfScope { .. } => "finite_enumeration_out_of_scope",
            SilenceReason::UniversalRingOutOfScope { .. } => "universal_ring_out_of_scope",
            SilenceReason::NonNoetherianInfinitePresentation { .. } => {
                "non_noetherian_infinite_presentation"
            }
            SilenceReason::SquareZeroConditionViolated { .. } => "square_zero_condition_violated",
            SilenceReason::SyzygyOutOfScope { .. } => "syzygy_out_of_scope",
            SilenceReason::ArtinOrderOutOfScope { .. } => "artin_order_out_of_scope",
            SilenceReason::DiagnosticsStratificationOutOfScope { .. } => {
                "diagnostics_stratification_out_of_scope"
            }
            SilenceReason::DisconnectedGraphOutOfScope { .. } => "disconnected_graph_out_of_scope",
            SilenceReason::UnsupportedCompletionClass { .. } => "unsupported_completion_class",
            SilenceReason::OperatorNotUniquelyDetermined { .. } => {
                "operator_not_uniquely_determined"
            }
            SilenceReason::OperatorRevisionReuseRejected { .. } => {
                "operator_revision_reuse_rejected"
            }
            SilenceReason::ResourceLimitExceeded { .. } => "resource_limit_exceeded",
            SilenceReason::GuardedOperationRequiresModelCheck { .. } => {
                "guarded_operation_requires_model_check"
            }
            SilenceReason::ApplicabilityConditionNotMet { .. } => "applicability_condition_not_met",
        }
    }

    pub fn to_json(&self) -> Json {
        let mut obj = JsonObject::from([("code".into(), Json::str(self.code()))]);
        match self {
            SilenceReason::UnobservedDependency { slots } => {
                obj.insert(
                    "missing_slots".into(),
                    Json::Arr(slots.iter().map(Json::str).collect()),
                );
            }
            SilenceReason::NonLinearRationalOrIntegerExistence {
                point_domain,
                detail,
            } => {
                obj.insert("point_domain".into(), point_domain.wire());
                obj.insert("detail".into(), Json::str(detail));
            }
            SilenceReason::InfinitePresentationNotFinitelyReducible { detail }
            | SilenceReason::QuotientIdealOutOfScope { detail }
            | SilenceReason::OpenConditionInInteraction { detail }
            | SilenceReason::UnboundedSearchOutOfScope { detail }
            | SilenceReason::ConstructibleStratificationOutOfScope { detail }
            | SilenceReason::FiniteEnumerationOutOfScope { detail }
            | SilenceReason::UniversalRingOutOfScope { detail }
            | SilenceReason::NonNoetherianInfinitePresentation { detail }
            | SilenceReason::SquareZeroConditionViolated { detail }
            | SilenceReason::SyzygyOutOfScope { detail }
            | SilenceReason::ArtinOrderOutOfScope { detail }
            | SilenceReason::DiagnosticsStratificationOutOfScope { detail }
            | SilenceReason::DisconnectedGraphOutOfScope { detail }
            | SilenceReason::UnsupportedCompletionClass { detail }
            | SilenceReason::OperatorNotUniquelyDetermined { detail }
            | SilenceReason::OperatorRevisionReuseRejected { detail } => {
                obj.insert("detail".into(), Json::str(detail));
            }
            SilenceReason::ResourceLimitExceeded {
                limit_name,
                limit,
                observed,
                detail,
            } => {
                obj.insert("limit_name".into(), Json::str(limit_name));
                obj.insert("limit".into(), Json::Nat(*limit));
                obj.insert("observed".into(), Json::Nat(*observed));
                obj.insert("detail".into(), Json::str(detail));
            }
            SilenceReason::UnsupportedCoeffRing { domain, detail } => {
                obj.insert("coeff_domain".into(), domain.wire());
                obj.insert("detail".into(), Json::str(detail));
            }
            SilenceReason::GuardedOperationRequiresModelCheck {
                guarded_operations,
                detail,
            } => {
                obj.insert(
                    "guarded_operations".into(),
                    Json::Arr(guarded_operations.iter().map(Json::str).collect()),
                );
                obj.insert("detail".into(), Json::str(detail));
            }
            SilenceReason::ApplicabilityConditionNotMet { condition, detail } => {
                obj.insert("condition".into(), Json::str(condition));
                obj.insert("detail".into(), Json::str(detail));
            }
        }
        Json::Obj(obj)
    }
}

/// 計算の最終状態。`Undetermined` はエラーではなく正常出力の一種（判定不能）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    Established,
    Refuted,
    Undetermined(SilenceReason),
}

impl Verdict {
    pub fn wire(&self) -> &'static str {
        match self {
            Verdict::Established => "established",
            Verdict::Refuted => "refuted",
            Verdict::Undetermined(_) => "undetermined",
        }
    }
}

/// 非可解 witness: `1 = sum_i cofactor_i * generator_i`。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EmptyWitness {
    pub generators: Vec<String>,
    pub cofactors: Vec<String>,
    /// 展開した線形結合が定数 `1` と一致することの検算結果。
    pub verified: bool,
}

impl EmptyWitness {
    pub fn to_json(&self) -> Json {
        Json::obj([
            (
                "generators",
                Json::Arr(self.generators.iter().map(Json::str).collect()),
            ),
            (
                "cofactors",
                Json::Arr(self.cofactors.iter().map(Json::str).collect()),
            ),
            ("verified", Json::Bool(self.verified)),
        ])
    }
}

/// 復元した操作式・状態表示・状態比較 h・語翻訳 τ の元式への再評価検算。
/// 実コードへの反映・変更後再観測の確認とは明確に区別する（R3.3）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReevalCheck {
    pub checked: bool,
    pub matched: bool,
    pub detail: String,
}

impl ReevalCheck {
    pub fn to_json(&self) -> Json {
        Json::obj([
            ("checked", Json::Bool(self.checked)),
            ("matched", Json::Bool(self.matched)),
            ("detail", Json::str(&self.detail)),
            ("scope", Json::str("mathematical_model_reevaluation")),
        ])
    }
}

/// 解から復元した具体的な操作式・状態 Law・h・τ。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RestoredArtifact {
    pub parameter_assignments: BTreeMap<String, String>,
    pub free_parameters: Vec<String>,
    pub operations: BTreeMap<String, BTreeMap<String, String>>,
    pub state_laws: BTreeMap<String, Vec<String>>,
    pub state_comparisons: BTreeMap<String, BTreeMap<String, String>>,
    pub word_translation: BTreeMap<String, Vec<String>>,
    pub reeval: ReevalCheck,
}

impl RestoredArtifact {
    pub fn to_json(&self) -> Json {
        let assignments = self
            .parameter_assignments
            .iter()
            .map(|(k, v)| (k.clone(), Json::str(v)))
            .collect();
        let ops = self
            .operations
            .iter()
            .map(|(op, updates)| {
                let map = updates
                    .iter()
                    .map(|(c, expr)| (c.clone(), Json::str(expr)))
                    .collect();
                (op.clone(), Json::Obj(map))
            })
            .collect();
        let laws = self
            .state_laws
            .iter()
            .map(|(phase, list)| {
                (
                    phase.clone(),
                    Json::Arr(list.iter().map(Json::str).collect()),
                )
            })
            .collect();
        let comparisons = self
            .state_comparisons
            .iter()
            .map(|(phase, map)| {
                let inner = map
                    .iter()
                    .map(|(c, expr)| (c.clone(), Json::str(expr)))
                    .collect();
                (phase.clone(), Json::Obj(inner))
            })
            .collect();
        let translations = self
            .word_translation
            .iter()
            .map(|(op, word)| (op.clone(), Json::Arr(word.iter().map(Json::str).collect())))
            .collect();
        Json::obj([
            ("parameter_assignments", Json::Obj(assignments)),
            (
                "free_parameters",
                Json::Arr(self.free_parameters.iter().map(Json::str).collect()),
            ),
            ("operations", Json::Obj(ops)),
            ("state_laws", Json::Obj(laws)),
            ("state_comparisons", Json::Obj(comparisons)),
            ("word_translation", Json::Obj(translations)),
            ("reevaluation", self.reeval.to_json()),
        ])
    }
}

/// 相互作用解析の結果。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InteractionSummary {
    /// 極小不成立部分族の最小サイズ（不成立なし＝残差 ideal 零なら `None`、
    /// 定数残差 `1 in J` で空集合不成立なら `Some(0)`、`t^m` なら `Some(1)`、`mu*delta` なら `Some(2)`）。
    pub min_interacting_variables: Option<usize>,
    /// 最大零化部分集合サイズ r（`forall |S| <= r, i_S^* J = 0` を満たす最大 r）。
    /// 定数残差（空集合でも不成立）なら `None`、`t^m` なら `Some(0)`、`mu*delta` なら `Some(1)`、
    /// 残差 ideal 零なら `Some(parameters.len())`。
    pub max_vanishing_subset_size: Option<usize>,
    /// 多項式恒等式として不成立となる包含極小の部分変数族。
    pub minimal_failing_subsets: Vec<Vec<String>>,
    /// 自由パラメータ全体。
    pub parameters: Vec<String>,
}

impl InteractionSummary {
    pub fn to_json(&self) -> Json {
        let mut obj = JsonObject::from([
            (
                "minimal_failing_subsets".into(),
                Json::Arr(
                    self.minimal_failing_subsets
                        .iter()
                        .map(|subset| Json::Arr(subset.iter().map(Json::str).collect()))
                        .collect(),
                ),
            ),
            (
                "parameters".into(),
                Json::Arr(self.parameters.iter().map(Json::str).collect()),
            ),
        ]);
        if let Some(min_vars) = self.min_interacting_variables {
            obj.insert(
                "min_interacting_variables".into(),
                Json::Nat(min_vars as u64),
            );
        }
        if let Some(max_r) = self.max_vanishing_subset_size {
            obj.insert("max_vanishing_subset_size".into(), Json::Nat(max_r as u64));
        }
        Json::Obj(obj)
    }
}

/// SHIGURE タスク種別ごとの計算結果詳細。
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub enum SolverDetail {
    #[default]
    None,
    Diagram(Box<DiagramOutcomeDetail>),
    Path(Box<PathOutcomeDetail>),
    Transfer(Box<TransferOutcomeDetail>),
    Robustness(Box<RobustnessOutcomeDetail>),
    Chevalley(Box<ChevalleyOutcomeDetail>),
    Observations(Box<ObservationOutcomeDetail>),
    Lift(Box<LiftOutcomeDetail>),
    Artin(Box<ArtinOutcomeDetail>),
    Diagnostics(Box<DiagnosticsOutcomeDetail>),
    Atlas(Box<AtlasOutcomeDetail>),
    Occurrence(Box<OccurrenceOutcomeDetail>),
    Partial(Box<PartialOutcomeDetail>),
    Revision(Box<RevisionOutcomeDetail>),
    Multisource(Box<MultisourceOutcomeDetail>),
    RepairObs(Box<RepairObsOutcomeDetail>),
    MigrationPlan(Box<MigrationPlanOutcomeDetail>),
    Visibility(Box<VisibilityOutcomeDetail>),
    SafeScheme(Box<SafeSchemeOutcomeDetail>),
    MultiLift(Box<MultiLiftOutcomeDetail>),
    OpenRepair(Box<OpenRepairOutcomeDetail>),
    HankelRealization(Box<HankelOutcomeDetail>),
    IntegerObstruction(Box<IntObsOutcomeDetail>),
}

/// SHIGURE 計算の共通出力構造。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SolverOutcome {
    pub verdict: Verdict,
    pub coeff_domain: CoeffDomain,
    pub point_domain: PointDomain,
    pub applicability: Vec<ApplicabilityCheck>,
    pub provenance: Provenance,
    pub residual_ideal: Vec<String>,
    pub empty_witness: Option<EmptyWitness>,
    pub restored: Option<RestoredArtifact>,
    pub interaction: Option<InteractionSummary>,
    pub detail: SolverDetail,
}

impl SolverOutcome {
    /// 詳細バリアント `SolverDetail::None`、残差 ideal を空で初期化する。
    pub fn empty_fields(
        verdict: Verdict,
        coeff_domain: CoeffDomain,
        point_domain: PointDomain,
        applicability: Vec<ApplicabilityCheck>,
        provenance: Provenance,
    ) -> Self {
        Self {
            verdict,
            coeff_domain,
            point_domain,
            applicability,
            provenance,
            residual_ideal: Vec::new(),
            empty_witness: None,
            restored: None,
            interaction: None,
            detail: SolverDetail::None,
        }
    }

    pub fn with_detail(mut self, detail: SolverDetail) -> Self {
        self.detail = detail;
        self
    }

    pub fn diagram(&self) -> Option<&DiagramOutcomeDetail> {
        match &self.detail {
            SolverDetail::Diagram(d) => Some(d),
            _ => None,
        }
    }

    pub fn path(&self) -> Option<&PathOutcomeDetail> {
        match &self.detail {
            SolverDetail::Path(d) => Some(d),
            _ => None,
        }
    }

    pub fn transfer(&self) -> Option<&TransferOutcomeDetail> {
        match &self.detail {
            SolverDetail::Transfer(d) => Some(d),
            _ => None,
        }
    }

    pub fn robustness(&self) -> Option<&RobustnessOutcomeDetail> {
        match &self.detail {
            SolverDetail::Robustness(d) => Some(d),
            _ => None,
        }
    }

    pub fn chevalley(&self) -> Option<&ChevalleyOutcomeDetail> {
        match &self.detail {
            SolverDetail::Chevalley(d) => Some(d),
            _ => None,
        }
    }

    pub fn observations(&self) -> Option<&ObservationOutcomeDetail> {
        match &self.detail {
            SolverDetail::Observations(d) => Some(d),
            _ => None,
        }
    }

    pub fn lift(&self) -> Option<&LiftOutcomeDetail> {
        match &self.detail {
            SolverDetail::Lift(d) => Some(d),
            _ => None,
        }
    }

    pub fn artin(&self) -> Option<&ArtinOutcomeDetail> {
        match &self.detail {
            SolverDetail::Artin(d) => Some(d),
            _ => None,
        }
    }

    pub fn diagnostics(&self) -> Option<&DiagnosticsOutcomeDetail> {
        match &self.detail {
            SolverDetail::Diagnostics(d) => Some(d),
            _ => None,
        }
    }

    pub fn atlas(&self) -> Option<&AtlasOutcomeDetail> {
        match &self.detail {
            SolverDetail::Atlas(d) => Some(d),
            _ => None,
        }
    }

    pub fn occurrence(&self) -> Option<&OccurrenceOutcomeDetail> {
        match &self.detail {
            SolverDetail::Occurrence(d) => Some(d),
            _ => None,
        }
    }

    pub fn partial(&self) -> Option<&PartialOutcomeDetail> {
        match &self.detail {
            SolverDetail::Partial(d) => Some(d),
            _ => None,
        }
    }

    pub fn revision(&self) -> Option<&RevisionOutcomeDetail> {
        match &self.detail {
            SolverDetail::Revision(d) => Some(d),
            _ => None,
        }
    }

    pub fn multisource(&self) -> Option<&MultisourceOutcomeDetail> {
        match &self.detail {
            SolverDetail::Multisource(d) => Some(d),
            _ => None,
        }
    }

    pub fn repair_obs(&self) -> Option<&RepairObsOutcomeDetail> {
        match &self.detail {
            SolverDetail::RepairObs(d) => Some(d),
            _ => None,
        }
    }

    pub fn migration_plan(&self) -> Option<&MigrationPlanOutcomeDetail> {
        match &self.detail {
            SolverDetail::MigrationPlan(d) => Some(d),
            _ => None,
        }
    }

    pub fn visibility(&self) -> Option<&VisibilityOutcomeDetail> {
        match &self.detail {
            SolverDetail::Visibility(d) => Some(d),
            _ => None,
        }
    }

    pub fn safe_scheme(&self) -> Option<&SafeSchemeOutcomeDetail> {
        match &self.detail {
            SolverDetail::SafeScheme(d) => Some(d),
            _ => None,
        }
    }

    pub fn multi_lift(&self) -> Option<&MultiLiftOutcomeDetail> {
        match &self.detail {
            SolverDetail::MultiLift(d) => Some(d),
            _ => None,
        }
    }

    pub fn open_repair(&self) -> Option<&OpenRepairOutcomeDetail> {
        match &self.detail {
            SolverDetail::OpenRepair(d) => Some(d),
            _ => None,
        }
    }

    pub fn hankel_realization(&self) -> Option<&HankelOutcomeDetail> {
        match &self.detail {
            SolverDetail::HankelRealization(d) => Some(d),
            _ => None,
        }
    }

    pub fn integer_obstruction(&self) -> Option<&IntObsOutcomeDetail> {
        match &self.detail {
            SolverDetail::IntegerObstruction(d) => Some(d),
            _ => None,
        }
    }

    pub fn to_json(&self) -> Json {
        self.to_json_with_list_cap(None)
    }

    /// `max_list_items` 指定時は、concise 出力で切り詰められる巨大配列の不要な JSON 化を避ける。
    pub fn to_json_with_list_cap(&self, max_list_items: Option<usize>) -> Json {
        let mut obj = JsonObject::from([
            ("verdict".into(), Json::str(self.verdict.wire())),
            ("coeff_domain".into(), self.coeff_domain.wire()),
            ("point_domain".into(), self.point_domain.wire()),
            (
                "applicability".into(),
                Json::Arr(
                    self.applicability
                        .iter()
                        .map(ApplicabilityCheck::to_json)
                        .collect(),
                ),
            ),
            ("provenance".into(), self.provenance.to_json()),
            (
                "residual_ideal".into(),
                Json::Arr(self.residual_ideal.iter().map(Json::str).collect()),
            ),
            ("result_kind".into(), Json::str("mathematical_computation")),
        ]);
        if let Verdict::Undetermined(reason) = &self.verdict {
            obj.insert("silence_reason".into(), reason.to_json());
        }
        if let Some(witness) = &self.empty_witness {
            obj.insert("empty_witness".into(), witness.to_json());
        }
        if let Some(restored) = &self.restored {
            obj.insert("restored".into(), restored.to_json());
        }
        if let Some(interaction) = &self.interaction {
            obj.insert("interaction".into(), interaction.to_json());
        }
        match &self.detail {
            SolverDetail::None => {}
            SolverDetail::Diagram(d) => {
                obj.insert("diagram".into(), d.to_json());
            }
            SolverDetail::Path(d) => {
                obj.insert("path".into(), d.to_json());
            }
            SolverDetail::Transfer(d) => {
                obj.insert("transfer".into(), d.to_json());
            }
            SolverDetail::Robustness(d) => {
                obj.insert("robustness".into(), d.to_json());
            }
            SolverDetail::Chevalley(d) => {
                obj.insert("chevalley".into(), d.to_json());
            }
            SolverDetail::Observations(d) => {
                obj.insert(
                    "observations".into(),
                    d.to_json_with_pair_cap(max_list_items),
                );
            }
            SolverDetail::Lift(d) => {
                obj.insert("lift".into(), d.to_json());
            }
            SolverDetail::Artin(d) => {
                obj.insert("artin".into(), d.to_json());
            }
            SolverDetail::Diagnostics(d) => {
                obj.insert("diagnostics".into(), d.to_json());
            }
            SolverDetail::Atlas(d) => {
                obj.insert("atlas".into(), d.to_json());
            }
            SolverDetail::Occurrence(d) => {
                obj.insert("occurrence".into(), d.to_json());
            }
            SolverDetail::Partial(d) => {
                obj.insert("partial".into(), d.to_json());
            }
            SolverDetail::Revision(d) => {
                obj.insert("revision".into(), d.to_json());
            }
            SolverDetail::Multisource(d) => {
                obj.insert("multisource".into(), d.to_json());
            }
            SolverDetail::RepairObs(d) => {
                obj.insert("repair_obs".into(), d.to_json());
            }
            SolverDetail::MigrationPlan(d) => {
                obj.insert("migration_plan".into(), d.to_json());
            }
            SolverDetail::Visibility(d) => {
                obj.insert("visibility".into(), d.to_json());
            }
            SolverDetail::SafeScheme(d) => {
                obj.insert("safe_scheme".into(), d.to_json());
            }
            SolverDetail::MultiLift(d) => {
                obj.insert("multi_lift".into(), d.to_json());
            }
            SolverDetail::OpenRepair(d) => {
                obj.insert("open_repair".into(), d.to_json());
            }
            SolverDetail::HankelRealization(d) => {
                obj.insert("hankel_realization".into(), d.to_json());
            }
            SolverDetail::IntegerObstruction(d) => {
                obj.insert("integer_obstruction".into(), d.to_json());
            }
        }
        Json::Obj(obj)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::algebra::poly::AlgebraError;

    #[test]
    fn from_algebra_with_preserves_unobserved_and_coeff_ring_errors() {
        let fallback = |e: AlgebraError| SilenceReason::ApplicabilityConditionNotMet {
            condition: "fallback".to_owned(),
            detail: e.to_string(),
        };
        assert_eq!(
            SilenceReason::from_algebra_with(
                AlgebraError::UnobservedDependency {
                    slots: vec!["e1.x".to_owned()],
                },
                fallback,
            ),
            SilenceReason::UnobservedDependency {
                slots: vec!["e1.x".to_owned()],
            }
        );
        assert!(matches!(
            SilenceReason::from_algebra_with(
                AlgebraError::InvalidPrimeModulus {
                    modulus: 4u32.into(),
                },
                fallback,
            ),
            SilenceReason::UnsupportedCoeffRing {
                domain: CoeffDomain::Fp(m),
                ..
            } if m == 4u32.into()
        ));
        assert!(matches!(
            SilenceReason::from_algebra_with(
                AlgebraError::DomainMismatch {
                    expected: "Q".to_owned(),
                    actual: "Z".to_owned(),
                },
                fallback,
            ),
            SilenceReason::ApplicabilityConditionNotMet { condition, .. }
                if condition == "fallback"
        ));
    }
}
