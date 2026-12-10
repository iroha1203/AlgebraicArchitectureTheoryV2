//! 統一アーキテクチャ IR（`UnifiedIr`）8 コンポーネント・値モデル・双方向精密依存グラフ（`computations.md §1`）。

use crate::json_wire::{WireJson, WireJsonExt};
use crate::provenance::ProvenanceRef;
use crate::typed::{
    IrChangeClause, IrCorrClause, IrExposeClause, IrMigrationClause, IrPostAssign, TypedExpr,
};
use archsig_common::limits::ShigureLimitConfig;
use archsig_lang::ast::archmap::{OriginKind, OriginMode, TraceEntry};
use archsig_lang::ast::law::InvariantRole;
use archsig_lang::check::archmap::{
    CheckedBranch, DefaultSnapshotResolution, MaterializedAlias, MaterializedCandidateField,
};
use archsig_lang::check::law::LawDeclKind;
use archsig_lang::check::schema::{
    CheckedAlign, CheckedArrow, CheckedData, CheckedEntity, ResolvedType,
};
use num_bigint::{BigInt, BigUint};
use num_integer::Integer;
use num_traits::Zero;
use std::collections::{BTreeMap, BTreeSet};

/// 既約分母正の厳密有理数。
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct IrRat {
    num: BigInt,
    den: BigInt,
}

impl IrRat {
    pub fn num(&self) -> &BigInt {
        &self.num
    }

    pub fn den(&self) -> &BigInt {
        &self.den
    }

    pub fn into_parts(self) -> (BigInt, BigInt) {
        (self.num, self.den)
    }
    pub fn from_i64(n: i64) -> Self {
        Self {
            num: BigInt::from(n),
            den: BigInt::from(1u8),
        }
    }

    pub fn from_u64(n: u64) -> Self {
        Self {
            num: BigInt::from(n),
            den: BigInt::from(1u8),
        }
    }

    pub fn from_int(num: BigInt) -> Self {
        Self {
            num,
            den: BigInt::from(1u8),
        }
    }

    pub fn try_new(mut num: BigInt, mut den: BigInt) -> Option<Self> {
        if den.is_zero() {
            return None;
        }
        if den < BigInt::zero() {
            num = -num;
            den = -den;
        }
        let g = num.gcd(&den);
        if !g.is_zero() {
            num /= &g;
            den /= g;
        }
        Some(Self { num, den })
    }

    pub fn to_display_string(&self) -> String {
        if self.den == BigInt::from(1u8) {
            self.num.to_string()
        } else {
            format!("{}/{}", self.num, self.den)
        }
    }

    /// 数学的順序で有理数を比較する（既約・分母正 `den > 0` を基本とし、負分母も正規化比較）。
    pub fn cmp_math(&self, other: &Self) -> std::cmp::Ordering {
        let (ln, ld) = if self.den < BigInt::zero() {
            (-&self.num, -&self.den)
        } else {
            (self.num.clone(), self.den.clone())
        };
        let (rn, rd) = if other.den < BigInt::zero() {
            (-&other.num, -&other.den)
        } else {
            (other.num.clone(), other.den.clone())
        };
        (ln * rd).cmp(&(rn * ld))
    }
}

impl PartialOrd for IrRat {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for IrRat {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.cmp_math(other)
    }
}

/// IR 内の正規化済み観測値（`Missing` バリアントを持たず、`Option<IrValue>` で欠測と厳密分離）。
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum IrValue {
    Unit,
    Bool(bool),
    Str(String),
    Int(BigInt),
    Rat(IrRat),
    Fp {
        value: BigInt,
        modulus: BigUint,
    },
    SubjectRef {
        snapshot: String,
        subject: String,
    },
    Ident(String),
    None,
    Some(Box<IrValue>),
    Tuple(Vec<IrValue>),
    List(Vec<IrValue>),
    Set(Vec<IrValue>),
    Map(Vec<(IrValue, IrValue)>),
    Ctor {
        path: String,
        args: Vec<IrValue>,
    },
    Fn {
        params: Vec<String>,
        body_repr: String,
    },
}

/// フィールドの観測状態（未観測 `Missing` と観測済み `Known` を厳密分離）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FieldState {
    Known {
        value: IrValue,
        ty: ResolvedType,
        provenance: ProvenanceRef,
    },
    Missing {
        ty: ResolvedType,
    },
}

impl FieldState {
    pub fn is_missing(&self) -> bool {
        matches!(self, Self::Missing { .. })
    }

    pub fn is_known(&self) -> bool {
        matches!(self, Self::Known { .. })
    }
}

/// `OperationSystem` の操作分類（`computations.md §1`）。
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum OperationClass {
    UnguardedPolynomial,
    GuardedTransition,
    FiniteRelation,
    MultiSortLinear,
}

impl OperationClass {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::UnguardedPolynomial => "unguarded_polynomial",
            Self::GuardedTransition => "guarded_transition",
            Self::FiniteRelation => "finite_relation",
            Self::MultiSortLinear => "multi_sort_linear",
        }
    }
}

/// `ConstraintSystem` の式クラス分類（`computations.md §1`）。
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ExprClass {
    Finite,
    AffineZ,
    AffineQ,
    AffineFp(BigUint),
    RationalHalfspace,
    Polynomial,
    General,
}

impl ExprClass {
    pub fn label(&self) -> String {
        match self {
            Self::Finite => "finite".to_owned(),
            Self::AffineZ => "affine_z".to_owned(),
            Self::AffineQ => "affine_q".to_owned(),
            Self::AffineFp(p) => format!("affine_fp_{p}"),
            Self::RationalHalfspace => "rational_halfspace".to_owned(),
            Self::Polynomial => "polynomial".to_owned(),
            Self::General => "general".to_owned(),
        }
    }
}

/// 1. `ObjectModel` 内の具象対象。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IrSubject {
    pub id: String,
    pub type_qname: String,
    pub is_arrow: bool,
    pub owned_by: Option<String>,
    pub children: BTreeSet<String>,
    pub arrow_endpoints: Option<(Option<String>, Option<String>)>,
    pub provenance: ProvenanceRef,
    pub fields: BTreeMap<String, FieldState>,
    pub missing_map_keys: BTreeMap<String, BTreeSet<String>>,
}

/// 1. `ObjectModel` 内の検索完了観測宣言（開領域での全称網羅記録）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IrCompleteDecl {
    pub type_qname: String,
    pub filter: Option<(String, String)>,
    pub provenance: ProvenanceRef,
}

/// 1. `ObjectModel` 内のスナップショット。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IrSnapshot {
    pub id: String,
    pub mode: OriginMode,
    pub extends: Option<String>,
    pub provenance: ProvenanceRef,
    pub using_schemas: Vec<String>,
    pub subjects: BTreeMap<String, IrSubject>,
    pub subjects_by_type: BTreeMap<String, Vec<String>>,
    pub completes: Vec<IrCompleteDecl>,
}

impl IrSnapshot {
    /// `subjects`（ソート済みキー順）から型別 subject ID インデックスを構築する。
    pub fn build_subjects_by_type(
        subjects: &BTreeMap<String, IrSubject>,
    ) -> BTreeMap<String, Vec<String>> {
        let mut by_type: BTreeMap<String, Vec<String>> = BTreeMap::new();
        for (id, subj) in subjects {
            by_type
                .entry(subj.type_qname.clone())
                .or_default()
                .push(id.clone());
        }
        by_type
    }
}

/// 1. `ObjectModel`（`.atoms` + `.archmap` の確定対象・所有階層・矢印・欠測/既知状態）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ObjectModel {
    pub schema_topo: Vec<String>,
    pub entities: BTreeMap<String, CheckedEntity>,
    pub arrows: BTreeMap<String, CheckedArrow>,
    pub data_types: BTreeMap<String, CheckedData>,
    pub aligns: Vec<CheckedAlign>,
    pub origins: BTreeMap<String, ProvenanceRef>,
    pub snapshot_topo: Vec<String>,
    pub default_snapshot: DefaultSnapshotResolution,
    pub snapshots: BTreeMap<String, IrSnapshot>,
}

/// 2. `OperationSystem` 内の名前付き状態遷移。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IrOperation {
    pub qname: String,
    pub module: String,
    pub name: String,
    pub params: Vec<(String, ResolvedType)>,
    pub class: OperationClass,
    pub is_guarded: bool,
    pub mutated_fields: BTreeSet<(String, String)>,
    pub read_fields: BTreeSet<(String, String)>,
    pub when_expr: Option<TypedExpr>,
    pub post_assigns: Vec<IrPostAssign>,
    pub referenced_views: BTreeSet<String>,
}

/// 2. `OperationSystem` 内の観測入出力トレース。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IrTrace {
    pub id: String,
    pub on_types: Vec<String>,
    pub subject: Option<String>,
    pub observing: ResolvedType,
    pub provenance: ProvenanceRef,
    pub entries: Vec<TraceEntry>,
}

/// 2. `OperationSystem`（`.law operation` + `.archmap trace`）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OperationSystem {
    pub operations: BTreeMap<String, IrOperation>,
    pub traces: BTreeMap<String, IrTrace>,
}

/// 3. `VisibilityCover` 内の `view`。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IrView {
    pub qname: String,
    pub module: String,
    pub name: String,
    pub params: Vec<(String, ResolvedType)>,
    pub ret_ty: ResolvedType,
    pub observe_cost: Option<IrRat>,
    pub support_fields: BTreeSet<(String, String)>,
    pub referenced_views: BTreeSet<String>,
    pub body: TypedExpr,
}

/// `expose` 内の任意追加読取り候補。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IrOptionalRead {
    pub fields: BTreeSet<(String, String)>,
    pub cost: Option<IrRat>,
}

/// 3. `VisibilityCover` 内の `expose` パッチ。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IrExpose {
    pub qname: String,
    pub module: String,
    pub name: String,
    pub params: Vec<(String, ResolvedType)>,
    pub reads_fields: BTreeSet<(String, String)>,
    pub when_fields: BTreeSet<(String, String)>,
    pub cost_fields: BTreeSet<(String, String)>,
    pub optional_reads: Vec<IrOptionalRead>,
    pub observe_cost_count: usize,
    pub when_expr: Option<TypedExpr>,
    pub clauses: Vec<IrExposeClause>,
    pub referenced_views: BTreeSet<String>,
}

/// Čech 被覆上の重なり辺または三重重なり面。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CechSimplex {
    pub patches: Vec<String>,
    pub shared_fields: BTreeSet<(String, String)>,
}

/// `expose` 群（または `invariant` 支持集合）から誘導される Čech 被覆。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CechCover {
    pub patches: BTreeMap<String, BTreeSet<(String, String)>>,
    pub edges: Vec<CechSimplex>,
    pub faces: Vec<CechSimplex>,
    pub auto_generated: bool,
}

/// 3. `VisibilityCover`（`.law expose / view`＋Čech 被覆）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VisibilityCover {
    pub views: BTreeMap<String, IrView>,
    pub exposes: BTreeMap<String, IrExpose>,
    pub cech_cover: CechCover,
}

/// 4. `ConstraintSystem` 内の不変条件。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IrInvariant {
    pub qname: String,
    pub module: String,
    pub name: String,
    pub role: InvariantRole,
    pub entity_params: Vec<(String, ResolvedType)>,
    pub scalar_params: Vec<(String, ResolvedType)>,
    pub has_guard: bool,
    pub expr_class: ExprClass,
    pub support_fields: BTreeSet<(String, String)>,
    pub referenced_views: BTreeSet<String>,
    pub when_expr: Option<TypedExpr>,
    pub body: TypedExpr,
}

/// 4. `ConstraintSystem`（`.law invariant`）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConstraintSystem {
    pub invariants: BTreeMap<String, IrInvariant>,
}

/// 5. `ChangeModel` 内の許容更新。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IrAllowRule {
    pub target_param: String,
    pub type_field: (String, String),
    pub cost: Option<IrRat>,
}

/// 5. `ChangeModel` 内の変更宣言。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IrChange {
    pub qname: String,
    pub module: String,
    pub name: String,
    pub params: Vec<(String, ResolvedType)>,
    pub default_cost: Option<IrRat>,
    pub fixed_decls: BTreeSet<String>,
    pub fixed_fields: BTreeSet<(String, String)>,
    pub allows: Vec<IrAllowRule>,
    pub target_fields: BTreeSet<(String, String)>,
    pub referenced_views: BTreeSet<String>,
    pub observe_cost_fields: BTreeSet<(String, String)>,
    pub has_rem_observation: bool,
    pub has_goal: bool,
    pub has_invertible: bool,
    pub when_expr: Option<TypedExpr>,
    pub clauses: Vec<IrChangeClause>,
    pub goal_exprs: Vec<TypedExpr>,
    pub invertible_exprs: Vec<TypedExpr>,
}

/// 5. `ChangeModel`（`.law change`）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChangeModel {
    pub changes: BTreeMap<String, IrChange>,
}

/// 6. `CorrespondenceModel`（`.law correspondence` + `migration`）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IrCorrespondence {
    pub qname: String,
    pub module: String,
    pub name: String,
    pub left_params: Vec<(String, ResolvedType)>,
    pub right_params: Vec<(String, ResolvedType)>,
    pub params: Vec<(String, ResolvedType)>,
    pub preserved_decls: BTreeSet<String>,
    pub referenced_ops: BTreeSet<String>,
    pub referenced_views: BTreeSet<String>,
    pub support_fields: BTreeSet<(String, String)>,
    pub has_symmetry: bool,
    pub clauses: Vec<IrCorrClause>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IrMigration {
    pub qname: String,
    pub module: String,
    pub name: String,
    pub params: Vec<(String, ResolvedType)>,
    pub via_decls: BTreeSet<String>,
    pub target_fields: BTreeSet<(String, String)>,
    pub referenced_views: BTreeSet<String>,
    pub max_concurrent_changes: Option<u64>,
    pub max_temporary_bridges: Option<u64>,
    pub max_steps: Option<u64>,
    pub clauses: Vec<IrMigrationClause>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CorrespondenceModel {
    pub correspondences: BTreeMap<String, IrCorrespondence>,
    pub migrations: BTreeMap<String, IrMigration>,
}

/// 7. `CandidateFamily`（確定事実 `ObjectModel` とは厳密分離された候補・別名・複数解釈分岐）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IrCandidate {
    pub snapshot: String,
    pub subject: String,
    pub field: String,
    pub value: Option<IrValue>,
    pub provenance: ProvenanceRef,
    pub from_snapshot: String,
    pub raw: MaterializedCandidateField,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IrAliasCandidate {
    pub snapshot: String,
    pub lhs: String,
    pub rhs: String,
    pub provenance: ProvenanceRef,
    pub from_snapshot: String,
    pub raw: MaterializedAlias,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IrInterpretation {
    pub id: String,
    pub on_snapshot: String,
    pub using_schemas: Vec<String>,
    pub branches: Vec<CheckedBranch>,
    pub branch_origins: Vec<(String, ProvenanceRef)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CandidateFamily {
    pub candidates_by_snapshot: BTreeMap<String, Vec<IrCandidate>>,
    pub aliases_by_snapshot: BTreeMap<String, Vec<IrAliasCandidate>>,
    pub interpretations: BTreeMap<String, IrInterpretation>,
}

/// Law 宣言種別（順序・ハッシュ可能な IR 用表現）。
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum IrDeclKind {
    View,
    Expose,
    Invariant,
    Operation,
    Change,
    Correspondence,
    Migration,
}

impl IrDeclKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::View => "view",
            Self::Expose => "expose",
            Self::Invariant => "invariant",
            Self::Operation => "operation",
            Self::Change => "change",
            Self::Correspondence => "correspondence",
            Self::Migration => "migration",
        }
    }

    pub fn from_lang(k: LawDeclKind) -> Self {
        match k {
            LawDeclKind::View => Self::View,
            LawDeclKind::Expose => Self::Expose,
            LawDeclKind::Invariant => Self::Invariant,
            LawDeclKind::Operation => Self::Operation,
            LawDeclKind::Change => Self::Change,
            LawDeclKind::Correspondence => Self::Correspondence,
            LawDeclKind::Migration => Self::Migration,
        }
    }
}

/// 8. `DependencyGraph` のノード（`(anchor) ↔ (snapshot, subject, field) ↔ (type, field) ↔ (LawDecl) ↔ (Derived)`）。
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum IrNode {
    Anchor(String),
    Slot {
        snapshot: String,
        subject: String,
        field: String,
    },
    TypeField {
        type_qname: String,
        field: String,
    },
    LawDecl {
        kind: IrDeclKind,
        qname: String,
    },
    Derived(String),
}

/// 8. 双方向精密依存グラフ（`computations.md §1, §2.6`）。
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct DependencyGraph {
    pub forward: BTreeMap<IrNode, BTreeSet<IrNode>>,
    pub reverse: BTreeMap<IrNode, BTreeSet<IrNode>>,
}

impl DependencyGraph {
    pub fn add_edge(&mut self, from: IrNode, to: IrNode) {
        self.forward
            .entry(from.clone())
            .or_default()
            .insert(to.clone());
        self.reverse.entry(to).or_default().insert(from);
    }

    /// 変更シードから順方向に到達可能な全影響ノード（`invalidation_cone`）を返す。
    pub fn invalidation_cone(&self, seeds: &[IrNode]) -> BTreeSet<IrNode> {
        let mut visited = BTreeSet::new();
        let mut stack: Vec<IrNode> = seeds.to_vec();
        while let Some(node) = stack.pop() {
            if !visited.insert(node.clone()) {
                continue;
            }
            if let Some(nexts) = self.forward.get(&node) {
                for nxt in nexts {
                    if !visited.contains(nxt) {
                        stack.push(nxt.clone());
                    }
                }
            }
        }
        visited
    }

    /// `invalidation_cone` のうち影響を受ける Law 宣言 `(IrDeclKind, qname)` のみを返す。
    pub fn affected_law_decls(&self, seeds: &[IrNode]) -> BTreeSet<(IrDeclKind, String)> {
        self.invalidation_cone(seeds)
            .into_iter()
            .filter_map(|n| match n {
                IrNode::LawDecl { kind, qname } => Some((kind, qname)),
                _ => None,
            })
            .collect()
    }

    /// 指定 Law 宣言が依存する実コード `Anchor` パス集合（逆方向走査）を返す。
    pub fn anchors_for_decl(&self, kind: IrDeclKind, qname: &str) -> BTreeSet<String> {
        let start = IrNode::LawDecl {
            kind,
            qname: qname.to_owned(),
        };
        let mut visited = BTreeSet::new();
        let mut stack = vec![start];
        let mut anchors = BTreeSet::new();
        while let Some(node) = stack.pop() {
            if !visited.insert(node.clone()) {
                continue;
            }
            if let IrNode::Anchor(path) = &node {
                anchors.insert(path.clone());
            }
            if let Some(prevs) = self.reverse.get(&node) {
                for p in prevs {
                    if !visited.contains(p) {
                        stack.push(p.clone());
                    }
                }
            }
        }
        anchors
    }
}

/// 統一アーキテクチャ IR（不変・全計算コマンドの唯一起点、`computations.md §1`）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnifiedIr {
    pub workspace_name: String,
    pub limits: ShigureLimitConfig,
    pub object_model: ObjectModel,
    pub operation_system: OperationSystem,
    pub visibility_cover: VisibilityCover,
    pub constraint_system: ConstraintSystem,
    pub change_model: ChangeModel,
    pub correspondence_model: CorrespondenceModel,
    pub candidate_family: CandidateFamily,
    pub dependency_graph: DependencyGraph,
    pub ir_digest: String,
}

impl UnifiedIr {
    /// 監査証跡・キャッシュ用の対象部分グラフ正規 SHA-256 ダイジェストを算出する。
    pub fn subgraph_digest(&self, decl_qnames: &[&str], snapshot_ids: &[&str]) -> String {
        let mut snaps: Vec<&str> = snapshot_ids.to_vec();
        snaps.sort_unstable();
        snaps.dedup();
        let mut decls: Vec<&str> = decl_qnames.to_vec();
        decls.sort_unstable();
        decls.dedup();

        let snap_items: Vec<WireJson> = snaps
            .into_iter()
            .map(|id| {
                let state = self
                    .object_model
                    .snapshots
                    .get(id)
                    .map(|s| format!("mode={}", s.mode.as_str()))
                    .unwrap_or_else(|| "missing".to_owned());
                WireJson::obj([
                    ("id", WireJson::Str(id.to_owned())),
                    ("state", WireJson::Str(state)),
                ])
            })
            .collect();
        let decl_items: Vec<WireJson> = decls
            .into_iter()
            .map(|q| WireJson::Str(q.to_owned()))
            .collect();
        let payload = WireJson::obj([
            ("ir_digest", WireJson::Str(self.ir_digest.clone())),
            ("snapshots", WireJson::Arr(snap_items)),
            ("decls", WireJson::Arr(decl_items)),
        ]);
        archsig_lang::lock::digest_bytes(payload.to_canonical_json_line().as_bytes())
    }
}

/// `OriginMode` / `OriginKind` を IR 診断で扱う際のヘルパ表示。
pub fn format_origin_tag(mode: OriginMode, kind: OriginKind) -> String {
    format!("{}/{}", mode.as_str(), kind.as_str())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ir_rat_try_new_rejects_zero_denominator() {
        assert!(IrRat::try_new(BigInt::from(1), BigInt::from(0)).is_none());
        let reduced = IrRat::try_new(BigInt::from(4), BigInt::from(-6)).unwrap();
        assert_eq!(reduced.num(), &BigInt::from(-2));
        assert_eq!(reduced.den(), &BigInt::from(3));
    }
}
