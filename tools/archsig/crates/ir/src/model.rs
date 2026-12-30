//! 統一アーキテクチャ IR（`UnifiedIr`）8 コンポーネント・値モデル・双方向精密依存グラフ（`computations.md §1`）。

use crate::json_wire::{WireJson, WireJsonExt};
use crate::provenance::ProvenanceRef;
use crate::typed::{
    IrChangeClause, IrCorrClause, IrExposeClause, IrMigrationClause, IrPostAssign, TypedExpr,
};
use archsig_common::limits::ShigureLimitConfig;
use archsig_lang::ast::archmap::{OriginKind, OriginMode};
use archsig_lang::ast::law::InvariantRole;
use archsig_lang::check::archmap::{CheckedBranch, DefaultSnapshotResolution};
pub use archsig_lang::check::law::LawDeclKind as IrDeclKind;
use archsig_lang::check::schema::{
    CheckedAlign, CheckedArrow, CheckedData, CheckedEntity, ResolvedType,
};
pub use archsig_lang::typed::{
    CheckedRat as IrRat, CheckedTraceEntry, CheckedTraceStep, CheckedValue as IrValue,
};
use num_bigint::{BigInt, BigUint};
use num_integer::Integer;
use num_traits::Zero;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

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
    pub subjects: BTreeMap<String, Arc<IrSubject>>,
    pub subjects_by_type: BTreeMap<String, Vec<String>>,
    pub completes: Vec<IrCompleteDecl>,
}

impl IrSnapshot {
    /// `subjects`（ソート済みキー順）から型別 subject ID インデックスを構築する。
    pub fn build_subjects_by_type(
        subjects: &BTreeMap<String, Arc<IrSubject>>,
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
    pub entries: Vec<CheckedTraceEntry>,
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
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IrAliasCandidate {
    pub snapshot: String,
    pub lhs: String,
    pub rhs: String,
    pub provenance: ProvenanceRef,
    pub from_snapshot: String,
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
///
/// `snapshot extends` で未変更のまま継承された対象（同一 `Arc<IrSubject>`）については、
/// 子スナップショット側の `Anchor -> Slot -> TypeField` エッジを `forward` / `reverse` に重複展開せず、
/// 軽量な継承テーブル（`inherited_subject_children` / `inherited_subject_origin`）で圧縮保持する。
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct DependencyGraph {
    pub forward: BTreeMap<IrNode, BTreeSet<IrNode>>,
    pub reverse: BTreeMap<IrNode, BTreeSet<IrNode>>,
    /// 継承テーブル用のスナップショット ID インターン表（`u32` インデックス化で文字列複製を排除）。
    inherited_snap_ids: Vec<String>,
    inherited_snap_to_idx: BTreeMap<String, u32>,
    /// 起源 `(origin_snap_idx, subject)` -> 未変更継承先スナップショット idx 列。
    inherited_subject_children: BTreeMap<(u32, String), Vec<u32>>,
    /// 継承先 `child_snap_idx` -> (`subject` -> `origin_snap_idx`) の逆引き。
    inherited_subject_origin: Vec<BTreeMap<String, u32>>,
    /// Step 1 の確定事実由来 `Anchor(span_key) -> origin_node` 辺。
    /// `invalidation_cone` で由来アンカー経由で到達した場合にのみ継承先ノードを展開する。
    baseline_anchor_origins: BTreeMap<String, Vec<IrNode>>,
}

fn parse_anchor_span_range(key: &str) -> Option<(&str, Option<(u32, u32)>)> {
    let (path, suffix) = key.rsplit_once(':')?;
    if path.is_empty() {
        return None;
    }
    if suffix == "file" {
        return Some((path, None));
    }
    if let Some((a, b)) = suffix.split_once('-') {
        let start = a.parse::<u32>().ok()?;
        let end = b.parse::<u32>().ok()?;
        if start == 0 || end < start {
            return None;
        }
        return Some((path, Some((start, end))));
    }
    let line = suffix.parse::<u32>().ok()?;
    if line == 0 {
        return None;
    }
    Some((path, Some((line, line))))
}

fn anchor_ranges_overlap(a: Option<(u32, u32)>, b: Option<(u32, u32)>) -> bool {
    match (a, b) {
        (None, _) | (_, None) => true,
        (Some((as_, ae)), Some((bs, be))) => as_ <= be && bs <= ae,
    }
}

fn parse_subject_derived_node(node: &IrNode) -> Option<(&str, &str)> {
    let IrNode::Derived(s) = node else {
        return None;
    };
    let rest = s.strip_prefix("subject:")?;
    rest.split_once(':')
}

impl DependencyGraph {
    pub fn add_edge(&mut self, from: IrNode, to: IrNode) {
        self.forward
            .entry(from.clone())
            .or_default()
            .insert(to.clone());
        self.reverse.entry(to).or_default().insert(from);
    }

    fn intern_inherited_snap(&mut self, snap_id: &str) -> u32 {
        if let Some(&idx) = self.inherited_snap_to_idx.get(snap_id) {
            return idx;
        }
        let idx = self.inherited_snap_ids.len() as u32;
        self.inherited_snap_ids.push(snap_id.to_owned());
        self.inherited_snap_to_idx.insert(snap_id.to_owned(), idx);
        self.inherited_subject_origin.push(BTreeMap::new());
        idx
    }

    /// 起源スナップショット `origin_snap` 上の対象 `subject` が `child_snap` へ未変更継承されたことを登録する。
    pub fn register_inherited_subject(
        &mut self,
        origin_snap: &str,
        child_snap: &str,
        subject: &str,
    ) {
        let origin_idx = self.intern_inherited_snap(origin_snap);
        let child_idx = self.intern_inherited_snap(child_snap);
        self.inherited_subject_children
            .entry((origin_idx, subject.to_owned()))
            .or_default()
            .push(child_idx);
        self.inherited_subject_origin[child_idx as usize].insert(subject.to_owned(), origin_idx);
    }

    /// Step 1 の確定事実由来 `Anchor(span_key) -> origin_node` 辺を登録する。
    pub fn register_baseline_anchor_origin(&mut self, span_key: String, origin_node: IrNode) {
        self.baseline_anchor_origins
            .entry(span_key)
            .or_default()
            .push(origin_node);
    }

    fn inherited_children_for(&self, origin_snap: &str, subject: &str) -> Option<&[u32]> {
        let &origin_idx = self.inherited_snap_to_idx.get(origin_snap)?;
        self.inherited_subject_children
            .get(&(origin_idx, subject.to_owned()))
            .map(Vec::as_slice)
    }

    fn origin_for_inherited(&self, child_snap: &str, subject: &str) -> Option<&str> {
        let &child_idx = self.inherited_snap_to_idx.get(child_snap)?;
        let &origin_idx = self.inherited_subject_origin[child_idx as usize].get(subject)?;
        self.inherited_snap_ids
            .get(origin_idx as usize)
            .map(String::as_str)
    }

    /// 変更シードから順方向に到達可能な全影響ノード（`invalidation_cone`）を返す。
    pub fn invalidation_cone(&self, seeds: &[IrNode]) -> BTreeSet<IrNode> {
        let mut visited = BTreeSet::new();
        let mut stack: Vec<IrNode> = seeds.to_vec();
        // 0. 入力シードに直接含まれる行範囲アンカー（`path:s-e` や `path:file`）のみを 1 段だけ
        //    同一ファイルの重なる登録済みアンカーへ展開する（DFS 内で再展開すると区間重なりが
        //    推移閉包になり、`:file` や部分重なりアンカー経由で非重なり宣言へ誤波及するため）。
        for seed in seeds {
            if let IrNode::Anchor(span_key) = seed
                && let Some((path, seed_range)) = parse_anchor_span_range(span_key)
                && let Some(file_spans) = self.forward.get(&IrNode::Anchor(path.to_owned()))
            {
                for cand in file_spans {
                    let IrNode::Anchor(cand_key) = cand else {
                        continue;
                    };
                    if cand_key == span_key {
                        continue;
                    }
                    if let Some((cpath, cand_range)) = parse_anchor_span_range(cand_key)
                        && cpath == path
                        && anchor_ranges_overlap(seed_range, cand_range)
                    {
                        stack.push(cand.clone());
                    }
                }
            }
        }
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
            match &node {
                IrNode::Anchor(span_key) => {
                    // 1. 確定事実由来の Anchor から到達した場合に限り、起源ノードに対応する全継承先ノードを展開する。
                    //    これにより origin Slot 直接シードや origin 側のみの interpretation/candidate 経由での子汚染を防ぐ。
                    if let Some(origin_nodes) = self.baseline_anchor_origins.get(span_key) {
                        for origin_node in origin_nodes {
                            match origin_node {
                                IrNode::Slot {
                                    snapshot,
                                    subject,
                                    field,
                                } => {
                                    if let Some(children) =
                                        self.inherited_children_for(snapshot, subject)
                                    {
                                        for &child_idx in children {
                                            let child_snap =
                                                &self.inherited_snap_ids[child_idx as usize];
                                            let child_slot = IrNode::Slot {
                                                snapshot: child_snap.clone(),
                                                subject: subject.clone(),
                                                field: field.clone(),
                                            };
                                            if !visited.contains(&child_slot) {
                                                stack.push(child_slot);
                                            }
                                        }
                                    }
                                }
                                IrNode::Derived(_) => {
                                    if let Some((snap, subj)) =
                                        parse_subject_derived_node(origin_node)
                                        && let Some(children) =
                                            self.inherited_children_for(snap, subj)
                                    {
                                        for &child_idx in children {
                                            let child_snap =
                                                &self.inherited_snap_ids[child_idx as usize];
                                            let child_node = IrNode::Derived(format!(
                                                "subject:{child_snap}:{subj}"
                                            ));
                                            if !visited.contains(&child_node) {
                                                stack.push(child_node);
                                            }
                                        }
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                }
                IrNode::Slot {
                    snapshot,
                    subject,
                    field,
                } => {
                    // 2. 継承先スロットに到達した場合、起源スロットの順方向遷移先（TypeField 等）のみを代理遷移する。
                    if let Some(origin_snap) = self.origin_for_inherited(snapshot, subject) {
                        let origin_slot = IrNode::Slot {
                            snapshot: origin_snap.to_owned(),
                            subject: subject.clone(),
                            field: field.clone(),
                        };
                        if let Some(nexts) = self.forward.get(&origin_slot) {
                            for nxt in nexts {
                                if !visited.contains(nxt) {
                                    stack.push(nxt.clone());
                                }
                            }
                        }
                    }
                }
                IrNode::Derived(_) => {
                    if let Some((snap, subj)) = parse_subject_derived_node(&node)
                        && let Some(origin_snap) = self.origin_for_inherited(snap, subj)
                    {
                        let origin_node = IrNode::Derived(format!("subject:{origin_snap}:{subj}"));
                        if let Some(nexts) = self.forward.get(&origin_node) {
                            for nxt in nexts {
                                if !visited.contains(nxt) {
                                    stack.push(nxt.clone());
                                }
                            }
                        }
                    }
                }
                _ => {}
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
            // 起源スロット（または 0 フィールド対象）から逆方向走査する際、
            // 継承先スナップショット側に candidate / alias / interpretation 等の reverse 辺が張られていれば辿る。
            match &node {
                IrNode::Slot {
                    snapshot,
                    subject,
                    field,
                } => {
                    if let Some(children) = self.inherited_children_for(snapshot, subject) {
                        for &child_idx in children {
                            let child_snap = &self.inherited_snap_ids[child_idx as usize];
                            let child_slot = IrNode::Slot {
                                snapshot: child_snap.clone(),
                                subject: subject.clone(),
                                field: field.clone(),
                            };
                            if self.reverse.contains_key(&child_slot)
                                && !visited.contains(&child_slot)
                            {
                                stack.push(child_slot);
                            }
                        }
                    }
                }
                IrNode::Derived(_) => {
                    if let Some((snap, subj)) = parse_subject_derived_node(&node)
                        && let Some(children) = self.inherited_children_for(snap, subj)
                    {
                        for &child_idx in children {
                            let child_snap = &self.inherited_snap_ids[child_idx as usize];
                            let child_node =
                                IrNode::Derived(format!("subject:{child_snap}:{subj}"));
                            if self.reverse.contains_key(&child_node)
                                && !visited.contains(&child_node)
                            {
                                stack.push(child_node);
                            }
                        }
                    }
                }
                _ => {}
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
        archsig_common::canonical::sha256_digest(payload.to_canonical_json_line().as_bytes())
    }

    /// 指定スナップショット単体の正規 SHA-256 ダイジェストを算出する。
    pub fn snapshot_model_digest(&self, snapshot_id: &str) -> String {
        crate::ir_digest::compute_snapshot_model_digest(self, snapshot_id)
    }

    /// 指定 Law モジュール・宣言集合の正規 SHA-256 ダイジェストを算出する。
    pub fn law_model_digest(&self, law_module: &str, decl_qnames: &[&str]) -> String {
        crate::ir_digest::compute_law_model_digest(self, law_module, decl_qnames)
    }

    /// エンティティ完全修飾名または短縮名を一意に解決する（曖昧な短縮名は `ambiguous_entity` エラー）。
    pub fn resolve_entity_qname_checked(
        &self,
        sort_name: &str,
    ) -> crate::error::IrResult<Option<String>> {
        if self.object_model.entities.contains_key(sort_name) {
            return Ok(Some(sort_name.to_owned()));
        }
        if sort_name.contains('.') {
            return Ok(None);
        }
        let suffix = format!(".{sort_name}");
        let matches: Vec<&String> = self
            .object_model
            .entities
            .keys()
            .filter(|k| k.ends_with(&suffix))
            .collect();
        match matches.as_slice() {
            [only] => Ok(Some((*only).clone())),
            [] => Ok(None),
            many => Err(crate::error::IrError::usage(
                "ambiguous_entity",
                format!(
                    "ambiguous entity short name `{sort_name}` matches multiple schema entities: {}",
                    many.iter()
                        .map(|s| s.as_str())
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
            )),
        }
    }

    /// エンティティ完全修飾名または一意な短縮名を解決する（未検出・曖昧時は `None`）。
    pub fn resolve_entity_qname(&self, sort_name: &str) -> Option<String> {
        self.resolve_entity_qname_checked(sort_name).ok().flatten()
    }

    pub fn collect_missing_slots(&self) -> Vec<crate::envelope::MissingSlot> {
        let mut missing_slots = Vec::new();
        for snap in self.object_model.snapshots.values() {
            for subj in snap.subjects.values() {
                for (fname, fstate) in &subj.fields {
                    if let FieldState::Missing { ty } = fstate {
                        missing_slots.push(crate::envelope::MissingSlot {
                            snapshot: snap.id.clone(),
                            subject: subj.id.clone(),
                            field: fname.clone(),
                            field_type: crate::typed::format_resolved_type(ty),
                            suggested_locations: Vec::new(),
                        });
                    }
                }
            }
        }
        missing_slots
    }

    pub fn collect_law_declarations(&self) -> Vec<(IrDeclKind, String)> {
        let mut out = Vec::new();
        for q in self.visibility_cover.views.keys() {
            out.push((IrDeclKind::View, q.clone()));
        }
        for q in self.visibility_cover.exposes.keys() {
            out.push((IrDeclKind::Expose, q.clone()));
        }
        for q in self.constraint_system.invariants.keys() {
            out.push((IrDeclKind::Invariant, q.clone()));
        }
        for q in self.operation_system.operations.keys() {
            out.push((IrDeclKind::Operation, q.clone()));
        }
        for q in self.change_model.changes.keys() {
            out.push((IrDeclKind::Change, q.clone()));
        }
        for q in self.correspondence_model.correspondences.keys() {
            out.push((IrDeclKind::Correspondence, q.clone()));
        }
        for q in self.correspondence_model.migrations.keys() {
            out.push((IrDeclKind::Migration, q.clone()));
        }
        out.sort();
        out.dedup();
        out
    }

    pub fn status_summary(&self) -> IrStatusSummary {
        IrStatusSummary {
            ir_digest: self.ir_digest.clone(),
            snapshots: self.object_model.snapshots.keys().cloned().collect(),
            declarations: self.collect_law_declarations(),
            missing_slots: self.collect_missing_slots(),
        }
    }
}

/// スキーマ型に従って `ArchMap` 側の整数リテラルを `Q` / `Fp`（および複合構造内）へ正規化する。
/// 異なる係数域の変数間変換は行わず、当該フィールド型自身へのリテラル正規化のみを担う。
pub fn normalize_value_for_type(val: &IrValue, ty: &ResolvedType) -> IrValue {
    match (val, ty) {
        (IrValue::Int(n), ResolvedType::Q) => IrValue::Rat(IrRat::from_int(n.clone())),
        (IrValue::Int(n), ResolvedType::Fp(p)) => {
            let value = if p.is_zero() {
                n.clone()
            } else {
                n.mod_floor(&BigInt::from(p.clone()))
            };
            IrValue::Fp {
                value,
                modulus: p.clone(),
            }
        }
        (IrValue::Fp { value, modulus }, ResolvedType::Fp(p)) if modulus == p => {
            let norm = if p.is_zero() {
                value.clone()
            } else {
                value.mod_floor(&BigInt::from(p.clone()))
            };
            IrValue::Fp {
                value: norm,
                modulus: p.clone(),
            }
        }
        (IrValue::Some(inner), ResolvedType::Option(inner_ty)) => {
            IrValue::Some(Box::new(normalize_value_for_type(inner, inner_ty)))
        }
        (IrValue::Tuple(vs), ResolvedType::Tuple(ts)) if vs.len() == ts.len() => IrValue::Tuple(
            vs.iter()
                .zip(ts.iter())
                .map(|(v, t)| normalize_value_for_type(v, t))
                .collect(),
        ),
        (IrValue::List(vs), ResolvedType::List(t)) => {
            IrValue::List(vs.iter().map(|v| normalize_value_for_type(v, t)).collect())
        }
        (IrValue::Set(vs), ResolvedType::Set(t)) => {
            let mut norm: Vec<IrValue> =
                vs.iter().map(|v| normalize_value_for_type(v, t)).collect();
            norm.sort();
            norm.dedup();
            IrValue::Set(norm)
        }
        (IrValue::Map(ps), ResolvedType::Map(kt, vt)) => {
            let mut norm: Vec<(IrValue, IrValue)> = ps
                .iter()
                .map(|(k, v)| {
                    (
                        normalize_value_for_type(k, kt),
                        normalize_value_for_type(v, vt),
                    )
                })
                .collect();
            norm.sort();
            IrValue::Map(norm)
        }
        _ => val.clone(),
    }
}

/// `archsig status` 向けの統合 IR 要約。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IrStatusSummary {
    pub ir_digest: String,
    pub snapshots: Vec<String>,
    pub declarations: Vec<(IrDeclKind, String)>,
    pub missing_slots: Vec<crate::envelope::MissingSlot>,
}

/// `OriginMode` / `OriginKind` を IR 診断で扱う際のヘルパ表示。
pub fn format_origin_tag(mode: OriginMode, kind: OriginKind) -> String {
    format!("{}/{}", mode.as_str(), kind.as_str())
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_bigint::BigInt;

    #[test]
    fn ir_rat_try_new_rejects_zero_denominator() {
        assert!(IrRat::try_new(BigInt::from(1), BigInt::from(0)).is_none());
        let reduced = IrRat::try_new(BigInt::from(4), BigInt::from(-6)).unwrap();
        assert_eq!(reduced.num(), &BigInt::from(-2));
        assert_eq!(reduced.den(), &BigInt::from(3));
    }
}
