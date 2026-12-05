//! `shigure migration_plan` 宣言（AAT 付録 E §E.1–E.5）の未解決 AST および検査済み入力モデル。

use super::ast_ext::ShigureScalarLit;
use super::ast_phase3::{
    RawMemberCoordValue, RawOriginRef, ShigureMemberCoordValue, ShigureOriginRef,
};
use super::{RawCoeffDomain, ShigureCoeffDomain};
use crate::law::ast::{Ident, Span};
use num_bigint::BigInt;

// ---- 観測参照（任意の ArchMap 座標束縛） ----

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawMigrationCoordSpec {
    pub id: Ident,
    pub value: RawMemberCoordValue,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureMigrationCoordSpec {
    pub id: String,
    pub value: ShigureMemberCoordValue,
    pub span: Span,
}

// ---- 1. 名前付き接続の移行幅・一時資源最適化（設定 E.3 / 定理 E.4 / 命題 E.7） ----

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawNamedBridgeEdge {
    pub id: Ident,
    pub u: Ident,
    pub v: Ident,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureNamedBridgeEdge {
    pub id: String,
    pub u: String,
    pub v: String,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawNamedBridgesSpec {
    pub vertices: Vec<Ident>,
    pub edges: Vec<RawNamedBridgeEdge>,
    pub max_width: Option<(BigInt, Span)>,
    pub bridge_budget: Option<(BigInt, Span)>,
    pub fixed_stages: Option<Vec<Vec<Ident>>>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureNamedBridgesSpec {
    pub vertices: Vec<String>,
    pub edges: Vec<ShigureNamedBridgeEdge>,
    pub max_width: Option<u64>,
    pub bridge_budget: Option<u64>,
    pub fixed_stages: Option<Vec<Vec<String>>>,
    pub span: Span,
}

// ---- 2. 有限状態有向多重グラフの資源・費用・最適語グラフ（定理 E.5） ----

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawStateGraphState {
    pub id: Ident,
    pub resource: BigInt,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureStateGraphState {
    pub id: String,
    pub resource: u64,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawStateGraphEdge {
    pub id: Ident,
    pub from: Ident,
    pub to: Ident,
    pub cost: ShigureScalarLit,
    pub width: BigInt,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureStateGraphEdge {
    pub id: String,
    pub from: String,
    pub to: String,
    pub cost: ShigureScalarLit,
    pub width: u64,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawStateGraphSpec {
    pub states: Vec<RawStateGraphState>,
    pub edges: Vec<RawStateGraphEdge>,
    pub start: Ident,
    pub goal: Ident,
    pub max_width: (BigInt, Span),
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureStateGraphSpec {
    pub states: Vec<ShigureStateGraphState>,
    pub edges: Vec<ShigureStateGraphEdge>,
    pub start: String,
    pub goal: String,
    pub max_width: u64,
    pub span: Span,
}

// ---- 3. 時間付き局所費用の木分解合成と最適経路 groupoid（定理 E.6） ----

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawTreeVarDecl {
    pub id: Ident,
    pub domain: Vec<(String, Span)>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureTreeVarDecl {
    pub id: String,
    pub domain: Vec<String>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawTreeRelationDecl {
    pub id: Ident,
    pub vars: Vec<Ident>,
    pub tuples: Vec<Vec<(String, Span)>>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureTreeRelationDecl {
    pub id: String,
    pub vars: Vec<String>,
    pub tuples: Vec<Vec<String>>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawTreeCostEntry {
    pub tuple: Vec<(String, Span)>,
    pub cost: ShigureScalarLit,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureTreeCostEntry {
    pub tuple: Vec<String>,
    pub cost: ShigureScalarLit,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawTreeCostFnDecl {
    pub id: Ident,
    pub vars: Vec<Ident>,
    pub default_cost: Option<(ShigureScalarLit, Span)>,
    pub entries: Vec<RawTreeCostEntry>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureTreeCostFnDecl {
    pub id: String,
    pub vars: Vec<String>,
    pub default_cost: Option<ShigureScalarLit>,
    pub entries: Vec<ShigureTreeCostEntry>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawTreeBagDecl {
    pub id: Ident,
    pub vars: Vec<Ident>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureTreeBagDecl {
    pub id: String,
    pub vars: Vec<String>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawTreeEdgeDecl {
    pub a: Ident,
    pub b: Ident,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureTreeEdgeDecl {
    pub a: String,
    pub b: String,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawGroupoidStateIso {
    pub id: Ident,
    pub from: (String, Span),
    pub to: (String, Span),
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureGroupoidStateIso {
    pub id: String,
    pub from: String,
    pub to: String,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawGroupoidStepMor {
    pub id: Ident,
    pub from: (String, Span),
    pub to: (String, Span),
    pub src_iso: Ident,
    pub dst_iso: Ident,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureGroupoidStepMor {
    pub id: String,
    pub from: String,
    pub to: String,
    pub src_iso: String,
    pub dst_iso: String,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawGroupoidSpec {
    pub state_isos: Vec<RawGroupoidStateIso>,
    pub state_identities: Vec<((String, Span), Ident, Span)>,
    pub state_compositions: Vec<(Ident, Ident, Ident, Span)>,
    pub state_var: Option<Ident>,
    pub alpha_var: Option<Ident>,
    pub beta_var: Option<Ident>,
    pub step_vars: Vec<Ident>,
    pub conn_vars: Vec<Ident>,
    pub fixed_vars: Vec<Ident>,
    pub step_mors: Vec<RawGroupoidStepMor>,
    pub step_identities: Vec<((String, Span), Ident, Span)>,
    pub step_compositions: Vec<(Ident, Ident, Ident, Span)>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureGroupoidSpec {
    pub state_isos: Vec<ShigureGroupoidStateIso>,
    pub state_identities: Vec<(String, String)>,
    pub state_compositions: Vec<(String, String, String)>,
    pub state_var: Option<String>,
    pub alpha_var: Option<String>,
    pub beta_var: Option<String>,
    pub step_vars: Vec<String>,
    pub conn_vars: Vec<String>,
    pub fixed_vars: Vec<String>,
    pub step_mors: Vec<ShigureGroupoidStepMor>,
    pub step_identities: Vec<(String, String)>,
    pub step_compositions: Vec<(String, String, String)>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawTreeGroupoidSpec {
    pub steps: (BigInt, Span),
    pub vars: Vec<RawTreeVarDecl>,
    pub relations: Vec<RawTreeRelationDecl>,
    pub cost_fns: Vec<RawTreeCostFnDecl>,
    pub bags: Vec<RawTreeBagDecl>,
    pub tree_edges: Vec<RawTreeEdgeDecl>,
    pub groupoid: Option<RawGroupoidSpec>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureTreeGroupoidSpec {
    pub steps: usize,
    pub vars: Vec<ShigureTreeVarDecl>,
    pub relations: Vec<ShigureTreeRelationDecl>,
    pub cost_fns: Vec<ShigureTreeCostFnDecl>,
    pub bags: Vec<ShigureTreeBagDecl>,
    pub tree_edges: Vec<ShigureTreeEdgeDecl>,
    pub groupoid: Option<ShigureGroupoidSpec>,
    pub span: Span,
}

// ---- 統合タスクモデル `shigure migration_plan` ----

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawMigrationPlanTask {
    pub name: Ident,
    pub domain: Option<RawCoeffDomain>,
    pub origins: Vec<RawOriginRef>,
    pub observed_coords: Vec<RawMigrationCoordSpec>,
    pub unbounded_paths: bool,
    pub infinite_candidates: bool,
    pub named_bridges: Option<RawNamedBridgesSpec>,
    pub state_graph: Option<RawStateGraphSpec>,
    pub tree_groupoid: Option<RawTreeGroupoidSpec>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureMigrationPlanTask {
    pub name: String,
    pub reading: String,
    pub coeff_domain: ShigureCoeffDomain,
    pub origins: Vec<ShigureOriginRef>,
    pub observed_coords: Vec<ShigureMigrationCoordSpec>,
    pub unbounded_paths: bool,
    pub infinite_candidates: bool,
    pub named_bridges: Option<ShigureNamedBridgesSpec>,
    pub state_graph: Option<ShigureStateGraphSpec>,
    pub tree_groupoid: Option<ShigureTreeGroupoidSpec>,
    pub span: Span,
}
