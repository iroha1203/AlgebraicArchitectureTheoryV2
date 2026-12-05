//! `shigure visibility` 宣言（AAT 第20章後半 §20.9–20.11）の未解決 AST および検査済み入力モデル。

use super::ast_ext::ShigureScalarLit;
use super::ast_phase3::{
    RawMemberCoordValue, RawOriginRef, ShigureMemberCoordValue, ShigureOriginRef,
};
use super::{RawCoeffDomain, ShigureCoeffDomain};
use crate::law::ast::{Ident, Span};

pub type RawRowOutputEntry = (Ident, Vec<(String, Span)>, Span);
pub type CheckedRowOutputMap = Vec<(String, Vec<String>)>;

// ---- 観測参照（任意の ArchMap 座標束縛） ----

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawVisibilityCoordSpec {
    pub id: Ident,
    pub value: RawMemberCoordValue,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureVisibilityCoordSpec {
    pub id: String,
    pub value: ShigureMemberCoordValue,
    pub span: Span,
}

// ---- 支持割り当て（構成 20.21） ----

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VisibilitySupportKind {
    PrimitiveCondition,
    LawSupport,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawVisibilitySupportDecl {
    pub kind: VisibilitySupportKind,
    pub id: Ident,
    pub support: Vec<Ident>,
    pub patch: Ident,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureVisibilitySupportDecl {
    pub kind: VisibilitySupportKind,
    pub id: String,
    pub support: Vec<String>,
    pub patch: String,
    pub span: Span,
}

// ---- 1. 有限表モード（設定 20.18 / 構成 20.21 / 定理 20.25） ----

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawVisibilityTableRow {
    pub id: Ident,
    pub values: Vec<(String, Span)>,
    pub eval: Vec<(String, Span)>,
    pub ok: bool,
    pub pub_vals: Vec<(String, Span)>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureVisibilityTableRow {
    pub id: String,
    pub values: Vec<String>,
    pub eval: Vec<String>,
    pub ok: bool,
    pub pub_vals: Vec<String>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawVisibilityTablePatch {
    pub id: Ident,
    pub coords: Vec<Ident>,
    pub rows: Vec<RawVisibilityTableRow>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureVisibilityTablePatch {
    pub id: String,
    pub coords: Vec<String>,
    pub rows: Vec<ShigureVisibilityTableRow>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawVisibilityTableSharedReadout {
    pub id: Ident,
    pub p1: Ident,
    pub p2: Ident,
    pub left_patch: Option<Ident>,
    pub left_map: Vec<RawRowOutputEntry>,
    pub right_patch: Option<Ident>,
    pub right_map: Vec<RawRowOutputEntry>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureVisibilityTableSharedReadout {
    pub id: String,
    pub p1: String,
    pub p2: String,
    pub left_map: CheckedRowOutputMap,
    pub right_map: CheckedRowOutputMap,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RawVisibilityTableCandidateKind {
    Local {
        patch: Ident,
        map: Vec<RawRowOutputEntry>,
    },
    Shared {
        p1: Ident,
        p2: Ident,
        left_patch: Option<Ident>,
        left_map: Vec<RawRowOutputEntry>,
        right_patch: Option<Ident>,
        right_map: Vec<RawRowOutputEntry>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ShigureVisibilityTableCandidateKind {
    Local {
        patch: String,
        map: CheckedRowOutputMap,
    },
    Shared {
        p1: String,
        p2: String,
        left_map: CheckedRowOutputMap,
        right_map: CheckedRowOutputMap,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawVisibilityTableCandidate {
    pub id: Ident,
    pub cost: Option<(ShigureScalarLit, Span)>,
    pub origin: Option<RawOriginRef>,
    pub kind: RawVisibilityTableCandidateKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureVisibilityTableCandidate {
    pub id: String,
    pub cost: Option<ShigureScalarLit>,
    pub origin: ShigureOriginRef,
    pub kind: ShigureVisibilityTableCandidateKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawVisibilityFiniteTableSpec {
    pub coords: Vec<Ident>,
    pub patches: Vec<RawVisibilityTablePatch>,
    pub supports: Vec<RawVisibilitySupportDecl>,
    pub shared_readouts: Vec<RawVisibilityTableSharedReadout>,
    pub candidates: Vec<RawVisibilityTableCandidate>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureVisibilityFiniteTableSpec {
    pub coords: Vec<String>,
    pub patches: Vec<ShigureVisibilityTablePatch>,
    pub supports: Vec<ShigureVisibilitySupportDecl>,
    pub shared_readouts: Vec<ShigureVisibilityTableSharedReadout>,
    pub candidates: Vec<ShigureVisibilityTableCandidate>,
    pub span: Span,
}

// ---- 2. アフィン変更族モード（定理 20.19 / 例 20.20 / 定理 20.22 / 命題 20.26） ----

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawVisibilityAffinePatch {
    pub id: Ident,
    pub coords: Vec<Ident>,
    pub base_point: Vec<ShigureScalarLit>,
    pub direction_matrix: Vec<Vec<ShigureScalarLit>>,
    pub eval_matrix: Vec<Vec<ShigureScalarLit>>,
    pub eval_offset: Vec<ShigureScalarLit>,
    pub pub_matrix: Vec<Vec<ShigureScalarLit>>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureVisibilityAffinePatch {
    pub id: String,
    pub coords: Vec<String>,
    pub base_point: Vec<ShigureScalarLit>,
    pub direction_matrix: Vec<Vec<ShigureScalarLit>>,
    pub eval_matrix: Vec<Vec<ShigureScalarLit>>,
    pub eval_offset: Vec<ShigureScalarLit>,
    pub pub_matrix: Vec<Vec<ShigureScalarLit>>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawVisibilityAffineSharedReadout {
    pub id: Ident,
    pub p1: Ident,
    pub p2: Ident,
    pub on_coords: Vec<Ident>,
    pub left_patch: Option<Ident>,
    pub left_matrix: Vec<Vec<ShigureScalarLit>>,
    pub right_patch: Option<Ident>,
    pub right_matrix: Vec<Vec<ShigureScalarLit>>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureVisibilityAffineSharedReadout {
    pub id: String,
    pub p1: String,
    pub p2: String,
    pub on_coords: Vec<String>,
    pub matrix: Vec<Vec<ShigureScalarLit>>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RawVisibilityAffineCandidateKind {
    Local {
        patch: Ident,
        matrix: Vec<Vec<ShigureScalarLit>>,
    },
    Shared {
        p1: Ident,
        p2: Ident,
        on_coords: Vec<Ident>,
        left_patch: Option<Ident>,
        left_matrix: Vec<Vec<ShigureScalarLit>>,
        right_patch: Option<Ident>,
        right_matrix: Vec<Vec<ShigureScalarLit>>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ShigureVisibilityAffineCandidateKind {
    Local {
        patch: String,
        matrix: Vec<Vec<ShigureScalarLit>>,
    },
    Shared {
        p1: String,
        p2: String,
        on_coords: Vec<String>,
        matrix: Vec<Vec<ShigureScalarLit>>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawVisibilityAffineCandidate {
    pub id: Ident,
    pub cost: Option<(ShigureScalarLit, Span)>,
    pub origin: Option<RawOriginRef>,
    pub kind: RawVisibilityAffineCandidateKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureVisibilityAffineCandidate {
    pub id: String,
    pub cost: Option<ShigureScalarLit>,
    pub origin: ShigureOriginRef,
    pub kind: ShigureVisibilityAffineCandidateKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawVisibilityAffineSpec {
    pub coords: Vec<Ident>,
    pub patches: Vec<RawVisibilityAffinePatch>,
    pub supports: Vec<RawVisibilitySupportDecl>,
    pub shared_readouts: Vec<RawVisibilityAffineSharedReadout>,
    pub candidates: Vec<RawVisibilityAffineCandidate>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureVisibilityAffineSpec {
    pub coords: Vec<String>,
    pub patches: Vec<ShigureVisibilityAffinePatch>,
    pub supports: Vec<ShigureVisibilitySupportDecl>,
    pub shared_readouts: Vec<ShigureVisibilityAffineSharedReadout>,
    pub candidates: Vec<ShigureVisibilityAffineCandidate>,
    pub span: Span,
}

// ---- 統合タスクモデル `shigure visibility` ----

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawVisibilityTask {
    pub name: Ident,
    pub domain: Option<RawCoeffDomain>,
    pub origins: Vec<RawOriginRef>,
    pub observed_coords: Vec<RawVisibilityCoordSpec>,
    pub nonlinear_out_of_scope: bool,
    pub finite_table: Option<RawVisibilityFiniteTableSpec>,
    pub affine: Option<RawVisibilityAffineSpec>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureVisibilityTask {
    pub name: String,
    pub reading: String,
    pub coeff_domain: ShigureCoeffDomain,
    pub origins: Vec<ShigureOriginRef>,
    pub observed_coords: Vec<ShigureVisibilityCoordSpec>,
    pub nonlinear_out_of_scope: bool,
    pub finite_table: Option<ShigureVisibilityFiniteTableSpec>,
    pub affine: Option<ShigureVisibilityAffineSpec>,
    pub span: Span,
}
