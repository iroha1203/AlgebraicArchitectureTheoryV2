//! `shigure repair_obs` 宣言（AAT 第21章後半 §21.8–21.14）の未解決 AST および検査済み入力モデル。

use super::ast_ext::ShigureScalarLit;
use super::ast_phase3::{
    RawMemberCoordValue, RawOriginRef, ShigureMemberCoordValue, ShigureOriginRef,
};
use super::ast_phase5_obs::{RawSymbolicValue, ShigureSymbolicValue};
use super::{RawCoeffDomain, ShigureCoeffDomain};
use crate::law::ast::{Ident, QName, Span};
use num_bigint::BigInt;

// ---- 1. 適応的問い合わせ決定木（定理 21.20 / 命題 21.16）----

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawAdaptiveQuery {
    pub id: Ident,
    pub cost: Option<ShigureScalarLit>,
    pub origin: RawOriginRef,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureAdaptiveQuery {
    pub id: String,
    pub cost: Option<ShigureScalarLit>,
    pub origin: ShigureOriginRef,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawAdaptiveCandidate {
    pub id: Ident,
    pub output: String,
    pub responses: Vec<(Ident, RawSymbolicValue, Span)>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureAdaptiveCandidate {
    pub id: String,
    pub output: String,
    pub responses: Vec<(String, ShigureSymbolicValue)>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RawAdaptiveSpec {
    Direct {
        queries: Vec<RawAdaptiveQuery>,
        candidates: Vec<RawAdaptiveCandidate>,
        span: Span,
    },
    FromObservations {
        observations_task: QName,
        span: Span,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ShigureAdaptiveSpec {
    Direct {
        queries: Vec<ShigureAdaptiveQuery>,
        candidates: Vec<ShigureAdaptiveCandidate>,
        span: Span,
    },
    FromObservations {
        observations_task: String,
        span: Span,
    },
}

// ---- 2. 凍結範囲の三項保存則（定理 21.17 / 例 21.18）----

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawConservationEdge {
    pub id: Ident,
    pub coords: Vec<usize>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureConservationEdge {
    pub id: String,
    pub coords: Vec<usize>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawConservationScope {
    pub id: Ident,
    pub edges: Vec<Ident>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureConservationScope {
    pub id: String,
    pub edges: Vec<String>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawConservationSpec {
    pub finite_exponent: Option<(BigInt, Span)>,
    pub dim0: usize,
    pub dim1: usize,
    pub dim2: usize,
    pub d0: Vec<Vec<ShigureScalarLit>>,
    pub d1: Vec<Vec<ShigureScalarLit>>,
    pub always_allowed: Vec<usize>,
    pub edges: Vec<RawConservationEdge>,
    pub scopes: Vec<RawConservationScope>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureConservationSpec {
    pub finite_exponent: Option<BigInt>,
    pub dim0: usize,
    pub dim1: usize,
    pub dim2: usize,
    pub d0: Vec<Vec<ShigureScalarLit>>,
    pub d1: Vec<Vec<ShigureScalarLit>>,
    pub always_allowed: Vec<usize>,
    pub edges: Vec<ShigureConservationEdge>,
    pub scopes: Vec<ShigureConservationScope>,
    pub span: Span,
}

// ---- 3. 整数アフィン修復の観測十分性と剰余障害（定理 21.23, 補題 21.24, 定理 21.25）----

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RawIntegerQueryKind {
    Linear {
        coeffs: Vec<ShigureScalarLit>,
    },
    Residue {
        coeffs: Vec<ShigureScalarLit>,
        modulus: BigInt,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ShigureIntegerQueryKind {
    Linear {
        coeffs: Vec<BigInt>,
    },
    Residue {
        coeffs: Vec<BigInt>,
        modulus: BigInt,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawIntegerQuery {
    pub id: Ident,
    pub kind: RawIntegerQueryKind,
    pub cost: Option<ShigureScalarLit>,
    pub origin: RawOriginRef,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureIntegerQuery {
    pub id: String,
    pub kind: ShigureIntegerQueryKind,
    pub cost: Option<ShigureScalarLit>,
    pub origin: ShigureOriginRef,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawIntegerSufficiencySpec {
    pub num_repair_vars: usize,
    pub num_input_vars: usize,
    pub d_matrix: Vec<Vec<ShigureScalarLit>>,
    pub b_matrix: Vec<Vec<ShigureScalarLit>>,
    pub b0: Vec<RawMemberCoordValue>,
    pub v0: Option<Vec<RawMemberCoordValue>>,
    pub lattice_generators: Option<Vec<Vec<ShigureScalarLit>>>,
    pub empty_family: bool,
    pub queries: Vec<RawIntegerQuery>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureIntegerSufficiencySpec {
    pub num_repair_vars: usize,
    pub num_input_vars: usize,
    pub d_matrix: Vec<Vec<BigInt>>,
    pub b_matrix: Vec<Vec<BigInt>>,
    pub b0: Vec<ShigureMemberCoordValue>,
    pub v0: Option<Vec<ShigureMemberCoordValue>>,
    pub lattice_generators: Option<Vec<Vec<BigInt>>>,
    pub empty_family: bool,
    pub queries: Vec<ShigureIntegerQuery>,
    pub span: Span,
}

// ---- 4. 上書き置換と範囲×観測パレート最適化（構成 21.27〜定理 21.34）----

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ShigureOverwriteMode {
    FixedOverwrite,
    ChooseWithinScope,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawOverwriteEdge {
    pub id: Ident,
    pub linear: Vec<Vec<ShigureScalarLit>>,
    pub base_translation: Vec<RawMemberCoordValue>,
    pub input_matrix: Vec<Vec<ShigureScalarLit>>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureOverwriteEdge {
    pub id: String,
    pub linear: Vec<Vec<ShigureScalarLit>>,
    pub base_translation: Vec<ShigureMemberCoordValue>,
    pub input_matrix: Vec<Vec<ShigureScalarLit>>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawOverwriteFace {
    pub id: Ident,
    pub left: Vec<Ident>,
    pub right: Vec<Ident>,
    pub base_comparison: Vec<RawMemberCoordValue>,
    pub input_matrix: Vec<Vec<ShigureScalarLit>>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureOverwriteFace {
    pub id: String,
    pub left: Vec<String>,
    pub right: Vec<String>,
    pub base_comparison: Vec<ShigureMemberCoordValue>,
    pub input_matrix: Vec<Vec<ShigureScalarLit>>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawOverwriteInputPoint {
    pub id: Ident,
    pub values: Vec<RawMemberCoordValue>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureOverwriteInputPoint {
    pub id: String,
    pub values: Vec<ShigureMemberCoordValue>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RawOverwriteQueryKind {
    Linear {
        coeffs: Vec<ShigureScalarLit>,
    },
    Residue {
        coeffs: Vec<ShigureScalarLit>,
        modulus: BigInt,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ShigureOverwriteQueryKind {
    Linear {
        coeffs: Vec<ShigureScalarLit>,
    },
    Residue {
        coeffs: Vec<BigInt>,
        modulus: BigInt,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawOverwriteQuery {
    pub id: Ident,
    pub kind: RawOverwriteQueryKind,
    pub cost: ShigureScalarLit,
    pub origin: RawOriginRef,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureOverwriteQuery {
    pub id: String,
    pub kind: ShigureOverwriteQueryKind,
    pub cost: ShigureScalarLit,
    pub origin: ShigureOriginRef,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawOverwriteScope {
    pub id: Ident,
    pub edges: Vec<Ident>,
    pub cost: ShigureScalarLit,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureOverwriteScope {
    pub id: String,
    pub edges: Vec<String>,
    pub cost: ShigureScalarLit,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawParetoWeightQuery {
    pub id: Ident,
    pub alpha: ShigureScalarLit,
    pub beta: ShigureScalarLit,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureParetoWeightQuery {
    pub id: String,
    pub alpha: ShigureScalarLit,
    pub beta: ShigureScalarLit,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawOverwriteParetoSpec {
    pub mode: ShigureOverwriteMode,
    pub nucleus_dim: usize,
    pub input_dim: usize,
    pub edges: Vec<RawOverwriteEdge>,
    pub faces: Vec<RawOverwriteFace>,
    pub v0: Option<Vec<RawMemberCoordValue>>,
    pub lattice_generators: Option<Vec<Vec<ShigureScalarLit>>>,
    pub empty_family: bool,
    pub input_points: Vec<RawOverwriteInputPoint>,
    pub queries: Vec<RawOverwriteQuery>,
    pub scopes: Vec<RawOverwriteScope>,
    pub comparisons: Vec<(Ident, Ident, Span)>,
    pub weight_queries: Vec<RawParetoWeightQuery>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureOverwriteParetoSpec {
    pub mode: ShigureOverwriteMode,
    pub nucleus_dim: usize,
    pub input_dim: usize,
    pub edges: Vec<ShigureOverwriteEdge>,
    pub faces: Vec<ShigureOverwriteFace>,
    pub v0: Option<Vec<ShigureMemberCoordValue>>,
    pub lattice_generators: Option<Vec<Vec<BigInt>>>,
    pub empty_family: bool,
    pub input_points: Vec<ShigureOverwriteInputPoint>,
    pub queries: Vec<ShigureOverwriteQuery>,
    pub scopes: Vec<ShigureOverwriteScope>,
    pub comparisons: Vec<(String, String)>,
    pub weight_queries: Vec<ShigureParetoWeightQuery>,
    pub span: Span,
}

// ---- 統合タスクモデル `shigure repair_obs` ----

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawRepairObsTask {
    pub name: Ident,
    pub domain: RawCoeffDomain,
    pub origins: Vec<RawOriginRef>,
    pub adaptive: Option<RawAdaptiveSpec>,
    pub conservation: Option<RawConservationSpec>,
    pub integer_sufficiency: Option<RawIntegerSufficiencySpec>,
    pub overwrite_pareto: Option<RawOverwriteParetoSpec>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureRepairObsTask {
    pub name: String,
    pub reading: String,
    pub coeff_domain: ShigureCoeffDomain,
    pub origins: Vec<ShigureOriginRef>,
    pub adaptive: Option<ShigureAdaptiveSpec>,
    pub conservation: Option<ShigureConservationSpec>,
    pub integer_sufficiency: Option<ShigureIntegerSufficiencySpec>,
    pub overwrite_pareto: Option<ShigureOverwriteParetoSpec>,
    pub span: Span,
}
