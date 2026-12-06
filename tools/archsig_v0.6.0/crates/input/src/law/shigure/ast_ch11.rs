//! `shigure open_repair` 宣言（AAT 第11章 §11.12）の未解決 AST および検査済み入力モデル。

use super::ast_phase3::{
    RawMemberCoordValue, RawOriginRef, ShigureMemberCoordValue, ShigureOriginRef,
};
use super::{ShigureCoeffDomain, ShigurePolyExpr};
use crate::law::ast::{Ident, Span};
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum OpenRepairEdgeRole {
    Fixed,
    AlwaysAllowed,
    Candidate,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawOpenRepairCoordSpec {
    pub id: Ident,
    pub value: RawMemberCoordValue,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureOpenRepairCoordSpec {
    pub id: String,
    pub value: ShigureMemberCoordValue,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawOpenRepairLawDecl {
    pub name: Ident,
    pub poly: ShigurePolyExpr,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureOpenRepairLawDecl {
    pub name: String,
    pub poly: ShigurePolyExpr,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawOpenRepairEdge {
    pub name: Ident,
    pub src: Ident,
    pub dst: Ident,
    pub role: OpenRepairEdgeRole,
    pub allowed_local: Option<bool>,
    pub allowed_ambient: Option<bool>,
    pub transport: Option<Vec<Vec<RawMemberCoordValue>>>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureOpenRepairEdge {
    pub name: String,
    pub src: String,
    pub dst: String,
    pub role: OpenRepairEdgeRole,
    pub allowed_local: Option<bool>,
    pub allowed_ambient: Option<bool>,
    pub transport: Option<Vec<Vec<ShigureMemberCoordValue>>>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawOpenRepairFace {
    pub name: Ident,
    pub lhs_path: Vec<Ident>,
    pub rhs_path: Vec<Ident>,
    pub fixed: bool,
    pub defect: Vec<RawMemberCoordValue>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureOpenRepairFace {
    pub name: String,
    pub lhs_path: Vec<String>,
    pub rhs_path: Vec<String>,
    pub fixed: bool,
    pub defect: Vec<ShigureMemberCoordValue>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawAmbientExtension {
    pub extra_vertices: Vec<Ident>,
    pub extra_fixed_vertices: Vec<Ident>,
    pub extra_edges: Vec<RawOpenRepairEdge>,
    pub extra_faces: Vec<RawOpenRepairFace>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureAmbientExtension {
    pub extra_vertices: Vec<String>,
    pub extra_fixed_vertices: Vec<String>,
    pub extra_edges: Vec<ShigureOpenRepairEdge>,
    pub extra_faces: Vec<ShigureOpenRepairFace>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawClosedImpossibilitySpec {
    pub kernel_dim: Option<(u32, Span)>,
    pub vertices: Option<(Vec<Ident>, Span)>,
    pub fixed_vertices: Vec<Ident>,
    pub permission_inclusion: Option<bool>,
    pub edges: Vec<RawOpenRepairEdge>,
    pub faces: Vec<RawOpenRepairFace>,
    pub ambient_extension: Option<RawAmbientExtension>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureClosedImpossibilitySpec {
    pub kernel_dim: usize,
    pub vertices: Vec<String>,
    pub fixed_vertices: Vec<String>,
    pub permission_inclusion: bool,
    pub edges: Vec<ShigureOpenRepairEdge>,
    pub faces: Vec<ShigureOpenRepairFace>,
    pub ambient_extension: Option<ShigureAmbientExtension>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawInternalSideSpec {
    pub internal_vars: Vec<Ident>,
    pub internal_candidates: Vec<Ident>,
    pub laws: Vec<RawOpenRepairLawDecl>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureInternalSideSpec {
    pub internal_vars: Vec<String>,
    pub internal_candidates: Vec<String>,
    pub laws: Vec<ShigureOpenRepairLawDecl>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawOpenRepairScopeSpec {
    pub name: Ident,
    pub shared_allowed: Vec<Ident>,
    pub before_allowed: Vec<Ident>,
    pub after_allowed: Vec<Ident>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureOpenRepairScopeSpec {
    pub name: String,
    pub shared_allowed: Vec<String>,
    pub before_allowed: Vec<String>,
    pub after_allowed: Vec<String>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawSubdivisionWitness {
    pub replaced_edge: Ident,
    pub split_edges: [Ident; 2],
    pub transport_factor: RawMemberCoordValue,
    pub new_vertex_fixed: bool,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureSubdivisionWitness {
    pub replaced_edge: String,
    pub split_edges: [String; 2],
    pub transport_factor: ShigureMemberCoordValue,
    pub new_vertex_fixed: bool,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawStrictIsoWitness {
    pub forward: Vec<(Ident, ShigurePolyExpr, Span)>,
    pub backward: Vec<(Ident, ShigurePolyExpr, Span)>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureStrictIsoWitness {
    pub forward: BTreeMap<String, ShigurePolyExpr>,
    pub backward: BTreeMap<String, ShigurePolyExpr>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawInternalReplaceSpec {
    pub shared_vars: Vec<Ident>,
    pub shared_candidates: Vec<Ident>,
    pub external_vars: Vec<Ident>,
    pub nonlinear_out_of_scope: bool,
    pub before_side: Option<RawInternalSideSpec>,
    pub after_side: Option<RawInternalSideSpec>,
    pub scopes: Vec<RawOpenRepairScopeSpec>,
    pub subdivision: Option<RawSubdivisionWitness>,
    pub strict_iso: Option<RawStrictIsoWitness>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureInternalReplaceSpec {
    pub shared_vars: Vec<String>,
    pub shared_candidates: Vec<String>,
    pub external_vars: Vec<String>,
    pub nonlinear_out_of_scope: bool,
    pub before_side: ShigureInternalSideSpec,
    pub after_side: ShigureInternalSideSpec,
    pub scopes: Vec<ShigureOpenRepairScopeSpec>,
    pub subdivision: Option<ShigureSubdivisionWitness>,
    pub strict_iso: Option<ShigureStrictIsoWitness>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawOpenRepairTask {
    pub name: Ident,
    pub domain: Option<super::RawCoeffDomain>,
    pub origins: Vec<RawOriginRef>,
    pub observed_coords: Vec<RawOpenRepairCoordSpec>,
    pub closed_impossibility: Option<RawClosedImpossibilitySpec>,
    pub internal_replace: Option<RawInternalReplaceSpec>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureOpenRepairTask {
    pub name: String,
    pub reading: String,
    pub coeff_domain: ShigureCoeffDomain,
    pub origins: Vec<ShigureOriginRef>,
    pub observed_coords: Vec<ShigureOpenRepairCoordSpec>,
    pub closed_impossibility: Option<ShigureClosedImpossibilitySpec>,
    pub internal_replace: Option<ShigureInternalReplaceSpec>,
    pub span: Span,
}
