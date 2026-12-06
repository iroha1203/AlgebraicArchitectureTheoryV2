//! `shigure multi_lift` 宣言（AAT 第12章 §12.8–12.10）の未解決 AST および検査済み入力モデル。

use super::ast_phase3::{
    RawMemberCoordValue, RawOriginRef, ShigureMemberCoordValue, ShigureOriginRef,
};
use super::{ShigureCoeffDomain, ShigurePolyExpr};
use crate::law::ast::{Ident, Span};
use std::collections::BTreeMap;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawMultiLiftCoordSpec {
    pub id: Ident,
    pub value: RawMemberCoordValue,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureMultiLiftCoordSpec {
    pub id: String,
    pub value: ShigureMemberCoordValue,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawMultiLiftLawDecl {
    pub name: Ident,
    pub poly: ShigurePolyExpr,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureMultiLiftLawDecl {
    pub name: String,
    pub poly: ShigurePolyExpr,
    pub span: Span,
}

pub type RawCoordAssigns = Vec<(Ident, RawMemberCoordValue, Span)>;
pub type RawMulTableRow = (Vec<Ident>, Span);

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawMultiLiftNamedVec {
    pub id: Ident,
    pub values: RawCoordAssigns,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureMultiLiftNamedVec {
    pub id: String,
    pub values: BTreeMap<String, ShigureMemberCoordValue>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawMultiLiftTripleSpec {
    pub vars: Option<(Vec<Ident>, Span)>,
    pub laws: Vec<RawMultiLiftLawDecl>,
    pub base_point: Option<(RawCoordAssigns, Span)>,
    pub directions: Vec<RawMultiLiftNamedVec>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureMultiLiftTripleSpec {
    pub vars: Vec<String>,
    pub laws: Vec<ShigureMultiLiftLawDecl>,
    pub base_point: BTreeMap<String, ShigureMemberCoordValue>,
    pub directions: Vec<ShigureMultiLiftNamedVec>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawMultiLiftTransition {
    pub i: Ident,
    pub j: Ident,
    pub elem: Ident,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureMultiLiftTransition {
    pub i: String,
    pub j: String,
    pub elem: usize,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawMultiLiftAllowed {
    pub i: Ident,
    pub j: Ident,
    pub elems: Vec<Ident>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureMultiLiftAllowed {
    pub i: String,
    pub j: String,
    pub elems: Vec<usize>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawMultiLiftPsi {
    pub i: Ident,
    pub j: Ident,
    pub map: Vec<(Ident, Ident, Span)>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureMultiLiftPsi {
    pub i: String,
    pub j: String,
    pub map: Vec<usize>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawMultiLiftCocycle {
    pub i: Ident,
    pub j: Ident,
    pub k: Ident,
    pub elem: Ident,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureMultiLiftCocycle {
    pub i: String,
    pub j: String,
    pub k: String,
    pub elem: usize,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawMultiLiftOverlapSpec {
    pub elements: Option<(Vec<Ident>, Span)>,
    pub identity: Option<(Ident, Span)>,
    pub mul_table: Option<(Vec<RawMulTableRow>, Span)>,
    pub patches: Option<(Vec<Ident>, Span)>,
    pub effective_descent: Option<bool>,
    pub transitions: Vec<RawMultiLiftTransition>,
    pub allowed: Vec<RawMultiLiftAllowed>,
    pub psis: Vec<RawMultiLiftPsi>,
    pub cocycles: Vec<RawMultiLiftCocycle>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureMultiLiftOverlapSpec {
    pub elements: Vec<String>,
    pub identity: usize,
    pub mul_table: Vec<Vec<usize>>,
    pub patches: Vec<String>,
    pub effective_descent: bool,
    pub transitions: Vec<ShigureMultiLiftTransition>,
    pub allowed: Vec<ShigureMultiLiftAllowed>,
    pub psis: Vec<ShigureMultiLiftPsi>,
    pub cocycles: Vec<ShigureMultiLiftCocycle>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawMultiLiftTheoryComp {
    pub name: Ident,
    pub extra_laws: Vec<RawMultiLiftLawDecl>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureMultiLiftTheoryComp {
    pub name: String,
    pub extra_laws: Vec<ShigureMultiLiftLawDecl>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawMultiLiftFutureReqSpec {
    pub req_vars: Option<(Vec<Ident>, Span)>,
    pub internal_vars: Option<(Vec<Ident>, Span)>,
    pub laws: Vec<RawMultiLiftLawDecl>,
    pub base_ring_contrast: Option<String>,
    pub candidates: Vec<RawMultiLiftNamedVec>,
    pub requirements: Vec<RawMultiLiftNamedVec>,
    pub theory_comparisons: Vec<RawMultiLiftTheoryComp>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureMultiLiftFutureReqSpec {
    pub req_vars: Vec<String>,
    pub internal_vars: Vec<String>,
    pub laws: Vec<ShigureMultiLiftLawDecl>,
    pub base_ring_contrast: Option<String>,
    pub candidates: Vec<ShigureMultiLiftNamedVec>,
    pub requirements: Vec<ShigureMultiLiftNamedVec>,
    pub theory_comparisons: Vec<ShigureMultiLiftTheoryComp>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawMultiLiftTask {
    pub name: Ident,
    pub domain: Option<super::RawCoeffDomain>,
    pub origins: Vec<RawOriginRef>,
    pub observed_coords: Vec<RawMultiLiftCoordSpec>,
    pub triple_lift: Option<RawMultiLiftTripleSpec>,
    pub nonabelian_overlap: Option<RawMultiLiftOverlapSpec>,
    pub future_req: Option<RawMultiLiftFutureReqSpec>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureMultiLiftTask {
    pub name: String,
    pub reading: String,
    pub coeff_domain: ShigureCoeffDomain,
    pub origins: Vec<ShigureOriginRef>,
    pub observed_coords: Vec<ShigureMultiLiftCoordSpec>,
    pub triple_lift: Option<ShigureMultiLiftTripleSpec>,
    pub nonabelian_overlap: Option<ShigureMultiLiftOverlapSpec>,
    pub future_req: Option<ShigureMultiLiftFutureReqSpec>,
    pub span: Span,
}
