//! `shigure hankel_realization` 宣言（AAT 第23章 §23.4）の未解決 AST および検査済み入力モデル。

use super::ast_phase3::{
    RawMemberCoordValue, RawOriginRef, ShigureMemberCoordValue, ShigureOriginRef,
};
use super::{ShigureCoeffDomain, ShigureScalarLit};
use crate::law::ast::{Ident, Span};
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum HankelLawKind {
    State,
    Input,
    Output,
    Io,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawHankelCoordSpec {
    pub id: Ident,
    pub value: RawMemberCoordValue,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureHankelCoordSpec {
    pub id: String,
    pub value: ShigureMemberCoordValue,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawHankelSortDecl {
    pub name: Ident,
    pub state_dim: usize,
    pub input_dim: usize,
    pub output_dim: usize,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureHankelSortDecl {
    pub name: String,
    pub state_dim: usize,
    pub input_dim: usize,
    pub output_dim: usize,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawHankelOpDecl {
    pub name: Ident,
    pub src: Ident,
    pub dst: Ident,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureHankelOpDecl {
    pub name: String,
    pub src: String,
    pub dst: String,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawHankelLawTerm {
    pub negated: bool,
    pub coeff: ShigureScalarLit,
    pub path: Vec<Ident>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureHankelLawTerm {
    pub negated: bool,
    pub coeff: ShigureScalarLit,
    pub path: Vec<String>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawHankelLawDecl {
    pub name: Ident,
    pub kind: HankelLawKind,
    pub src: Ident,
    pub dst: Ident,
    pub terms: Vec<RawHankelLawTerm>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureHankelLawDecl {
    pub name: String,
    pub kind: HankelLawKind,
    pub src: String,
    pub dst: String,
    pub terms: Vec<ShigureHankelLawTerm>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawHankelTableEntry {
    pub path: Vec<Ident>,
    pub src: Ident,
    pub dst: Ident,
    pub matrix: Vec<Vec<RawMemberCoordValue>>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureHankelTableEntry {
    pub path: Vec<String>,
    pub src: String,
    pub dst: String,
    pub matrix: Vec<Vec<ShigureMemberCoordValue>>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawHankelRealizationBody {
    pub inputs: Vec<(Ident, Vec<Vec<RawMemberCoordValue>>, Span)>,
    pub outputs: Vec<(Ident, Vec<Vec<RawMemberCoordValue>>, Span)>,
    pub op_matrices: Vec<(Ident, Vec<Vec<RawMemberCoordValue>>, Span)>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureHankelRealizationBody {
    pub inputs: BTreeMap<String, Vec<Vec<ShigureMemberCoordValue>>>,
    pub outputs: BTreeMap<String, Vec<Vec<ShigureMemberCoordValue>>>,
    pub op_matrices: BTreeMap<String, Vec<Vec<ShigureMemberCoordValue>>>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawHankelCompareSpec {
    pub left: RawHankelRealizationBody,
    pub right: RawHankelRealizationBody,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureHankelCompareSpec {
    pub left: ShigureHankelRealizationBody,
    pub right: ShigureHankelRealizationBody,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawHankelRealizationTask {
    pub name: Ident,
    pub domain: Option<super::RawCoeffDomain>,
    pub origins: Vec<RawOriginRef>,
    pub observed_coords: Vec<RawHankelCoordSpec>,
    pub nonlinear_out_of_scope: bool,
    pub sorts: Vec<RawHankelSortDecl>,
    pub ops: Vec<RawHankelOpDecl>,
    pub laws: Vec<RawHankelLawDecl>,
    pub hankel_table: Option<Vec<RawHankelTableEntry>>,
    pub minimality_check: Option<RawHankelRealizationBody>,
    pub compare_realizations: Option<RawHankelCompareSpec>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureHankelRealizationTask {
    pub name: String,
    pub reading: String,
    pub coeff_domain: ShigureCoeffDomain,
    pub origins: Vec<ShigureOriginRef>,
    pub observed_coords: Vec<ShigureHankelCoordSpec>,
    pub nonlinear_out_of_scope: bool,
    pub sorts: Vec<ShigureHankelSortDecl>,
    pub ops: Vec<ShigureHankelOpDecl>,
    pub laws: Vec<ShigureHankelLawDecl>,
    pub hankel_table: Option<Vec<ShigureHankelTableEntry>>,
    pub minimality_check: Option<ShigureHankelRealizationBody>,
    pub compare_realizations: Option<ShigureHankelCompareSpec>,
    pub span: Span,
}
