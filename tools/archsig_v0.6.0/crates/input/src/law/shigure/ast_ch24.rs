//! `shigure safe_scheme` 宣言（AAT 第24章 §24.1–24.6）の未解決 AST および検査済み入力モデル。

use super::ast_ext::ShigureScalarLit;
use super::ast_phase3::{
    RawMemberCoordValue, RawOriginRef, ShigureMemberCoordValue, ShigureOriginRef,
};
use super::{ShigureCoeffDomain, ShigurePolyExpr};
use crate::law::ast::{Ident, Span};
use std::collections::BTreeMap;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawSafeSchemeCoordSpec {
    pub id: Ident,
    pub value: RawMemberCoordValue,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureSafeSchemeCoordSpec {
    pub id: String,
    pub value: ShigureMemberCoordValue,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawSafeSchemeLawDecl {
    pub name: Ident,
    pub poly: ShigurePolyExpr,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureSafeSchemeLawDecl {
    pub name: String,
    pub poly: ShigurePolyExpr,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawSafeSchemeOpDecl {
    pub name: Ident,
    pub guard: Option<(String, Span)>,
    pub updates: Vec<(Ident, ShigurePolyExpr, Span)>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureSafeSchemeOpDecl {
    pub name: String,
    pub guard: Option<String>,
    pub updates: BTreeMap<String, ShigurePolyExpr>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawSafeSchemeInitialState {
    pub id: Ident,
    pub values: Vec<(Ident, RawMemberCoordValue, Span)>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureSafeSchemeInitialState {
    pub id: String,
    pub values: BTreeMap<String, ShigureMemberCoordValue>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawSafeSchemeDualState {
    pub id: Ident,
    pub values: Vec<(Ident, ShigureScalarLit, ShigureScalarLit, Span)>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureSafeSchemeDualState {
    pub id: String,
    pub values: BTreeMap<String, (ShigureScalarLit, ShigureScalarLit)>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawSafeSchemeTask {
    pub name: Ident,
    pub domain: Option<super::RawCoeffDomain>,
    pub origins: Vec<RawOriginRef>,
    pub observed_coords: Vec<RawSafeSchemeCoordSpec>,
    pub vars: Option<(Vec<Ident>, Span)>,
    pub laws: Vec<RawSafeSchemeLawDecl>,
    pub operations: Vec<RawSafeSchemeOpDecl>,
    pub initial_states: Vec<RawSafeSchemeInitialState>,
    pub dual_states: Vec<RawSafeSchemeDualState>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureSafeSchemeTask {
    pub name: String,
    pub reading: String,
    pub coeff_domain: ShigureCoeffDomain,
    pub origins: Vec<ShigureOriginRef>,
    pub observed_coords: Vec<ShigureSafeSchemeCoordSpec>,
    pub vars: Vec<String>,
    pub laws: Vec<ShigureSafeSchemeLawDecl>,
    pub operations: Vec<ShigureSafeSchemeOpDecl>,
    pub initial_states: Vec<ShigureSafeSchemeInitialState>,
    pub dual_states: Vec<ShigureSafeSchemeDualState>,
    pub span: Span,
}
