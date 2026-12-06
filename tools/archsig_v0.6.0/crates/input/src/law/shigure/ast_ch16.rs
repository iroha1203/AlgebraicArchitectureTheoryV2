//! `shigure integer_obstruction` 宣言（AAT 第16章 §16.12・付録 C §C.5–C.7）の未解決 AST および検査済み入力モデル。

use super::ShigureCoeffDomain;
use super::ast_phase3::{
    RawMemberCoordValue, RawOriginRef, ShigureMemberCoordValue, ShigureOriginRef,
};
use crate::law::ast::{Ident, Span};
use std::collections::BTreeMap;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawIntObsCoordSpec {
    pub id: Ident,
    pub value: RawMemberCoordValue,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureIntObsCoordSpec {
    pub id: String,
    pub value: ShigureMemberCoordValue,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawIntObsDiffSpec {
    pub degree: usize,
    pub matrix: Vec<Vec<RawMemberCoordValue>>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawIntObsComplexSpec {
    pub name: Ident,
    pub dims: Vec<usize>,
    pub diffs: Vec<RawIntObsDiffSpec>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureIntObsComplexSpec {
    pub name: String,
    pub dims: Vec<usize>,
    pub diffs: BTreeMap<usize, Vec<Vec<ShigureMemberCoordValue>>>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawIntObsRepairCheckSpec {
    pub degree: usize,
    pub cocycle: Vec<RawMemberCoordValue>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureIntObsRepairCheckSpec {
    pub degree: usize,
    pub cocycle: Vec<ShigureMemberCoordValue>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawIntObsMapSpec {
    pub degree: usize,
    pub matrix: Vec<Vec<RawMemberCoordValue>>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawIntObsZeroReflectionSpec {
    pub degree: usize,
    pub maps: Vec<RawIntObsMapSpec>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureIntObsZeroReflectionSpec {
    pub degree: usize,
    pub maps: BTreeMap<usize, Vec<Vec<ShigureMemberCoordValue>>>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawIntObsPeriodBoundSpec {
    pub degree: usize,
    pub cocycle: Option<Vec<RawMemberCoordValue>>,
    pub cycle_basis: Option<Vec<Vec<RawMemberCoordValue>>>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureIntObsPeriodBoundSpec {
    pub degree: usize,
    pub cocycle: Option<Vec<ShigureMemberCoordValue>>,
    pub cycle_basis: Option<Vec<Vec<ShigureMemberCoordValue>>>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawIntObsTask {
    pub name: Ident,
    pub domain: Option<RawCoeffDomain>,
    pub origins: Vec<RawOriginRef>,
    pub observed_coords: Vec<RawIntObsCoordSpec>,
    pub complex: RawIntObsComplexSpec,
    pub target_complex: Option<RawIntObsComplexSpec>,
    pub repair_check: Option<RawIntObsRepairCheckSpec>,
    pub zero_reflection: Option<RawIntObsZeroReflectionSpec>,
    pub period_bound: Option<RawIntObsPeriodBoundSpec>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShigureIntObsTask {
    pub name: String,
    pub reading: String,
    pub coeff_domain: ShigureCoeffDomain,
    pub origins: Vec<ShigureOriginRef>,
    pub observed_coords: Vec<ShigureIntObsCoordSpec>,
    pub complex: ShigureIntObsComplexSpec,
    pub target_complex: Option<ShigureIntObsComplexSpec>,
    pub repair_check: Option<ShigureIntObsRepairCheckSpec>,
    pub zero_reflection: Option<ShigureIntObsZeroReflectionSpec>,
    pub period_bound: Option<ShigureIntObsPeriodBoundSpec>,
    pub span: Span,
}

use super::RawCoeffDomain;
