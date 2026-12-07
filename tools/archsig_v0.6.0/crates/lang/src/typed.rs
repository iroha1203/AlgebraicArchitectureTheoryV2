//! 型検査・名前解決済みのスパン非依存コア式 IR（`TypedExpr`）および検査済み Law 宣言。

use crate::ast::expr::{BinaryOp, QuantKind, UnaryOp};
use crate::ast::law::InvariantRole;
use crate::ast::types::RatOrIntLit;
use crate::check::schema::ResolvedType;
use crate::span::Span;
use num_bigint::{BigInt, BigUint};

/// スパンを持たない、型および解決済み識別子つきのコア式。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypedExpr {
    pub kind: TypedExprKind,
    pub ty: ResolvedType,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TypedQuantDomain {
    Collection(Box<TypedExpr>),
    Type(ResolvedType),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypedPattern {
    pub kind: TypedPatternKind,
    pub ty: ResolvedType,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TypedPatternKind {
    Wildcard,
    Unit,
    Bool(bool),
    String(String),
    Int(BigInt),
    Rat {
        num: BigInt,
        den: BigInt,
    },
    Fp {
        value: BigInt,
        modulus: BigUint,
    },
    None,
    Some(Box<TypedPattern>),
    Tuple(Vec<TypedPattern>),
    Ctor {
        data_qname: String,
        ctor_qname: String,
        ctor_short: String,
        args: Vec<TypedPattern>,
    },
    Var(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypedMatchArm {
    pub pattern: TypedPattern,
    pub body: TypedExpr,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TypedExprKind {
    Unit,
    Bool(bool),
    String(String),
    Int(BigInt),
    Rat {
        num: BigInt,
        den: BigInt,
    },
    Fp {
        value: BigInt,
        modulus: BigUint,
    },
    None,
    Some(Box<TypedExpr>),
    Var(String),
    /// 名前解決済みの `view` 呼び出し（0 引数 `QualDecl` および `Call` を統合）。
    ViewCall {
        view_qname: String,
        args: Vec<TypedExpr>,
    },
    /// 解決済み `data` コンストラクタ（0 引数および引数つき）。
    Ctor {
        data_qname: String,
        ctor_qname: String,
        ctor_short: String,
        args: Vec<TypedExpr>,
    },
    /// ローカル関数値 (`Fn<...>`) の呼び出し。
    FnCall {
        callee: Box<TypedExpr>,
        args: Vec<TypedExpr>,
    },
    Tuple(Vec<TypedExpr>),
    ListLit(Vec<TypedExpr>),
    ListComp {
        elem: Box<TypedExpr>,
        var: String,
        var_ty: ResolvedType,
        iter: Box<TypedExpr>,
        filter: Option<Box<TypedExpr>>,
    },
    SetLit(Vec<TypedExpr>),
    SetComp {
        elem: Box<TypedExpr>,
        var: String,
        var_ty: ResolvedType,
        iter: Box<TypedExpr>,
        filter: Option<Box<TypedExpr>>,
    },
    OwnedAll {
        target_qname: String,
        owner: Box<TypedExpr>,
    },
    Count(Box<TypedExpr>),
    Sum(Box<TypedExpr>),
    Rem {
        expr: Box<TypedExpr>,
        modulus: BigUint,
    },
    FieldAccess {
        target: Box<TypedExpr>,
        owner_type_qname: String,
        field: String,
        primed: bool,
    },
    TupleIndex {
        target: Box<TypedExpr>,
        index: usize,
    },
    Index {
        target: Box<TypedExpr>,
        index: Box<TypedExpr>,
    },
    Pow {
        base: Box<TypedExpr>,
        exp: u32,
    },
    Unary {
        op: UnaryOp,
        expr: Box<TypedExpr>,
    },
    Binary {
        op: BinaryOp,
        lhs: Box<TypedExpr>,
        rhs: Box<TypedExpr>,
    },
    Let {
        name: String,
        value: Box<TypedExpr>,
        body: Box<TypedExpr>,
    },
    If {
        cond: Box<TypedExpr>,
        then_branch: Box<TypedExpr>,
        else_branch: Box<TypedExpr>,
    },
    Match {
        scrutinee: Box<TypedExpr>,
        arms: Vec<TypedMatchArm>,
    },
    Quant {
        kind: QuantKind,
        var: String,
        var_ty: ResolvedType,
        domain: TypedQuantDomain,
        body: Box<TypedExpr>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedParam {
    pub name: String,
    pub ty: ResolvedType,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedPostAssign {
    pub target: String,
    pub owner_type_qname: String,
    pub field: String,
    pub value: TypedExpr,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CheckedExposeClause {
    Reads(Vec<TypedExpr>),
    OptionalReads {
        expr: TypedExpr,
        cost: Option<RatOrIntLit>,
    },
    ObserveCost {
        expr: TypedExpr,
        cost: RatOrIntLit,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedExpose {
    pub qname: String,
    pub short_name: String,
    pub params: Vec<CheckedParam>,
    pub when_expr: Option<TypedExpr>,
    pub clauses: Vec<CheckedExposeClause>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedInvariant {
    pub qname: String,
    pub short_name: String,
    pub role: InvariantRole,
    pub params: Vec<CheckedParam>,
    pub when_expr: Option<TypedExpr>,
    pub body: TypedExpr,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedOperation {
    pub qname: String,
    pub short_name: String,
    pub params: Vec<CheckedParam>,
    pub when_expr: Option<TypedExpr>,
    pub post_assigns: Vec<CheckedPostAssign>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CheckedChangeClause {
    FixDecl(String),
    FixField {
        target: String,
        owner_type_qname: String,
        field: String,
    },
    Allow {
        target: String,
        owner_type_qname: String,
        field: String,
        value: TypedExpr,
        cost: Option<RatOrIntLit>,
    },
    ObserveCost {
        expr: TypedExpr,
        cost: RatOrIntLit,
    },
    Goal(TypedExpr),
    Invertible(TypedExpr),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedChange {
    pub qname: String,
    pub short_name: String,
    pub params: Vec<CheckedParam>,
    pub default_cost: Option<RatOrIntLit>,
    pub when_expr: Option<TypedExpr>,
    pub clauses: Vec<CheckedChangeClause>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedWordStep {
    pub op: String,
    pub args: Vec<TypedExpr>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedSymRule {
    pub lhs: String,
    pub rhs: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CheckedCorrClause {
    Map {
        left: TypedExpr,
        right: TypedExpr,
    },
    Lift {
        target: String,
        owner_type_qname: String,
        field: String,
        expr: TypedExpr,
    },
    Domain(TypedExpr),
    Preserve(String),
    Translate {
        from_op: String,
        to_ops: Vec<String>,
    },
    CheckWord {
        name: String,
        params: Vec<CheckedParam>,
        steps: Vec<CheckedWordStep>,
    },
    LiftWord {
        name: String,
        params: Vec<CheckedParam>,
        steps: Vec<CheckedWordStep>,
        max_length: Option<u64>,
    },
    Symmetry {
        name: String,
        rules: Vec<CheckedSymRule>,
    },
    Transition {
        name: String,
    },
    AllowSymmetry {
        names: Vec<String>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedCorrespondence {
    pub qname: String,
    pub short_name: String,
    pub left_params: Vec<CheckedParam>,
    pub right_params: Vec<CheckedParam>,
    pub clauses: Vec<CheckedCorrClause>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CheckedMigrationClause {
    MaxConcurrentChanges(u64),
    MaxTemporaryBridges(u64),
    MaxSteps(u64),
    Bridge {
        id: String,
        left: String,
        right: String,
    },
    Phase {
        id: String,
        resource: Option<u64>,
        when_expr: Option<TypedExpr>,
    },
    Step {
        id: String,
        from_phase: Option<String>,
        to_phase: Option<String>,
        via: Option<String>,
        changes: Vec<(String, String, String)>,
        cost: Option<RatOrIntLit>,
        width: Option<u64>,
        after: Vec<String>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedMigration {
    pub qname: String,
    pub short_name: String,
    pub params: Vec<CheckedParam>,
    pub clauses: Vec<CheckedMigrationClause>,
}
