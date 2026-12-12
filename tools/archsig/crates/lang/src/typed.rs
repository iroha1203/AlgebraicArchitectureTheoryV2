//! 型検査・名前解決済みのスパン非依存コア式 IR（`TypedExpr`）および検査済み Law 宣言。

use crate::ast::expr::{BinaryOp, QuantKind, UnaryOp};
use crate::ast::law::InvariantRole;
use crate::check::schema::ResolvedType;
use crate::span::Span;
use num_bigint::{BigInt, BigUint};
use num_integer::Integer;
use num_traits::Zero;

/// 既約分母正の厳密有理数。
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CheckedRat {
    num: BigInt,
    den: BigInt,
}

impl CheckedRat {
    pub fn num(&self) -> &BigInt {
        &self.num
    }

    pub fn den(&self) -> &BigInt {
        &self.den
    }

    pub fn into_parts(self) -> (BigInt, BigInt) {
        (self.num, self.den)
    }

    pub fn from_i64(n: i64) -> Self {
        Self {
            num: BigInt::from(n),
            den: BigInt::from(1u8),
        }
    }

    pub fn from_u64(n: u64) -> Self {
        Self {
            num: BigInt::from(n),
            den: BigInt::from(1u8),
        }
    }

    pub fn from_int(num: BigInt) -> Self {
        Self {
            num,
            den: BigInt::from(1u8),
        }
    }

    pub fn try_new(mut num: BigInt, mut den: BigInt) -> Option<Self> {
        if den.is_zero() {
            return None;
        }
        if den < BigInt::zero() {
            num = -num;
            den = -den;
        }
        let g = num.gcd(&den);
        if !g.is_zero() {
            num /= &g;
            den /= g;
        }
        Some(Self { num, den })
    }

    pub fn checked_add(&self, other: &Self) -> Option<Self> {
        Self::try_new(
            &self.num * &other.den + &other.num * &self.den,
            &self.den * &other.den,
        )
    }

    pub fn to_display_string(&self) -> String {
        if self.den == BigInt::from(1u8) {
            self.num.to_string()
        } else {
            format!("{}/{}", self.num, self.den)
        }
    }

    /// 数学的順序で有理数を比較する（既約・分母正 `den > 0` を基本とし、負分母も正規化比較）。
    pub fn cmp_math(&self, other: &Self) -> std::cmp::Ordering {
        let (ln, ld) = if self.den < BigInt::zero() {
            (-&self.num, -&self.den)
        } else {
            (self.num.clone(), self.den.clone())
        };
        let (rn, rd) = if other.den < BigInt::zero() {
            (-&other.num, -&other.den)
        } else {
            (other.num.clone(), other.den.clone())
        };
        (ln * rd).cmp(&(rn * ld))
    }
}

impl PartialOrd for CheckedRat {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for CheckedRat {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.cmp_math(other)
    }
}

/// 型検査済み `fn (...) => body` の純粋式本体ラッパ（`CheckedValue` の順序・ハッシュ実装を維持）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedFnBody(pub Box<TypedExpr>);

impl PartialOrd for CheckedFnBody {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for CheckedFnBody {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        if self.0 == other.0 {
            std::cmp::Ordering::Equal
        } else {
            format!("{:?}", self.0).cmp(&format!("{:?}", other.0))
        }
    }
}

impl std::hash::Hash for CheckedFnBody {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        format!("{:?}", self.0).hash(state);
    }
}

/// 検査・正規化済みの観測値（`Missing` バリアントを持たず、`Option<CheckedValue>` で欠測と厳密分離）。
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CheckedValue {
    Unit,
    Bool(bool),
    Str(String),
    Int(BigInt),
    Rat(CheckedRat),
    Fp {
        value: BigInt,
        modulus: BigUint,
    },
    SubjectRef {
        snapshot: String,
        subject: String,
    },
    /// 現在のスナップショット内の対象への相対参照（`snapshot extends` 間で `Arc` CoW を維持する）。
    SelfSubjectRef(String),
    Ident(String),
    None,
    Some(Box<CheckedValue>),
    Tuple(Vec<CheckedValue>),
    List(Vec<CheckedValue>),
    Set(Vec<CheckedValue>),
    Map(Vec<(CheckedValue, CheckedValue)>),
    Ctor {
        path: String,
        args: Vec<CheckedValue>,
    },
    Fn {
        params: Vec<String>,
        body_repr: String,
        body: Option<CheckedFnBody>,
    },
}

impl CheckedValue {
    /// 値（入れ子コレクション・コンストラクタ含む）の中に相対自スナップショット参照が含まれるか。
    pub fn has_self_snap_ref(&self) -> bool {
        match self {
            Self::SelfSubjectRef(_) => true,
            Self::Some(inner) => inner.has_self_snap_ref(),
            Self::Tuple(vs) | Self::List(vs) | Self::Set(vs) => {
                vs.iter().any(Self::has_self_snap_ref)
            }
            Self::Map(es) => es
                .iter()
                .any(|(k, v)| k.has_self_snap_ref() || v.has_self_snap_ref()),
            Self::Ctor { args, .. } => args.iter().any(Self::has_self_snap_ref),
            _ => false,
        }
    }

    /// 相対参照 `SelfSubjectRef(s)` を指定スナップショット `snap_id` の `SubjectRef` へ解決する。
    /// `SelfSubjectRef` を含まない場合はアロケーションなしで借用を返す。
    /// `Set` / `Map` 内で自スナップショット参照と外部参照が混在する場合は正規ソート順を再整列する。
    pub fn resolve_self_snap<'a>(&'a self, snap_id: &str) -> std::borrow::Cow<'a, CheckedValue> {
        if !self.has_self_snap_ref() {
            return std::borrow::Cow::Borrowed(self);
        }
        std::borrow::Cow::Owned(self.resolve_self_snap_owned(snap_id))
    }

    fn resolve_self_snap_owned(&self, snap_id: &str) -> CheckedValue {
        match self {
            Self::SelfSubjectRef(subject) => CheckedValue::SubjectRef {
                snapshot: snap_id.to_owned(),
                subject: subject.clone(),
            },
            Self::Some(inner) => {
                CheckedValue::Some(Box::new(inner.resolve_self_snap_owned(snap_id)))
            }
            Self::Tuple(vs) => CheckedValue::Tuple(
                vs.iter()
                    .map(|v| v.resolve_self_snap_owned(snap_id))
                    .collect(),
            ),
            Self::List(vs) => CheckedValue::List(
                vs.iter()
                    .map(|v| v.resolve_self_snap_owned(snap_id))
                    .collect(),
            ),
            Self::Set(vs) => {
                let mut out: Vec<_> = vs
                    .iter()
                    .map(|v| v.resolve_self_snap_owned(snap_id))
                    .collect();
                out.sort();
                out.dedup();
                CheckedValue::Set(out)
            }
            Self::Map(es) => {
                let mut out: Vec<_> = es
                    .iter()
                    .map(|(k, v)| {
                        (
                            k.resolve_self_snap_owned(snap_id),
                            v.resolve_self_snap_owned(snap_id),
                        )
                    })
                    .collect();
                out.sort();
                CheckedValue::Map(out)
            }
            Self::Ctor { path, args } => CheckedValue::Ctor {
                path: path.clone(),
                args: args
                    .iter()
                    .map(|v| v.resolve_self_snap_owned(snap_id))
                    .collect(),
            },
            other => other.clone(),
        }
    }

    /// 対象参照であれば `(snapshot_id, subject_id)` を返す（`SelfSubjectRef` は `current_snap` へ解決）。
    pub fn as_subject_ref<'a>(&'a self, current_snap: &'a str) -> Option<(&'a str, &'a str)> {
        match self {
            Self::SubjectRef { snapshot, subject } => Some((snapshot.as_str(), subject.as_str())),
            Self::SelfSubjectRef(subject) => Some((current_snap, subject.as_str())),
            _ => None,
        }
    }

    /// 対象参照であれば `subject_id` のみを返す。
    pub fn subject_ref_id(&self) -> Option<&str> {
        match self {
            Self::SubjectRef { subject, .. } | Self::SelfSubjectRef(subject) => {
                Some(subject.as_str())
            }
            _ => None,
        }
    }
}

/// 検査・正規化済みの観測トレースステップ。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedTraceStep {
    pub op: String,
    pub args: Vec<Option<CheckedValue>>,
}

/// 検査・正規化済みの観測トレース項目。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedTraceEntry {
    pub steps: Vec<CheckedTraceStep>,
    pub output: Option<CheckedValue>,
}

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
        cost: Option<CheckedRat>,
    },
    ObserveCost {
        expr: TypedExpr,
        cost: CheckedRat,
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
        cost: Option<CheckedRat>,
    },
    ObserveCost {
        expr: TypedExpr,
        cost: CheckedRat,
    },
    Goal(TypedExpr),
    Invertible(TypedExpr),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedChange {
    pub qname: String,
    pub short_name: String,
    pub params: Vec<CheckedParam>,
    pub default_cost: Option<CheckedRat>,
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
        params: Vec<(String, ResolvedType)>,
        steps: Vec<CheckedWordStep>,
    },
    LiftWord {
        name: String,
        params: Vec<(String, ResolvedType)>,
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
        cost: Option<CheckedRat>,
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
