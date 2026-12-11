//! 係数域、スカラー定数、および型付き affine / 多項式構文木（PolyExpr）。

use crate::ir::provenance::SourceRef;
use archsig_common::canonical::Json;
use num_bigint::{BigInt, BigUint};
use num_integer::Integer;
use num_traits::{One, Signed, Zero};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::fmt;
use std::hash::{Hash, Hasher};
use std::sync::{Arc, OnceLock};

/// SHIGURE IR が扱う基礎係数域（Z / Q / F_p）。
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CoeffDomain {
    Z,
    Q,
    Fp(BigUint),
}

impl CoeffDomain {
    pub fn wire(&self) -> Json {
        match self {
            CoeffDomain::Z => Json::str("Z"),
            CoeffDomain::Q => Json::str("Q"),
            CoeffDomain::Fp(p) => Json::Arr(vec![Json::str("Fp"), Json::str(p.to_string())]),
        }
    }
}

impl fmt::Display for CoeffDomain {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CoeffDomain::Z => write!(f, "Z"),
            CoeffDomain::Q => write!(f, "Q"),
            CoeffDomain::Fp(p) => write!(f, "Fp({p})"),
        }
    }
}

/// 係数域に属する正確なスカラー定数。
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ScalarLit {
    Z(BigInt),
    /// 既約分数（`den > 0`、`gcd(|num|, den) == 1`）。
    Q {
        num: BigInt,
        den: BigInt,
    },
    /// 有限体 `Fp(modulus)` の正規代表（`0 <= value < modulus`）。
    Fp {
        value: BigUint,
        modulus: BigUint,
    },
}

impl ScalarLit {
    pub fn int(n: impl Into<BigInt>) -> Self {
        ScalarLit::Z(n.into())
    }

    /// 既約有理数を構築する。分母が 0 なら `None`。
    pub fn rat(num: impl Into<BigInt>, den: impl Into<BigInt>) -> Option<Self> {
        let mut n = num.into();
        let mut d = den.into();
        if d.is_zero() {
            return None;
        }
        if d.is_negative() {
            n = -n;
            d = -d;
        }
        if n.is_zero() {
            return Some(ScalarLit::Q {
                num: BigInt::zero(),
                den: BigInt::one(),
            });
        }
        let g = n.gcd(&d);
        Some(ScalarLit::Q {
            num: n / &g,
            den: d / g,
        })
    }

    /// `Fp(modulus)` の元を構築する。法が 2 未満なら `None`。
    pub fn fp(value: BigInt, modulus: BigUint) -> Option<Self> {
        if modulus < BigUint::from(2u32) {
            return None;
        }
        let m_signed = BigInt::from(modulus.clone());
        let reduced = value.mod_floor(&m_signed);
        let (_, mag) = reduced.into_parts();
        Some(ScalarLit::Fp {
            value: mag,
            modulus,
        })
    }

    pub fn domain(&self) -> CoeffDomain {
        match self {
            ScalarLit::Z(_) => CoeffDomain::Z,
            ScalarLit::Q { .. } => CoeffDomain::Q,
            ScalarLit::Fp { modulus, .. } => CoeffDomain::Fp(modulus.clone()),
        }
    }

    pub fn matches_domain(&self, expected: &CoeffDomain) -> bool {
        match (self, expected) {
            (ScalarLit::Z(_), CoeffDomain::Z) => true,
            (ScalarLit::Q { .. }, CoeffDomain::Q) => true,
            (ScalarLit::Fp { modulus, .. }, CoeffDomain::Fp(p)) => modulus == p,
            _ => false,
        }
    }

    pub fn to_json(&self) -> Json {
        match self {
            ScalarLit::Z(n) => Json::str(n.to_string()),
            ScalarLit::Q { num, den } => {
                Json::Arr(vec![Json::str(num.to_string()), Json::str(den.to_string())])
            }
            ScalarLit::Fp { value, .. } => Json::str(value.to_string()),
        }
    }
}

impl fmt::Display for ScalarLit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ScalarLit::Z(n) => write!(f, "{n}"),
            ScalarLit::Q { num, den } if den.is_one() => write!(f, "{num}"),
            ScalarLit::Q { num, den } => write!(f, "{num}/{den}"),
            ScalarLit::Fp { value, modulus } => write!(f, "{value} mod {modulus}"),
        }
    }
}

/// 状態座標・操作引数・探索パラメータ上の型付き多項式 / affine 構文 DAG（G-140 P0.1）。
///
/// 未観測値（`Unobserved`）を既知の零定数と型レベルで分離し、
/// 子ノードを `Arc<PolyExpr>` で共有することで `Clone` を O(1) に保つ。
/// 深い鎖やダイヤモンド DAG でもスタックを枯渇させないよう
/// `PartialEq`・`Hash`・`Display`・`Drop` および各種走査を反復＋メモ化実装する。
#[derive(Clone, Debug, Eq)]
pub enum PolyExpr {
    Const(ScalarLit),
    /// 現在の phase に属する状態座標変数。
    StateVar(String),
    /// 操作宣言の引数変数。
    ArgVar(String),
    /// 許容変換 H が導入する探索・記号パラメータ変数。
    ParamVar(String),
    /// 未観測の原始値への依存。零へ丸めず欠測位置を保持する。
    Unobserved {
        slot: String,
        origin: Option<SourceRef>,
    },
    Neg(Arc<PolyExpr>),
    Add(Arc<PolyExpr>, Arc<PolyExpr>),
    Sub(Arc<PolyExpr>, Arc<PolyExpr>),
    Mul(Arc<PolyExpr>, Arc<PolyExpr>),
    Pow(Arc<PolyExpr>, u32),
}

impl PolyExpr {
    pub fn constant(lit: ScalarLit) -> Self {
        PolyExpr::Const(lit)
    }

    pub fn int(n: impl Into<BigInt>) -> Self {
        PolyExpr::Const(ScalarLit::int(n))
    }

    pub fn rat(num: impl Into<BigInt>, den: impl Into<BigInt>) -> Option<Self> {
        ScalarLit::rat(num, den).map(PolyExpr::Const)
    }

    pub fn state(name: impl Into<String>) -> Self {
        PolyExpr::StateVar(name.into())
    }

    pub fn arg(name: impl Into<String>) -> Self {
        PolyExpr::ArgVar(name.into())
    }

    pub fn param(name: impl Into<String>) -> Self {
        PolyExpr::ParamVar(name.into())
    }

    pub fn unobserved(slot: impl Into<String>, origin: Option<SourceRef>) -> Self {
        PolyExpr::Unobserved {
            slot: slot.into(),
            origin,
        }
    }

    pub fn negate(expr: PolyExpr) -> Self {
        PolyExpr::Neg(Arc::new(expr))
    }

    pub fn sum(lhs: PolyExpr, rhs: PolyExpr) -> Self {
        PolyExpr::Add(Arc::new(lhs), Arc::new(rhs))
    }

    pub fn diff(lhs: PolyExpr, rhs: PolyExpr) -> Self {
        PolyExpr::Sub(Arc::new(lhs), Arc::new(rhs))
    }

    pub fn prod(lhs: PolyExpr, rhs: PolyExpr) -> Self {
        PolyExpr::Mul(Arc::new(lhs), Arc::new(rhs))
    }

    pub fn pow(base: PolyExpr, exp: u32) -> Self {
        PolyExpr::Pow(Arc::new(base), exp)
    }

    /// 式中に現れる未観測 slot 名をすべて収集する（共有 DAG 上で O(|V|) 反復走査）。
    pub fn collect_unobserved(&self, out: &mut BTreeSet<String>) {
        let mut stack = vec![self];
        let mut seen: HashSet<usize> = HashSet::new();
        while let Some(node) = stack.pop() {
            if !seen.insert(node as *const PolyExpr as usize) {
                continue;
            }
            match node {
                PolyExpr::Unobserved { slot, .. } => {
                    out.insert(slot.clone());
                }
                PolyExpr::Const(_)
                | PolyExpr::StateVar(_)
                | PolyExpr::ArgVar(_)
                | PolyExpr::ParamVar(_) => {}
                PolyExpr::Neg(e) | PolyExpr::Pow(e, _) => stack.push(e),
                PolyExpr::Add(a, b) | PolyExpr::Sub(a, b) | PolyExpr::Mul(a, b) => {
                    stack.push(b);
                    stack.push(a);
                }
            }
        }
    }

    /// 式中の状態変数・引数変数・パラメータ変数の集合を収集する（共有 DAG 上で O(|V|) 反復走査）。
    pub fn collect_vars(
        &self,
        states: &mut BTreeSet<String>,
        args: &mut BTreeSet<String>,
        params: &mut BTreeSet<String>,
    ) {
        let mut stack = vec![self];
        let mut seen: HashSet<usize> = HashSet::new();
        while let Some(node) = stack.pop() {
            if !seen.insert(node as *const PolyExpr as usize) {
                continue;
            }
            match node {
                PolyExpr::StateVar(v) => {
                    states.insert(v.clone());
                }
                PolyExpr::ArgVar(v) => {
                    args.insert(v.clone());
                }
                PolyExpr::ParamVar(v) => {
                    params.insert(v.clone());
                }
                PolyExpr::Const(_) | PolyExpr::Unobserved { .. } => {}
                PolyExpr::Neg(e) | PolyExpr::Pow(e, _) => stack.push(e),
                PolyExpr::Add(a, b) | PolyExpr::Sub(a, b) | PolyExpr::Mul(a, b) => {
                    stack.push(b);
                    stack.push(a);
                }
            }
        }
    }

    /// 式中のパラメータ変数（`ParamVar`）のみを収集する（共有 DAG 上で O(|V|) 反復走査）。
    pub fn collect_params(&self, params: &mut BTreeSet<String>) {
        let mut stack = vec![self];
        let mut seen: HashSet<usize> = HashSet::new();
        while let Some(node) = stack.pop() {
            if !seen.insert(node as *const PolyExpr as usize) {
                continue;
            }
            match node {
                PolyExpr::ParamVar(v) => {
                    params.insert(v.clone());
                }
                PolyExpr::Const(_)
                | PolyExpr::StateVar(_)
                | PolyExpr::ArgVar(_)
                | PolyExpr::Unobserved { .. } => {}
                PolyExpr::Neg(e) | PolyExpr::Pow(e, _) => stack.push(e),
                PolyExpr::Add(a, b) | PolyExpr::Sub(a, b) | PolyExpr::Mul(a, b) => {
                    stack.push(b);
                    stack.push(a);
                }
            }
        }
    }

    /// 式が状態座標と操作引数について持つ最大次数を返す（パラメータ係数は次数 0、共有 DAG メモ化反復走査）。
    /// 未観測値（`Unobserved`）を含む式は次数未確定として `None` を返す。
    ///
    /// G-140 P0.1 の型付き affine term の適用条件検査に用いる。
    pub fn max_state_arg_degree(&self) -> Option<u32> {
        enum DegFrame<'a> {
            Visit(&'a PolyExpr),
            Memoize(usize),
            Max2,
            Add2,
            MulConst(u32),
        }
        let mut work = vec![DegFrame::Visit(self)];
        let mut vals: Vec<u32> = Vec::new();
        let mut memo: HashMap<usize, u32> = HashMap::new();
        while let Some(frame) = work.pop() {
            match frame {
                DegFrame::Visit(node) => match node {
                    PolyExpr::Unobserved { .. } => return None,
                    PolyExpr::Const(_) | PolyExpr::ParamVar(_) => vals.push(0),
                    PolyExpr::StateVar(_) | PolyExpr::ArgVar(_) => vals.push(1),
                    PolyExpr::Neg(e) => {
                        let ptr = node as *const PolyExpr as usize;
                        if let Some(&d) = memo.get(&ptr) {
                            vals.push(d);
                        } else {
                            work.push(DegFrame::Memoize(ptr));
                            work.push(DegFrame::Visit(e));
                        }
                    }
                    PolyExpr::Add(a, b) | PolyExpr::Sub(a, b) => {
                        let ptr = node as *const PolyExpr as usize;
                        if let Some(&d) = memo.get(&ptr) {
                            vals.push(d);
                        } else {
                            work.push(DegFrame::Memoize(ptr));
                            work.push(DegFrame::Max2);
                            work.push(DegFrame::Visit(b));
                            work.push(DegFrame::Visit(a));
                        }
                    }
                    PolyExpr::Mul(a, b) => {
                        let ptr = node as *const PolyExpr as usize;
                        if let Some(&d) = memo.get(&ptr) {
                            vals.push(d);
                        } else {
                            work.push(DegFrame::Memoize(ptr));
                            work.push(DegFrame::Add2);
                            work.push(DegFrame::Visit(b));
                            work.push(DegFrame::Visit(a));
                        }
                    }
                    PolyExpr::Pow(e, exp) => {
                        let ptr = node as *const PolyExpr as usize;
                        if let Some(&d) = memo.get(&ptr) {
                            vals.push(d);
                        } else {
                            work.push(DegFrame::Memoize(ptr));
                            work.push(DegFrame::MulConst(*exp));
                            work.push(DegFrame::Visit(e));
                        }
                    }
                },
                DegFrame::Memoize(ptr) => {
                    let d = *vals.last()?;
                    memo.insert(ptr, d);
                }
                DegFrame::Max2 => {
                    let b = vals.pop()?;
                    let a = vals.pop()?;
                    vals.push(a.max(b));
                }
                DegFrame::Add2 => {
                    let b = vals.pop()?;
                    let a = vals.pop()?;
                    vals.push(a.saturating_add(b));
                }
                DegFrame::MulConst(exp) => {
                    let a = vals.pop()?;
                    vals.push(a.saturating_mul(exp));
                }
            }
        }
        vals.pop()
    }

    /// 状態座標・操作引数について affine（次数 1 以下）かを返す。
    /// 未観測値を含む場合は `None`（未確定）を返し、affine と誤認定しない。
    pub fn is_affine_in_state_and_args(&self) -> Option<bool> {
        self.max_state_arg_degree().map(|deg| deg <= 1)
    }
}

impl std::ops::Neg for PolyExpr {
    type Output = PolyExpr;
    fn neg(self) -> PolyExpr {
        PolyExpr::negate(self)
    }
}

impl std::ops::Add for PolyExpr {
    type Output = PolyExpr;
    fn add(self, rhs: PolyExpr) -> PolyExpr {
        PolyExpr::sum(self, rhs)
    }
}

impl std::ops::Sub for PolyExpr {
    type Output = PolyExpr;
    fn sub(self, rhs: PolyExpr) -> PolyExpr {
        PolyExpr::diff(self, rhs)
    }
}

impl std::ops::Mul for PolyExpr {
    type Output = PolyExpr;
    fn mul(self, rhs: PolyExpr) -> PolyExpr {
        PolyExpr::prod(self, rhs)
    }
}

fn dummy_leaf_arc() -> Arc<PolyExpr> {
    static DUMMY: OnceLock<Arc<PolyExpr>> = OnceLock::new();
    Arc::clone(DUMMY.get_or_init(|| Arc::new(PolyExpr::Const(ScalarLit::Z(BigInt::from(0))))))
}

impl Drop for PolyExpr {
    fn drop(&mut self) {
        let mut stack: Vec<Arc<PolyExpr>> = Vec::new();
        take_poly_expr_children(self, &mut stack);
        while let Some(arc) = stack.pop() {
            if let Ok(mut node) = Arc::try_unwrap(arc) {
                take_poly_expr_children(&mut node, &mut stack);
            }
        }
    }
}

fn take_poly_expr_children(expr: &mut PolyExpr, stack: &mut Vec<Arc<PolyExpr>>) {
    match expr {
        PolyExpr::Neg(a) | PolyExpr::Pow(a, _) => {
            stack.push(std::mem::replace(a, dummy_leaf_arc()));
        }
        PolyExpr::Add(a, b) | PolyExpr::Sub(a, b) | PolyExpr::Mul(a, b) => {
            stack.push(std::mem::replace(a, dummy_leaf_arc()));
            stack.push(std::mem::replace(b, dummy_leaf_arc()));
        }
        PolyExpr::Const(_)
        | PolyExpr::StateVar(_)
        | PolyExpr::ArgVar(_)
        | PolyExpr::ParamVar(_)
        | PolyExpr::Unobserved { .. } => {}
    }
}

impl PartialEq for PolyExpr {
    fn eq(&self, other: &Self) -> bool {
        let mut stack = vec![(self, other)];
        let mut seen: HashSet<(usize, usize)> = HashSet::new();
        while let Some((lhs, rhs)) = stack.pop() {
            let lp = lhs as *const PolyExpr as usize;
            let rp = rhs as *const PolyExpr as usize;
            if lp == rp || !seen.insert((lp, rp)) {
                continue;
            }
            match (lhs, rhs) {
                (PolyExpr::Const(a), PolyExpr::Const(b)) => {
                    if a != b {
                        return false;
                    }
                }
                (PolyExpr::StateVar(a), PolyExpr::StateVar(b))
                | (PolyExpr::ArgVar(a), PolyExpr::ArgVar(b))
                | (PolyExpr::ParamVar(a), PolyExpr::ParamVar(b)) => {
                    if a != b {
                        return false;
                    }
                }
                (
                    PolyExpr::Unobserved {
                        slot: s1,
                        origin: o1,
                    },
                    PolyExpr::Unobserved {
                        slot: s2,
                        origin: o2,
                    },
                ) => {
                    if s1 != s2 || o1 != o2 {
                        return false;
                    }
                }
                (PolyExpr::Neg(a), PolyExpr::Neg(b)) => stack.push((a, b)),
                (PolyExpr::Add(a1, a2), PolyExpr::Add(b1, b2))
                | (PolyExpr::Sub(a1, a2), PolyExpr::Sub(b1, b2))
                | (PolyExpr::Mul(a1, a2), PolyExpr::Mul(b1, b2)) => {
                    stack.push((a2, b2));
                    stack.push((a1, b1));
                }
                (PolyExpr::Pow(a, e1), PolyExpr::Pow(b, e2)) => {
                    if e1 != e2 {
                        return false;
                    }
                    stack.push((a, b));
                }
                _ => return false,
            }
        }
        true
    }
}

/// 共有 DAG 上で O(|V|) の構造的ハッシュをボトムアップ計算する（`PartialEq` の同値条件と完全一致）。
impl Hash for PolyExpr {
    fn hash<H: Hasher>(&self, state: &mut H) {
        use std::collections::hash_map::DefaultHasher;

        enum HashFrame<'a> {
            Visit(&'a PolyExpr),
            CombineUnary { ptr: usize, tag: u8 },
            CombineBinary { ptr: usize, tag: u8 },
            CombinePow { ptr: usize, exp: u32 },
        }

        let mut work = vec![HashFrame::Visit(self)];
        let mut vals: Vec<u64> = Vec::new();
        let mut memo: HashMap<usize, u64> = HashMap::new();

        while let Some(frame) = work.pop() {
            match frame {
                HashFrame::Visit(node) => {
                    let ptr = node as *const PolyExpr as usize;
                    if let Some(&h) = memo.get(&ptr) {
                        vals.push(h);
                        continue;
                    }
                    match node {
                        PolyExpr::Const(c) => {
                            let mut h = DefaultHasher::new();
                            0u8.hash(&mut h);
                            c.hash(&mut h);
                            vals.push(h.finish());
                        }
                        PolyExpr::StateVar(v) => {
                            let mut h = DefaultHasher::new();
                            1u8.hash(&mut h);
                            v.hash(&mut h);
                            vals.push(h.finish());
                        }
                        PolyExpr::ArgVar(v) => {
                            let mut h = DefaultHasher::new();
                            2u8.hash(&mut h);
                            v.hash(&mut h);
                            vals.push(h.finish());
                        }
                        PolyExpr::ParamVar(v) => {
                            let mut h = DefaultHasher::new();
                            3u8.hash(&mut h);
                            v.hash(&mut h);
                            vals.push(h.finish());
                        }
                        PolyExpr::Unobserved { slot, origin } => {
                            let mut h = DefaultHasher::new();
                            4u8.hash(&mut h);
                            slot.hash(&mut h);
                            origin.hash(&mut h);
                            vals.push(h.finish());
                        }
                        PolyExpr::Neg(a) => {
                            work.push(HashFrame::CombineUnary { ptr, tag: 5 });
                            work.push(HashFrame::Visit(a));
                        }
                        PolyExpr::Add(a, b) => {
                            work.push(HashFrame::CombineBinary { ptr, tag: 6 });
                            work.push(HashFrame::Visit(b));
                            work.push(HashFrame::Visit(a));
                        }
                        PolyExpr::Sub(a, b) => {
                            work.push(HashFrame::CombineBinary { ptr, tag: 7 });
                            work.push(HashFrame::Visit(b));
                            work.push(HashFrame::Visit(a));
                        }
                        PolyExpr::Mul(a, b) => {
                            work.push(HashFrame::CombineBinary { ptr, tag: 8 });
                            work.push(HashFrame::Visit(b));
                            work.push(HashFrame::Visit(a));
                        }
                        PolyExpr::Pow(a, exp) => {
                            work.push(HashFrame::CombinePow { ptr, exp: *exp });
                            work.push(HashFrame::Visit(a));
                        }
                    }
                }
                HashFrame::CombineUnary { ptr, tag } => {
                    let a = vals.pop().expect("hash unary");
                    let mut h = DefaultHasher::new();
                    tag.hash(&mut h);
                    a.hash(&mut h);
                    let res = h.finish();
                    memo.insert(ptr, res);
                    vals.push(res);
                }
                HashFrame::CombineBinary { ptr, tag } => {
                    let b = vals.pop().expect("hash binary rhs");
                    let a = vals.pop().expect("hash binary lhs");
                    let mut h = DefaultHasher::new();
                    tag.hash(&mut h);
                    a.hash(&mut h);
                    b.hash(&mut h);
                    let res = h.finish();
                    memo.insert(ptr, res);
                    vals.push(res);
                }
                HashFrame::CombinePow { ptr, exp } => {
                    let a = vals.pop().expect("hash pow");
                    let mut h = DefaultHasher::new();
                    9u8.hash(&mut h);
                    a.hash(&mut h);
                    exp.hash(&mut h);
                    let res = h.finish();
                    memo.insert(ptr, res);
                    vals.push(res);
                }
            }
        }
        let root_hash = vals.pop().expect("root hash");
        root_hash.hash(state);
    }
}

impl fmt::Display for PolyExpr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        enum DispFrame<'a> {
            Expr(&'a PolyExpr),
            Text(&'static str),
            PowSuffix(u32),
        }
        let mut stack = vec![DispFrame::Expr(self)];
        while let Some(frame) = stack.pop() {
            match frame {
                DispFrame::Text(s) => f.write_str(s)?,
                DispFrame::PowSuffix(exp) => write!(f, "^{exp})")?,
                DispFrame::Expr(node) => match node {
                    PolyExpr::Const(c) => write!(f, "{c}")?,
                    PolyExpr::StateVar(v) | PolyExpr::ArgVar(v) | PolyExpr::ParamVar(v) => {
                        f.write_str(v)?;
                    }
                    PolyExpr::Unobserved { slot, .. } => write!(f, "?{slot}")?,
                    PolyExpr::Neg(e) => {
                        stack.push(DispFrame::Text(")"));
                        stack.push(DispFrame::Expr(e));
                        stack.push(DispFrame::Text("(-"));
                    }
                    PolyExpr::Add(a, b) => {
                        stack.push(DispFrame::Text(")"));
                        stack.push(DispFrame::Expr(b));
                        stack.push(DispFrame::Text(" + "));
                        stack.push(DispFrame::Expr(a));
                        stack.push(DispFrame::Text("("));
                    }
                    PolyExpr::Sub(a, b) => {
                        stack.push(DispFrame::Text(")"));
                        stack.push(DispFrame::Expr(b));
                        stack.push(DispFrame::Text(" - "));
                        stack.push(DispFrame::Expr(a));
                        stack.push(DispFrame::Text("("));
                    }
                    PolyExpr::Mul(a, b) => {
                        stack.push(DispFrame::Text(")"));
                        stack.push(DispFrame::Expr(b));
                        stack.push(DispFrame::Text(" * "));
                        stack.push(DispFrame::Expr(a));
                        stack.push(DispFrame::Text("("));
                    }
                    PolyExpr::Pow(e, exp) => {
                        stack.push(DispFrame::PowSuffix(*exp));
                        stack.push(DispFrame::Expr(e));
                        stack.push(DispFrame::Text("("));
                    }
                },
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod issue7086_dag_tests {
    use super::*;
    use std::collections::hash_map::DefaultHasher;

    #[test]
    fn deep_diamond_dag_drop_eq_hash_and_traversals_are_stack_safe_and_linear() {
        let mut cur = Arc::new(PolyExpr::state("x"));
        for _ in 0..100_000 {
            cur = Arc::new(PolyExpr::Add(Arc::clone(&cur), Arc::clone(&cur)));
        }
        let expr = PolyExpr::Add(Arc::clone(&cur), Arc::clone(&cur));
        let cloned = expr.clone();
        assert_eq!(expr, cloned);

        let mut h1 = DefaultHasher::new();
        expr.hash(&mut h1);
        let mut h2 = DefaultHasher::new();
        cloned.hash(&mut h2);
        assert_eq!(h1.finish(), h2.finish());

        let mut states = BTreeSet::new();
        let mut args = BTreeSet::new();
        let mut params = BTreeSet::new();
        expr.collect_vars(&mut states, &mut args, &mut params);
        assert_eq!(states, BTreeSet::from(["x".to_owned()]));
        assert!(args.is_empty());
        assert!(params.is_empty());

        let mut unobs = BTreeSet::new();
        expr.collect_unobserved(&mut unobs);
        assert!(unobs.is_empty());

        assert_eq!(expr.max_state_arg_degree(), Some(1));

        drop(cloned);
        drop(expr);
        drop(cur);
    }

    #[test]
    fn hash_contract_matches_structural_equality_regardless_of_sharing() {
        let shared = Arc::new(PolyExpr::state("x"));
        let dag = PolyExpr::Add(Arc::clone(&shared), Arc::clone(&shared));
        let tree = PolyExpr::sum(PolyExpr::state("x"), PolyExpr::state("x"));
        assert_eq!(dag, tree);

        let mut h_dag = DefaultHasher::new();
        dag.hash(&mut h_dag);
        let mut h_tree = DefaultHasher::new();
        tree.hash(&mut h_tree);
        assert_eq!(h_dag.finish(), h_tree.finish());
    }
}
