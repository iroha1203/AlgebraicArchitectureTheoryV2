//! 変数順序 `VarOrder`・名前空間束縛 `ExprBindings`・`PolyExpr` 展開・多項式エラー型。

use crate::algebra::poly::Poly;
use crate::algebra::scalar::{FpElem, Rat, RingCoeff};
use crate::control::is_prime_checked;
use crate::ir::term::{PolyExpr, ScalarLit};
use crate::limits::ShigureLimitsExt;
use num_bigint::{BigInt, BigUint};
use num_traits::Zero;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt;

/// 多項式環計算で発生し得るエラー。
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AlgebraError {
    /// 未観測値への依存が残るため多項式展開できない（沈黙へ接続）。
    UnobservedDependency { slots: Vec<String> },
    /// 環に未登録の変数を参照した。
    UnknownVariable { name: String },
    /// 係数域が計算環と一致しない。
    DomainMismatch { expected: String, actual: String },
    /// 素数でない法を指定した。
    InvalidPrimeModulus { modulus: BigUint },
    /// 変数数の不一致。
    ArityMismatch { expected: usize, actual: usize },
    /// 計算資源・ステップ上限超過または適用域外。
    OutOfScope { detail: String },
    /// BigInt ビット長や多項式項数などのリソース上限超過（沈黙理由 `ResourceLimitExceeded` へ接続）。
    ResourceLimitExceeded {
        limit_name: String,
        limit: u64,
        observed: u64,
        detail: String,
    },
    /// SIGINT / SIGTERM / `--timeout` による協調中断。
    Cancelled {
        signal: archsig_common::control::Signal,
        detail: String,
    },
}

impl fmt::Display for AlgebraError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            AlgebraError::UnobservedDependency { slots } => {
                write!(
                    f,
                    "expression depends on unobserved slots: {}",
                    slots.join(", ")
                )
            }
            AlgebraError::UnknownVariable { name } => write!(f, "unknown variable `{name}`"),
            AlgebraError::DomainMismatch { expected, actual } => {
                write!(
                    f,
                    "coefficient domain mismatch: expected {expected}, got {actual}"
                )
            }
            AlgebraError::InvalidPrimeModulus { modulus } => {
                write!(f, "modulus `{modulus}` is not prime")
            }
            AlgebraError::ArityMismatch { expected, actual } => {
                write!(f, "arity mismatch: expected {expected}, got {actual}")
            }
            AlgebraError::OutOfScope { detail } => write!(f, "out of scope: {detail}"),
            AlgebraError::ResourceLimitExceeded {
                limit_name,
                limit,
                observed,
                detail,
            } => write!(
                f,
                "resource limit exceeded ({limit_name}: observed {observed} > limit {limit}): {detail}"
            ),
            AlgebraError::Cancelled { detail, .. } => write!(f, "cancelled: {detail}"),
        }
    }
}

impl std::error::Error for AlgebraError {}

/// 多項式環の変数順序（インデックス 0 が最上位変数）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VarOrder {
    vars: Vec<String>,
    index: BTreeMap<String, usize>,
}

impl VarOrder {
    pub fn new(vars: Vec<String>) -> Result<Self, AlgebraError> {
        let mut index = BTreeMap::new();
        for (i, v) in vars.iter().enumerate() {
            if v.trim().is_empty() || index.insert(v.clone(), i).is_some() {
                return Err(AlgebraError::OutOfScope {
                    detail: format!("invalid or duplicate variable name `{v}`"),
                });
            }
        }
        Ok(Self { vars, index })
    }

    pub fn len(&self) -> usize {
        self.vars.len()
    }

    pub fn is_empty(&self) -> bool {
        self.vars.is_empty()
    }

    pub fn vars(&self) -> &[String] {
        &self.vars
    }

    pub fn index_of(&self, name: &str) -> Option<usize> {
        self.index.get(name).copied()
    }

    /// 先頭に補助変数（Rabinowitsch 変数等）を追加した消去用の変数順序を返す。
    pub fn prepend_vars(&self, extra: Vec<String>) -> Result<Self, AlgebraError> {
        let mut combined = extra;
        combined.extend(self.vars.iter().cloned());
        Self::new(combined)
    }
}

/// `PolyExpr` の 3 名前空間（`StateVar` / `ArgVar` / `ParamVar`）を互いに分離して
/// 多項式環の変数インデックスへ対応付ける束縛表。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExprBindings {
    num_vars: usize,
    state_vars: BTreeMap<String, usize>,
    arg_vars: BTreeMap<String, usize>,
    param_vars: BTreeMap<String, usize>,
}

impl ExprBindings {
    /// `VarOrder` の全変数を `ParamVar` 名前空間のみに束縛する（状態変数・引数変数は未束縛）。
    pub fn params_only(vars: &VarOrder) -> Self {
        let mut param_vars = BTreeMap::new();
        for (i, name) in vars.vars().iter().enumerate() {
            param_vars.insert(name.clone(), i);
        }
        Self {
            num_vars: vars.len(),
            state_vars: BTreeMap::new(),
            arg_vars: BTreeMap::new(),
            param_vars,
        }
    }

    /// 状態変数・引数変数・パラメータ変数の 3 名前空間を順に `[state..., arg..., param...]` へ配置し、
    /// 対応する `VarOrder` と `ExprBindings` を構築する。
    /// 異なる名前空間間で同名変数がある場合は表示名のみ接頭辞で分離し、名前空間自体は衝突させない。
    pub fn from_slices(
        state_names: &[String],
        arg_names: &[String],
        param_names: &[String],
    ) -> Result<(VarOrder, Self), AlgebraError> {
        for (kind, names) in [
            ("state", state_names),
            ("arg", arg_names),
            ("param", param_names),
        ] {
            let mut seen = BTreeSet::new();
            for name in names {
                if name.trim().is_empty() || !seen.insert(name.as_str()) {
                    return Err(AlgebraError::OutOfScope {
                        detail: format!("invalid or duplicate {kind} variable name `{name}`"),
                    });
                }
            }
        }

        let mut counts: BTreeMap<&str, usize> = BTreeMap::new();
        for name in state_names
            .iter()
            .chain(arg_names.iter())
            .chain(param_names.iter())
        {
            *counts.entry(name.as_str()).or_insert(0) += 1;
        }

        let mut used_display: BTreeSet<String> = BTreeSet::new();
        let mut display_vars: Vec<String> =
            Vec::with_capacity(state_names.len() + arg_names.len() + param_names.len());
        let mut state_vars = BTreeMap::new();
        let mut arg_vars = BTreeMap::new();
        let mut param_vars = BTreeMap::new();

        let mut push_var = |prefix: &str, name: &str, map: &mut BTreeMap<String, usize>| {
            let idx = display_vars.len();
            let base = if counts.get(name).copied().unwrap_or(0) > 1 {
                format!("{prefix}::{name}")
            } else {
                name.to_owned()
            };
            let mut disp = base;
            while !used_display.insert(disp.clone()) {
                disp.push('_');
            }
            display_vars.push(disp);
            map.insert(name.to_owned(), idx);
        };

        for name in state_names {
            push_var("state", name, &mut state_vars);
        }
        for name in arg_names {
            push_var("arg", name, &mut arg_vars);
        }
        for name in param_names {
            push_var("param", name, &mut param_vars);
        }

        let order = VarOrder::new(display_vars)?;
        let bindings = Self {
            num_vars: order.len(),
            state_vars,
            arg_vars,
            param_vars,
        };
        Ok((order, bindings))
    }

    pub fn num_vars(&self) -> usize {
        self.num_vars
    }

    pub fn state_index(&self, name: &str) -> Option<usize> {
        self.state_vars.get(name).copied()
    }

    pub fn arg_index(&self, name: &str) -> Option<usize> {
        self.arg_vars.get(name).copied()
    }

    pub fn param_index(&self, name: &str) -> Option<usize> {
        self.param_vars.get(name).copied()
    }
}

fn expand_expr_with<C, F>(
    expr: &PolyExpr,
    bindings: &ExprBindings,
    zero: &C,
    lit_to_coeff: &F,
) -> Result<Poly<C>, AlgebraError>
where
    C: RingCoeff,
    F: Fn(&ScalarLit) -> Result<C, AlgebraError>,
{
    let limits = crate::limits::active_limits();
    expand_expr_with_limits(expr, bindings, zero, lit_to_coeff, &limits)
}

/// 2 つの `PolyExpr` が同一ポインタまたは直下の子 `Arc` ポインタまで完全一致するかを O(1) で判定する。
fn same_expr_shallow(a: &PolyExpr, b: &PolyExpr) -> bool {
    if std::ptr::eq(a, b) {
        return true;
    }
    match (a, b) {
        (PolyExpr::Neg(x), PolyExpr::Neg(y)) => std::sync::Arc::ptr_eq(x, y),
        (PolyExpr::Add(x1, x2), PolyExpr::Add(y1, y2))
        | (PolyExpr::Sub(x1, x2), PolyExpr::Sub(y1, y2))
        | (PolyExpr::Mul(x1, x2), PolyExpr::Mul(y1, y2)) => {
            std::sync::Arc::ptr_eq(x1, y1) && std::sync::Arc::ptr_eq(x2, y2)
        }
        (PolyExpr::Pow(x, e1), PolyExpr::Pow(y, e2)) => e1 == e2 && std::sync::Arc::ptr_eq(x, y),
        (PolyExpr::Const(x), PolyExpr::Const(y)) => x == y,
        (PolyExpr::StateVar(x), PolyExpr::StateVar(y))
        | (PolyExpr::ArgVar(x), PolyExpr::ArgVar(y))
        | (PolyExpr::ParamVar(x), PolyExpr::ParamVar(y)) => x == y,
        _ => false,
    }
}

/// `Mul(a, a)`（共有二乗）および `Pow(e, k)` の連鎖を `(base, total_exp)` へ畳む。
/// `u64` 乗算がオーバーフローする段で打ち切り、`node == cur^{exp}` の厳密等式を常に維持する。
fn extract_power_chain(node: &PolyExpr) -> Option<(&PolyExpr, u64)> {
    let mut cur = node;
    let mut exp: u64 = 1;
    let mut matched = false;
    loop {
        match cur {
            PolyExpr::Mul(a, b) if same_expr_shallow(a, b) => {
                let Some(next) = exp.checked_mul(2) else {
                    break;
                };
                exp = next;
                cur = a;
                matched = true;
            }
            PolyExpr::Pow(e, k) if *k >= 1 => {
                let Some(next) = exp.checked_mul(u64::from(*k)) else {
                    break;
                };
                exp = next;
                cur = e;
                matched = true;
            }
            _ => break,
        }
    }
    if matched && exp >= 2 {
        Some((cur, exp))
    } else {
        None
    }
}

fn expand_expr_with_limits<C, F>(
    expr: &PolyExpr,
    bindings: &ExprBindings,
    zero: &C,
    lit_to_coeff: &F,
    limits: &crate::limits::ShigureLimits,
) -> Result<Poly<C>, AlgebraError>
where
    C: RingCoeff,
    F: Fn(&ScalarLit) -> Result<C, AlgebraError>,
{
    enum ExpandFrame<'a> {
        Visit(&'a PolyExpr),
        Memoize(usize),
        Neg,
        Add,
        Sub,
        Mul,
        Pow(u64),
    }

    let n = bindings.num_vars();
    let mut work = vec![ExpandFrame::Visit(expr)];
    let mut vals: Vec<Poly<C>> = Vec::new();
    let mut memo: HashMap<usize, Poly<C>> = HashMap::new();

    while let Some(frame) = work.pop() {
        match frame {
            ExpandFrame::Visit(node) => {
                crate::control::check_cancelled("poly_expr_expand")?;
                match node {
                    PolyExpr::Const(lit) => {
                        let c = lit_to_coeff(lit)?;
                        limits.check_coeff(&c, "poly_expr const")?;
                        vals.push(Poly::constant(n, c));
                    }
                    PolyExpr::StateVar(v) => {
                        let idx = bindings.state_index(v).ok_or_else(|| {
                            AlgebraError::UnknownVariable {
                                name: format!("state:{v}"),
                            }
                        })?;
                        vals.push(Poly::var(n, idx, zero.clone()));
                    }
                    PolyExpr::ArgVar(v) => {
                        let idx =
                            bindings
                                .arg_index(v)
                                .ok_or_else(|| AlgebraError::UnknownVariable {
                                    name: format!("arg:{v}"),
                                })?;
                        vals.push(Poly::var(n, idx, zero.clone()));
                    }
                    PolyExpr::ParamVar(v) => {
                        let idx = bindings.param_index(v).ok_or_else(|| {
                            AlgebraError::UnknownVariable {
                                name: format!("param:{v}"),
                            }
                        })?;
                        vals.push(Poly::var(n, idx, zero.clone()));
                    }
                    PolyExpr::Unobserved { slot, .. } => {
                        return Err(AlgebraError::UnobservedDependency {
                            slots: vec![slot.clone()],
                        });
                    }
                    PolyExpr::Neg(e) => {
                        let ptr = node as *const PolyExpr as usize;
                        if let Some(cached) = memo.get(&ptr) {
                            vals.push(cached.clone());
                        } else {
                            work.push(ExpandFrame::Memoize(ptr));
                            work.push(ExpandFrame::Neg);
                            work.push(ExpandFrame::Visit(e));
                        }
                    }
                    PolyExpr::Add(a, b) => {
                        let ptr = node as *const PolyExpr as usize;
                        if let Some(cached) = memo.get(&ptr) {
                            vals.push(cached.clone());
                        } else {
                            work.push(ExpandFrame::Memoize(ptr));
                            work.push(ExpandFrame::Add);
                            work.push(ExpandFrame::Visit(b));
                            work.push(ExpandFrame::Visit(a));
                        }
                    }
                    PolyExpr::Sub(a, b) => {
                        let ptr = node as *const PolyExpr as usize;
                        if let Some(cached) = memo.get(&ptr) {
                            vals.push(cached.clone());
                        } else {
                            work.push(ExpandFrame::Memoize(ptr));
                            work.push(ExpandFrame::Sub);
                            work.push(ExpandFrame::Visit(b));
                            work.push(ExpandFrame::Visit(a));
                        }
                    }
                    PolyExpr::Mul(a, b) => {
                        let ptr = node as *const PolyExpr as usize;
                        if let Some(cached) = memo.get(&ptr) {
                            vals.push(cached.clone());
                        } else if let Some((base, total_exp)) = extract_power_chain(node) {
                            work.push(ExpandFrame::Memoize(ptr));
                            work.push(ExpandFrame::Pow(total_exp));
                            work.push(ExpandFrame::Visit(base));
                        } else {
                            work.push(ExpandFrame::Memoize(ptr));
                            work.push(ExpandFrame::Mul);
                            work.push(ExpandFrame::Visit(b));
                            work.push(ExpandFrame::Visit(a));
                        }
                    }
                    PolyExpr::Pow(e, exp) => {
                        let ptr = node as *const PolyExpr as usize;
                        if let Some(cached) = memo.get(&ptr) {
                            vals.push(cached.clone());
                        } else if let Some((base, total_exp)) = extract_power_chain(node) {
                            work.push(ExpandFrame::Memoize(ptr));
                            work.push(ExpandFrame::Pow(total_exp));
                            work.push(ExpandFrame::Visit(base));
                        } else {
                            work.push(ExpandFrame::Memoize(ptr));
                            work.push(ExpandFrame::Pow(u64::from(*exp)));
                            work.push(ExpandFrame::Visit(e));
                        }
                    }
                }
            }
            ExpandFrame::Memoize(ptr) => {
                if let Some(top) = vals.last() {
                    memo.insert(ptr, top.clone());
                }
            }
            ExpandFrame::Neg => {
                let p = vals.pop().expect("expand neg").neg();
                limits.check_poly(&p, "poly_expr neg")?;
                vals.push(p);
            }
            ExpandFrame::Add => {
                crate::control::check_cancelled("poly_expr_add_sub")?;
                let rhs = vals.pop().expect("expand add rhs");
                let lhs = vals.pop().expect("expand add lhs");
                let p = lhs.checked_add_bounded(&rhs, limits, "poly_expr add")?;
                vals.push(p);
            }
            ExpandFrame::Sub => {
                crate::control::check_cancelled("poly_expr_add_sub")?;
                let rhs = vals.pop().expect("expand sub rhs");
                let lhs = vals.pop().expect("expand sub lhs");
                let p = lhs.checked_sub_bounded(&rhs, limits, "poly_expr sub")?;
                vals.push(p);
            }
            ExpandFrame::Mul => {
                crate::control::check_cancelled("poly_expr_mul")?;
                let rhs = vals.pop().expect("expand mul rhs");
                let lhs = vals.pop().expect("expand mul lhs");
                let p = lhs.checked_mul_bounded(&rhs, limits, "poly_expr mul")?;
                vals.push(p);
            }
            ExpandFrame::Pow(exp) => {
                crate::control::check_cancelled("poly_expr_pow")?;
                let base = vals.pop().expect("expand pow");
                let p = base.checked_pow_bounded_u64(exp, limits, "poly_expr pow")?;
                vals.push(p);
            }
        }
    }

    vals.pop().ok_or_else(|| AlgebraError::OutOfScope {
        detail: "empty polynomial expression expansion".to_owned(),
    })
}

fn check_unobserved(expr: &PolyExpr) -> Result<(), AlgebraError> {
    let mut missing = BTreeSet::new();
    expr.collect_unobserved(&mut missing);
    if !missing.is_empty() {
        return Err(AlgebraError::UnobservedDependency {
            slots: missing.into_iter().collect(),
        });
    }
    Ok(())
}

impl Poly<Rat> {
    /// `PolyExpr` を `Q` 上の多項式へ展開する。未観測値を含む場合は零化せず `UnobservedDependency` を返す。
    pub fn from_expr_q(expr: &PolyExpr, bindings: &ExprBindings) -> Result<Self, AlgebraError> {
        check_unobserved(expr)?;
        let zero = Rat::zero();
        expand_expr_with(expr, bindings, &zero, &|lit| match lit {
            ScalarLit::Q { num, den } => {
                Rat::new(num.clone(), den.clone()).ok_or_else(|| AlgebraError::OutOfScope {
                    detail: "zero denominator in rational literal".to_owned(),
                })
            }
            ScalarLit::Z(z) => Ok(Rat::from_int(z.clone())),
            ScalarLit::Fp { modulus, .. } => Err(AlgebraError::DomainMismatch {
                expected: "Q".to_owned(),
                actual: format!("Fp({modulus})"),
            }),
        })
    }
}

impl Poly<BigInt> {
    /// `PolyExpr` を `Z` 上の多項式へ展開する。
    pub fn from_expr_z(expr: &PolyExpr, bindings: &ExprBindings) -> Result<Self, AlgebraError> {
        check_unobserved(expr)?;
        let zero = BigInt::zero();
        expand_expr_with(expr, bindings, &zero, &|lit| match lit {
            ScalarLit::Z(z) => Ok(z.clone()),
            other => Err(AlgebraError::DomainMismatch {
                expected: "Z".to_owned(),
                actual: other.domain().to_string(),
            }),
        })
    }
}

impl Poly<FpElem> {
    /// `PolyExpr` を素数体 `Fp(modulus)` 上の多項式へ展開する。
    pub fn from_expr_fp(
        expr: &PolyExpr,
        bindings: &ExprBindings,
        modulus: &BigUint,
    ) -> Result<Self, AlgebraError> {
        if !is_prime_checked(modulus, "poly_from_expr_fp")? {
            return Err(AlgebraError::InvalidPrimeModulus {
                modulus: modulus.clone(),
            });
        }
        check_unobserved(expr)?;
        let zero = FpElem::from_checked_prime(BigInt::zero(), modulus.clone());
        expand_expr_with(expr, bindings, &zero, &|lit| match lit {
            ScalarLit::Fp {
                value,
                modulus: lit_mod,
            } => {
                if lit_mod != modulus {
                    return Err(AlgebraError::DomainMismatch {
                        expected: format!("Fp({modulus})"),
                        actual: format!("Fp({lit_mod})"),
                    });
                }
                Ok(FpElem::from_checked_prime(
                    BigInt::from(value.clone()),
                    modulus.clone(),
                ))
            }
            other => Err(AlgebraError::DomainMismatch {
                expected: format!("Fp({modulus})"),
                actual: other.domain().to_string(),
            }),
        })
    }
}

#[cfg(test)]
mod issue7086_expand_tests {
    use super::*;
    use std::sync::Arc;
    use std::time::Instant;

    #[test]
    fn repeated_squaring_symbolic_dag_hits_max_poly_terms_fast() {
        // p_0 = x + 1, p_k = p_{k-1} * p_{k-1} (17 steps => degree 131072 > max_poly_terms 16384)
        let mut cur = Arc::new(PolyExpr::sum(PolyExpr::state("x"), PolyExpr::int(1)));
        for _ in 0..17 {
            cur = Arc::new(PolyExpr::Mul(Arc::clone(&cur), Arc::clone(&cur)));
        }
        let expr = (*cur).clone();
        let (order, bindings) = ExprBindings::from_slices(&["x".to_owned()], &[], &[]).unwrap();
        assert_eq!(order.len(), 1);
        let start = Instant::now();
        let err = Poly::<BigInt>::from_expr_z(&expr, &bindings).unwrap_err();
        let elapsed = start.elapsed();
        assert!(
            matches!(
                err,
                AlgebraError::ResourceLimitExceeded {
                    ref limit_name,
                    ..
                } if limit_name == "max_poly_terms"
            ),
            "expected max_poly_terms, got {err:?}"
        );
        assert!(
            elapsed.as_millis() < 2_000,
            "memoized DAG expansion took too long: {elapsed:?}"
        );
    }

    #[test]
    fn power_chain_over_64_squarings_and_fp_frobenius_stay_exact() {
        // (-1)^(2^64) = +1 (must NOT saturate exponent to odd u64::MAX and return -1)
        let mut neg_one = Arc::new(PolyExpr::int(-1));
        for _ in 0..64 {
            neg_one = Arc::new(PolyExpr::Mul(Arc::clone(&neg_one), Arc::clone(&neg_one)));
        }
        let (_, b0) = ExprBindings::from_slices(&[], &[], &[]).unwrap();
        let p_z = Poly::<BigInt>::from_expr_z(&neg_one, &b0).unwrap();
        assert_eq!(p_z.constant_value(), BigInt::from(1));

        // In Fp(5): 2^(2^64) == 2^(2^64 mod 4) == 2^0 == 1 (mod 5)
        let mod5 = BigUint::from(5u32);
        let mut two_fp = Arc::new(PolyExpr::Const(
            ScalarLit::fp(BigInt::from(2), mod5.clone()).unwrap(),
        ));
        for _ in 0..64 {
            two_fp = Arc::new(PolyExpr::Mul(Arc::clone(&two_fp), Arc::clone(&two_fp)));
        }
        let p_fp5 = Poly::<FpElem>::from_expr_fp(&two_fp, &b0, &mod5).unwrap();
        assert_eq!(*p_fp5.constant_value().value(), BigUint::from(1u32));

        // In Fp(2): (x + 1)^(2^15) = x^32768 + 1 has only 2 terms (< max_poly_terms = 16384)
        let mod2 = BigUint::from(2u32);
        let one_fp2 = PolyExpr::Const(ScalarLit::fp(BigInt::from(1), mod2.clone()).unwrap());
        let mut binom_fp2 = Arc::new(PolyExpr::sum(PolyExpr::state("x"), one_fp2));
        for _ in 0..15 {
            binom_fp2 = Arc::new(PolyExpr::Mul(
                Arc::clone(&binom_fp2),
                Arc::clone(&binom_fp2),
            ));
        }
        let (_, bx) = ExprBindings::from_slices(&["x".to_owned()], &[], &[]).unwrap();
        let p_fp2 = Poly::<FpElem>::from_expr_fp(&binom_fp2, &bx, &mod2).unwrap();
        assert_eq!(p_fp2.terms().len(), 2);
        assert_eq!(p_fp2.total_degree(), 32768);
    }
}
