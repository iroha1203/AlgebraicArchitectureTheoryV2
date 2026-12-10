//! `ScalarLit` 環演算・`PolyExpr` 反復置換/点評価・体上線形核計算の集約モジュール。

use crate::algebra::artin::{AffineSolutionField, solve_affine_field};
use crate::algebra::poly_expr::AlgebraError;
use crate::algebra::scalar::{FpElem, Rat};
use crate::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use archsig_common::control::{Checkpoint, Control};
use num_bigint::{BigInt, BigUint};
use num_traits::{One, Zero};
use std::collections::BTreeMap;

impl ScalarLit {
    /// 指定係数域の加法単位元 `0` を返す。
    pub fn zero_for(domain: &CoeffDomain) -> Result<Self, AlgebraError> {
        match domain {
            CoeffDomain::Z => Ok(ScalarLit::int(BigInt::zero())),
            CoeffDomain::Q => ScalarLit::rat(BigInt::zero(), BigInt::one()).ok_or_else(|| {
                AlgebraError::OutOfScope {
                    detail: "failed to construct 0/1 rational literal".to_owned(),
                }
            }),
            CoeffDomain::Fp(p) => ScalarLit::fp(BigInt::zero(), p.clone())
                .ok_or_else(|| AlgebraError::InvalidPrimeModulus { modulus: p.clone() }),
        }
    }

    /// 指定係数域の乗法単位元 `1` を返す。
    pub fn one_for(domain: &CoeffDomain) -> Result<Self, AlgebraError> {
        match domain {
            CoeffDomain::Z => Ok(ScalarLit::int(BigInt::one())),
            CoeffDomain::Q => ScalarLit::rat(BigInt::one(), BigInt::one()).ok_or_else(|| {
                AlgebraError::OutOfScope {
                    detail: "failed to construct 1/1 rational literal".to_owned(),
                }
            }),
            CoeffDomain::Fp(p) => ScalarLit::fp(BigInt::one(), p.clone())
                .ok_or_else(|| AlgebraError::InvalidPrimeModulus { modulus: p.clone() }),
        }
    }

    /// 零元かどうかを判定する。
    pub fn is_zero(&self) -> bool {
        match self {
            ScalarLit::Z(n) => n.is_zero(),
            ScalarLit::Q { num, .. } => num.is_zero(),
            ScalarLit::Fp { value, .. } => value.is_zero(),
        }
    }

    /// 指定係数域の単位元 `1` かどうかを判定する。
    pub fn is_one_in(&self, domain: &CoeffDomain) -> bool {
        match (self, domain) {
            (ScalarLit::Z(n), CoeffDomain::Z) => *n == BigInt::one(),
            (ScalarLit::Q { num, den }, CoeffDomain::Q) => {
                *num == BigInt::one() && *den == BigInt::one()
            }
            (ScalarLit::Fp { value, modulus }, CoeffDomain::Fp(p)) => {
                modulus == p && *value == BigUint::one()
            }
            _ => false,
        }
    }

    /// 指定係数域の `-1` かどうかを判定する。
    pub fn is_neg_one_in(&self, domain: &CoeffDomain) -> bool {
        match (self, domain) {
            (ScalarLit::Z(n), CoeffDomain::Z) => *n == BigInt::from(-1),
            (ScalarLit::Q { num, den }, CoeffDomain::Q) => {
                *num == BigInt::from(-1) && *den == BigInt::one()
            }
            (ScalarLit::Fp { value, modulus }, CoeffDomain::Fp(p)) => {
                modulus == p
                    && (BigInt::from(value.clone()) + BigInt::one()) == BigInt::from(p.clone())
            }
            _ => false,
        }
    }

    /// 指定係数域における可逆元（単元）かどうかを判定する。
    pub fn is_unit_in(&self, domain: &CoeffDomain) -> bool {
        match (self, domain) {
            (ScalarLit::Z(n), CoeffDomain::Z) => *n == BigInt::one() || *n == BigInt::from(-1),
            (ScalarLit::Q { num, .. }, CoeffDomain::Q) => !num.is_zero(),
            (ScalarLit::Fp { value, modulus }, CoeffDomain::Fp(p)) => {
                modulus == p && !value.is_zero()
            }
            _ => false,
        }
    }

    /// 指定係数域での加法逆元 `-self` を返す。
    pub fn neg_in(&self, domain: &CoeffDomain) -> Result<Self, AlgebraError> {
        match (self, domain) {
            (ScalarLit::Z(n), CoeffDomain::Z) => Ok(ScalarLit::int(-n)),
            (ScalarLit::Q { num, den }, CoeffDomain::Q) => ScalarLit::rat(-num, den.clone())
                .ok_or_else(|| AlgebraError::OutOfScope {
                    detail: "invalid rational denominator during negation".to_owned(),
                }),
            (ScalarLit::Fp { value, modulus }, CoeffDomain::Fp(p)) if modulus == p => {
                ScalarLit::fp(-BigInt::from(value.clone()), p.clone())
                    .ok_or_else(|| AlgebraError::InvalidPrimeModulus { modulus: p.clone() })
            }
            _ => Err(AlgebraError::DomainMismatch {
                expected: domain.to_string(),
                actual: self.domain().to_string(),
            }),
        }
    }

    /// 指定係数域での加算 `self + rhs` を返す。
    pub fn add_in(&self, rhs: &Self, domain: &CoeffDomain) -> Result<Self, AlgebraError> {
        match (self, rhs, domain) {
            (ScalarLit::Z(x), ScalarLit::Z(y), CoeffDomain::Z) => Ok(ScalarLit::int(x + y)),
            (
                ScalarLit::Q { num: an, den: ad },
                ScalarLit::Q { num: bn, den: bd },
                CoeffDomain::Q,
            ) => {
                ScalarLit::rat(an * bd + bn * ad, ad * bd).ok_or_else(|| AlgebraError::OutOfScope {
                    detail: "invalid rational denominator during addition".to_owned(),
                })
            }
            (
                ScalarLit::Fp {
                    value: x,
                    modulus: xm,
                },
                ScalarLit::Fp {
                    value: y,
                    modulus: ym,
                },
                CoeffDomain::Fp(p),
            ) if xm == p && ym == p => {
                ScalarLit::fp(BigInt::from(x.clone()) + BigInt::from(y.clone()), p.clone())
                    .ok_or_else(|| AlgebraError::InvalidPrimeModulus { modulus: p.clone() })
            }
            _ => Err(domain_mismatch_pair(domain, self, rhs)),
        }
    }

    /// 指定係数域での減算 `self - rhs` を返す。
    pub fn sub_in(&self, rhs: &Self, domain: &CoeffDomain) -> Result<Self, AlgebraError> {
        let neg_rhs = rhs.neg_in(domain)?;
        self.add_in(&neg_rhs, domain)
    }

    /// 指定係数域での乗算 `self * rhs` を返す。
    pub fn mul_in(&self, rhs: &Self, domain: &CoeffDomain) -> Result<Self, AlgebraError> {
        match (self, rhs, domain) {
            (ScalarLit::Z(x), ScalarLit::Z(y), CoeffDomain::Z) => Ok(ScalarLit::int(x * y)),
            (
                ScalarLit::Q { num: an, den: ad },
                ScalarLit::Q { num: bn, den: bd },
                CoeffDomain::Q,
            ) => ScalarLit::rat(an * bn, ad * bd).ok_or_else(|| AlgebraError::OutOfScope {
                detail: "invalid rational denominator during multiplication".to_owned(),
            }),
            (
                ScalarLit::Fp {
                    value: x,
                    modulus: xm,
                },
                ScalarLit::Fp {
                    value: y,
                    modulus: ym,
                },
                CoeffDomain::Fp(p),
            ) if xm == p && ym == p => {
                ScalarLit::fp(BigInt::from(x.clone()) * BigInt::from(y.clone()), p.clone())
                    .ok_or_else(|| AlgebraError::InvalidPrimeModulus { modulus: p.clone() })
            }
            _ => Err(domain_mismatch_pair(domain, self, rhs)),
        }
    }

    /// 指定係数域の整数倍 `self * k` を返す。
    pub fn mul_bigint_in(&self, k: &BigInt, domain: &CoeffDomain) -> Result<Self, AlgebraError> {
        let k_lit = match domain {
            CoeffDomain::Z => ScalarLit::int(k.clone()),
            CoeffDomain::Q => ScalarLit::rat(k.clone(), BigInt::one()).ok_or_else(|| {
                AlgebraError::OutOfScope {
                    detail: "invalid rational scalar multiplier".to_owned(),
                }
            })?,
            CoeffDomain::Fp(p) => ScalarLit::fp(k.clone(), p.clone())
                .ok_or_else(|| AlgebraError::InvalidPrimeModulus { modulus: p.clone() })?,
        };
        self.mul_in(&k_lit, domain)
    }

    /// 指定係数域の単元除算 `self / rhs` を返す。非可逆元による除算は `OutOfScope`。
    pub fn div_in(&self, rhs: &Self, domain: &CoeffDomain) -> Result<Self, AlgebraError> {
        match (self, rhs, domain) {
            (ScalarLit::Z(x), ScalarLit::Z(y), CoeffDomain::Z)
                if *y == BigInt::one() || *y == BigInt::from(-1) =>
            {
                Ok(ScalarLit::int(x * y))
            }
            (
                ScalarLit::Q { num: an, den: ad },
                ScalarLit::Q { num: bn, den: bd },
                CoeffDomain::Q,
            ) if !bn.is_zero() => {
                ScalarLit::rat(an * bd, ad * bn).ok_or_else(|| AlgebraError::OutOfScope {
                    detail: "invalid rational denominator during division".to_owned(),
                })
            }
            (
                ScalarLit::Fp {
                    value: x,
                    modulus: xm,
                },
                ScalarLit::Fp {
                    value: y,
                    modulus: ym,
                },
                CoeffDomain::Fp(p),
            ) if xm == p && ym == p => {
                let bx = FpElem::try_new(BigInt::from(x.clone()), p.clone())?;
                let by = bx.with_same_modulus(BigInt::from(y.clone()));
                let inv = by.inv().ok_or_else(|| AlgebraError::OutOfScope {
                    detail: "division requires non-zero Fp unit".to_owned(),
                })?;
                let q = bx
                    .mul_checked(&inv)
                    .ok_or_else(|| AlgebraError::DomainMismatch {
                        expected: domain.to_string(),
                        actual: rhs.domain().to_string(),
                    })?;
                ScalarLit::fp(BigInt::from(q.value().clone()), p.clone())
                    .ok_or_else(|| AlgebraError::InvalidPrimeModulus { modulus: p.clone() })
            }
            _ => Err(AlgebraError::OutOfScope {
                detail: "division requires domain unit".to_owned(),
            }),
        }
    }

    /// Z 表現へ無損失寄りに変換する（Z 整数・分母 1 の Q・Fp 代表値）。
    pub fn to_bigint_lossless(&self) -> BigInt {
        match self {
            ScalarLit::Z(v) => v.clone(),
            ScalarLit::Q { num, .. } => num.clone(),
            ScalarLit::Fp { value, .. } => BigInt::from(value.clone()),
        }
    }

    /// Q 表現へ変換する（Z / Q / Fp 代表値）。
    pub fn to_rat_lossless(&self) -> Rat {
        match self {
            ScalarLit::Z(v) => Rat::from_int(v.clone()),
            ScalarLit::Q { num, den } => {
                Rat::new(num.clone(), den.clone()).unwrap_or_else(Rat::zero)
            }
            ScalarLit::Fp { value, .. } => Rat::from_int(BigInt::from(value.clone())),
        }
    }

    /// `Z` / `Q` のみを `Rat` へ変換する（`Fp` は `None`）。
    pub fn to_rat_non_fp(&self) -> Option<Rat> {
        match self {
            ScalarLit::Z(v) => Some(Rat::from_int(v.clone())),
            ScalarLit::Q { num, den } => Rat::new(num.clone(), den.clone()),
            ScalarLit::Fp { .. } => None,
        }
    }

    /// 既存の素数法済み `FpElem` と同じ法で `FpElem` へ埋め込む。
    pub fn to_fp_elem_with(&self, ring: &FpElem) -> FpElem {
        let v = match self {
            ScalarLit::Z(n) => n.clone(),
            ScalarLit::Fp { value, .. } => BigInt::from(value.clone()),
            ScalarLit::Q { num, .. } => num.clone(),
        };
        ring.with_same_modulus(v)
    }

    /// スカラー値のビット長が `max_bits` を超えていないか検査する。
    pub fn check_bits(&self, max_bits: u64, context: &str) -> Result<(), AlgebraError> {
        let over = |bits: u64, what: &str| {
            Err(AlgebraError::ResourceLimitExceeded {
                limit_name: "max_bigint_bits".to_owned(),
                limit: max_bits,
                observed: bits,
                detail: format!(
                    "{context}: {what} bit length {bits} exceeds max_bigint_bits={max_bits}"
                ),
            })
        };
        match self {
            ScalarLit::Z(n) => {
                if n.bits() > max_bits {
                    return over(n.bits(), "bigint");
                }
            }
            ScalarLit::Q { num, den } => {
                if num.bits() > max_bits {
                    return over(num.bits(), "rational numerator");
                }
                if den.bits() > max_bits {
                    return over(den.bits(), "rational denominator");
                }
            }
            ScalarLit::Fp { value, modulus } => {
                if modulus.bits() > max_bits {
                    return over(modulus.bits(), "Fp modulus");
                }
                if value.bits() > max_bits {
                    return over(value.bits(), "Fp value");
                }
            }
        }
        Ok(())
    }
}

fn domain_mismatch_pair(domain: &CoeffDomain, a: &ScalarLit, b: &ScalarLit) -> AlgebraError {
    let actual = if !a.matches_domain(domain) {
        a.domain()
    } else {
        b.domain()
    };
    AlgebraError::DomainMismatch {
        expected: domain.to_string(),
        actual: actual.to_string(),
    }
}

/// 行列とベクトルの積 `mat * vec` を係数域上で計算する。
pub fn mat_vec_mul_lits(
    mat: &[Vec<ScalarLit>],
    vec: &[ScalarLit],
    domain: &CoeffDomain,
) -> Result<Vec<ScalarLit>, AlgebraError> {
    let zero = ScalarLit::zero_for(domain)?;
    let mut res = Vec::with_capacity(mat.len());
    for row in mat {
        if row.len() != vec.len() {
            return Err(AlgebraError::ArityMismatch {
                expected: row.len(),
                actual: vec.len(),
            });
        }
        let mut acc = zero.clone();
        for (a, x) in row.iter().zip(vec) {
            let prod = a.mul_in(x, domain)?;
            acc = acc.add_in(&prod, domain)?;
        }
        res.push(acc);
    }
    Ok(res)
}

/// `Q` または `Fp` 上で線形同次系 `D1 * v = 0` の核基底（列方向 `k x dim0`）を計算する。
pub fn compute_field_kernel_lits(
    d1_lits: &[Vec<ScalarLit>],
    k: usize,
    domain: &CoeffDomain,
) -> Result<(usize, Vec<Vec<ScalarLit>>), AlgebraError> {
    let m = d1_lits.len();
    match domain {
        CoeffDomain::Q => {
            let mat: Vec<Vec<Rat>> = d1_lits
                .iter()
                .map(|r| r.iter().map(ScalarLit::to_rat_lossless).collect())
                .collect();
            let rhs = vec![Rat::zero(); m];
            let AffineSolutionField::Consistent { kernel_basis, .. } =
                solve_affine_field(&mat, &rhs, k, &Rat::zero())?
            else {
                return Err(AlgebraError::OutOfScope {
                    detail: "unexpected inconsistent homogeneous conservation kernel".to_owned(),
                });
            };
            let dim0 = kernel_basis.len();
            let mut d0 = vec![vec![]; k];
            for (row_idx, d0_row) in d0.iter_mut().enumerate() {
                *d0_row = (0..dim0)
                    .map(|col_idx| {
                        ScalarLit::rat(
                            kernel_basis[col_idx][row_idx].num().clone(),
                            kernel_basis[col_idx][row_idx].den().clone(),
                        )
                        .ok_or_else(|| AlgebraError::OutOfScope {
                            detail: "non-rational conservation kernel scalar".to_owned(),
                        })
                    })
                    .collect::<Result<Vec<_>, _>>()?;
            }
            Ok((dim0, d0))
        }
        CoeffDomain::Fp(p) => {
            let zero = FpElem::try_zero(p.clone())?;
            let mat: Vec<Vec<FpElem>> = d1_lits
                .iter()
                .map(|r| r.iter().map(|l| l.to_fp_elem_with(&zero)).collect())
                .collect();
            let rhs = vec![zero.clone(); m];
            let AffineSolutionField::Consistent { kernel_basis, .. } =
                solve_affine_field(&mat, &rhs, k, &zero)?
            else {
                return Err(AlgebraError::OutOfScope {
                    detail: "unexpected inconsistent Fp conservation kernel".to_owned(),
                });
            };
            let dim0 = kernel_basis.len();
            let mut d0 = vec![vec![]; k];
            for (row_idx, d0_row) in d0.iter_mut().enumerate() {
                *d0_row = (0..dim0)
                    .map(|col_idx| {
                        ScalarLit::fp(
                            BigInt::from(kernel_basis[col_idx][row_idx].value().clone()),
                            p.clone(),
                        )
                        .ok_or_else(|| AlgebraError::InvalidPrimeModulus { modulus: p.clone() })
                    })
                    .collect::<Result<Vec<_>, _>>()?;
            }
            Ok((dim0, d0))
        }
        CoeffDomain::Z => Err(AlgebraError::DomainMismatch {
            expected: "Q or Fp".to_owned(),
            actual: "Z".to_owned(),
        }),
    }
}

/// `PolyExpr` 内の変数種別参照。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PolyVarRef<'a> {
    State(&'a str),
    Arg(&'a str),
    Param(&'a str),
}

impl<'a> PolyVarRef<'a> {
    pub fn name(self) -> &'a str {
        match self {
            PolyVarRef::State(s) | PolyVarRef::Arg(s) | PolyVarRef::Param(s) => s,
        }
    }
}

/// `PolyExpr` 中の変数ノードを反復（スタック安全）に写像・置換する。
pub fn map_poly_vars(
    expr: &PolyExpr,
    mut f: impl FnMut(PolyVarRef<'_>) -> Option<PolyExpr>,
) -> PolyExpr {
    enum Frame<'a> {
        Visit(&'a PolyExpr),
        Memoize(usize),
        Neg,
        Add,
        Sub,
        Mul,
        Pow(u32),
    }

    let mut work = vec![Frame::Visit(expr)];
    let mut vals: Vec<PolyExpr> = Vec::new();
    let mut memo: std::collections::HashMap<usize, PolyExpr> = std::collections::HashMap::new();
    while let Some(frame) = work.pop() {
        match frame {
            Frame::Visit(node) => match node {
                PolyExpr::Const(c) => vals.push(PolyExpr::Const(c.clone())),
                PolyExpr::Unobserved { slot, origin } => vals.push(PolyExpr::Unobserved {
                    slot: slot.clone(),
                    origin: origin.clone(),
                }),
                PolyExpr::StateVar(v) => {
                    vals.push(f(PolyVarRef::State(v)).unwrap_or_else(|| node.clone()));
                }
                PolyExpr::ArgVar(v) => {
                    vals.push(f(PolyVarRef::Arg(v)).unwrap_or_else(|| node.clone()));
                }
                PolyExpr::ParamVar(v) => {
                    vals.push(f(PolyVarRef::Param(v)).unwrap_or_else(|| node.clone()));
                }
                PolyExpr::Neg(a) => {
                    let ptr = node as *const PolyExpr as usize;
                    if let Some(cached) = memo.get(&ptr) {
                        vals.push(cached.clone());
                    } else {
                        work.push(Frame::Memoize(ptr));
                        work.push(Frame::Neg);
                        work.push(Frame::Visit(a));
                    }
                }
                PolyExpr::Add(a, b) => {
                    let ptr = node as *const PolyExpr as usize;
                    if let Some(cached) = memo.get(&ptr) {
                        vals.push(cached.clone());
                    } else {
                        work.push(Frame::Memoize(ptr));
                        work.push(Frame::Add);
                        work.push(Frame::Visit(b));
                        work.push(Frame::Visit(a));
                    }
                }
                PolyExpr::Sub(a, b) => {
                    let ptr = node as *const PolyExpr as usize;
                    if let Some(cached) = memo.get(&ptr) {
                        vals.push(cached.clone());
                    } else {
                        work.push(Frame::Memoize(ptr));
                        work.push(Frame::Sub);
                        work.push(Frame::Visit(b));
                        work.push(Frame::Visit(a));
                    }
                }
                PolyExpr::Mul(a, b) => {
                    let ptr = node as *const PolyExpr as usize;
                    if let Some(cached) = memo.get(&ptr) {
                        vals.push(cached.clone());
                    } else {
                        work.push(Frame::Memoize(ptr));
                        work.push(Frame::Mul);
                        work.push(Frame::Visit(b));
                        work.push(Frame::Visit(a));
                    }
                }
                PolyExpr::Pow(a, e) => {
                    let ptr = node as *const PolyExpr as usize;
                    if let Some(cached) = memo.get(&ptr) {
                        vals.push(cached.clone());
                    } else {
                        work.push(Frame::Memoize(ptr));
                        work.push(Frame::Pow(*e));
                        work.push(Frame::Visit(a));
                    }
                }
            },
            Frame::Memoize(ptr) => {
                if let Some(top) = vals.last() {
                    memo.insert(ptr, top.clone());
                }
            }
            Frame::Neg => {
                if let Some(a) = vals.pop() {
                    vals.push(PolyExpr::negate(a));
                }
            }
            Frame::Add => {
                if let (Some(b), Some(a)) = (vals.pop(), vals.pop()) {
                    vals.push(PolyExpr::sum(a, b));
                }
            }
            Frame::Sub => {
                if let (Some(b), Some(a)) = (vals.pop(), vals.pop()) {
                    vals.push(PolyExpr::diff(a, b));
                }
            }
            Frame::Mul => {
                if let (Some(b), Some(a)) = (vals.pop(), vals.pop()) {
                    vals.push(PolyExpr::prod(a, b));
                }
            }
            Frame::Pow(e) => {
                if let Some(a) = vals.pop() {
                    vals.push(PolyExpr::pow(a, e));
                }
            }
        }
    }
    vals.pop().unwrap_or_else(|| expr.clone())
}

/// `StateVar`・`ArgVar`・`ParamVar` を `ScalarLit` マップで置換する。
pub fn subst_poly_lits(expr: &PolyExpr, map: &BTreeMap<String, ScalarLit>) -> PolyExpr {
    map_poly_vars(expr, |v| map.get(v.name()).cloned().map(PolyExpr::Const))
}

/// `ParamVar` を別の `PolyExpr` で置換する。
pub fn subst_poly_params(expr: &PolyExpr, subst: &BTreeMap<String, PolyExpr>) -> PolyExpr {
    map_poly_vars(expr, |v| match v {
        PolyVarRef::Param(name) => subst.get(name).cloned(),
        PolyVarRef::State(_) | PolyVarRef::Arg(_) => None,
    })
}

/// `StateVar` を別の `PolyExpr` で置換する。
pub fn subst_poly_state_vars(expr: &PolyExpr, subst: &BTreeMap<String, PolyExpr>) -> PolyExpr {
    map_poly_vars(expr, |v| match v {
        PolyVarRef::State(name) => subst.get(name).cloned(),
        PolyVarRef::Param(_) | PolyVarRef::Arg(_) => None,
    })
}

/// `PolyExpr` を変数割り当て `params` の下でビット長上限・協調中断検査付きに反復評価する。
pub fn eval_poly_expr_at_checked(
    poly: &PolyExpr,
    params: &BTreeMap<String, ScalarLit>,
    domain: &CoeffDomain,
    max_bits: u64,
    control: &Control,
) -> Result<ScalarLit, AlgebraError> {
    enum EvalFrame<'a> {
        Visit(&'a PolyExpr),
        Memoize(usize),
        Neg,
        Add,
        Sub,
        Mul,
        Pow(u32),
    }

    let mut work = vec![EvalFrame::Visit(poly)];
    let mut vals: Vec<ScalarLit> = Vec::new();
    let mut memo: std::collections::HashMap<usize, ScalarLit> = std::collections::HashMap::new();
    while let Some(frame) = work.pop() {
        if let Err(signal) = control.checkpoint(Checkpoint::Work) {
            return Err(AlgebraError::Cancelled {
                signal,
                detail: format!("cancelled during polynomial evaluation ({})", signal.wire()),
            });
        }
        match frame {
            EvalFrame::Visit(node) => match node {
                PolyExpr::Const(s) => {
                    s.check_bits(max_bits, "poly_eval")?;
                    vals.push(s.clone());
                }
                PolyExpr::ParamVar(v) | PolyExpr::ArgVar(v) | PolyExpr::StateVar(v) => {
                    let lit = params
                        .get(v)
                        .ok_or_else(|| AlgebraError::UnknownVariable { name: v.clone() })?;
                    lit.check_bits(max_bits, "poly_eval")?;
                    vals.push(lit.clone());
                }
                PolyExpr::Unobserved { slot, .. } => {
                    return Err(AlgebraError::UnobservedDependency {
                        slots: vec![slot.clone()],
                    });
                }
                PolyExpr::Neg(a) => {
                    let ptr = node as *const PolyExpr as usize;
                    if let Some(cached) = memo.get(&ptr) {
                        vals.push(cached.clone());
                    } else {
                        work.push(EvalFrame::Memoize(ptr));
                        work.push(EvalFrame::Neg);
                        work.push(EvalFrame::Visit(a));
                    }
                }
                PolyExpr::Add(a, b) => {
                    let ptr = node as *const PolyExpr as usize;
                    if let Some(cached) = memo.get(&ptr) {
                        vals.push(cached.clone());
                    } else {
                        work.push(EvalFrame::Memoize(ptr));
                        work.push(EvalFrame::Add);
                        work.push(EvalFrame::Visit(b));
                        work.push(EvalFrame::Visit(a));
                    }
                }
                PolyExpr::Sub(a, b) => {
                    let ptr = node as *const PolyExpr as usize;
                    if let Some(cached) = memo.get(&ptr) {
                        vals.push(cached.clone());
                    } else {
                        work.push(EvalFrame::Memoize(ptr));
                        work.push(EvalFrame::Sub);
                        work.push(EvalFrame::Visit(b));
                        work.push(EvalFrame::Visit(a));
                    }
                }
                PolyExpr::Mul(a, b) => {
                    let ptr = node as *const PolyExpr as usize;
                    if let Some(cached) = memo.get(&ptr) {
                        vals.push(cached.clone());
                    } else {
                        work.push(EvalFrame::Memoize(ptr));
                        work.push(EvalFrame::Mul);
                        work.push(EvalFrame::Visit(b));
                        work.push(EvalFrame::Visit(a));
                    }
                }
                PolyExpr::Pow(a, e) => {
                    if *e == 0 {
                        let acc = ScalarLit::one_for(domain)?;
                        acc.check_bits(max_bits, "poly_eval")?;
                        vals.push(acc);
                    } else {
                        let ptr = node as *const PolyExpr as usize;
                        if let Some(cached) = memo.get(&ptr) {
                            vals.push(cached.clone());
                        } else {
                            work.push(EvalFrame::Memoize(ptr));
                            work.push(EvalFrame::Pow(*e));
                            work.push(EvalFrame::Visit(a));
                        }
                    }
                }
            },
            EvalFrame::Memoize(ptr) => {
                if let Some(top) = vals.last() {
                    memo.insert(ptr, top.clone());
                }
            }
            EvalFrame::Neg => {
                let a = vals.pop().ok_or_else(|| AlgebraError::OutOfScope {
                    detail: "poly eval stack underflow (neg)".to_owned(),
                })?;
                let out = a.neg_in(domain)?;
                out.check_bits(max_bits, "poly_eval")?;
                vals.push(out);
            }
            EvalFrame::Add => {
                let b = vals.pop().ok_or_else(|| AlgebraError::OutOfScope {
                    detail: "poly eval stack underflow (add)".to_owned(),
                })?;
                let a = vals.pop().ok_or_else(|| AlgebraError::OutOfScope {
                    detail: "poly eval stack underflow (add)".to_owned(),
                })?;
                let out = a.add_in(&b, domain)?;
                out.check_bits(max_bits, "poly_eval")?;
                vals.push(out);
            }
            EvalFrame::Sub => {
                let b = vals.pop().ok_or_else(|| AlgebraError::OutOfScope {
                    detail: "poly eval stack underflow (sub)".to_owned(),
                })?;
                let a = vals.pop().ok_or_else(|| AlgebraError::OutOfScope {
                    detail: "poly eval stack underflow (sub)".to_owned(),
                })?;
                let out = a.sub_in(&b, domain)?;
                out.check_bits(max_bits, "poly_eval")?;
                vals.push(out);
            }
            EvalFrame::Mul => {
                let b = vals.pop().ok_or_else(|| AlgebraError::OutOfScope {
                    detail: "poly eval stack underflow (mul)".to_owned(),
                })?;
                let a = vals.pop().ok_or_else(|| AlgebraError::OutOfScope {
                    detail: "poly eval stack underflow (mul)".to_owned(),
                })?;
                let out = a.mul_in(&b, domain)?;
                out.check_bits(max_bits, "poly_eval")?;
                vals.push(out);
            }
            EvalFrame::Pow(mut exp) => {
                let mut base = vals.pop().ok_or_else(|| AlgebraError::OutOfScope {
                    detail: "poly eval stack underflow (pow)".to_owned(),
                })?;
                let mut acc = ScalarLit::one_for(domain)?;
                loop {
                    if let Err(signal) = control.checkpoint(Checkpoint::Work) {
                        return Err(AlgebraError::Cancelled {
                            signal,
                            detail: format!(
                                "cancelled during polynomial exponentiation ({})",
                                signal.wire()
                            ),
                        });
                    }
                    if exp & 1 == 1 {
                        acc = acc.mul_in(&base, domain)?;
                        acc.check_bits(max_bits, "poly_eval_pow")?;
                    }
                    exp >>= 1;
                    if exp == 0 {
                        break;
                    }
                    base = base.mul_in(&base, domain)?;
                    base.check_bits(max_bits, "poly_eval_pow")?;
                }
                vals.push(acc);
            }
        }
    }
    vals.pop().ok_or_else(|| AlgebraError::OutOfScope {
        detail: "poly eval produced no value".to_owned(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scalar_lit_ring_ops_across_z_q_fp() {
        for (domain, a, b, expected_sum, expected_prod) in [
            (
                CoeffDomain::Z,
                ScalarLit::int(BigInt::from(3)),
                ScalarLit::int(BigInt::from(-2)),
                ScalarLit::int(BigInt::from(1)),
                ScalarLit::int(BigInt::from(-6)),
            ),
            (
                CoeffDomain::Q,
                ScalarLit::rat(BigInt::from(1), BigInt::from(2)).unwrap(),
                ScalarLit::rat(BigInt::from(1), BigInt::from(3)).unwrap(),
                ScalarLit::rat(BigInt::from(5), BigInt::from(6)).unwrap(),
                ScalarLit::rat(BigInt::from(1), BigInt::from(6)).unwrap(),
            ),
            (
                CoeffDomain::Fp(BigUint::from(5u32)),
                ScalarLit::fp(BigInt::from(4), BigUint::from(5u32)).unwrap(),
                ScalarLit::fp(BigInt::from(3), BigUint::from(5u32)).unwrap(),
                ScalarLit::fp(BigInt::from(2), BigUint::from(5u32)).unwrap(),
                ScalarLit::fp(BigInt::from(2), BigUint::from(5u32)).unwrap(),
            ),
        ] {
            let zero = ScalarLit::zero_for(&domain).unwrap();
            let one = ScalarLit::one_for(&domain).unwrap();
            let neg_one = one.neg_in(&domain).unwrap();
            assert!(zero.is_zero());
            assert!(one.is_one_in(&domain));
            assert!(neg_one.is_neg_one_in(&domain));
            assert!(one.is_unit_in(&domain));
            assert!(!zero.is_unit_in(&domain));
            assert_eq!(a.add_in(&b, &domain).unwrap(), expected_sum);
            assert_eq!(a.mul_in(&b, &domain).unwrap(), expected_prod);
            assert_eq!(expected_sum.sub_in(&b, &domain).unwrap(), a);
        }

        let z_two = ScalarLit::int(BigInt::from(2));
        assert!(!z_two.is_unit_in(&CoeffDomain::Z));
        assert!(matches!(
            z_two.add_in(
                &ScalarLit::one_for(&CoeffDomain::Q).unwrap(),
                &CoeffDomain::Z
            ),
            Err(AlgebraError::DomainMismatch { .. })
        ));
    }
}
