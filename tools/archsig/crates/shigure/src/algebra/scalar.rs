//! 正確なスカラー演算（任意精度有理数 `Rat`、素数体 `FpElem`、共通環トレイト `RingCoeff`）。

use crate::algebra::poly_expr::AlgebraError;
use crate::control::is_prime_checked;
use crate::ir::term::ScalarLit;
use archsig_common::prime::is_prime;
use num_bigint::{BigInt, BigUint};
use num_integer::Integer;
use num_traits::{One, Signed, Zero};
use std::fmt;
use std::ops::{Add, Div, Mul, Neg, Sub};

/// 多項式係数として扱う可換環要素の共通演算。
pub trait RingCoeff: Clone + Eq + fmt::Debug + fmt::Display {
    fn coeff_is_zero(&self) -> bool;
    fn coeff_is_one(&self) -> bool;
    fn add_ref(&self, other: &Self) -> Self;
    fn sub_ref(&self, other: &Self) -> Self;
    fn mul_ref(&self, other: &Self) -> Self;
    fn neg_ref(&self) -> Self;
    /// 同じ環（同じ法 `p` 等）に属する零元を返す。
    fn zero_like(&self) -> Self;
    /// 同じ環に属する単位元 `1` を返す。
    fn one_like(&self) -> Self;
    /// 同じ環に属する非負整数 `n * 1` を返す（標数 `p` では自動的に `n mod p`）。
    fn u32_like(&self, n: u32) -> Self {
        let mut acc = self.zero_like();
        let mut base = self.one_like();
        let mut k = n;
        while k > 0 {
            if k & 1 == 1 {
                acc = acc.add_ref(&base);
            }
            k >>= 1;
            if k > 0 {
                base = base.add_ref(&base);
            }
        }
        acc
    }
    /// 2 つの係数が同じ係数環（特に `FpElem` の同一素数法）に属するか判定する。
    fn same_ring(&self, _other: &Self) -> bool {
        true
    }
    /// 係数の多倍長整数表現における最大ビット長を返す。
    fn coeff_max_bits(&self) -> u64;
    /// 係数環が標数 0（`Z` / `Q`）かを返す（`Fp` は `false`）。
    fn is_char_zero(&self) -> bool {
        false
    }
    /// 順序付き標数 0 環における非零係数の符号（`Some(1)` / `Some(-1)`）。零または順序なし環は `None`。
    fn coeff_sign_nonzero(&self) -> Option<i8> {
        None
    }
    /// 係数を `ScalarLit` へ lossless 変換する。
    fn to_scalar_lit(&self) -> ScalarLit;
    /// `self` と同じ係数環に属すると見なして `ScalarLit` を係数へ変換する（整数リテラルは当該環へ埋込む）。
    fn cast_scalar_lit(&self, lit: &ScalarLit) -> Result<Self, AlgebraError>;
    /// 既約分母 `1` の有理整数表現（`Q { num, den: 1 }`）も `Z` として許容する変換。
    fn cast_scalar_lit_integral(&self, lit: &ScalarLit) -> Result<Self, AlgebraError> {
        self.cast_scalar_lit(lit)
    }
    /// 指定された `CoeffDomain` に従い `ScalarLit` を `Self` 型へ変換する。
    fn from_scalar_lit_in_domain(
        lit: &ScalarLit,
        domain: &crate::ir::term::CoeffDomain,
    ) -> Result<Self, AlgebraError>;
}

impl RingCoeff for BigInt {
    fn coeff_is_zero(&self) -> bool {
        Zero::is_zero(self)
    }

    fn coeff_is_one(&self) -> bool {
        One::is_one(self)
    }

    fn add_ref(&self, other: &Self) -> Self {
        self + other
    }

    fn sub_ref(&self, other: &Self) -> Self {
        self - other
    }

    fn mul_ref(&self, other: &Self) -> Self {
        self * other
    }

    fn neg_ref(&self) -> Self {
        -self
    }

    fn zero_like(&self) -> Self {
        BigInt::zero()
    }

    fn one_like(&self) -> Self {
        BigInt::one()
    }

    fn coeff_max_bits(&self) -> u64 {
        self.bits()
    }

    fn is_char_zero(&self) -> bool {
        true
    }

    fn coeff_sign_nonzero(&self) -> Option<i8> {
        if self.is_positive() {
            Some(1)
        } else if self.is_negative() {
            Some(-1)
        } else {
            None
        }
    }

    fn to_scalar_lit(&self) -> ScalarLit {
        ScalarLit::Z(self.clone())
    }

    fn cast_scalar_lit(&self, lit: &ScalarLit) -> Result<Self, AlgebraError> {
        match lit {
            ScalarLit::Z(n) => Ok(n.clone()),
            _ => Err(AlgebraError::DomainMismatch {
                expected: "Z".to_owned(),
                actual: format!("{lit:?}"),
            }),
        }
    }

    fn cast_scalar_lit_integral(&self, lit: &ScalarLit) -> Result<Self, AlgebraError> {
        match lit {
            ScalarLit::Z(n) => Ok(n.clone()),
            ScalarLit::Q { num, den } if den.is_one() => Ok(num.clone()),
            _ => Err(AlgebraError::DomainMismatch {
                expected: "Z".to_owned(),
                actual: format!("{lit:?}"),
            }),
        }
    }

    fn from_scalar_lit_in_domain(
        lit: &ScalarLit,
        domain: &crate::ir::term::CoeffDomain,
    ) -> Result<Self, AlgebraError> {
        match domain {
            crate::ir::term::CoeffDomain::Z => BigInt::zero().cast_scalar_lit(lit),
            other => Err(AlgebraError::DomainMismatch {
                expected: "Z".to_owned(),
                actual: format!("{other:?}"),
            }),
        }
    }
}

/// 任意精度の既約有理数（不変条件: `den > 0`、`gcd(|num|, den) == 1`、`0` は `0/1`）。
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Rat {
    num: BigInt,
    den: BigInt,
}

impl Ord for Rat {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        // 不変条件 `den > 0` より `a/b <=> c/d` は `a*d <=> c*b` と同値。
        (&self.num * &other.den).cmp(&(&other.num * &self.den))
    }
}

impl PartialOrd for Rat {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Rat {
    pub fn zero() -> Self {
        Self {
            num: BigInt::zero(),
            den: BigInt::one(),
        }
    }

    pub fn one() -> Self {
        Self {
            num: BigInt::one(),
            den: BigInt::one(),
        }
    }

    pub fn from_int(n: impl Into<BigInt>) -> Self {
        Self {
            num: n.into(),
            den: BigInt::one(),
        }
    }

    pub fn new(num: impl Into<BigInt>, den: impl Into<BigInt>) -> Option<Self> {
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
            return Some(Self::zero());
        }
        let g = n.gcd(&d);
        Some(Self {
            num: n / &g,
            den: d / g,
        })
    }

    pub fn num(&self) -> &BigInt {
        &self.num
    }

    pub fn den(&self) -> &BigInt {
        &self.den
    }

    pub fn is_zero(&self) -> bool {
        self.num.is_zero()
    }

    pub fn is_one(&self) -> bool {
        self.num.is_one() && self.den.is_one()
    }

    pub fn is_neg_one(&self) -> bool {
        self.num == BigInt::from(-1) && self.den.is_one()
    }

    pub fn is_negative(&self) -> bool {
        self.num.is_negative()
    }

    pub fn inv(&self) -> Option<Self> {
        if self.num.is_zero() {
            None
        } else if self.num.is_negative() {
            Some(Self {
                num: -&self.den,
                den: -&self.num,
            })
        } else {
            Some(Self {
                num: self.den.clone(),
                den: self.num.clone(),
            })
        }
    }

    fn add_sub_impl(&self, rhs: &Rat, sub: bool) -> Rat {
        if rhs.is_zero() {
            return self.clone();
        }
        if self.is_zero() {
            return if sub { -rhs } else { rhs.clone() };
        }
        if self.den.is_one() && rhs.den.is_one() {
            let num = if sub {
                &self.num - &rhs.num
            } else {
                &self.num + &rhs.num
            };
            return Rat {
                num,
                den: BigInt::one(),
            };
        }
        let g = self.den.gcd(&rhs.den);
        if g.is_one() {
            let lhs = &self.num * &rhs.den;
            let rhs_term = &rhs.num * &self.den;
            let num = if sub { lhs - rhs_term } else { lhs + rhs_term };
            if num.is_zero() {
                return Rat::zero();
            }
            return Rat {
                num,
                den: &self.den * &rhs.den,
            };
        }
        let lhs_scale = &rhs.den / &g;
        let rhs_scale = &self.den / &g;
        let lhs = &self.num * &lhs_scale;
        let rhs_term = &rhs.num * &rhs_scale;
        let num = if sub { lhs - rhs_term } else { lhs + rhs_term };
        if num.is_zero() {
            return Rat::zero();
        }
        let g2 = num.gcd(&g);
        if g2.is_one() {
            Rat {
                num,
                den: &self.den * &lhs_scale,
            }
        } else {
            Rat {
                num: num / &g2,
                den: (&self.den / &g2) * &lhs_scale,
            }
        }
    }

    pub fn to_scalar_lit(&self) -> ScalarLit {
        ScalarLit::Q {
            num: self.num.clone(),
            den: self.den.clone(),
        }
    }
}

impl Neg for Rat {
    type Output = Rat;
    fn neg(self) -> Rat {
        Rat {
            num: -self.num,
            den: self.den,
        }
    }
}

impl Neg for &Rat {
    type Output = Rat;
    fn neg(self) -> Rat {
        Rat {
            num: -&self.num,
            den: self.den.clone(),
        }
    }
}

impl Add for &Rat {
    type Output = Rat;
    fn add(self, rhs: &Rat) -> Rat {
        self.add_sub_impl(rhs, false)
    }
}

impl Add for Rat {
    type Output = Rat;
    fn add(self, rhs: Rat) -> Rat {
        &self + &rhs
    }
}

impl Sub for &Rat {
    type Output = Rat;
    fn sub(self, rhs: &Rat) -> Rat {
        self.add_sub_impl(rhs, true)
    }
}

impl Sub for Rat {
    type Output = Rat;
    fn sub(self, rhs: Rat) -> Rat {
        &self - &rhs
    }
}

impl Mul for &Rat {
    type Output = Rat;
    fn mul(self, rhs: &Rat) -> Rat {
        if self.is_zero() || rhs.is_zero() {
            return Rat::zero();
        }
        if self.is_one() {
            return rhs.clone();
        }
        if rhs.is_one() {
            return self.clone();
        }
        if self.den.is_one() && rhs.den.is_one() {
            return Rat {
                num: &self.num * &rhs.num,
                den: BigInt::one(),
            };
        }
        let g1 = self.num.gcd(&rhs.den);
        let g2 = rhs.num.gcd(&self.den);
        let n1 = (!g1.is_one()).then(|| &self.num / &g1);
        let d2 = (!g1.is_one()).then(|| &rhs.den / &g1);
        let n2 = (!g2.is_one()).then(|| &rhs.num / &g2);
        let d1 = (!g2.is_one()).then(|| &self.den / &g2);
        Rat {
            num: n1.as_ref().unwrap_or(&self.num) * n2.as_ref().unwrap_or(&rhs.num),
            den: d1.as_ref().unwrap_or(&self.den) * d2.as_ref().unwrap_or(&rhs.den),
        }
    }
}

impl Mul for Rat {
    type Output = Rat;
    fn mul(self, rhs: Rat) -> Rat {
        &self * &rhs
    }
}

impl Div for &Rat {
    type Output = Option<Rat>;
    fn div(self, rhs: &Rat) -> Option<Rat> {
        rhs.inv().map(|inv| self * &inv)
    }
}

impl RingCoeff for Rat {
    fn coeff_is_zero(&self) -> bool {
        Rat::is_zero(self)
    }

    fn is_char_zero(&self) -> bool {
        true
    }

    fn coeff_sign_nonzero(&self) -> Option<i8> {
        if self.num().is_positive() {
            Some(1)
        } else if self.num().is_negative() {
            Some(-1)
        } else {
            None
        }
    }

    fn coeff_is_one(&self) -> bool {
        Rat::is_one(self)
    }

    fn add_ref(&self, other: &Self) -> Self {
        self + other
    }

    fn sub_ref(&self, other: &Self) -> Self {
        self - other
    }

    fn mul_ref(&self, other: &Self) -> Self {
        self * other
    }

    fn neg_ref(&self) -> Self {
        -self
    }

    fn zero_like(&self) -> Self {
        Rat::zero()
    }

    fn one_like(&self) -> Self {
        Rat::one()
    }

    fn coeff_max_bits(&self) -> u64 {
        self.num.bits().max(self.den.bits())
    }

    fn to_scalar_lit(&self) -> ScalarLit {
        Rat::to_scalar_lit(self)
    }

    fn cast_scalar_lit(&self, lit: &ScalarLit) -> Result<Self, AlgebraError> {
        match lit {
            ScalarLit::Z(n) => Ok(Rat::from_int(n.clone())),
            ScalarLit::Q { num, den } => {
                Rat::new(num.clone(), den.clone()).ok_or_else(|| AlgebraError::OutOfScope {
                    detail: "zero denominator in rational literal".to_owned(),
                })
            }
            ScalarLit::Fp { .. } => Err(AlgebraError::DomainMismatch {
                expected: "Q".to_owned(),
                actual: format!("{lit:?}"),
            }),
        }
    }

    fn from_scalar_lit_in_domain(
        lit: &ScalarLit,
        domain: &crate::ir::term::CoeffDomain,
    ) -> Result<Self, AlgebraError> {
        match domain {
            crate::ir::term::CoeffDomain::Q => Rat::zero().cast_scalar_lit(lit),
            other => Err(AlgebraError::DomainMismatch {
                expected: "Q".to_owned(),
                actual: format!("{other:?}"),
            }),
        }
    }
}

impl fmt::Display for Rat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.den.is_one() {
            write!(f, "{}", self.num)
        } else {
            write!(f, "{}/{}", self.num, self.den)
        }
    }
}

/// 素数体 `F_p` の元（不変条件: `p` は素数、`0 <= value < p`）。
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FpElem {
    value: BigUint,
    modulus: BigUint,
}

impl FpElem {
    /// 素数 `modulus` を限界検査・中断検査付きで検証して `F_p` の元を作る。
    pub fn try_new(value: BigInt, modulus: BigUint) -> Result<Self, AlgebraError> {
        if !is_prime_checked(&modulus, "fp_elem")? {
            return Err(AlgebraError::InvalidPrimeModulus { modulus });
        }
        Ok(Self::from_checked_prime(value, modulus))
    }

    pub fn try_zero(modulus: BigUint) -> Result<Self, AlgebraError> {
        Self::try_new(BigInt::zero(), modulus)
    }

    pub fn try_one(modulus: BigUint) -> Result<Self, AlgebraError> {
        Self::try_new(BigInt::one(), modulus)
    }

    /// 素数 `modulus` を検証して `F_p` の元を作る。非素数・上限超過・中断時は `None`。
    pub fn new(value: BigInt, modulus: BigUint) -> Option<Self> {
        Self::try_new(value, modulus).ok()
    }

    /// 素数性検証済みの法から元を作る（内部用）。
    pub(crate) fn from_checked_prime(value: BigInt, modulus: BigUint) -> Self {
        debug_assert!(is_prime(&modulus));
        let m_signed = BigInt::from(modulus.clone());
        let reduced = value.mod_floor(&m_signed);
        let (_, mag) = reduced.into_parts();
        Self {
            value: mag,
            modulus,
        }
    }

    /// 既に素数検証済みの `self.modulus` 上の元を生成する（再素数判定を行わない）。
    pub fn with_same_modulus(&self, value: BigInt) -> Self {
        Self::from_checked_prime(value, self.modulus.clone())
    }

    pub fn zero(modulus: BigUint) -> Option<Self> {
        Self::new(BigInt::zero(), modulus)
    }

    pub fn one(modulus: BigUint) -> Option<Self> {
        Self::new(BigInt::one(), modulus)
    }

    pub fn value(&self) -> &BigUint {
        &self.value
    }

    pub fn modulus(&self) -> &BigUint {
        &self.modulus
    }

    pub fn is_zero(&self) -> bool {
        self.value.is_zero()
    }

    pub fn is_one(&self) -> bool {
        self.value.is_one()
    }

    pub fn add_checked(&self, other: &Self) -> Option<Self> {
        if self.modulus != other.modulus {
            return None;
        }
        let sum = (&self.value + &other.value) % &self.modulus;
        Some(Self {
            value: sum,
            modulus: self.modulus.clone(),
        })
    }

    pub fn sub_checked(&self, other: &Self) -> Option<Self> {
        if self.modulus != other.modulus {
            return None;
        }
        let diff = if self.value >= other.value {
            &self.value - &other.value
        } else {
            &self.modulus - (&other.value - &self.value)
        };
        Some(Self {
            value: diff,
            modulus: self.modulus.clone(),
        })
    }

    pub fn mul_checked(&self, other: &Self) -> Option<Self> {
        if self.modulus != other.modulus {
            return None;
        }
        let prod = (&self.value * &other.value) % &self.modulus;
        Some(Self {
            value: prod,
            modulus: self.modulus.clone(),
        })
    }

    pub fn neg_elem(&self) -> Self {
        if self.value.is_zero() {
            self.clone()
        } else {
            Self {
                value: &self.modulus - &self.value,
                modulus: self.modulus.clone(),
            }
        }
    }

    /// 拡張ユークリッド互除法による逆元。零元なら `None`。
    pub fn inv(&self) -> Option<Self> {
        if self.value.is_zero() {
            return None;
        }
        let a = BigInt::from(self.value.clone());
        let p = BigInt::from(self.modulus.clone());
        let egcd = a.extended_gcd(&p);
        if !egcd.gcd.is_one() {
            return None;
        }
        Some(Self::from_checked_prime(egcd.x, self.modulus.clone()))
    }
}

impl RingCoeff for FpElem {
    fn coeff_is_zero(&self) -> bool {
        FpElem::is_zero(self)
    }

    fn coeff_is_one(&self) -> bool {
        FpElem::is_one(self)
    }

    fn add_ref(&self, other: &Self) -> Self {
        self.add_checked(other)
            .expect("FpElem operands in a polynomial ring share the same prime modulus")
    }

    fn sub_ref(&self, other: &Self) -> Self {
        self.sub_checked(other)
            .expect("FpElem operands in a polynomial ring share the same prime modulus")
    }

    fn mul_ref(&self, other: &Self) -> Self {
        self.mul_checked(other)
            .expect("FpElem operands in a polynomial ring share the same prime modulus")
    }

    fn neg_ref(&self) -> Self {
        self.neg_elem()
    }

    fn zero_like(&self) -> Self {
        Self {
            value: BigUint::zero(),
            modulus: self.modulus.clone(),
        }
    }

    fn one_like(&self) -> Self {
        Self {
            value: BigUint::one(),
            modulus: self.modulus.clone(),
        }
    }

    fn same_ring(&self, other: &Self) -> bool {
        self.modulus == other.modulus
    }

    fn coeff_max_bits(&self) -> u64 {
        self.value.bits().max(self.modulus.bits())
    }

    fn to_scalar_lit(&self) -> ScalarLit {
        ScalarLit::Fp {
            value: self.value.clone(),
            modulus: self.modulus.clone(),
        }
    }

    fn cast_scalar_lit(&self, lit: &ScalarLit) -> Result<Self, AlgebraError> {
        match lit {
            ScalarLit::Z(n) => Ok(self.with_same_modulus(n.clone())),
            ScalarLit::Fp { value, modulus } if modulus == &self.modulus => {
                Ok(self.with_same_modulus(BigInt::from(value.clone())))
            }
            other => Err(AlgebraError::DomainMismatch {
                expected: format!("Fp({})", self.modulus),
                actual: format!("{other:?}"),
            }),
        }
    }

    fn from_scalar_lit_in_domain(
        lit: &ScalarLit,
        domain: &crate::ir::term::CoeffDomain,
    ) -> Result<Self, AlgebraError> {
        match domain {
            crate::ir::term::CoeffDomain::Fp(p) => {
                let zero = Self::try_new(BigInt::zero(), p.clone())?;
                zero.cast_scalar_lit(lit)
            }
            other => Err(AlgebraError::DomainMismatch {
                expected: "Fp(p)".to_owned(),
                actual: format!("{other:?}"),
            }),
        }
    }
}

impl fmt::Display for FpElem {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.value)
    }
}
