//! 単項式 `Monomial`・多変数多項式 `Poly<C>`（偏微分・多項式代入・次数打ち切り含む）。

use crate::algebra::MonomialOrder;
use crate::algebra::scalar::{Rat, RingCoeff};
use crate::limits::ShigureLimitsExt;
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

pub use crate::algebra::poly_expr::{AlgebraError, ExprBindings, VarOrder};

/// 固定変数数上の単項式（指数ベクトル）。
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Monomial {
    exps: Vec<u32>,
    total_deg: u64,
}

impl Monomial {
    pub fn one(num_vars: usize) -> Self {
        Self {
            exps: vec![0; num_vars],
            total_deg: 0,
        }
    }

    pub fn var(num_vars: usize, idx: usize) -> Self {
        let mut exps = vec![0; num_vars];
        exps[idx] = 1;
        Self { exps, total_deg: 1 }
    }

    pub fn from_exps(exps: Vec<u32>) -> Self {
        let total_deg = exps.iter().map(|&e| u64::from(e)).sum();
        Self { exps, total_deg }
    }

    pub fn exps(&self) -> &[u32] {
        &self.exps
    }

    pub fn num_vars(&self) -> usize {
        self.exps.len()
    }

    #[inline]
    pub fn total_degree(&self) -> u64 {
        self.total_deg
    }

    #[inline]
    pub fn is_one(&self) -> bool {
        self.total_deg == 0
    }

    /// 指数 > 0 の変数インデックス集合（G-141 F11–F12 の支持）。
    pub fn support(&self) -> BTreeSet<usize> {
        self.exps
            .iter()
            .enumerate()
            .filter_map(|(i, &e)| (e > 0).then_some(i))
            .collect()
    }

    pub fn checked_mul(&self, other: &Self) -> Option<Self> {
        assert_eq!(self.exps.len(), other.exps.len(), "monomial arity mismatch");
        let mut exps = Vec::with_capacity(self.exps.len());
        for (&a, &b) in self.exps.iter().zip(&other.exps) {
            exps.push(a.checked_add(b)?);
        }
        let total_deg = self.total_deg.checked_add(other.total_deg)?;
        Some(Self { exps, total_deg })
    }

    pub fn mul(&self, other: &Self) -> Self {
        self.checked_mul(other)
            .expect("monomial exponent addition overflowed u32")
    }

    #[inline]
    pub fn divides(&self, target: &Self) -> bool {
        assert_eq!(
            self.exps.len(),
            target.exps.len(),
            "monomial arity mismatch"
        );
        self.total_deg <= target.total_deg
            && self.exps.iter().zip(&target.exps).all(|(&a, &b)| a <= b)
    }

    pub fn div_exact(&self, divisor: &Self) -> Option<Self> {
        if !divisor.divides(self) {
            return None;
        }
        let exps = self
            .exps
            .iter()
            .zip(&divisor.exps)
            .map(|(&a, &b)| a - b)
            .collect();
        Some(Self {
            exps,
            total_deg: self.total_deg - divisor.total_deg,
        })
    }

    pub fn lcm(&self, other: &Self) -> Self {
        assert_eq!(self.exps.len(), other.exps.len(), "monomial arity mismatch");
        let mut total_deg = 0u64;
        let exps = self
            .exps
            .iter()
            .zip(&other.exps)
            .map(|(&a, &b)| {
                let m = a.max(b);
                total_deg += u64::from(m);
                m
            })
            .collect();
        Self { exps, total_deg }
    }

    /// Buchberger 第 1 基準（互いに素判定: `gcd(m1, m2) == 1`）。
    pub fn gcd_is_one(&self, other: &Self) -> bool {
        assert_eq!(self.exps.len(), other.exps.len(), "monomial arity mismatch");
        self.exps
            .iter()
            .zip(&other.exps)
            .all(|(&a, &b)| a == 0 || b == 0)
    }

    pub fn cmp_order(&self, other: &Self, order: MonomialOrder) -> Ordering {
        assert_eq!(self.exps.len(), other.exps.len(), "monomial arity mismatch");
        match order {
            MonomialOrder::Lex => self.exps.cmp(&other.exps),
            MonomialOrder::Grevlex => {
                let d1 = self.total_degree();
                let d2 = other.total_degree();
                match d1.cmp(&d2) {
                    Ordering::Equal => {
                        for (&a, &b) in self.exps.iter().rev().zip(other.exps.iter().rev()) {
                            if a != b {
                                // Grevlex: 末尾の指数が小さい方が大きい単項式。
                                return b.cmp(&a);
                            }
                        }
                        Ordering::Equal
                    }
                    ord => ord,
                }
            }
        }
    }

    pub fn display(&self, vars: &VarOrder) -> String {
        let mut parts = Vec::new();
        for (i, &e) in self.exps.iter().enumerate() {
            if e == 1 {
                parts.push(vars.vars()[i].clone());
            } else if e > 1 {
                parts.push(format!("{}^{e}", vars.vars()[i]));
            }
        }
        if parts.is_empty() {
            "1".to_owned()
        } else {
            parts.join("*")
        }
    }
}

impl Ord for Monomial {
    fn cmp(&self, other: &Self) -> Ordering {
        self.exps.cmp(&other.exps)
    }
}

impl PartialOrd for Monomial {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// 疎表現の多変数多項式（非零係数のみを保持する正規表現）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Poly<C: RingCoeff> {
    num_vars: usize,
    zero_coeff: C,
    terms: BTreeMap<Monomial, C>,
}

impl<C: RingCoeff> Poly<C> {
    pub fn zero(num_vars: usize, zero_coeff: C) -> Self {
        Self {
            num_vars,
            zero_coeff: zero_coeff.zero_like(),
            terms: BTreeMap::new(),
        }
    }

    pub fn constant(num_vars: usize, coeff: C) -> Self {
        let zero_coeff = coeff.zero_like();
        let mut terms = BTreeMap::new();
        if !coeff.coeff_is_zero() {
            terms.insert(Monomial::one(num_vars), coeff);
        }
        Self {
            num_vars,
            zero_coeff,
            terms,
        }
    }

    pub fn one(num_vars: usize, zero_coeff: C) -> Self {
        let one = zero_coeff.one_like();
        Self::constant(num_vars, one)
    }

    pub fn var(num_vars: usize, idx: usize, zero_coeff: C) -> Self {
        let zero_coeff = zero_coeff.zero_like();
        let one = zero_coeff.one_like();
        let mut terms = BTreeMap::new();
        if !one.coeff_is_zero() {
            terms.insert(Monomial::var(num_vars, idx), one);
        }
        Self {
            num_vars,
            zero_coeff,
            terms,
        }
    }

    pub fn num_vars(&self) -> usize {
        self.num_vars
    }

    pub fn zero_coeff(&self) -> &C {
        &self.zero_coeff
    }

    pub fn terms(&self) -> &BTreeMap<Monomial, C> {
        &self.terms
    }

    pub fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    pub fn is_constant(&self) -> bool {
        self.terms.is_empty()
            || (self.terms.len() == 1 && self.terms.keys().next().is_some_and(Monomial::is_one))
    }

    pub fn constant_value(&self) -> C {
        self.terms
            .get(&Monomial::one(self.num_vars))
            .cloned()
            .unwrap_or_else(|| self.zero_coeff.clone())
    }

    pub fn total_degree(&self) -> u64 {
        self.terms
            .keys()
            .map(Monomial::total_degree)
            .max()
            .unwrap_or(0)
    }

    pub fn is_affine(&self) -> bool {
        self.total_degree() <= 1
    }

    /// アフィン多項式を `(row, rhs)`（`row · x = rhs`）へ検証付きで変換する（次数 2 以上・変数数不整合・変数範囲外は `None`）。
    pub fn try_affine_row(&self, num_vars: usize) -> Option<(Vec<C>, C)> {
        if self.num_vars != num_vars {
            return None;
        }
        let mut row = vec![self.zero_coeff.clone(); num_vars];
        let mut constant = self.zero_coeff.clone();
        for (mono, coeff) in &self.terms {
            if mono.is_one() {
                constant = coeff.clone();
            } else if mono.total_degree() == 1 {
                let (idx, _) = mono.exps().iter().enumerate().find(|(_, e)| **e == 1)?;
                if idx >= num_vars {
                    return None;
                }
                row[idx] = coeff.clone();
            } else {
                return None;
            }
        }
        Some((row, constant.neg_ref()))
    }

    fn check_arity(&self, actual: usize) -> Result<(), AlgebraError> {
        if actual != self.num_vars {
            return Err(AlgebraError::ArityMismatch {
                expected: self.num_vars,
                actual,
            });
        }
        Ok(())
    }

    fn check_ring(&self, coeff: &C) -> Result<(), AlgebraError> {
        if !self.zero_coeff.same_ring(coeff) {
            return Err(AlgebraError::DomainMismatch {
                expected: format!("{:?}", self.zero_coeff),
                actual: format!("{coeff:?}"),
            });
        }
        Ok(())
    }

    /// 変数数・係数環（`FpElem` の法を含む）を検査した上で単項式項を加算する。
    pub fn try_add_term(&mut self, mono: Monomial, coeff: C) -> Result<(), AlgebraError> {
        use std::collections::btree_map::Entry;
        self.check_arity(mono.num_vars())?;
        self.check_ring(&coeff)?;
        if coeff.coeff_is_zero() {
            return Ok(());
        }
        match self.terms.entry(mono) {
            Entry::Vacant(v) => {
                v.insert(coeff);
            }
            Entry::Occupied(mut o) => {
                let next = o.get().add_ref(&coeff);
                if next.coeff_is_zero() {
                    o.remove();
                } else {
                    o.insert(next);
                }
            }
        }
        Ok(())
    }

    pub fn add_term(&mut self, mono: Monomial, coeff: C) {
        self.try_add_term(mono, coeff)
            .expect("polynomial arity or coefficient ring mismatch");
    }

    pub fn remove_term(&mut self, mono: &Monomial) -> Option<C> {
        assert_eq!(mono.num_vars(), self.num_vars, "polynomial arity mismatch");
        self.terms.remove(mono)
    }

    /// 変数数・係数環・単項式指数のオーバーフロー・項数/係数ビット長上限を検査しながら
    /// `self -= other * (scalar * mono)` を in-place 実行する（失敗時は `self` を破壊しない）。
    pub fn checked_sub_mul_term_assign_bounded(
        &mut self,
        other: &Self,
        mono: &Monomial,
        scalar: &C,
        limits: &crate::limits::ShigureLimits,
        context: &str,
    ) -> Result<(), AlgebraError> {
        self.check_arity(other.num_vars)?;
        self.check_arity(mono.num_vars())?;
        self.check_ring(&other.zero_coeff)?;
        self.check_ring(scalar)?;
        if scalar.coeff_is_zero() || other.is_zero() {
            return Ok(());
        }
        limits.check_poly_terms(self.terms.len(), context)?;
        let mut updates: Vec<(Monomial, Option<C>)> = Vec::with_capacity(other.terms.len());
        let mut predicted_terms = self.terms.len();
        for (m, c) in &other.terms {
            let prod = c.mul_ref(scalar).neg_ref();
            if !prod.coeff_is_zero() {
                let shifted = m
                    .checked_mul(mono)
                    .ok_or_else(|| AlgebraError::OutOfScope {
                        detail: "monomial exponent addition overflowed u32".to_owned(),
                    })?;
                if let Some(existing) = self.terms.get(&shifted) {
                    let combined = existing.add_ref(&prod);
                    if combined.coeff_is_zero() {
                        predicted_terms = predicted_terms.saturating_sub(1);
                        updates.push((shifted, None));
                    } else {
                        limits.check_coeff(&combined, context)?;
                        updates.push((shifted, Some(combined)));
                    }
                } else {
                    limits.check_coeff(&prod, context)?;
                    predicted_terms += 1;
                    limits.check_poly_terms(predicted_terms, context)?;
                    updates.push((shifted, Some(prod)));
                }
            }
        }
        for (shifted, next) in updates {
            match next {
                None => {
                    self.terms.remove(&shifted);
                }
                Some(val) => {
                    self.terms.insert(shifted, val);
                }
            }
        }
        Ok(())
    }

    /// 変数数・係数環・単項式指数のオーバーフローを検査しながら
    /// `self -= other * (scalar * mono)` を in-place 実行する（失敗時は `self` を破壊しない）。
    pub fn checked_sub_mul_term_assign(
        &mut self,
        other: &Self,
        mono: &Monomial,
        scalar: &C,
    ) -> Result<(), AlgebraError> {
        self.check_arity(other.num_vars)?;
        self.check_arity(mono.num_vars())?;
        self.check_ring(&other.zero_coeff)?;
        self.check_ring(scalar)?;
        if scalar.coeff_is_zero() || other.is_zero() {
            return Ok(());
        }
        let mut updates = Vec::with_capacity(other.terms.len());
        for (m, c) in &other.terms {
            let prod = c.mul_ref(scalar).neg_ref();
            if !prod.coeff_is_zero() {
                let shifted = m
                    .checked_mul(mono)
                    .ok_or_else(|| AlgebraError::OutOfScope {
                        detail: "monomial exponent addition overflowed u32".to_owned(),
                    })?;
                updates.push((shifted, prod));
            }
        }
        for (shifted, prod) in updates {
            self.add_term(shifted, prod);
        }
        Ok(())
    }

    /// `self -= other * (scalar * mono)` を多項式全体の複製なしに in-place 実行する。
    pub fn sub_mul_term_assign(&mut self, other: &Self, mono: &Monomial, scalar: &C) {
        self.checked_sub_mul_term_assign(other, mono, scalar)
            .expect("polynomial arity, ring, or exponent overflow in sub_mul_term_assign");
    }

    pub fn add(&self, other: &Self) -> Self {
        assert_eq!(self.num_vars, other.num_vars, "polynomial arity mismatch");
        assert!(
            self.zero_coeff.same_ring(&other.zero_coeff),
            "polynomial coefficient ring mismatch"
        );
        let mut out = self.clone();
        for (m, c) in &other.terms {
            out.add_term(m.clone(), c.clone());
        }
        out
    }

    fn combine_bounded(
        &self,
        other: &Self,
        negate_other: bool,
        limits: &crate::limits::ShigureLimits,
        context: &str,
    ) -> Result<Self, AlgebraError> {
        self.check_arity(other.num_vars)?;
        self.check_ring(&other.zero_coeff)?;
        limits.check_poly(self, context)?;
        let mut out = self.clone();
        for (m, c) in &other.terms {
            let term_c = if negate_other { c.neg_ref() } else { c.clone() };
            limits.check_coeff(&term_c, context)?;
            out.add_term(m.clone(), term_c);
            if let Some(updated) = out.terms.get(m) {
                limits.check_coeff(updated, context)?;
            }
            limits.check_poly_terms(out.terms.len(), context)?;
        }
        Ok(out)
    }

    /// 係数ビット長および多項式項数上限を検査しながら加算する。
    pub fn checked_add_bounded(
        &self,
        other: &Self,
        limits: &crate::limits::ShigureLimits,
        context: &str,
    ) -> Result<Self, AlgebraError> {
        self.combine_bounded(other, false, limits, context)
    }

    /// 係数ビット長および多項式項数上限を検査しながら減算する。
    pub fn checked_sub_bounded(
        &self,
        other: &Self,
        limits: &crate::limits::ShigureLimits,
        context: &str,
    ) -> Result<Self, AlgebraError> {
        self.combine_bounded(other, true, limits, context)
    }

    pub fn neg(&self) -> Self {
        let terms = self
            .terms
            .iter()
            .map(|(m, c)| (m.clone(), c.neg_ref()))
            .collect();
        Self {
            num_vars: self.num_vars,
            zero_coeff: self.zero_coeff.clone(),
            terms,
        }
    }

    pub fn sub(&self, other: &Self) -> Self {
        assert_eq!(self.num_vars, other.num_vars, "polynomial arity mismatch");
        assert!(
            self.zero_coeff.same_ring(&other.zero_coeff),
            "polynomial coefficient ring mismatch"
        );
        let mut out = self.clone();
        for (m, c) in &other.terms {
            out.add_term(m.clone(), c.neg_ref());
        }
        out
    }

    pub fn scale(&self, scalar: &C) -> Self {
        assert!(
            self.zero_coeff.same_ring(scalar),
            "polynomial scalar ring mismatch"
        );
        if scalar.coeff_is_zero() || self.is_zero() {
            return Self::zero(self.num_vars, self.zero_coeff.clone());
        }
        let mut out = Self::zero(self.num_vars, self.zero_coeff.clone());
        for (m, c) in &self.terms {
            let prod = c.mul_ref(scalar);
            if !prod.coeff_is_zero() {
                out.terms.insert(m.clone(), prod);
            }
        }
        out
    }

    /// 変数数・係数環・単項式指数のオーバーフローを検査しながら単項式項を掛ける。
    pub fn checked_mul_term(&self, mono: &Monomial, scalar: &C) -> Result<Self, AlgebraError> {
        self.check_arity(mono.num_vars())?;
        self.check_ring(scalar)?;
        if scalar.coeff_is_zero() || self.is_zero() {
            return Ok(Self::zero(self.num_vars, self.zero_coeff.clone()));
        }
        let mut out = Self::zero(self.num_vars, self.zero_coeff.clone());
        for (m, c) in &self.terms {
            let prod = c.mul_ref(scalar);
            if !prod.coeff_is_zero() {
                let shifted = m
                    .checked_mul(mono)
                    .ok_or_else(|| AlgebraError::OutOfScope {
                        detail: "monomial exponent addition overflowed u32".to_owned(),
                    })?;
                out.add_term(shifted, prod);
            }
        }
        Ok(out)
    }

    pub fn mul_term(&self, mono: &Monomial, scalar: &C) -> Self {
        self.checked_mul_term(mono, scalar)
            .expect("polynomial arity, ring, or exponent overflow in mul_term")
    }

    /// 変数数・係数環・単項式指数のオーバーフローおよび項数・係数ビット長上限を検査しながら乗算する。
    pub fn checked_mul_bounded(
        &self,
        other: &Self,
        limits: &crate::limits::ShigureLimits,
        context: &str,
    ) -> Result<Self, AlgebraError> {
        self.check_arity(other.num_vars)?;
        self.check_ring(&other.zero_coeff)?;
        if self.is_zero() || other.is_zero() {
            return Ok(Self::zero(self.num_vars, self.zero_coeff.clone()));
        }
        let mut out = Self::zero(self.num_vars, self.zero_coeff.clone());
        let mut mul_steps = 0usize;
        let max_mul_steps = limits.max_poly_terms.saturating_mul(16).max(256);
        let is_char_zero = self.zero_coeff.is_char_zero();
        // 先頭・末尾の単項式を交互に掛けることで、項数が max_poly_terms を超過する積を早期検出する。
        let mut outer = self.terms.iter();
        let mut take_front = true;
        while let Some((m1, c1)) = if take_front {
            outer.next()
        } else {
            outer.next_back()
        } {
            take_front = !take_front;
            let b1 = c1.coeff_max_bits();
            for (m2, c2) in &other.terms {
                if mul_steps & 31 == 0 {
                    crate::control::check_cancelled(context)?;
                }
                if mul_steps >= max_mul_steps {
                    return Err(AlgebraError::ResourceLimitExceeded {
                        limit_name: "max_poly_terms".to_owned(),
                        limit: limits.max_poly_terms as u64,
                        observed: mul_steps as u64,
                        detail: format!(
                            "{context}: polynomial multiplication steps {mul_steps} exceed budget ({max_mul_steps} derived from max_poly_terms={})",
                            limits.max_poly_terms
                        ),
                    });
                }
                mul_steps += 1;
                if is_char_zero {
                    let b2 = c2.coeff_max_bits();
                    let est_bits = b1.saturating_add(b2);
                    if est_bits > limits.max_bigint_bits.saturating_mul(2) {
                        return Err(AlgebraError::ResourceLimitExceeded {
                            limit_name: "max_bigint_bits".to_owned(),
                            limit: limits.max_bigint_bits,
                            observed: est_bits,
                            detail: format!(
                                "{context}: estimated product bit length {est_bits} exceeds limit ({})",
                                limits.max_bigint_bits
                            ),
                        });
                    }
                }
                let mono = m1.checked_mul(m2).ok_or_else(|| AlgebraError::OutOfScope {
                    detail: "monomial exponent addition overflowed u32".to_owned(),
                })?;
                let prod = c1.mul_ref(c2);
                limits.check_coeff(&prod, context)?;
                if prod.coeff_is_zero() {
                    continue;
                }
                match out.terms.entry(mono) {
                    std::collections::btree_map::Entry::Vacant(v) => {
                        v.insert(prod);
                        limits.check_poly_terms(out.terms.len(), context)?;
                    }
                    std::collections::btree_map::Entry::Occupied(mut o) => {
                        let sum = o.get().add_ref(&prod);
                        if sum.coeff_is_zero() {
                            o.remove();
                        } else {
                            limits.check_coeff(&sum, context)?;
                            *o.get_mut() = sum;
                        }
                    }
                }
            }
        }
        Ok(out)
    }

    /// 変数数・係数環・単項式指数のオーバーフローを検査しながら乗算する。
    pub fn checked_mul(&self, other: &Self) -> Result<Self, AlgebraError> {
        self.check_arity(other.num_vars)?;
        self.check_ring(&other.zero_coeff)?;
        if self.is_zero() || other.is_zero() {
            return Ok(Self::zero(self.num_vars, self.zero_coeff.clone()));
        }
        let mut out = Self::zero(self.num_vars, self.zero_coeff.clone());
        let mut mul_steps = 0usize;
        for (m1, c1) in &self.terms {
            for (m2, c2) in &other.terms {
                if mul_steps & 31 == 0 {
                    crate::control::check_cancelled("poly_checked_mul")?;
                }
                mul_steps += 1;
                let mono = m1.checked_mul(m2).ok_or_else(|| AlgebraError::OutOfScope {
                    detail: "monomial exponent addition overflowed u32".to_owned(),
                })?;
                out.add_term(mono, c1.mul_ref(c2));
            }
        }
        Ok(out)
    }

    pub fn mul(&self, other: &Self) -> Self {
        self.checked_mul(other)
            .expect("polynomial arity, ring, or exponent overflow in mul")
    }

    /// 単項式指数のオーバーフロー・係数ビット長・多項式項数上限を検査しながら冪乗する。
    pub fn checked_pow_bounded(
        &self,
        exp: u32,
        limits: &crate::limits::ShigureLimits,
        context: &str,
    ) -> Result<Self, AlgebraError> {
        self.checked_pow_bounded_u64(u64::from(exp), limits, context)
    }

    /// `u64` 指数に対する上限付き冪乗（標数 0 の 2 項式および同符号多項式では項数下界 `exp + 1` を事前検査）。
    pub fn checked_pow_bounded_u64(
        &self,
        mut exp: u64,
        limits: &crate::limits::ShigureLimits,
        context: &str,
    ) -> Result<Self, AlgebraError> {
        if exp == 0 {
            return Ok(Self::one(self.num_vars, self.zero_coeff.clone()));
        }
        if self.is_zero() {
            return Ok(Self::zero(self.num_vars, self.zero_coeff.clone()));
        }
        limits.check_poly(self, context)?;
        if self.zero_coeff.is_char_zero() && self.terms.len() >= 2 {
            // 標数 0 では (a*m1 + b*m2)^n の項数は二項定理より厳密に n + 1。
            // また全係数が同符号の多項式 f では最小〜最大単項式鎖が相殺されないため項数は n + 1 以上。
            let exact_or_lower_bound = self.terms.len() == 2 || {
                let mut signs = self.terms.values().map(RingCoeff::coeff_sign_nonzero);
                matches!(signs.next(), Some(Some(s0)) if signs.all(|s| s == Some(s0)))
            };
            if exact_or_lower_bound {
                let min_terms = exp.saturating_add(1);
                if min_terms > limits.max_poly_terms as u64 {
                    return Err(AlgebraError::ResourceLimitExceeded {
                        limit_name: "max_poly_terms".to_owned(),
                        limit: limits.max_poly_terms as u64,
                        observed: min_terms,
                        detail: format!(
                            "{context}: polynomial power term count {min_terms} exceeds limit ({})",
                            limits.max_poly_terms
                        ),
                    });
                }
            }
        }
        let mut result = Self::one(self.num_vars, self.zero_coeff.clone());
        let mut base = self.clone();
        while exp > 0 {
            if exp % 2 == 1 {
                result = result.checked_mul_bounded(&base, limits, context)?;
            }
            exp /= 2;
            if exp > 0 {
                base = base.checked_mul_bounded(&base, limits, context)?;
            }
        }
        Ok(result)
    }

    /// 単項式指数のオーバーフローを検査しながら冪乗する。
    pub fn checked_pow(&self, mut exp: u32) -> Result<Self, AlgebraError> {
        if exp == 0 {
            return Ok(Self::one(self.num_vars, self.zero_coeff.clone()));
        }
        if self.is_zero() {
            return Ok(Self::zero(self.num_vars, self.zero_coeff.clone()));
        }
        let mut result = Self::one(self.num_vars, self.zero_coeff.clone());
        let mut base = self.clone();
        while exp > 0 {
            if exp % 2 == 1 {
                result = result.checked_mul(&base)?;
            }
            exp /= 2;
            if exp > 0 {
                base = base.checked_mul(&base)?;
            }
        }
        Ok(result)
    }

    pub fn pow(&self, exp: u32) -> Self {
        self.checked_pow(exp)
            .expect("monomial exponent overflow in pow")
    }

    /// 形式偏微分 `∂self / ∂x_{var_idx}`（標数 p でも正確に `e * 1` を計算）。
    pub fn partial_derivative(&self, var_idx: usize) -> Result<Self, AlgebraError> {
        if var_idx >= self.num_vars {
            return Err(AlgebraError::ArityMismatch {
                expected: self.num_vars,
                actual: var_idx + 1,
            });
        }
        let mut out = Self::zero(self.num_vars, self.zero_coeff.clone());
        for (mono, coeff) in &self.terms {
            let exp = mono.exps()[var_idx];
            if exp == 0 {
                continue;
            }
            let factor = self.zero_coeff.u32_like(exp);
            let next_coeff = coeff.mul_ref(&factor);
            if next_coeff.coeff_is_zero() {
                continue;
            }
            let mut next_exps = mono.exps().to_vec();
            next_exps[var_idx] = exp - 1;
            out.add_term(Monomial::from_exps(next_exps), next_coeff);
        }
        Ok(out)
    }

    /// 各変数 `x_i` へ多項式 `replacements[i]` を同時代入する（出力変数数は `replacements` の変数数）。
    pub fn substitute(&self, replacements: &[Self]) -> Result<Self, AlgebraError> {
        self.check_arity(replacements.len())?;
        let out_vars = replacements.first().map_or(self.num_vars, |p| p.num_vars());
        for p in replacements {
            if p.num_vars() != out_vars {
                return Err(AlgebraError::ArityMismatch {
                    expected: out_vars,
                    actual: p.num_vars(),
                });
            }
            self.check_ring(&p.zero_coeff)?;
        }
        let limits = crate::limits::active_limits();
        limits.check_poly(self, "poly_substitute")?;
        let mut acc = Self::zero(out_vars, self.zero_coeff.clone());
        for (mono, coeff) in &self.terms {
            limits.check_coeff(coeff, "poly_substitute")?;
            let mut term = Self::constant(out_vars, coeff.clone());
            for (idx, &e) in mono.exps().iter().enumerate() {
                if e > 0 {
                    let powered =
                        replacements[idx].checked_pow_bounded(e, &limits, "poly_substitute")?;
                    term = term.checked_mul_bounded(&powered, &limits, "poly_substitute")?;
                }
            }
            acc = acc.checked_add_bounded(&term, &limits, "poly_substitute")?;
        }
        Ok(acc)
    }

    /// 全次数が `max_deg` 以下の項だけを残した打ち切り多項式（`mod m^{max_deg + 1}`）を返す。
    pub fn truncate_degree(&self, max_deg: u64) -> Self {
        let mut out = Self::zero(self.num_vars, self.zero_coeff.clone());
        for (mono, coeff) in &self.terms {
            if mono.total_degree() <= max_deg {
                out.terms.insert(mono.clone(), coeff.clone());
            }
        }
        out
    }

    pub fn leading_term(&self, order: MonomialOrder) -> Option<(&Monomial, &C)> {
        match order {
            // BTreeMap は Monomial::Ord (= Lex) 順でソートされているため最大元は常に末尾。
            MonomialOrder::Lex => self.terms.last_key_value(),
            MonomialOrder::Grevlex => {
                let mut iter = self.terms.iter();
                let (mut best_m, mut best_c) = iter.next()?;
                for (m, c) in iter {
                    let ord = match m.total_deg.cmp(&best_m.total_deg) {
                        Ordering::Equal => {
                            let mut tie = Ordering::Equal;
                            for (&a, &b) in m.exps.iter().rev().zip(best_m.exps.iter().rev()) {
                                if a != b {
                                    tie = b.cmp(&a);
                                    break;
                                }
                            }
                            tie
                        }
                        ord => ord,
                    };
                    if ord == Ordering::Greater {
                        best_m = m;
                        best_c = c;
                    }
                }
                Some((best_m, best_c))
            }
        }
    }

    /// 変数へのスカラー代入による評価（上限・協調中断検査付き）。
    pub fn eval_at(&self, values: &[C]) -> Result<C, AlgebraError> {
        self.check_arity(values.len())?;
        let limits = crate::control::active_limits_rc();
        for v in values {
            self.check_ring(v)?;
            limits.check_coeff(v, "poly_eval_at")?;
        }
        let mut acc = self.zero_coeff.clone();
        for (mono, coeff) in &self.terms {
            crate::control::check_cancelled("poly_eval_at")?;
            let mut term_val = coeff.clone();
            limits.check_coeff(&term_val, "poly_eval_at")?;
            for (idx, &e) in mono.exps().iter().enumerate() {
                if e > 0 {
                    let p = pow_coeff_checked(
                        &values[idx],
                        e,
                        self.zero_coeff.one_like(),
                        &limits,
                        "poly_eval_at",
                    )?;
                    term_val = term_val.mul_ref(&p);
                    limits.check_coeff(&term_val, "poly_eval_at")?;
                }
            }
            acc = acc.add_ref(&term_val);
            limits.check_coeff(&acc, "poly_eval_at")?;
        }
        Ok(acc)
    }

    /// 一部の変数へスカラー値を固定代入し、同じ環上の多項式として縮約する（上限・協調中断検査付き）。
    pub fn try_partial_eval(&self, fixed: &BTreeMap<usize, C>) -> Result<Self, AlgebraError> {
        let limits = crate::limits::active_limits();
        for (&idx, val) in fixed {
            if idx >= self.num_vars {
                return Err(AlgebraError::OutOfScope {
                    detail: format!(
                        "partial_eval variable index {idx} out of bounds (num_vars = {})",
                        self.num_vars
                    ),
                });
            }
            self.check_ring(val)?;
            limits.check_coeff(val, "poly_partial_eval")?;
        }
        let mut out = Self::zero(self.num_vars, self.zero_coeff.clone());
        for (mono, coeff) in &self.terms {
            crate::control::check_cancelled("poly_partial_eval")?;
            let mut new_exps = mono.exps().to_vec();
            let mut new_coeff = coeff.clone();
            for (&idx, val) in fixed {
                if new_exps[idx] > 0 {
                    let e = new_exps[idx];
                    new_exps[idx] = 0;
                    let p = pow_coeff_checked(
                        val,
                        e,
                        self.zero_coeff.one_like(),
                        &limits,
                        "poly_partial_eval",
                    )?;
                    new_coeff = new_coeff.mul_ref(&p);
                    limits.check_coeff(&new_coeff, "poly_partial_eval")?;
                }
            }
            out.add_term(Monomial::from_exps(new_exps), new_coeff);
            limits.check_poly_terms(out.terms.len(), "poly_partial_eval")?;
        }
        limits.check_poly(&out, "poly_partial_eval")?;
        Ok(out)
    }

    /// 変数空間の埋め込み（先頭に `prepend` 個の補助変数を追加する等）。
    pub fn lift_vars(&self, prepend: usize) -> Self {
        let mut terms = BTreeMap::new();
        for (mono, coeff) in &self.terms {
            let mut exps = vec![0; prepend];
            exps.extend_from_slice(mono.exps());
            terms.insert(Monomial::from_exps(exps), coeff.clone());
        }
        Self {
            num_vars: self.num_vars + prepend,
            zero_coeff: self.zero_coeff.clone(),
            terms,
        }
    }

    /// 先頭 `drop_prefix` 個の補助変数が一切現れない場合のみ元の環へ射影する。
    pub fn drop_prefix_vars(&self, drop_prefix: usize) -> Option<Self> {
        if drop_prefix > self.num_vars {
            return None;
        }
        let mut terms = BTreeMap::new();
        for (mono, coeff) in &self.terms {
            if mono.exps()[..drop_prefix].iter().any(|&e| e > 0) {
                return None;
            }
            terms.insert(
                Monomial::from_exps(mono.exps()[drop_prefix..].to_vec()),
                coeff.clone(),
            );
        }
        Some(Self {
            num_vars: self.num_vars - drop_prefix,
            zero_coeff: self.zero_coeff.clone(),
            terms,
        })
    }

    pub fn display(&self, vars: &VarOrder, order: MonomialOrder) -> String {
        if self.is_zero() {
            return "0".to_owned();
        }
        let mut items: Vec<(&Monomial, &C)> = self.terms.iter().collect();
        items.sort_by(|(m1, _), (m2, _)| m2.cmp_order(m1, order));
        let mut out = String::new();
        for (i, (mono, coeff)) in items.into_iter().enumerate() {
            let c_str = coeff.to_string();
            let neg = c_str.starts_with('-');
            let abs_str = c_str.strip_prefix('-').unwrap_or(&c_str);
            if i == 0 {
                if neg {
                    out.push('-');
                }
            } else if neg {
                out.push_str(" - ");
            } else {
                out.push_str(" + ");
            }
            if mono.is_one() {
                out.push_str(abs_str);
            } else if abs_str == "1" {
                out.push_str(&mono.display(vars));
            } else {
                out.push_str(abs_str);
                out.push('*');
                out.push_str(&mono.display(vars));
            }
        }
        out
    }
}

fn pow_coeff_checked<C: RingCoeff>(
    base: &C,
    mut exp: u32,
    one: C,
    limits: &crate::limits::ShigureLimits,
    context: &str,
) -> Result<C, AlgebraError> {
    limits.check_coeff(base, context)?;
    let mut acc = one;
    let mut b = base.clone();
    while exp > 0 {
        crate::control::check_cancelled(context)?;
        if exp % 2 == 1 {
            acc = acc.mul_ref(&b);
            limits.check_coeff(&acc, context)?;
        }
        exp /= 2;
        if exp > 0 {
            b = b.mul_ref(&b);
            limits.check_coeff(&b, context)?;
        }
    }
    Ok(acc)
}

impl Poly<Rat> {
    pub fn monic(&self, order: MonomialOrder) -> Self {
        let Some((_, lc)) = self.leading_term(order) else {
            return self.clone();
        };
        let inv = lc
            .inv()
            .expect("leading coefficient of nonzero polynomial is nonzero");
        self.scale(&inv)
    }
}

/// 展開済み `Poly<C>` 列を一括でアフィン行列・RHS（`mat * x = rhs`）へ検証付き変換する。
pub fn try_affine_rows<C: RingCoeff>(
    polys: &[Poly<C>],
    num_vars: usize,
) -> Option<(Vec<Vec<C>>, Vec<C>)> {
    let mut mat = Vec::with_capacity(polys.len());
    let mut rhs = Vec::with_capacity(polys.len());
    for poly in polys {
        let (row, r) = poly.try_affine_row(num_vars)?;
        mat.push(row);
        rhs.push(r);
    }
    Some((mat, rhs))
}

#[cfg(test)]
mod try_affine_row_tests {
    use super::*;
    use num_bigint::BigInt;

    #[test]
    fn try_affine_row_rejects_nonlinear_and_oob_and_extracts_exact_row_rhs() {
        let aff = Poly {
            num_vars: 2,
            zero_coeff: BigInt::from(0),
            terms: BTreeMap::from([
                (Monomial::var(2, 0), BigInt::from(2)),
                (Monomial::var(2, 1), BigInt::from(-3)),
                (Monomial::one(2), BigInt::from(5)),
            ]),
        };
        assert_eq!(
            aff.try_affine_row(2),
            Some((vec![BigInt::from(2), BigInt::from(-3)], BigInt::from(-5),))
        );
        // Out-of-bounds variable index -> None
        assert_eq!(aff.try_affine_row(1), None);

        // Degree >= 2 (x^2) -> None
        let sq = Poly {
            num_vars: 2,
            zero_coeff: BigInt::from(0),
            terms: BTreeMap::from([
                (Monomial::from_exps(vec![2, 0]), BigInt::from(1)),
                (Monomial::one(2), BigInt::from(-1)),
            ]),
        };
        assert_eq!(sq.try_affine_row(2), None);

        // Bilinear term (x_0 * x_1) -> None
        let bil = Poly {
            num_vars: 2,
            zero_coeff: BigInt::from(0),
            terms: BTreeMap::from([(Monomial::from_exps(vec![1, 1]), BigInt::from(1))]),
        };
        assert_eq!(bil.try_affine_row(2), None);

        // try_affine_rows fails closed on mixed slice
        assert!(try_affine_rows(&[aff, sq], 2).is_none());

        // Dimension mismatch (self.num_vars != num_vars) even on constant polynomial -> None
        let c3 = Poly {
            num_vars: 3,
            zero_coeff: BigInt::from(0),
            terms: BTreeMap::from([(Monomial::one(3), BigInt::from(7))]),
        };
        assert_eq!(c3.try_affine_row(1), None);
        assert_eq!(c3.try_affine_row(5), None);
        assert_eq!(
            c3.try_affine_row(3),
            Some((vec![BigInt::from(0); 3], BigInt::from(-7)))
        );
    }
}

impl Poly<num_bigint::BigInt> {
    /// $\mathbb{Z}[x]$ 多項式を自然に $\mathbb{Q}[x]$ へ埋め込む。
    pub fn to_rat_poly(&self) -> Poly<crate::algebra::scalar::Rat> {
        let mut out = Poly::zero(self.num_vars, crate::algebra::scalar::Rat::zero());
        for (m, c) in &self.terms {
            out.add_term(m.clone(), crate::algebra::scalar::Rat::from_int(c.clone()));
        }
        out
    }
}

#[derive(Clone, Eq, PartialEq)]
struct GrevlexMono(Monomial);

impl Ord for GrevlexMono {
    fn cmp(&self, other: &Self) -> Ordering {
        self.0.cmp_order(&other.0, MonomialOrder::Grevlex)
    }
}

impl PartialOrd for GrevlexMono {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

trait MonoKey: Ord {
    fn from_mono(m: Monomial) -> Self;
    fn as_mono(&self) -> &Monomial;
    fn into_mono(self) -> Monomial;
}

impl MonoKey for Monomial {
    fn from_mono(m: Monomial) -> Self {
        m
    }
    fn as_mono(&self) -> &Monomial {
        self
    }
    fn into_mono(self) -> Monomial {
        self
    }
}

impl MonoKey for GrevlexMono {
    fn from_mono(m: Monomial) -> Self {
        Self(m)
    }
    fn as_mono(&self) -> &Monomial {
        &self.0
    }
    fn into_mono(self) -> Monomial {
        self.0
    }
}

enum ReducibleTerms<C> {
    Lex(BTreeMap<Monomial, C>),
    Grevlex(BTreeMap<GrevlexMono, C>),
}

/// 簡約ループ中に $O(\log T)$ で最大項（Lex / Grevlex）を取り出せる一時作業用多項式表現。
pub(crate) struct ReduciblePoly<C: RingCoeff> {
    num_vars: usize,
    zero_coeff: C,
    terms: ReducibleTerms<C>,
}

fn sub_mul_map_bounded<K: MonoKey, C: RingCoeff>(
    map: &mut BTreeMap<K, C>,
    other: &Poly<C>,
    mono: &Monomial,
    scalar: &C,
    limits: &crate::limits::ShigureLimits,
    context: &str,
) -> Result<(), AlgebraError> {
    if scalar.coeff_is_zero() || other.is_zero() {
        return Ok(());
    }
    limits.check_poly_terms(map.len(), context)?;
    let mut updates: Vec<(K, Option<C>)> = Vec::with_capacity(other.terms().len());
    let mut predicted_terms = map.len();
    for (m, c) in other.terms() {
        let prod = c.mul_ref(scalar).neg_ref();
        if !prod.coeff_is_zero() {
            let shifted = m
                .checked_mul(mono)
                .ok_or_else(|| AlgebraError::OutOfScope {
                    detail: "monomial exponent addition overflowed u32".to_owned(),
                })?;
            let key = K::from_mono(shifted);
            if let Some(existing) = map.get(&key) {
                let combined = existing.add_ref(&prod);
                if combined.coeff_is_zero() {
                    predicted_terms = predicted_terms.saturating_sub(1);
                    updates.push((key, None));
                } else {
                    limits.check_coeff(&combined, context)?;
                    updates.push((key, Some(combined)));
                }
            } else {
                limits.check_coeff(&prod, context)?;
                predicted_terms += 1;
                limits.check_poly_terms(predicted_terms, context)?;
                updates.push((key, Some(prod)));
            }
        }
    }
    for (key, next) in updates {
        match next {
            None => {
                map.remove(&key);
            }
            Some(val) => {
                map.insert(key, val);
            }
        }
    }
    Ok(())
}

impl<C: RingCoeff> ReduciblePoly<C> {
    pub(crate) fn from_poly(p: &Poly<C>, order: MonomialOrder) -> Self {
        let terms = match order {
            MonomialOrder::Lex => ReducibleTerms::Lex(p.terms.clone()),
            MonomialOrder::Grevlex => ReducibleTerms::Grevlex(
                p.terms
                    .iter()
                    .map(|(m, c)| (GrevlexMono(m.clone()), c.clone()))
                    .collect(),
            ),
        };
        Self {
            num_vars: p.num_vars,
            zero_coeff: p.zero_coeff.clone(),
            terms,
        }
    }

    pub(crate) fn peek_leading_term(&self) -> Option<(&Monomial, &C)> {
        match &self.terms {
            ReducibleTerms::Lex(m) => m.last_key_value(),
            ReducibleTerms::Grevlex(m) => m.last_key_value().map(|(k, c)| (k.as_mono(), c)),
        }
    }

    pub(crate) fn pop_leading_term(&mut self) -> Option<(Monomial, C)> {
        match &mut self.terms {
            ReducibleTerms::Lex(m) => m.pop_last(),
            ReducibleTerms::Grevlex(m) => m.pop_last().map(|(k, c)| (k.into_mono(), c)),
        }
    }

    pub(crate) fn sub_mul_term_bounded(
        &mut self,
        other: &Poly<C>,
        mono: &Monomial,
        scalar: &C,
        limits: &crate::limits::ShigureLimits,
        context: &str,
    ) -> Result<(), AlgebraError> {
        if self.num_vars != other.num_vars {
            return Err(AlgebraError::ArityMismatch {
                expected: self.num_vars,
                actual: other.num_vars,
            });
        }
        if self.num_vars != mono.num_vars() {
            return Err(AlgebraError::ArityMismatch {
                expected: self.num_vars,
                actual: mono.num_vars(),
            });
        }
        if !self.zero_coeff.same_ring(&other.zero_coeff) {
            return Err(AlgebraError::DomainMismatch {
                expected: format!("{:?}", self.zero_coeff),
                actual: format!("{:?}", other.zero_coeff),
            });
        }
        if !self.zero_coeff.same_ring(scalar) {
            return Err(AlgebraError::DomainMismatch {
                expected: format!("{:?}", self.zero_coeff),
                actual: format!("{scalar:?}"),
            });
        }
        match &mut self.terms {
            ReducibleTerms::Lex(m) => sub_mul_map_bounded(m, other, mono, scalar, limits, context),
            ReducibleTerms::Grevlex(m) => {
                sub_mul_map_bounded(m, other, mono, scalar, limits, context)
            }
        }
    }
}
