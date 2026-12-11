//! 整数多項式環 `Z[x_1, ..., x_n]` 上の cofactor 追跡付き Strong Gröbner 基底（Kandri-Rody–Kapur / Möller 法）。

use crate::algebra::MonomialOrder;
use crate::algebra::poly::{AlgebraError, Monomial, Poly, ReduciblePoly, VarOrder};
use crate::ir::result::EmptyWitness;
use crate::limits::{ShigureLimits, ShigureLimitsExt};
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{Signed, Zero};
use std::cmp::Ordering;
use std::collections::BinaryHeap;

/// 元の生成元列 `F = [f_0, ..., f_{k-1}]` に対する整数多項式表現 `poly = sum_i cofactors[i] * f_i`。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TrackedPolyZ {
    pub poly: Poly<BigInt>,
    pub cofactors: Vec<Poly<BigInt>>,
}

/// `Z[x]` 上の Strong Gröbner 基底。
#[derive(Clone, Debug)]
pub struct StrongGroebnerBasisZ {
    vars: VarOrder,
    order: MonomialOrder,
    originals: Vec<Poly<BigInt>>,
    basis: Vec<TrackedPolyZ>,
    basis_lms: Vec<Monomial>,
}

/// `Z[x]` イデアル所属判定結果（整数係数補因子の独立再展開検算付き）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MembershipResultZ {
    pub is_member: bool,
    pub remainder: Poly<BigInt>,
    pub cofactors: Vec<Poly<BigInt>>,
    pub verified: bool,
}

#[derive(Clone, Copy, Eq, PartialEq)]
struct PairEntryZ {
    lcm_deg: u64,
    i: usize,
    j: usize,
}

impl Ord for PairEntryZ {
    fn cmp(&self, other: &Self) -> Ordering {
        other
            .lcm_deg
            .cmp(&self.lcm_deg)
            .then_with(|| other.i.cmp(&self.i))
            .then_with(|| other.j.cmp(&self.j))
    }
}

impl PartialOrd for PairEntryZ {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl StrongGroebnerBasisZ {
    pub fn compute_with_limits(
        generators: &[Poly<BigInt>],
        vars: VarOrder,
        order: MonomialOrder,
        limits: &ShigureLimits,
    ) -> Result<Self, AlgebraError> {
        let n = vars.len();
        for g in generators {
            if g.num_vars() != n {
                return Err(AlgebraError::ArityMismatch {
                    expected: n,
                    actual: g.num_vars(),
                });
            }
            limits.check_poly(g, "strong_gb_z_input")?;
        }
        let max_pairs = limits.max_buchberger_pairs;
        let k = generators.len();
        let zero_p = Poly::zero(n, BigInt::zero());
        let one_p = Poly::one(n, BigInt::zero());

        let mut basis: Vec<TrackedPolyZ> = Vec::new();
        let mut basis_lms: Vec<Monomial> = Vec::new();
        let mut queue: BinaryHeap<PairEntryZ> = BinaryHeap::new();

        let mut early_unit = false;
        for (idx, g) in generators.iter().enumerate() {
            if g.is_zero() {
                continue;
            }
            let mut cofs = vec![zero_p.clone(); k];
            cofs[idx] = one_p.clone();
            let norm = normalize_positive_lc_z(
                TrackedPolyZ {
                    poly: g.clone(),
                    cofactors: cofs,
                },
                order,
            );
            let red = d_reduce_tracked_z(&norm, &basis, &basis_lms, order, limits)?;
            if !red.poly.is_zero() {
                let norm_r = normalize_positive_lc_z(red, order);
                if push_basis_z(norm_r, &mut basis, &mut basis_lms, &mut queue, order) {
                    early_unit = true;
                    break;
                }
            }
        }

        let mut processed = 0usize;
        while let Some(PairEntryZ { i, j, .. }) = queue.pop() {
            if early_unit {
                break;
            }
            crate::control::check_cancelled("strong_gb_z")?;
            processed += 1;
            if processed > max_pairs {
                return Err(AlgebraError::ResourceLimitExceeded {
                    limit_name: "max_buchberger_pairs".to_owned(),
                    limit: max_pairs as u64,
                    observed: processed as u64,
                    detail: format!(
                        "Z Strong Groebner computation exceeded pair limit ({max_pairs})"
                    ),
                });
            }

            let Some((lm_i, lc_i)) = basis[i].poly.leading_term(order) else {
                continue;
            };
            let Some((lm_j, lc_j)) = basis[j].poly.leading_term(order) else {
                continue;
            };
            let lm_i = lm_i.clone();
            let lm_j = lm_j.clone();
            let lc_i = lc_i.clone();
            let lc_j = lc_j.clone();
            let lcm = lm_i.lcm(&lm_j);
            let m_i = lcm.div_exact(&lm_i).expect("lcm divisible");
            let m_j = lcm.div_exact(&lm_j).expect("lcm divisible");
            let both_unit_coprime =
                lm_i.gcd_is_one(&lm_j) && lc_i == BigInt::from(1) && lc_j == BigInt::from(1);
            let egcd = lc_i.extended_gcd(&lc_j);
            let d = egcd.gcd;
            let s_factor = egcd.x;
            let t_factor = egcd.y;
            let q_i = &lc_j / &d;
            let q_j = &lc_i / &d;

            // 1. G-多項式（両先頭係数が互いに非整除なときのみ lt 係数を gcd へ下げる）。
            if d < lc_i && d < lc_j {
                let g_poly = combine_tracked_z(
                    (&basis[i], &m_i, &s_factor),
                    (&basis[j], &m_j, &t_factor),
                    limits,
                    "strong_gb_z_gpoly",
                )?;
                let red_g = d_reduce_tracked_z(&g_poly, &basis, &basis_lms, order, limits)?;
                if !red_g.poly.is_zero() {
                    let norm_g = normalize_positive_lc_z(red_g, order);
                    if push_basis_z(norm_g, &mut basis, &mut basis_lms, &mut queue, order) {
                        break;
                    }
                }
            }

            // 2. S-多項式（(lcm == lm_i * lm_j かつ両方単元係数 1) のときのみ省略可能）。
            if !both_unit_coprime {
                let s_poly = combine_tracked_z(
                    (&basis[i], &m_i, &q_i),
                    (&basis[j], &m_j, &(-q_j)),
                    limits,
                    "strong_gb_z_spoly",
                )?;
                let red_s = d_reduce_tracked_z(&s_poly, &basis, &basis_lms, order, limits)?;
                if !red_s.poly.is_zero() {
                    let norm_s = normalize_positive_lc_z(red_s, order);
                    if push_basis_z(norm_s, &mut basis, &mut basis_lms, &mut queue, order) {
                        break;
                    }
                }
            }
        }

        // 各基底元の cofactor 恒等式を独立検算する。
        for tp in &basis {
            if !verify_cofactor_identity_z(&tp.poly, &tp.cofactors, generators, limits)? {
                return Err(AlgebraError::OutOfScope {
                    detail: "internal Z Strong Groebner basis element failed cofactor identity verification".to_owned(),
                });
            }
        }

        Ok(Self {
            vars,
            order,
            originals: generators.to_vec(),
            basis,
            basis_lms,
        })
    }

    pub fn basis_polys(&self) -> Vec<&Poly<BigInt>> {
        self.basis.iter().map(|b| &b.poly).collect()
    }

    pub fn vars(&self) -> &VarOrder {
        &self.vars
    }

    pub fn contains_one(&self) -> bool {
        self.basis.iter().any(|b| {
            b.poly
                .leading_term(self.order)
                .is_some_and(|(m, c)| m.is_one() && c.abs() == BigInt::from(1))
        })
    }

    pub fn membership_with_limits(
        &self,
        target: &Poly<BigInt>,
        limits: &ShigureLimits,
    ) -> Result<MembershipResultZ, AlgebraError> {
        let n = self.vars.len();
        if target.num_vars() != n {
            return Err(AlgebraError::ArityMismatch {
                expected: n,
                actual: target.num_vars(),
            });
        }
        limits.check_poly(target, "strong_gb_z_mem_target")?;
        let k = self.originals.len();
        let zero_p = Poly::zero(n, BigInt::zero());
        if target.is_zero() {
            return Ok(MembershipResultZ {
                is_member: true,
                remainder: zero_p.clone(),
                cofactors: vec![zero_p; k],
                verified: true,
            });
        }
        if k == 0 {
            return Ok(MembershipResultZ {
                is_member: false,
                remainder: target.clone(),
                cofactors: Vec::new(),
                verified: true,
            });
        }

        let (rem, q_row) = d_divide_z(target, &self.basis, &self.basis_lms, self.order, limits)?;
        let mut cofactors = vec![zero_p; k];
        for (q_a, g_a) in q_row.iter().zip(&self.basis) {
            if q_a.is_zero() {
                continue;
            }
            for (dst, a_aj) in cofactors.iter_mut().zip(&g_a.cofactors) {
                if !a_aj.is_zero() {
                    let prod = q_a.checked_mul_bounded(a_aj, limits, "strong_gb_z_cof")?;
                    *dst = dst.checked_add_bounded(&prod, limits, "strong_gb_z_cof")?;
                }
            }
        }
        let expected_part = target.sub(&rem);
        let verified =
            verify_cofactor_identity_z(&expected_part, &cofactors, &self.originals, limits)?;
        Ok(MembershipResultZ {
            is_member: rem.is_zero(),
            remainder: rem,
            cofactors,
            verified,
        })
    }

    pub fn empty_witness_with_limits(
        &self,
        limits: &ShigureLimits,
    ) -> Result<Option<EmptyWitness>, AlgebraError> {
        if !self.contains_one() {
            return Ok(None);
        }
        let one = Poly::one(self.vars.len(), BigInt::zero());
        let res = self.membership_with_limits(&one, limits)?;
        if !res.is_member {
            return Ok(None);
        }
        Ok(Some(EmptyWitness {
            generators: self
                .originals
                .iter()
                .map(|g| g.display(&self.vars, self.order))
                .collect(),
            cofactors: res
                .cofactors
                .iter()
                .map(|c| c.display(&self.vars, self.order))
                .collect(),
            verified: res.verified,
        }))
    }
}

fn push_basis_z(
    norm: TrackedPolyZ,
    basis: &mut Vec<TrackedPolyZ>,
    basis_lms: &mut Vec<Monomial>,
    queue: &mut BinaryHeap<PairEntryZ>,
    order: MonomialOrder,
) -> bool {
    let Some((new_lm, new_lc)) = norm.poly.leading_term(order) else {
        return false;
    };
    let new_lm = new_lm.clone();
    if new_lm.is_one() && *new_lc == BigInt::from(1) {
        basis.clear();
        basis_lms.clear();
        basis.push(norm);
        basis_lms.push(new_lm);
        return true;
    }
    let idx = basis.len();
    for (prev, prev_lm) in basis_lms.iter().enumerate() {
        queue.push(PairEntryZ {
            lcm_deg: prev_lm.lcm(&new_lm).total_degree(),
            i: prev,
            j: idx,
        });
    }
    basis.push(norm);
    basis_lms.push(new_lm);
    false
}

fn normalize_positive_lc_z(mut tp: TrackedPolyZ, order: MonomialOrder) -> TrackedPolyZ {
    let Some((_, lc)) = tp.poly.leading_term(order) else {
        return tp;
    };
    if lc.is_negative() {
        tp.poly = tp.poly.neg();
        for c in &mut tp.cofactors {
            *c = c.neg();
        }
    }
    tp
}

fn combine_tracked_z(
    (a, m_a, c_a): (&TrackedPolyZ, &Monomial, &BigInt),
    (b, m_b, c_b): (&TrackedPolyZ, &Monomial, &BigInt),
    limits: &ShigureLimits,
    context: &str,
) -> Result<TrackedPolyZ, AlgebraError> {
    let pa = a.poly.checked_mul_term(m_a, c_a)?;
    let pb = b.poly.checked_mul_term(m_b, c_b)?;
    let poly = pa.checked_add_bounded(&pb, limits, context)?;
    let mut cofactors = Vec::with_capacity(a.cofactors.len());
    for (ca, cb) in a.cofactors.iter().zip(&b.cofactors) {
        let ta = ca.checked_mul_term(m_a, c_a)?;
        let tb = cb.checked_mul_term(m_b, c_b)?;
        cofactors.push(ta.checked_add_bounded(&tb, limits, context)?);
    }
    Ok(TrackedPolyZ { poly, cofactors })
}

fn pick_d_divisor_z(
    lm_p: &Monomial,
    lc_p: &BigInt,
    basis_lms: &[Monomial],
    basis_lcs: &[Option<BigInt>],
) -> Option<(usize, Monomial, BigInt)> {
    let mut best_inexact: Option<(usize, Monomial, BigInt)> = None;
    for (idx, (lm_g, lc_opt)) in basis_lms.iter().zip(basis_lcs).enumerate() {
        let Some(q_mono) = lm_p.div_exact(lm_g) else {
            continue;
        };
        let Some(lc_g) = lc_opt else {
            continue;
        };
        let q = lc_p.div_floor(lc_g);
        if q.is_zero() {
            continue;
        }
        if (lc_p % lc_g).is_zero() {
            return Some((idx, q_mono, q));
        }
        if best_inexact.is_none() {
            best_inexact = Some((idx, q_mono, q));
        }
    }
    best_inexact
}

fn d_reduce_tracked_z(
    target: &TrackedPolyZ,
    basis: &[TrackedPolyZ],
    basis_lms: &[Monomial],
    order: MonomialOrder,
    limits: &ShigureLimits,
) -> Result<TrackedPolyZ, AlgebraError> {
    let mut work = normalize_positive_lc_z(target.clone(), order);
    let n = work.poly.num_vars();
    let basis_lcs: Vec<Option<BigInt>> = basis
        .iter()
        .map(|g| {
            let (_, lc_g) = g.poly.leading_term(order)?;
            let abs = lc_g.abs();
            (!abs.is_zero()).then_some(abs)
        })
        .collect();
    let mut p = ReduciblePoly::from_poly(&work.poly, order);
    let mut cofs = work.cofactors;
    let mut rem = Poly::zero(n, BigInt::zero());
    let mut steps = 0usize;

    while let Some((lm_p, lc_p)) = p.peek_leading_term() {
        steps += 1;
        if steps & 63 == 0 {
            crate::control::check_cancelled("strong_gb_z_reduce")?;
        }
        let lm_p = lm_p.clone();
        let lc_p = lc_p.clone();
        if let Some((idx, q_mono, q_coeff)) = pick_d_divisor_z(&lm_p, &lc_p, basis_lms, &basis_lcs)
        {
            limits.check_bigint_bits(&q_coeff, "strong_gb_z_reduce_q")?;
            p.sub_mul_term_bounded(
                &basis[idx].poly,
                &q_mono,
                &q_coeff,
                limits,
                "strong_gb_z_reduce",
            )?;
            for (dst, gc) in cofs.iter_mut().zip(&basis[idx].cofactors) {
                if !gc.is_zero() {
                    dst.checked_sub_mul_term_assign_bounded(
                        gc,
                        &q_mono,
                        &q_coeff,
                        limits,
                        "strong_gb_z_reduce_cof",
                    )?;
                }
            }
        } else {
            let (popped_m, popped_c) = p.pop_leading_term().expect("peeked leading term exists");
            limits.check_bigint_bits(&popped_c, "strong_gb_z_reduce_rem")?;
            rem.add_term(popped_m, popped_c);
            limits.check_poly_terms(rem.terms().len(), "strong_gb_z_reduce_rem")?;
        }
    }
    work.poly = rem;
    work.cofactors = cofs;
    Ok(normalize_positive_lc_z(work, order))
}

fn d_divide_z(
    target: &Poly<BigInt>,
    basis: &[TrackedPolyZ],
    basis_lms: &[Monomial],
    order: MonomialOrder,
    limits: &ShigureLimits,
) -> Result<(Poly<BigInt>, Vec<Poly<BigInt>>), AlgebraError> {
    let n = target.num_vars();
    let basis_lcs: Vec<Option<BigInt>> = basis
        .iter()
        .map(|g| {
            let (_, lc_g) = g.poly.leading_term(order)?;
            let abs = lc_g.abs();
            (!abs.is_zero()).then_some(abs)
        })
        .collect();
    let mut p = ReduciblePoly::from_poly(target, order);
    let mut rem = Poly::zero(n, BigInt::zero());
    let mut q_row = vec![Poly::zero(n, BigInt::zero()); basis.len()];
    let mut steps = 0usize;

    while let Some((lm_p, lc_p)) = p.peek_leading_term() {
        steps += 1;
        if steps & 63 == 0 {
            crate::control::check_cancelled("strong_gb_z_div")?;
        }
        let lm_p = lm_p.clone();
        let lc_p = lc_p.clone();
        if let Some((idx, q_mono, q_coeff)) = pick_d_divisor_z(&lm_p, &lc_p, basis_lms, &basis_lcs)
        {
            limits.check_bigint_bits(&q_coeff, "strong_gb_z_div_q")?;
            q_row[idx].try_add_term(q_mono.clone(), q_coeff.clone())?;
            if let Some(updated_q) = q_row[idx].terms().get(&q_mono) {
                limits.check_bigint_bits(updated_q, "strong_gb_z_div_q")?;
            }
            limits.check_poly_terms(q_row[idx].terms().len(), "strong_gb_z_div_q")?;
            p.sub_mul_term_bounded(
                &basis[idx].poly,
                &q_mono,
                &q_coeff,
                limits,
                "strong_gb_z_div",
            )?;
        } else {
            let (popped_m, popped_c) = p.pop_leading_term().expect("peeked leading term exists");
            limits.check_bigint_bits(&popped_c, "strong_gb_z_div_rem")?;
            rem.add_term(popped_m, popped_c);
            limits.check_poly_terms(rem.terms().len(), "strong_gb_z_div_rem")?;
        }
    }
    Ok((rem, q_row))
}

fn verify_cofactor_identity_z(
    expected: &Poly<BigInt>,
    cofactors: &[Poly<BigInt>],
    originals: &[Poly<BigInt>],
    limits: &ShigureLimits,
) -> Result<bool, AlgebraError> {
    if cofactors.len() != originals.len() {
        return Ok(false);
    }
    let mut recon = Poly::zero(expected.num_vars(), BigInt::zero());
    for (c, f) in cofactors.iter().zip(originals) {
        if !c.is_zero() && !f.is_zero() {
            let term = c.checked_mul_bounded(f, limits, "strong_gb_z_verify")?;
            recon = recon.checked_add_bounded(&term, limits, "strong_gb_z_verify")?;
        }
    }
    Ok(&recon == expected)
}
