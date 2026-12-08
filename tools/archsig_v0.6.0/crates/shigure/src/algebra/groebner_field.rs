//! 体係数 `F: FieldCoeff`（`Rat`・`FpElem`）ジェネリック簡約 Gröbner 基底・witness 付き所属判定・Rabinowitsch 消去。

use crate::algebra::MonomialOrder;
use crate::algebra::poly::{AlgebraError, Monomial, Poly, VarOrder};
use crate::algebra::syzygy::FieldCoeff;
use crate::ir::result::EmptyWitness;
use crate::limits::{ShigureLimits, ShigureLimitsExt};
use std::cmp::Ordering;
use std::collections::BinaryHeap;
use std::sync::OnceLock;

/// 元の生成元列 `F = [f_0, ..., f_{k-1}]` に対する表現 `poly = sum_i cofactors[i] * f_i` を保持する元。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TrackedPolyField<F: FieldCoeff> {
    pub poly: Poly<F>,
    pub cofactors: Vec<Poly<F>>,
}

/// 体 `K: FieldCoeff`（`Q` または `F_p`）上の簡約 Gröbner 基底（cofactor は要求時のみ遅延計算する）。
#[derive(Clone, Debug)]
pub struct GroebnerBasisField<F: FieldCoeff> {
    vars: VarOrder,
    order: MonomialOrder,
    zero_coeff: F,
    originals: Vec<Poly<F>>,
    basis_polys: Vec<Poly<F>>,
    basis_lms: Vec<Monomial>,
    build_limits: ShigureLimits,
    tracked: OnceLock<Vec<TrackedPolyField<F>>>,
}

/// 所属判定結果と独立再展開検算済み witness（`target = sum_i cofactors[i] * originals[i] + remainder`）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MembershipResultField<F: FieldCoeff> {
    pub is_member: bool,
    pub remainder: Poly<F>,
    pub cofactors: Vec<Poly<F>>,
    pub verified: bool,
}

/// 体 `K` 上での Rabinowitsch 可逆条件解析結果。
#[derive(Clone, Debug)]
pub struct RabinowitschResultField<F: FieldCoeff> {
    pub parameter_equations: Vec<Poly<F>>,
    pub is_empty_over_closure: bool,
    pub empty_witness: Option<EmptyWitness>,
    pub extended_vars: VarOrder,
    pub basis: GroebnerBasisField<F>,
}

#[derive(Clone, Copy, Eq, PartialEq)]
struct PairEntry {
    lcm_deg: u64,
    i: usize,
    j: usize,
    pair_idx: usize,
}

impl Ord for PairEntry {
    fn cmp(&self, other: &Self) -> Ordering {
        other
            .lcm_deg
            .cmp(&self.lcm_deg)
            .then_with(|| other.i.cmp(&self.i))
            .then_with(|| other.j.cmp(&self.j))
            .then_with(|| other.pair_idx.cmp(&self.pair_idx))
    }
}

impl PartialOrd for PairEntry {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

struct ActivePair {
    i: usize,
    j: usize,
    lcm: Monomial,
    active: bool,
}

struct PairQueue {
    all: Vec<ActivePair>,
    heap: BinaryHeap<PairEntry>,
}

impl PairQueue {
    fn new() -> Self {
        Self {
            all: Vec::new(),
            heap: BinaryHeap::new(),
        }
    }

    fn update_gm(&mut self, basis_lms: &[Monomial], t: usize) {
        let lm_t = &basis_lms[t];
        let mut cands: Vec<(usize, Monomial)> = Vec::with_capacity(t);
        for (i, lm_i) in basis_lms.iter().enumerate().take(t) {
            cands.push((i, lm_i.lcm(lm_t)));
        }
        let mut keep_pair = vec![true; t];
        for i in 0..t {
            let lcm_it = &cands[i].1;
            for (k, _) in cands.iter().enumerate().take(t) {
                if k == i {
                    continue;
                }
                let lcm_kt = &cands[k].1;
                if lcm_kt.divides(lcm_it) && (lcm_kt != lcm_it || k < i) {
                    keep_pair[i] = false;
                    break;
                }
            }
        }
        for active_pair in &mut self.all {
            if !active_pair.active {
                continue;
            }
            let lcm_ij = &active_pair.lcm;
            if lm_t.divides(lcm_ij)
                && &cands[active_pair.i].1 != lcm_ij
                && &cands[active_pair.j].1 != lcm_ij
            {
                active_pair.active = false;
            }
        }
        for i in 0..t {
            if !keep_pair[i] || basis_lms[i].gcd_is_one(lm_t) {
                continue;
            }
            let lcm = cands[i].1.clone();
            let lcm_deg = lcm.total_degree();
            let pair_idx = self.all.len();
            self.all.push(ActivePair {
                i,
                j: t,
                lcm,
                active: true,
            });
            self.heap.push(PairEntry {
                lcm_deg,
                i,
                j: t,
                pair_idx,
            });
        }
    }

    fn pop_next(&mut self) -> Option<(usize, usize)> {
        while let Some(entry) = self.heap.pop() {
            let pair = &mut self.all[entry.pair_idx];
            if pair.active {
                pair.active = false;
                return Some((entry.i, entry.j));
            }
        }
        None
    }
}

impl<F: FieldCoeff> GroebnerBasisField<F> {
    pub fn compute_with_limits(
        generators: &[Poly<F>],
        vars: VarOrder,
        order: MonomialOrder,
        zero_coeff: F,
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
            if !zero_coeff.same_ring(g.zero_coeff()) {
                return Err(AlgebraError::DomainMismatch {
                    expected: format!("{zero_coeff:?}"),
                    actual: format!("{:?}", g.zero_coeff()),
                });
            }
            limits.check_poly(g, "groebner_field_input")?;
        }
        let (basis_polys, basis_lms) =
            compute_untracked_basis_field(generators, &zero_coeff, order, limits)?;
        Ok(Self {
            vars,
            order,
            zero_coeff,
            originals: generators.to_vec(),
            basis_polys,
            basis_lms,
            build_limits: limits.clone(),
            tracked: OnceLock::new(),
        })
    }

    pub fn vars(&self) -> &VarOrder {
        &self.vars
    }

    pub fn order(&self) -> MonomialOrder {
        self.order
    }

    pub fn zero_coeff(&self) -> &F {
        &self.zero_coeff
    }

    pub fn basis_polys(&self) -> &[Poly<F>] {
        &self.basis_polys
    }

    pub fn contains_one(&self) -> bool {
        self.basis_lms.len() == 1 && self.basis_lms[0].is_one()
    }

    pub fn normal_form_with_limits(
        &self,
        poly: &Poly<F>,
        limits: &ShigureLimits,
    ) -> Result<Poly<F>, AlgebraError> {
        if poly.num_vars() != self.vars.len() {
            return Err(AlgebraError::ArityMismatch {
                expected: self.vars.len(),
                actual: poly.num_vars(),
            });
        }
        if !self.zero_coeff.same_ring(poly.zero_coeff()) {
            return Err(AlgebraError::DomainMismatch {
                expected: format!("{:?}", self.zero_coeff),
                actual: format!("{:?}", poly.zero_coeff()),
            });
        }
        limits.check_poly(poly, "groebner_field_nf")?;
        reduce_poly_only_field(
            poly,
            &self.basis_polys,
            &self.basis_lms,
            None,
            self.order,
            limits,
        )
    }

    fn tracked_basis(
        &self,
        limits: &ShigureLimits,
    ) -> Result<&[TrackedPolyField<F>], AlgebraError> {
        if let Some(cached) = self.tracked.get() {
            return Ok(cached.as_slice());
        }
        let mut merged = self.build_limits.clone();
        merged.max_buchberger_pairs = merged.max_buchberger_pairs.min(limits.max_buchberger_pairs);
        merged.max_poly_terms = merged.max_poly_terms.min(limits.max_poly_terms);
        merged.max_bigint_bits = merged.max_bigint_bits.min(limits.max_bigint_bits);
        let computed = compute_tracked_basis_field(
            &self.originals,
            self.vars.len(),
            &self.zero_coeff,
            self.order,
            &merged,
        )?;
        let _ = self.tracked.set(computed);
        Ok(self
            .tracked
            .get()
            .expect("initialized tracked basis")
            .as_slice())
    }

    pub fn membership_with_limits(
        &self,
        target: &Poly<F>,
        limits: &ShigureLimits,
    ) -> Result<MembershipResultField<F>, AlgebraError> {
        let n = self.vars.len();
        if target.num_vars() != n {
            return Err(AlgebraError::ArityMismatch {
                expected: n,
                actual: target.num_vars(),
            });
        }
        if !self.zero_coeff.same_ring(target.zero_coeff()) {
            return Err(AlgebraError::DomainMismatch {
                expected: format!("{:?}", self.zero_coeff),
                actual: format!("{:?}", target.zero_coeff()),
            });
        }
        limits.check_poly(target, "groebner_field_mem_target")?;
        let zero_p = Poly::zero(n, self.zero_coeff.clone());
        let k = self.originals.len();
        if target.is_zero() {
            return Ok(MembershipResultField {
                is_member: true,
                remainder: zero_p.clone(),
                cofactors: vec![zero_p; k],
                verified: true,
            });
        }
        if k == 0 {
            return Ok(MembershipResultField {
                is_member: false,
                remainder: target.clone(),
                cofactors: Vec::new(),
                verified: true,
            });
        }

        let quick_rem = reduce_poly_only_field(
            target,
            &self.basis_polys,
            &self.basis_lms,
            None,
            self.order,
            limits,
        )?;
        if !quick_rem.is_zero() {
            return Ok(MembershipResultField {
                is_member: false,
                remainder: quick_rem,
                cofactors: vec![zero_p; k],
                verified: true,
            });
        }

        let basis = self.tracked_basis(limits)?;
        let (remainder, b_row) =
            divide_poly_tracked_field(target, basis, &self.zero_coeff, self.order, limits)?;
        let mut cofactors = vec![zero_p.clone(); k];
        for (q_a, g_a) in b_row.iter().zip(basis) {
            if q_a.is_zero() {
                continue;
            }
            for (dst, a_aj) in cofactors.iter_mut().zip(&g_a.cofactors) {
                if !a_aj.is_zero() {
                    let prod = q_a.checked_mul_bounded(a_aj, limits, "groebner_field_cof")?;
                    *dst = dst.checked_add_bounded(&prod, limits, "groebner_field_cof")?;
                }
            }
        }

        let mut reconstructed = remainder.clone();
        for (c, f) in cofactors.iter().zip(&self.originals) {
            if !c.is_zero() && !f.is_zero() {
                let prod = c.checked_mul_bounded(f, limits, "groebner_field_verify")?;
                reconstructed =
                    reconstructed.checked_add_bounded(&prod, limits, "groebner_field_verify")?;
            }
        }
        let is_member = remainder.is_zero();
        let verified = &reconstructed == target;
        Ok(MembershipResultField {
            is_member,
            remainder,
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
        let one = Poly::one(self.vars.len(), self.zero_coeff.clone());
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

/// 体 `K: FieldCoeff` 上で Rabinowitsch 可逆条件 `V(equations) ∩ D(invertibles)` を解く。
pub fn rabinowitsch_solve_field_with_limits<F: FieldCoeff>(
    equations: &[Poly<F>],
    invertibles: &[Poly<F>],
    vars: &VarOrder,
    zero_coeff: F,
    limits: &ShigureLimits,
) -> Result<RabinowitschResultField<F>, AlgebraError> {
    let n = vars.len();
    for p in equations.iter().chain(invertibles) {
        if p.num_vars() != n {
            return Err(AlgebraError::ArityMismatch {
                expected: n,
                actual: p.num_vars(),
            });
        }
        if !zero_coeff.same_ring(p.zero_coeff()) {
            return Err(AlgebraError::DomainMismatch {
                expected: format!("{zero_coeff:?}"),
                actual: format!("{:?}", p.zero_coeff()),
            });
        }
        limits.check_poly(p, "rabinowitsch_field_input")?;
    }
    let m = invertibles.len();
    let aux_names: Vec<String> = (0..m).map(|i| fresh_aux_name(vars, i)).collect();
    let ext_vars = vars.prepend_vars(aux_names)?;
    let ext_n = ext_vars.len();

    let mut ext_gens: Vec<Poly<F>> = equations.iter().map(|p| p.lift_vars(m)).collect();
    let one = Poly::one(ext_n, zero_coeff.clone());
    for (i, g) in invertibles.iter().enumerate() {
        let u_i = Poly::var(ext_n, i, zero_coeff.clone());
        let g_ext = g.lift_vars(m);
        ext_gens.push(
            u_i.checked_mul_bounded(&g_ext, limits, "rabinowitsch_field_aux")?
                .sub(&one),
        );
    }

    let basis = GroebnerBasisField::compute_with_limits(
        &ext_gens,
        ext_vars.clone(),
        MonomialOrder::Lex,
        zero_coeff,
        limits,
    )?;
    let is_empty = basis.contains_one();
    let empty_witness = if is_empty {
        basis.empty_witness_with_limits(limits)?
    } else {
        None
    };

    let mut parameter_equations = Vec::new();
    if !is_empty {
        for p in basis.basis_polys() {
            if let Some(projected) = p.drop_prefix_vars(m)
                && !projected.is_zero()
            {
                parameter_equations.push(projected);
            }
        }
    }

    Ok(RabinowitschResultField {
        parameter_equations,
        is_empty_over_closure: is_empty,
        empty_witness,
        extended_vars: ext_vars,
        basis,
    })
}

fn fresh_aux_name(vars: &VarOrder, idx: usize) -> String {
    let mut candidate = format!("__u{idx}");
    while vars.index_of(&candidate).is_some() {
        candidate.push('_');
    }
    candidate
}

fn compute_untracked_basis_field<F: FieldCoeff>(
    originals: &[Poly<F>],
    zero_coeff: &F,
    order: MonomialOrder,
    limits: &ShigureLimits,
) -> Result<(Vec<Poly<F>>, Vec<Monomial>), AlgebraError> {
    let max_pairs = limits.max_buchberger_pairs;
    let mut basis: Vec<Poly<F>> = Vec::new();
    let mut basis_lms: Vec<Monomial> = Vec::new();
    let mut pairs = PairQueue::new();

    for f in originals {
        if f.is_zero() {
            continue;
        }
        let monic = make_monic_poly_field(f.clone(), order, limits)?;
        let Some((lm, _)) = monic.leading_term(order) else {
            continue;
        };
        let lm = lm.clone();
        if lm.is_one() {
            return Ok((vec![monic], vec![lm]));
        }
        let t = basis.len();
        basis.push(monic);
        basis_lms.push(lm);
        pairs.update_gm(&basis_lms, t);
    }

    let mut processed = 0usize;
    while let Some((i, j)) = pairs.pop_next() {
        crate::control::check_cancelled("groebner_field")?;
        processed += 1;
        if processed > max_pairs {
            return Err(AlgebraError::ResourceLimitExceeded {
                limit_name: "max_buchberger_pairs".to_owned(),
                limit: max_pairs as u64,
                observed: processed as u64,
                detail: format!("Groebner basis computation exceeded pair limit ({max_pairs})"),
            });
        }
        let s_poly = s_polynomial_only_field(
            &basis[i],
            &basis_lms[i],
            &basis[j],
            &basis_lms[j],
            order,
            limits,
        )?;
        let reduced = reduce_poly_only_field(&s_poly, &basis, &basis_lms, None, order, limits)?;
        if !reduced.is_zero() {
            let monic = make_monic_poly_field(reduced, order, limits)?;
            let Some((new_lm, _)) = monic.leading_term(order) else {
                continue;
            };
            let new_lm = new_lm.clone();
            if new_lm.is_one() {
                return Ok((vec![monic], vec![new_lm]));
            }
            let new_idx = basis.len();
            basis.push(monic);
            basis_lms.push(new_lm);
            pairs.update_gm(&basis_lms, new_idx);
        }
    }

    inter_reduce_untracked_field(basis, basis_lms, zero_coeff, order, limits)
}

fn inter_reduce_untracked_field<F: FieldCoeff>(
    basis: Vec<Poly<F>>,
    basis_lms: Vec<Monomial>,
    _zero_coeff: &F,
    order: MonomialOrder,
    limits: &ShigureLimits,
) -> Result<(Vec<Poly<F>>, Vec<Monomial>), AlgebraError> {
    let mut keep_flags = vec![true; basis.len()];
    for i in 0..basis.len() {
        for j in 0..basis.len() {
            if i == j || !keep_flags[j] {
                continue;
            }
            if basis_lms[j].divides(&basis_lms[i]) && (basis_lms[j] != basis_lms[i] || j < i) {
                keep_flags[i] = false;
                break;
            }
        }
    }
    let mut polys: Vec<Poly<F>> = Vec::new();
    let mut lms: Vec<Monomial> = Vec::new();
    for (p, keep) in basis.into_iter().zip(keep_flags) {
        if keep && let Some((lm, _)) = p.leading_term(order) {
            lms.push(lm.clone());
            polys.push(p);
        }
    }
    for i in 0..polys.len() {
        let target = polys[i].clone();
        let red = reduce_poly_only_field(&target, &polys, &lms, Some(i), order, limits)?;
        let monic = make_monic_poly_field(red, order, limits)?;
        if let Some((lm, _)) = monic.leading_term(order) {
            lms[i] = lm.clone();
        }
        polys[i] = monic;
    }
    let mut paired: Vec<(Poly<F>, Monomial)> = polys.into_iter().zip(lms).collect();
    paired.sort_by(|a, b| a.1.cmp_order(&b.1, order));
    let out_polys = paired.iter().map(|(p, _)| p.clone()).collect();
    let out_lms = paired.into_iter().map(|(_, m)| m).collect();
    Ok((out_polys, out_lms))
}

fn compute_tracked_basis_field<F: FieldCoeff>(
    originals: &[Poly<F>],
    n: usize,
    zero_coeff: &F,
    order: MonomialOrder,
    limits: &ShigureLimits,
) -> Result<Vec<TrackedPolyField<F>>, AlgebraError> {
    let max_pairs = limits.max_buchberger_pairs;
    let k = originals.len();
    let zero_p = Poly::zero(n, zero_coeff.clone());
    let one_p = Poly::one(n, zero_coeff.clone());

    let mut basis: Vec<TrackedPolyField<F>> = Vec::new();
    let mut basis_lms: Vec<Monomial> = Vec::new();
    let mut pairs = PairQueue::new();

    for (idx, f) in originals.iter().enumerate() {
        if f.is_zero() {
            continue;
        }
        let mut cofs = vec![zero_p.clone(); k];
        cofs[idx] = one_p.clone();
        let monic = make_monic_tracked_field(
            TrackedPolyField {
                poly: f.clone(),
                cofactors: cofs,
            },
            order,
            limits,
        )?;
        let Some((lm, _)) = monic.poly.leading_term(order) else {
            continue;
        };
        let lm = lm.clone();
        if lm.is_one() {
            return Ok(vec![monic]);
        }
        let t = basis.len();
        basis.push(monic);
        basis_lms.push(lm);
        pairs.update_gm(&basis_lms, t);
    }

    let mut processed = 0usize;
    while let Some((i, j)) = pairs.pop_next() {
        crate::control::check_cancelled("groebner_field_tracked")?;
        processed += 1;
        if processed > max_pairs {
            return Err(AlgebraError::ResourceLimitExceeded {
                limit_name: "max_buchberger_pairs".to_owned(),
                limit: max_pairs as u64,
                observed: processed as u64,
                detail: format!("tracked Groebner computation exceeded pair limit ({max_pairs})"),
            });
        }
        let sp = s_polynomial_tracked_field(
            &basis[i],
            &basis_lms[i],
            &basis[j],
            &basis_lms[j],
            order,
            limits,
        )?;
        let red = reduce_tracked_field(&sp, &basis, &basis_lms, zero_coeff, order, limits)?;
        if !red.poly.is_zero() {
            let monic = make_monic_tracked_field(red, order, limits)?;
            let Some((new_lm, _)) = monic.poly.leading_term(order) else {
                continue;
            };
            let new_lm = new_lm.clone();
            if new_lm.is_one() {
                return Ok(vec![monic]);
            }
            let new_idx = basis.len();
            basis.push(monic);
            basis_lms.push(new_lm);
            pairs.update_gm(&basis_lms, new_idx);
        }
    }
    Ok(basis)
}

fn make_monic_poly_field<F: FieldCoeff>(
    mut poly: Poly<F>,
    order: MonomialOrder,
    limits: &ShigureLimits,
) -> Result<Poly<F>, AlgebraError> {
    let Some((_, lc)) = poly.leading_term(order) else {
        return Ok(poly);
    };
    if lc.coeff_is_one() {
        return Ok(poly);
    }
    let inv = lc.coeff_inv().expect("nonzero field coeff has inverse");
    poly = poly.scale(&inv);
    limits.check_poly(&poly, "groebner_field_make_monic")?;
    Ok(poly)
}

fn make_monic_tracked_field<F: FieldCoeff>(
    mut tracked: TrackedPolyField<F>,
    order: MonomialOrder,
    limits: &ShigureLimits,
) -> Result<TrackedPolyField<F>, AlgebraError> {
    let Some((_, lc)) = tracked.poly.leading_term(order) else {
        return Ok(tracked);
    };
    if lc.coeff_is_one() {
        return Ok(tracked);
    }
    let inv = lc.coeff_inv().expect("nonzero field coeff has inverse");
    tracked.poly = tracked.poly.scale(&inv);
    limits.check_poly(&tracked.poly, "groebner_field_make_monic")?;
    for c in &mut tracked.cofactors {
        *c = c.scale(&inv);
        limits.check_poly(c, "groebner_field_make_monic_cof")?;
    }
    Ok(tracked)
}

fn s_polynomial_only_field<F: FieldCoeff>(
    a: &Poly<F>,
    lm_a: &Monomial,
    b: &Poly<F>,
    lm_b: &Monomial,
    order: MonomialOrder,
    limits: &ShigureLimits,
) -> Result<Poly<F>, AlgebraError> {
    let lcm = lm_a.lcm(lm_b);
    let m_a = lcm.div_exact(lm_a).expect("lcm divisible");
    let m_b = lcm.div_exact(lm_b).expect("lcm divisible");
    let (_, lc_a) = a.leading_term(order).expect("a nonzero");
    let (_, lc_b) = b.leading_term(order).expect("b nonzero");
    let inv_a = lc_a.coeff_inv().expect("lc_a nonzero");
    let inv_b = lc_b.coeff_inv().expect("lc_b nonzero");
    let mut out = a.checked_mul_term(&m_a, &inv_a)?;
    sub_mul_term_assign(&mut out, b, &m_b, &inv_b, limits, "groebner_field_s_poly")?;
    Ok(out)
}

fn s_polynomial_tracked_field<F: FieldCoeff>(
    a: &TrackedPolyField<F>,
    lm_a: &Monomial,
    b: &TrackedPolyField<F>,
    lm_b: &Monomial,
    order: MonomialOrder,
    limits: &ShigureLimits,
) -> Result<TrackedPolyField<F>, AlgebraError> {
    let lcm = lm_a.lcm(lm_b);
    let m_a = lcm.div_exact(lm_a).expect("lcm divisible");
    let m_b = lcm.div_exact(lm_b).expect("lcm divisible");
    let (_, lc_a) = a.poly.leading_term(order).expect("a nonzero");
    let (_, lc_b) = b.poly.leading_term(order).expect("b nonzero");
    let inv_a = lc_a.coeff_inv().expect("lc_a nonzero");
    let inv_b = lc_b.coeff_inv().expect("lc_b nonzero");
    let mut poly = a.poly.checked_mul_term(&m_a, &inv_a)?;
    sub_mul_term_assign(
        &mut poly,
        &b.poly,
        &m_b,
        &inv_b,
        limits,
        "groebner_field_s_poly",
    )?;
    let mut cofactors = Vec::with_capacity(a.cofactors.len());
    for (ca, cb) in a.cofactors.iter().zip(&b.cofactors) {
        let mut diff = ca.checked_mul_term(&m_a, &inv_a)?;
        sub_mul_term_assign(
            &mut diff,
            cb,
            &m_b,
            &inv_b,
            limits,
            "groebner_field_s_poly_cof",
        )?;
        cofactors.push(diff);
    }
    Ok(TrackedPolyField { poly, cofactors })
}

fn reduce_poly_only_field<F: FieldCoeff>(
    target: &Poly<F>,
    basis: &[Poly<F>],
    basis_lms: &[Monomial],
    skip_idx: Option<usize>,
    order: MonomialOrder,
    limits: &ShigureLimits,
) -> Result<Poly<F>, AlgebraError> {
    let n = target.num_vars();
    let mut p = target.clone();
    let mut rem = Poly::zero(n, target.zero_coeff().clone());
    let mut steps = 0usize;
    while let Some((lm_p, lc_p)) = p.leading_term(order) {
        steps += 1;
        if steps & 63 == 0 {
            crate::control::check_cancelled("groebner_field_reduce")?;
        }
        let lm_p = lm_p.clone();
        let lc_p = lc_p.clone();
        let mut divided = false;
        for (idx, (g, lm_g)) in basis.iter().zip(basis_lms).enumerate() {
            if skip_idx == Some(idx) {
                continue;
            }
            if let Some(q_mono) = lm_p.div_exact(lm_g) {
                let lc_g = g.leading_term(order).map(|(_, c)| c).expect("g nonzero");
                let inv_g = lc_g.coeff_inv().expect("lc_g nonzero");
                let q_coeff = lc_p.mul_ref(&inv_g);
                limits.check_coeff(&q_coeff, "groebner_field_reduce")?;
                sub_mul_term_assign(
                    &mut p,
                    g,
                    &q_mono,
                    &q_coeff,
                    limits,
                    "groebner_field_reduce",
                )?;
                divided = true;
                break;
            }
        }
        if !divided {
            p.remove_term(&lm_p);
            rem.add_term(lm_p, lc_p);
            limits.check_poly(&rem, "groebner_field_reduce_rem")?;
        }
    }
    Ok(rem)
}

fn divide_poly_tracked_field<F: FieldCoeff>(
    target: &Poly<F>,
    basis: &[TrackedPolyField<F>],
    zero_coeff: &F,
    order: MonomialOrder,
    limits: &ShigureLimits,
) -> Result<(Poly<F>, Vec<Poly<F>>), AlgebraError> {
    let n = target.num_vars();
    let mut p = target.clone();
    let mut rem = Poly::zero(n, zero_coeff.clone());
    let mut q_row = vec![Poly::zero(n, zero_coeff.clone()); basis.len()];
    let mut steps = 0usize;
    while let Some((lm_p, lc_p)) = p.leading_term(order) {
        steps += 1;
        if steps & 63 == 0 {
            crate::control::check_cancelled("groebner_field_div")?;
        }
        let lm_p = lm_p.clone();
        let lc_p = lc_p.clone();
        let mut divided = false;
        for (idx, g) in basis.iter().enumerate() {
            if let Some((lm_g, lc_g)) = g.poly.leading_term(order)
                && let Some(q_mono) = lm_p.div_exact(lm_g)
            {
                let inv_g = lc_g.coeff_inv().expect("lc_g nonzero");
                let q_coeff = lc_p.mul_ref(&inv_g);
                limits.check_coeff(&q_coeff, "groebner_field_div")?;
                q_row[idx].try_add_term(q_mono.clone(), q_coeff.clone())?;
                limits.check_poly(&q_row[idx], "groebner_field_div_q")?;
                sub_mul_term_assign(
                    &mut p,
                    &g.poly,
                    &q_mono,
                    &q_coeff,
                    limits,
                    "groebner_field_div",
                )?;
                divided = true;
                break;
            }
        }
        if !divided {
            p.remove_term(&lm_p);
            rem.add_term(lm_p, lc_p);
            limits.check_poly(&rem, "groebner_field_div_rem")?;
        }
    }
    Ok((rem, q_row))
}

fn reduce_tracked_field<F: FieldCoeff>(
    target: &TrackedPolyField<F>,
    basis: &[TrackedPolyField<F>],
    basis_lms: &[Monomial],
    zero_coeff: &F,
    order: MonomialOrder,
    limits: &ShigureLimits,
) -> Result<TrackedPolyField<F>, AlgebraError> {
    let n = target.poly.num_vars();
    let mut p = target.poly.clone();
    let mut cofs = target.cofactors.clone();
    let mut rem = Poly::zero(n, zero_coeff.clone());
    let mut steps = 0usize;
    while let Some((lm_p, lc_p)) = p.leading_term(order) {
        steps += 1;
        if steps & 63 == 0 {
            crate::control::check_cancelled("groebner_field_red_tr")?;
        }
        let lm_p = lm_p.clone();
        let lc_p = lc_p.clone();
        let mut divided = false;
        for (g, lm_g) in basis.iter().zip(basis_lms) {
            if let Some(q_mono) = lm_p.div_exact(lm_g) {
                let lc_g = g
                    .poly
                    .leading_term(order)
                    .map(|(_, c)| c)
                    .expect("g nonzero");
                let inv_g = lc_g.coeff_inv().expect("lc_g nonzero");
                let q_coeff = lc_p.mul_ref(&inv_g);
                limits.check_coeff(&q_coeff, "groebner_field_red_tr")?;
                sub_mul_term_assign(
                    &mut p,
                    &g.poly,
                    &q_mono,
                    &q_coeff,
                    limits,
                    "groebner_field_red_tr",
                )?;
                for (dst, gc) in cofs.iter_mut().zip(&g.cofactors) {
                    if !gc.is_zero() {
                        sub_mul_term_assign(
                            dst,
                            gc,
                            &q_mono,
                            &q_coeff,
                            limits,
                            "groebner_field_red_tr_cof",
                        )?;
                    }
                }
                divided = true;
                break;
            }
        }
        if !divided {
            p.remove_term(&lm_p);
            rem.add_term(lm_p, lc_p);
            limits.check_poly(&rem, "groebner_field_red_tr_rem")?;
        }
    }
    Ok(TrackedPolyField {
        poly: rem,
        cofactors: cofs,
    })
}

fn sub_mul_term_assign<F: FieldCoeff>(
    acc: &mut Poly<F>,
    rhs: &Poly<F>,
    mono: &Monomial,
    scalar: &F,
    limits: &ShigureLimits,
    context: &str,
) -> Result<(), AlgebraError> {
    let prod = rhs.checked_mul_term(mono, scalar)?;
    *acc = acc.checked_sub_bounded(&prod, limits, context)?;
    Ok(())
}
