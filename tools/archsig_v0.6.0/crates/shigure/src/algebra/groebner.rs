//! Q 上の Gröbner 基底、witness 付き ideal 所属判定、および Rabinowitsch 可逆条件（G-141 D5 / AC5(a)）。

use crate::algebra::MonomialOrder;
use crate::algebra::poly::{AlgebraError, Monomial, Poly, VarOrder};
use crate::algebra::scalar::Rat;
use crate::ir::result::EmptyWitness;
use crate::limits::{ShigureLimits, ShigureLimitsExt};
use std::cmp::Ordering;
use std::collections::BinaryHeap;
use std::sync::OnceLock;

/// Buchberger 反復の安全上限（超過時は誤判定せず `AlgebraError::ResourceLimitExceeded` を返す）。
pub use crate::limits::DEFAULT_MAX_BUCHBERGER_PAIRS;

/// 元の生成元列 `F = [f_0, ..., f_{k-1}]` に対する表現 `poly = sum_i cofactors[i] * f_i` を保持する元。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TrackedPoly {
    pub poly: Poly<Rat>,
    pub cofactors: Vec<Poly<Rat>>,
}

/// Q 上の簡約 Gröbner 基底（membership / witness 要求時のみ cofactor を遅延追跡する）。
#[derive(Clone, Debug)]
pub struct GroebnerBasis {
    vars: VarOrder,
    order: MonomialOrder,
    originals: Vec<Poly<Rat>>,
    basis_polys: Vec<Poly<Rat>>,
    basis_lms: Vec<Monomial>,
    tracked: OnceLock<Vec<TrackedPoly>>,
}

/// ideal 所属判定の結果と検算済み witness（`target = sum_i cofactors[i] * originals[i] + remainder`）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MembershipResult {
    pub is_member: bool,
    pub remainder: Poly<Rat>,
    pub cofactors: Vec<Poly<Rat>>,
    pub verified: bool,
}

/// Rabinowitsch 可逆条件 `V(equations) ∩ D(invertibles)` の解析結果。
#[derive(Clone, Debug)]
pub struct RabinowitschResult {
    /// 元の変数空間での消去済み残差（補助変数を含まない基底元）。
    pub parameter_equations: Vec<Poly<Rat>>,
    /// `1 in I` なら代数閉包上で空。
    pub is_empty_over_closure: bool,
    /// 空のときの検算済み witness `1 = sum h_i f_i`（拡大環上の生成元と係数）。
    pub empty_witness: Option<EmptyWitness>,
    /// 拡大環の変数順序。
    pub extended_vars: VarOrder,
    /// 拡大環の Gröbner 基底。
    pub basis: GroebnerBasis,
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

    /// Gebauer-Möller 更新則（基準 B・M・F + 互いに素判定）で新基底元 `t` の臨界対を追加する。
    fn update_gm(&mut self, basis_lms: &[Monomial], t: usize) {
        let lm_t = &basis_lms[t];
        let mut cands: Vec<(usize, Monomial)> = Vec::with_capacity(t);
        for (i, lm_i) in basis_lms.iter().enumerate().take(t) {
            cands.push((i, lm_i.lcm(lm_t)));
        }

        // 基準 M & F: 他の `(k, t)` の lcm が `(i, t)` の lcm を真に割り切るか、
        // 同値で `k < i` ならば `(i, t)` は冗長なので除外する。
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

        // 基準 B: 既存ペア `(i, j)` を `lm_t` が割り切り、かつ `(i, t)`・`(j, t)` の lcm と異なれば除去。
        for pair in &mut self.all {
            if !pair.active {
                continue;
            }
            if lm_t.divides(&pair.lcm)
                && cands[pair.i].1 != pair.lcm
                && cands[pair.j].1 != pair.lcm
            {
                pair.active = false;
            }
        }

        // 基準 M/F 通過後に第 1 基準（先頭単項式が互いに素）を除外し優先度キューへ積む。
        for (i, lcm) in cands {
            if !keep_pair[i] || basis_lms[i].gcd_is_one(lm_t) {
                continue;
            }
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
            if self.all[entry.pair_idx].active {
                self.all[entry.pair_idx].active = false;
                return Some((entry.i, entry.j));
            }
        }
        None
    }
}

impl GroebnerBasis {
    /// 与えられた生成元列から簡約 Gröbner 基底を構成する。
    pub fn compute(
        generators: &[Poly<Rat>],
        vars: VarOrder,
        order: MonomialOrder,
    ) -> Result<Self, AlgebraError> {
        let limits = crate::limits::active_limits();
        Self::compute_with_limits(generators, vars, order, &limits)
    }

    pub fn compute_with_limit(
        generators: &[Poly<Rat>],
        vars: VarOrder,
        order: MonomialOrder,
        max_pairs: usize,
    ) -> Result<Self, AlgebraError> {
        let mut limits = crate::limits::active_limits();
        limits.max_buchberger_pairs = max_pairs;
        Self::compute_with_limits(generators, vars, order, &limits)
    }

    pub fn compute_with_limits(
        generators: &[Poly<Rat>],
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
            limits.check_poly(g, "groebner_input")?;
        }
        let max_pairs = limits.max_buchberger_pairs;

        let mut basis_polys: Vec<Poly<Rat>> = Vec::new();
        let mut basis_lms: Vec<Monomial> = Vec::new();
        let mut pairs = PairQueue::new();
        for g in generators {
            if g.is_zero() {
                continue;
            }
            let monic = make_monic_poly(g.clone(), order, limits)?;
            let Some((lm, _)) = monic.leading_term(order) else {
                continue;
            };
            let lm = lm.clone();
            if lm.is_one() {
                return Ok(Self {
                    vars,
                    order,
                    originals: generators.to_vec(),
                    basis_polys: vec![monic],
                    basis_lms: vec![lm],
                    tracked: OnceLock::new(),
                });
            }
            let t = basis_polys.len();
            basis_polys.push(monic);
            basis_lms.push(lm);
            pairs.update_gm(&basis_lms, t);
        }

        let mut processed = 0usize;
        while let Some((i, j)) = pairs.pop_next() {
            crate::control::check_cancelled("groebner")?;
            processed += 1;
            if processed > max_pairs {
                return Err(AlgebraError::ResourceLimitExceeded {
                    limit_name: "max_buchberger_pairs".to_owned(),
                    limit: max_pairs as u64,
                    observed: processed as u64,
                    detail: format!("Groebner basis computation exceeded pair limit ({max_pairs})"),
                });
            }

            let s_poly = s_polynomial_poly(
                &basis_polys[i],
                &basis_lms[i],
                &basis_polys[j],
                &basis_lms[j],
                order,
                limits,
            )?;
            let reduced = reduce_poly_only(&s_poly, &basis_polys, &basis_lms, order, limits)?;
            if !reduced.is_zero() {
                let monic = make_monic_poly(reduced, order, limits)?;
                let Some((new_lm, _)) = monic.leading_term(order) else {
                    continue;
                };
                let new_lm = new_lm.clone();
                if new_lm.is_one() {
                    return Ok(Self {
                        vars,
                        order,
                        originals: generators.to_vec(),
                        basis_polys: vec![monic],
                        basis_lms: vec![new_lm],
                        tracked: OnceLock::new(),
                    });
                }
                let new_idx = basis_polys.len();
                basis_polys.push(monic);
                basis_lms.push(new_lm);
                pairs.update_gm(&basis_lms, new_idx);
            }
        }

        let (reduced_polys, reduced_lms) = inter_reduce_polys(basis_polys, basis_lms, order, limits)?;
        Ok(Self {
            vars,
            order,
            originals: generators.to_vec(),
            basis_polys: reduced_polys,
            basis_lms: reduced_lms,
            tracked: OnceLock::new(),
        })
    }

    pub fn vars(&self) -> &VarOrder {
        &self.vars
    }

    pub fn order(&self) -> MonomialOrder {
        self.order
    }

    pub fn originals(&self) -> &[Poly<Rat>] {
        &self.originals
    }

    pub fn basis_polys(&self) -> Vec<&Poly<Rat>> {
        self.basis_polys.iter().collect()
    }

    pub fn contains_one(&self) -> bool {
        self.basis_lms.iter().any(Monomial::is_one)
    }

    fn ensure_tracked(&self, limits: &ShigureLimits) -> Result<&[TrackedPoly], AlgebraError> {
        if let Some(cached) = self.tracked.get() {
            return Ok(cached.as_slice());
        }
        let built = compute_tracked_basis(&self.originals, &self.vars, self.order, limits)?;
        let _ = self.tracked.set(built);
        Ok(self.tracked.get().expect("tracked basis was just populated"))
    }

    /// 対象多項式 `target` の ideal 所属を判定し、元の生成元に対する witness
    /// `target = sum_i cofactors[i] * originals[i] + remainder` を構成して独立検算する。
    pub fn membership(&self, target: &Poly<Rat>) -> Result<MembershipResult, AlgebraError> {
        let limits = crate::limits::active_limits();
        self.membership_with_limits(target, &limits)
    }

    pub fn membership_with_limits(
        &self,
        target: &Poly<Rat>,
        limits: &ShigureLimits,
    ) -> Result<MembershipResult, AlgebraError> {
        if target.num_vars() != self.vars.len() {
            return Err(AlgebraError::ArityMismatch {
                expected: self.vars.len(),
                actual: target.num_vars(),
            });
        }
        limits.check_poly(target, "groebner_membership_target")?;
        let tracked_basis = self.ensure_tracked(limits)?;
        let n = self.vars.len();
        let k = self.originals.len();
        let zero_p = Poly::zero(n, Rat::zero());
        let (remainder, quotients) =
            divide_with_quotients(target, tracked_basis, self.order, limits)?;

        let mut cofactors = vec![zero_p; k];
        for (q, g) in quotients.iter().zip(tracked_basis) {
            if q.is_zero() {
                continue;
            }
            for (acc, gc) in cofactors.iter_mut().zip(&g.cofactors) {
                if !gc.is_zero() {
                    let term = q.checked_mul_bounded(gc, limits, "groebner_membership_cofactor")?;
                    *acc = acc.add(&term);
                    limits.check_poly(acc, "groebner_membership_cofactor")?;
                }
            }
        }

        // 独立検算: `sum_i cofactors[i] * originals[i] + remainder == target`
        let mut recon = remainder.clone();
        for (h, f) in cofactors.iter().zip(&self.originals) {
            if !h.is_zero() && !f.is_zero() {
                let term = h.checked_mul_bounded(f, limits, "groebner_membership_verify")?;
                recon = recon.add(&term);
                limits.check_poly(&recon, "groebner_membership_verify")?;
            }
        }
        let verified = recon == *target;
        let is_member = remainder.is_zero() && verified;

        Ok(MembershipResult {
            is_member,
            remainder,
            cofactors,
            verified,
        })
    }

    /// `1 in I` の空性証明 witness を生成・検算する。
    pub fn empty_witness(&self) -> Result<Option<EmptyWitness>, AlgebraError> {
        let one = Poly::one(self.vars.len(), Rat::zero());
        let res = self.membership(&one)?;
        if !res.is_member {
            return Ok(None);
        }
        let generators = self
            .originals
            .iter()
            .map(|p| p.display(&self.vars, self.order))
            .collect();
        let cofactors = res
            .cofactors
            .iter()
            .map(|p| p.display(&self.vars, self.order))
            .collect();
        Ok(Some(EmptyWitness {
            generators,
            cofactors,
            verified: res.verified,
        }))
    }

    /// 基底による正規形（剰余のみ）を返す。
    pub fn normal_form(&self, target: &Poly<Rat>) -> Result<Poly<Rat>, AlgebraError> {
        let limits = crate::limits::active_limits();
        self.normal_form_with_limits(target, &limits)
    }

    pub fn normal_form_with_limits(
        &self,
        target: &Poly<Rat>,
        limits: &ShigureLimits,
    ) -> Result<Poly<Rat>, AlgebraError> {
        if target.num_vars() != self.vars.len() {
            return Err(AlgebraError::ArityMismatch {
                expected: self.vars.len(),
                actual: target.num_vars(),
            });
        }
        limits.check_poly(target, "groebner_normal_form")?;
        reduce_poly_only(target, &self.basis_polys, &self.basis_lms, self.order, limits)
    }
}

/// cofactor 追跡付きの Gröbner 基底計算（membership / empty_witness 要求時のみ遅延実行）。
fn compute_tracked_basis(
    generators: &[Poly<Rat>],
    vars: &VarOrder,
    order: MonomialOrder,
    limits: &ShigureLimits,
) -> Result<Vec<TrackedPoly>, AlgebraError> {
    let n = vars.len();
    let max_pairs = limits.max_buchberger_pairs;
    let k = generators.len();
    let zero_p = Poly::zero(n, Rat::zero());
    let one_p = Poly::one(n, Rat::zero());

    let mut basis: Vec<TrackedPoly> = Vec::new();
    let mut basis_lms: Vec<Monomial> = Vec::new();
    let mut pairs = PairQueue::new();
    for (i, g) in generators.iter().enumerate() {
        if g.is_zero() {
            continue;
        }
        let mut cofactors = vec![zero_p.clone(); k];
        cofactors[i] = one_p.clone();
        let tracked = make_monic(
            TrackedPoly {
                poly: g.clone(),
                cofactors,
            },
            order,
            limits,
        )?;
        let Some((lm, _)) = tracked.poly.leading_term(order) else {
            continue;
        };
        let lm = lm.clone();
        if lm.is_one() {
            return Ok(vec![tracked]);
        }
        let t = basis.len();
        basis.push(tracked);
        basis_lms.push(lm);
        pairs.update_gm(&basis_lms, t);
    }

    let mut processed = 0usize;
    while let Some((i, j)) = pairs.pop_next() {
        crate::control::check_cancelled("groebner")?;
        processed += 1;
        if processed > max_pairs {
            return Err(AlgebraError::ResourceLimitExceeded {
                limit_name: "max_buchberger_pairs".to_owned(),
                limit: max_pairs as u64,
                observed: processed as u64,
                detail: format!("Groebner basis computation exceeded pair limit ({max_pairs})"),
            });
        }

        let s_poly = s_polynomial_tracked(&basis[i], &basis_lms[i], &basis[j], &basis_lms[j], order, limits)?;
        let reduced = reduce_tracked(&s_poly, &basis, &basis_lms, None, order, limits)?;
        if !reduced.poly.is_zero() {
            let monic = make_monic(reduced, order, limits)?;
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

    inter_reduce_tracked(basis, basis_lms, order, limits)
}

/// Rabinowitsch 補助変数 `u_j` と式 `u_j * g_j - 1 = 0` を用いて
/// `V(equations) ∩ D(invertibles)` を計算し、補助変数を消去したパラメータ式と空性 witness を返す。
pub fn rabinowitsch_solve(
    equations: &[Poly<Rat>],
    invertibles: &[Poly<Rat>],
    vars: &VarOrder,
) -> Result<RabinowitschResult, AlgebraError> {
    let limits = crate::limits::active_limits();
    rabinowitsch_solve_with_limits(equations, invertibles, vars, &limits)
}

pub fn rabinowitsch_solve_with_limits(
    equations: &[Poly<Rat>],
    invertibles: &[Poly<Rat>],
    vars: &VarOrder,
    limits: &ShigureLimits,
) -> Result<RabinowitschResult, AlgebraError> {
    let n = vars.len();
    for p in equations.iter().chain(invertibles) {
        if p.num_vars() != n {
            return Err(AlgebraError::ArityMismatch {
                expected: n,
                actual: p.num_vars(),
            });
        }
        limits.check_poly(p, "rabinowitsch_input")?;
    }
    let m = invertibles.len();
    let aux_names: Vec<String> = (0..m).map(|i| fresh_aux_name(vars, i)).collect();
    let ext_vars = vars.prepend_vars(aux_names)?;
    let ext_n = ext_vars.len();

    let mut ext_gens: Vec<Poly<Rat>> = equations.iter().map(|p| p.lift_vars(m)).collect();
    let one = Poly::one(ext_n, Rat::zero());
    for (i, g) in invertibles.iter().enumerate() {
        let u_i = Poly::var(ext_n, i, Rat::zero());
        let g_ext = g.lift_vars(m);
        ext_gens.push(
            u_i.checked_mul_bounded(&g_ext, limits, "rabinowitsch_aux")?
                .sub(&one),
        );
    }

    // 補助変数を最上位に置いた Lex 順序により、補助変数を含まないパラメータ式が自然に消去される。
    let basis = GroebnerBasis::compute_with_limits(
        &ext_gens,
        ext_vars.clone(),
        MonomialOrder::Lex,
        limits,
    )?;
    let is_empty = basis.contains_one();
    let empty_witness = if is_empty {
        let one_ext = Poly::one(ext_vars.len(), Rat::zero());
        let res = basis.membership_with_limits(&one_ext, limits)?;
        if res.is_member {
            Some(EmptyWitness {
                generators: basis
                    .originals()
                    .iter()
                    .map(|p| p.display(&ext_vars, MonomialOrder::Lex))
                    .collect(),
                cofactors: res
                    .cofactors
                    .iter()
                    .map(|p| p.display(&ext_vars, MonomialOrder::Lex))
                    .collect(),
                verified: res.verified,
            })
        } else {
            None
        }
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

    Ok(RabinowitschResult {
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

fn make_monic_poly(
    mut poly: Poly<Rat>,
    order: MonomialOrder,
    limits: &ShigureLimits,
) -> Result<Poly<Rat>, AlgebraError> {
    let Some((_, lc)) = poly.leading_term(order) else {
        return Ok(poly);
    };
    if lc.is_one() {
        return Ok(poly);
    }
    let inv = lc.inv().expect("leading coefficient is nonzero");
    poly = poly.scale(&inv);
    limits.check_poly(&poly, "groebner_make_monic")?;
    Ok(poly)
}

fn make_monic(
    mut tracked: TrackedPoly,
    order: MonomialOrder,
    limits: &ShigureLimits,
) -> Result<TrackedPoly, AlgebraError> {
    let Some((_, lc)) = tracked.poly.leading_term(order) else {
        return Ok(tracked);
    };
    if lc.is_one() {
        return Ok(tracked);
    }
    let inv = lc.inv().expect("leading coefficient is nonzero");
    tracked.poly = tracked.poly.scale(&inv);
    limits.check_poly(&tracked.poly, "groebner_make_monic")?;
    for c in &mut tracked.cofactors {
        *c = c.scale(&inv);
        limits.check_poly(c, "groebner_make_monic_cofactor")?;
    }
    Ok(tracked)
}

/// monic な正規化済み多項式ペアに対する S-多項式（逆数除算を省略する）。
fn s_polynomial_poly(
    a: &Poly<Rat>,
    lm_a: &Monomial,
    b: &Poly<Rat>,
    lm_b: &Monomial,
    order: MonomialOrder,
    limits: &ShigureLimits,
) -> Result<Poly<Rat>, AlgebraError> {
    let lcm = lm_a.lcm(lm_b);
    let m_a = lcm.div_exact(lm_a).expect("lcm divisible by lm_a");
    let m_b = lcm.div_exact(lm_b).expect("lcm divisible by lm_b");
    let (_, lc_a) = a.leading_term(order).expect("S-poly a nonzero");
    let (_, lc_b) = b.leading_term(order).expect("S-poly b nonzero");
    let mut out = if lc_a.is_one() {
        a.checked_mul_term(&m_a, lc_a)?
    } else {
        let inv_a = lc_a.inv().expect("lc_a nonzero");
        a.checked_mul_term(&m_a, &inv_a)?
    };
    let factor_b = if lc_b.is_one() {
        lc_b.clone()
    } else {
        lc_b.inv().expect("lc_b nonzero")
    };
    out.checked_sub_mul_term_assign_bounded(b, &m_b, &factor_b, limits, "groebner_s_poly")?;
    Ok(out)
}

fn s_polynomial_tracked(
    a: &TrackedPoly,
    lm_a: &Monomial,
    b: &TrackedPoly,
    lm_b: &Monomial,
    order: MonomialOrder,
    limits: &ShigureLimits,
) -> Result<TrackedPoly, AlgebraError> {
    let (_, lc_a) = a
        .poly
        .leading_term(order)
        .expect("S-polynomial requires nonzero polynomials");
    let (_, lc_b) = b
        .poly
        .leading_term(order)
        .expect("S-polynomial requires nonzero polynomials");
    let lcm = lm_a.lcm(lm_b);
    let m_a = lcm.div_exact(lm_a).expect("lcm divisible by lm_a");
    let m_b = lcm.div_exact(lm_b).expect("lcm divisible by lm_b");
    let inv_a = if lc_a.is_one() {
        lc_a.clone()
    } else {
        lc_a.inv().expect("lc_a nonzero")
    };
    let inv_b = if lc_b.is_one() {
        lc_b.clone()
    } else {
        lc_b.inv().expect("lc_b nonzero")
    };

    let mut poly = a.poly.checked_mul_term(&m_a, &inv_a)?;
    poly.checked_sub_mul_term_assign_bounded(&b.poly, &m_b, &inv_b, limits, "groebner_s_poly")?;
    let mut cofactors = Vec::with_capacity(a.cofactors.len());
    for (ca, cb) in a.cofactors.iter().zip(&b.cofactors) {
        let mut diff = ca.checked_mul_term(&m_a, &inv_a)?;
        diff.checked_sub_mul_term_assign_bounded(
            cb,
            &m_b,
            &inv_b,
            limits,
            "groebner_s_poly_cofactor",
        )?;
        cofactors.push(diff);
    }
    Ok(TrackedPoly { poly, cofactors })
}

fn reduce_poly_only(
    target: &Poly<Rat>,
    basis: &[Poly<Rat>],
    basis_lms: &[Monomial],
    order: MonomialOrder,
    limits: &ShigureLimits,
) -> Result<Poly<Rat>, AlgebraError> {
    reduce_poly_only_skip(target, basis, basis_lms, None, order, limits)
}

fn reduce_poly_only_skip(
    target: &Poly<Rat>,
    basis: &[Poly<Rat>],
    basis_lms: &[Monomial],
    skip_idx: Option<usize>,
    order: MonomialOrder,
    limits: &ShigureLimits,
) -> Result<Poly<Rat>, AlgebraError> {
    let n = target.num_vars();
    let mut p = target.clone();
    let mut rem = Poly::zero(n, Rat::zero());
    let mut red_steps = 0usize;

    while let Some((lm_p, lc_p)) = p.leading_term(order) {
        red_steps += 1;
        if red_steps & 63 == 0 {
            crate::control::check_cancelled("groebner_reduce")?;
        }
        let lm_p = lm_p.clone();
        let lc_p = lc_p.clone();
        let mut divided = false;
        for (idx, (g, lm_g)) in basis.iter().zip(basis_lms).enumerate() {
            if skip_idx == Some(idx) {
                continue;
            }
            if let Some(q_mono) = lm_p.div_exact(lm_g) {
                let lc_g = g
                    .leading_term(order)
                    .map(|(_, c)| c)
                    .expect("divisor in basis is nonzero");
                let q_coeff = if lc_g.is_one() {
                    lc_p.clone()
                } else {
                    let q = (&lc_p / lc_g).expect("divisor leading coeff nonzero");
                    limits.check_rat_bits(&q, "groebner_reduce_quotient")?;
                    q
                };
                p.checked_sub_mul_term_assign_bounded(
                    g,
                    &q_mono,
                    &q_coeff,
                    limits,
                    "groebner_reduce",
                )?;
                divided = true;
                break;
            }
        }
        if !divided {
            p.remove_term(&lm_p);
            rem.add_term(lm_p, lc_p);
            limits.check_poly(&rem, "groebner_reduce_rem")?;
        }
    }
    Ok(rem)
}

fn reduce_tracked(
    target: &TrackedPoly,
    basis: &[TrackedPoly],
    basis_lms: &[Monomial],
    skip_idx: Option<usize>,
    order: MonomialOrder,
    limits: &ShigureLimits,
) -> Result<TrackedPoly, AlgebraError> {
    let n = target.poly.num_vars();
    let mut p = target.poly.clone();
    let mut cofactors = target.cofactors.clone();
    let mut rem = Poly::zero(n, Rat::zero());
    let mut red_steps = 0usize;

    while let Some((lm_p, lc_p)) = p.leading_term(order) {
        red_steps += 1;
        if red_steps & 63 == 0 {
            crate::control::check_cancelled("groebner_reduce")?;
        }
        let lm_p = lm_p.clone();
        let lc_p = lc_p.clone();
        let mut divided = false;
        for (idx, (g, lm_g)) in basis.iter().zip(basis_lms).enumerate() {
            if skip_idx == Some(idx) {
                continue;
            }
            if let Some(q_mono) = lm_p.div_exact(lm_g) {
                let lc_g = g
                    .poly
                    .leading_term(order)
                    .map(|(_, c)| c)
                    .expect("divisor in basis is nonzero");
                let q_coeff = if lc_g.is_one() {
                    lc_p.clone()
                } else {
                    let q = (&lc_p / lc_g).expect("divisor leading coeff nonzero");
                    limits.check_rat_bits(&q, "groebner_reduce_quotient")?;
                    q
                };
                p.checked_sub_mul_term_assign_bounded(
                    &g.poly,
                    &q_mono,
                    &q_coeff,
                    limits,
                    "groebner_reduce",
                )?;
                for (acc, gc) in cofactors.iter_mut().zip(&g.cofactors) {
                    if !gc.is_zero() {
                        acc.checked_sub_mul_term_assign_bounded(
                            gc,
                            &q_mono,
                            &q_coeff,
                            limits,
                            "groebner_reduce_cofactor",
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
            limits.check_poly(&rem, "groebner_reduce_rem")?;
        }
    }

    Ok(TrackedPoly {
        poly: rem,
        cofactors,
    })
}

fn divide_with_quotients(
    target: &Poly<Rat>,
    basis: &[TrackedPoly],
    order: MonomialOrder,
    limits: &ShigureLimits,
) -> Result<(Poly<Rat>, Vec<Poly<Rat>>), AlgebraError> {
    let n = target.num_vars();
    let mut p = target.clone();
    let mut rem = Poly::zero(n, Rat::zero());
    let mut quotients = vec![Poly::zero(n, Rat::zero()); basis.len()];
    let mut div_steps = 0usize;

    while let Some((lm_p, lc_p)) = p.leading_term(order) {
        div_steps += 1;
        if div_steps & 63 == 0 {
            crate::control::check_cancelled("groebner_divide")?;
        }
        let lm_p = lm_p.clone();
        let lc_p = lc_p.clone();
        let mut divided = false;
        for (idx, g) in basis.iter().enumerate() {
            if let Some((lm_g, lc_g)) = g.poly.leading_term(order)
                && let Some(q_mono) = lm_p.div_exact(lm_g)
            {
                let q_coeff = if lc_g.is_one() {
                    lc_p.clone()
                } else {
                    let q = (&lc_p / lc_g).expect("divisor leading coeff nonzero");
                    limits.check_rat_bits(&q, "groebner_divide_quotient")?;
                    q
                };
                p.checked_sub_mul_term_assign_bounded(
                    &g.poly,
                    &q_mono,
                    &q_coeff,
                    limits,
                    "groebner_divide",
                )?;
                quotients[idx].add_term(q_mono, q_coeff);
                limits.check_poly(&quotients[idx], "groebner_divide_quotients")?;
                divided = true;
                break;
            }
        }
        if !divided {
            p.remove_term(&lm_p);
            rem.add_term(lm_p, lc_p);
            limits.check_poly(&rem, "groebner_divide_rem")?;
        }
    }

    Ok((rem, quotients))
}

fn inter_reduce_polys(
    basis: Vec<Poly<Rat>>,
    basis_lms: Vec<Monomial>,
    order: MonomialOrder,
    limits: &ShigureLimits,
) -> Result<(Vec<Poly<Rat>>, Vec<Monomial>), AlgebraError> {
    let mut minimal: Vec<(Poly<Rat>, Monomial)> = Vec::new();
    for (i, (candidate, lm_i)) in basis.into_iter().zip(&basis_lms).enumerate() {
        if candidate.is_zero() {
            continue;
        }
        let redundant = basis_lms.iter().enumerate().any(|(j, lm_j)| {
            i != j && lm_j.divides(lm_i) && (lm_j != lm_i || j < i)
        });
        if !redundant {
            minimal.push((make_monic_poly(candidate, order, limits)?, lm_i.clone()));
        }
    }

    let (mut polys, mut lms): (Vec<_>, Vec<_>) = minimal.into_iter().unzip();
    let len = polys.len();
    for i in 0..len {
        let reduced = reduce_poly_only_skip(&polys[i], &polys, &lms, Some(i), order, limits)?;
        let next = make_monic_poly(reduced, order, limits)?;
        if let Some((lm, _)) = next.leading_term(order) {
            lms[i] = lm.clone();
        }
        polys[i] = next;
    }

    let mut pairs: Vec<(Poly<Rat>, Monomial)> = polys
        .into_iter()
        .zip(lms)
        .filter(|(p, _)| !p.is_zero())
        .collect();
    pairs.sort_by(|a, b| a.1.cmp_order(&b.1, order));
    Ok(pairs.into_iter().unzip())
}

fn inter_reduce_tracked(
    basis: Vec<TrackedPoly>,
    basis_lms: Vec<Monomial>,
    order: MonomialOrder,
    limits: &ShigureLimits,
) -> Result<Vec<TrackedPoly>, AlgebraError> {
    let mut minimal: Vec<(TrackedPoly, Monomial)> = Vec::new();
    for (i, (candidate, lm_i)) in basis.into_iter().zip(&basis_lms).enumerate() {
        if candidate.poly.is_zero() {
            continue;
        }
        let redundant = basis_lms.iter().enumerate().any(|(j, lm_j)| {
            i != j && lm_j.divides(lm_i) && (lm_j != lm_i || j < i)
        });
        if !redundant {
            minimal.push((make_monic(candidate, order, limits)?, lm_i.clone()));
        }
    }

    let (mut reduced, mut lms): (Vec<_>, Vec<_>) = minimal.into_iter().unzip();
    let len = reduced.len();
    for i in 0..len {
        let step = reduce_tracked(&reduced[i], &reduced, &lms, Some(i), order, limits)?;
        let next = make_monic(step, order, limits)?;
        if let Some((lm, _)) = next.poly.leading_term(order) {
            lms[i] = lm.clone();
        }
        reduced[i] = next;
    }

    let mut pairs: Vec<(TrackedPoly, Monomial)> = reduced
        .into_iter()
        .zip(lms)
        .filter(|(g, _)| !g.poly.is_zero())
        .collect();
    pairs.sort_by(|a, b| a.1.cmp_order(&b.1, order));
    Ok(pairs.into_iter().map(|(g, _)| g).collect())
}
