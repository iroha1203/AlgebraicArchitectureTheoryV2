//! AAT 第9章 定理 9.23: 有限群拡大の $H^2(H, K)$ 群切断判定（可換核 $\mathbb{Z}$ SNF・非可換核直接探索）。

use crate::algebra::linear::{AffineSolutionZ, solve_affine_z_with_limits};
use crate::algebra::poly::AlgebraError;
use crate::control::check_cancelled;
use crate::limits::ShigureLimits;
use num_bigint::BigInt;
use num_traits::{One, Zero};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

pub(super) fn compose_bijs(maps: &[&[usize]]) -> Vec<usize> {
    if maps.is_empty() {
        return Vec::new();
    }
    let n = maps.last().map_or(0, |m| m.len());
    let mut cur: Vec<usize> = (0..n).collect();
    for m in maps.iter().rev() {
        cur = cur.into_iter().map(|x| m[x]).collect();
    }
    cur
}

pub(super) fn generate_perm_subgroup(
    fsize: usize,
    gens: &[Vec<usize>],
    max_enum_points: usize,
) -> Result<Vec<Vec<usize>>, AlgebraError> {
    let id: Vec<usize> = (0..fsize).collect();
    let mut seen = BTreeSet::new();
    seen.insert(id.clone());
    let mut elems = vec![id];
    let mut q = VecDeque::from([0usize]);
    while let Some(u) = q.pop_front() {
        check_cancelled("perm_subgroup_closure")?;
        for g in gens {
            let prod = compose_bijs(&[g, &elems[u]]);
            if seen.insert(prod.clone()) {
                if elems.len() >= max_enum_points {
                    return Err(AlgebraError::ResourceLimitExceeded {
                        limit_name: "max_enum_points".to_owned(),
                        limit: max_enum_points as u64,
                        observed: (elems.len() + 1) as u64,
                        detail: "holonomy subgroup exceeded max_enum_points".to_owned(),
                    });
                }
                let idx = elems.len();
                elems.push(prod);
                q.push_back(idx);
            }
        }
    }
    Ok(elems)
}

pub(super) struct CocycleCheckResult {
    pub(super) exists: bool,
    pub(super) method: &'static str,
    pub(super) section_lifts: Vec<usize>,
    pub(super) h0_order: Option<usize>,
    pub(super) h1_order: Option<usize>,
}

/// 有限群表 `k_mult`（単位元 `0`）上の逆元表を構築する。
pub(super) fn invert_group_table(mult: &[Vec<usize>]) -> Vec<usize> {
    let m = mult.len();
    let mut inv = vec![0usize; m];
    for (a, row) in mult.iter().enumerate() {
        for (b, &prod) in row.iter().enumerate() {
            if prod == 0 && mult[b][a] == 0 {
                inv[a] = b;
                break;
            }
        }
    }
    inv
}

/// 可換群 $K$ に対し、定数 9.23 型のねじれ共役微分 $(d^0, d^1)$ を $\mathbb{Z}$-連立線形系で解き、
/// $H^0, H^1$ 位数および全区間群切断 $b: H \to K$ を構成する。
pub(super) fn solve_abelian_h2_cocycle(
    h_mult: &[Vec<usize>],
    k_mult: &[Vec<usize>],
    alpha: &[Vec<usize>],
    cocycle: &[Vec<usize>],
    h_gens: &[usize],
    limits: &ShigureLimits,
) -> Result<CocycleCheckResult, AlgebraError> {
    let h_len = h_mult.len();
    let k_len = k_mult.len();
    let h0_order = Some(
        (0..k_len)
            .filter(|&k| (1..h_len).all(|g| alpha[g][k] == k))
            .count(),
    );

    if h_len <= 1 || k_len <= 1 {
        return Ok(CocycleCheckResult {
            exists: true,
            method: "abelian_snf_h2",
            section_lifts: vec![0; h_len],
            h0_order,
            h1_order: Some(1),
        });
    }

    // 1. K \cong \bigoplus_{i=1}^r \mathbb{Z}/d_i\mathbb{Z} へ基底分解
    let decomp = decompose_finite_abelian_group(k_mult)?;
    let r = decomp.orders.len();
    let nh = h_len - 1;
    let b_vars = nh * r;
    let pairs = nh * nh;
    let q_vars = pairs * r;
    let total_vars = b_vars + q_vars;
    if total_vars > limits.max_enum_points.saturating_mul(2) {
        return Err(AlgebraError::ResourceLimitExceeded {
            limit_name: "max_enum_points".to_owned(),
            limit: limits.max_enum_points as u64,
            observed: total_vars as u64,
            detail: "abelian H^2 coboundary linear system exceeds limit".to_owned(),
        });
    }

    // alpha[g] を座標基底上の r x r 行列へ変換
    let alpha_mats: Vec<Vec<Vec<i64>>> = (0..h_len)
        .map(|g| {
            let mut mat = vec![vec![0i64; r]; r];
            for (j, &gen_k) in decomp.gens.iter().enumerate() {
                let img = &decomp.to_coords[alpha[g][gen_k]];
                for i in 0..r {
                    mat[i][j] = img[i];
                }
            }
            mat
        })
        .collect();

    let mut rows = Vec::with_capacity(q_vars);
    let mut rhs = Vec::with_capacity(q_vars);
    let mut eq_idx = 0usize;
    for g in 1..h_len {
        for h in 1..h_len {
            let gh = h_mult[g][h];
            let c_coords = &decomp.to_coords[cocycle[g][h]];
            for i in 0..r {
                let mut row = vec![BigInt::zero(); total_vars];
                // b_{g,i} + \sum_j A_{g,i,j} b_{h,j} - b_{gh,i} + d_i q_{g,h,i} = -c_{g,h,i}
                row[(g - 1) * r + i] += BigInt::one();
                for j in 0..r {
                    row[(h - 1) * r + j] += BigInt::from(alpha_mats[g][i][j]);
                }
                if gh != 0 {
                    row[(gh - 1) * r + i] -= BigInt::one();
                }
                row[b_vars + eq_idx] = BigInt::from(decomp.orders[i]);
                rows.push(row);
                rhs.push(BigInt::from(-c_coords[i]));
                eq_idx += 1;
            }
        }
    }

    let exists = match solve_affine_z_with_limits(&rows, &rhs, total_vars, limits)? {
        AffineSolutionZ::Consistent { particular, .. } => {
            let mut b_lifts = vec![0usize; h_len];
            for g in 1..h_len {
                let coords: Vec<i64> = (0..r)
                    .map(|i| {
                        let d = decomp.orders[i] as i64;
                        let mut v = (&particular[(g - 1) * r + i] % BigInt::from(d))
                            .to_string()
                            .parse::<i64>()
                            .unwrap_or(0);
                        v = ((v % d) + d) % d;
                        v
                    })
                    .collect();
                b_lifts[g] = decomp.coords_to_elem(&coords, k_mult);
            }
            Some(b_lifts)
        }
        AffineSolutionZ::Inconsistent { .. } => None,
    };

    let h1_order = count_z1_abelian(h_mult, k_mult, alpha, h_gens, limits)?.and_then(|z1| {
        let h0 = h0_order?;
        let b1 = k_len / h0.max(1);
        Some((z1 / b1.max(1)).max(1))
    });

    Ok(CocycleCheckResult {
        exists: exists.is_some(),
        method: "abelian_snf_h2",
        section_lifts: exists.unwrap_or_default(),
        h0_order,
        h1_order,
    })
}

/// 非可換核 $K$ に対し、有界逆戻り探索で直接 $b_g \alpha_g(b_h) c(g, h) b_{gh}^{-1} = 1$ を解く。
pub(super) fn solve_nonabelian_cocycle(
    h_mult: &[Vec<usize>],
    k_mult: &[Vec<usize>],
    k_inv: &[usize],
    alpha: &[Vec<usize>],
    cocycle: &[Vec<usize>],
    limits: &ShigureLimits,
) -> Result<CocycleCheckResult, AlgebraError> {
    let h_len = h_mult.len();
    let k_len = k_mult.len();
    let mut assigns = vec![usize::MAX; h_len];
    assigns[0] = 0;
    let mut steps = 0usize;
    let budget = limits.max_nonabelian_group_search;
    let found = backtrack_cocycle(
        h_mult,
        k_mult,
        k_inv,
        alpha,
        cocycle,
        1,
        &mut assigns,
        &mut steps,
        budget,
    )?;
    let _ = k_len;
    Ok(CocycleCheckResult {
        exists: found,
        method: "nonabelian_direct_cocycle_search",
        section_lifts: if found { assigns } else { Vec::new() },
        h0_order: None,
        h1_order: None,
    })
}

#[allow(clippy::too_many_arguments)]
fn backtrack_cocycle(
    h_mult: &[Vec<usize>],
    k_mult: &[Vec<usize>],
    k_inv: &[usize],
    alpha: &[Vec<usize>],
    cocycle: &[Vec<usize>],
    pos: usize,
    assigns: &mut [usize],
    steps: &mut usize,
    budget: usize,
) -> Result<bool, AlgebraError> {
    let h_len = h_mult.len();
    if pos == h_len {
        return Ok(true);
    }
    for cand in 0..k_mult.len() {
        *steps += 1;
        if (*steps).is_multiple_of(128) {
            check_cancelled("nonabelian_cocycle_search")?;
        }
        if *steps > budget {
            return Err(AlgebraError::ResourceLimitExceeded {
                limit_name: "max_nonabelian_group_search".to_owned(),
                limit: budget as u64,
                observed: *steps as u64,
                detail: "nonabelian cocycle search exceeded max_nonabelian_group_search".to_owned(),
            });
        }
        assigns[pos] = cand;
        if partial_cocycle_ok(h_mult, k_mult, k_inv, alpha, cocycle, assigns)
            && backtrack_cocycle(
                h_mult,
                k_mult,
                k_inv,
                alpha,
                cocycle,
                pos + 1,
                assigns,
                steps,
                budget,
            )?
        {
            return Ok(true);
        }
    }
    assigns[pos] = usize::MAX;
    Ok(false)
}

fn partial_cocycle_ok(
    h_mult: &[Vec<usize>],
    k_mult: &[Vec<usize>],
    k_inv: &[usize],
    alpha: &[Vec<usize>],
    cocycle: &[Vec<usize>],
    assigns: &[usize],
) -> bool {
    let h_len = h_mult.len();
    for g in 0..h_len {
        if assigns[g] == usize::MAX {
            continue;
        }
        for h in 0..h_len {
            if assigns[h] == usize::MAX {
                continue;
            }
            let gh = h_mult[g][h];
            if assigns[gh] == usize::MAX {
                continue;
            }
            // b_g * alpha_g(b_h) * c(g, h) * b_{gh}^{-1} == 0 (identity)
            let p1 = k_mult[assigns[g]][alpha[g][assigns[h]]];
            let p2 = k_mult[p1][cocycle[g][h]];
            let p3 = k_mult[p2][k_inv[assigns[gh]]];
            if p3 != 0 {
                return false;
            }
        }
    }
    true
}

fn count_z1_abelian(
    h_mult: &[Vec<usize>],
    k_mult: &[Vec<usize>],
    alpha: &[Vec<usize>],
    h_gens: &[usize],
    limits: &ShigureLimits,
) -> Result<Option<usize>, AlgebraError> {
    let h_len = h_mult.len();
    let k_len = k_mult.len();
    let mut total = 1u64;
    for _ in h_gens {
        total = total.saturating_mul(k_len as u64);
        if total > limits.max_enum_points as u64 {
            return Ok(None);
        }
    }
    let mut assigns = vec![usize::MAX; h_len];
    assigns[0] = 0;
    let mut count = 0usize;
    let zero_c = vec![vec![0usize; h_len]; h_len];
    let k_inv = invert_group_table(k_mult);
    enum_z1_recursive(
        h_mult,
        k_mult,
        &k_inv,
        alpha,
        &zero_c,
        h_gens,
        0,
        &mut assigns,
        &mut count,
    )?;
    Ok(Some(count))
}

#[allow(clippy::too_many_arguments)]
fn enum_z1_recursive(
    h_mult: &[Vec<usize>],
    k_mult: &[Vec<usize>],
    k_inv: &[usize],
    alpha: &[Vec<usize>],
    zero_c: &[Vec<usize>],
    h_gens: &[usize],
    g_idx: usize,
    assigns: &mut [usize],
    count: &mut usize,
) -> Result<(), AlgebraError> {
    if g_idx == h_gens.len() {
        check_cancelled("z1_enum")?;
        if let Some(full) = close_crossed_hom(h_mult, k_mult, alpha, assigns)
            && partial_cocycle_ok(h_mult, k_mult, k_inv, alpha, zero_c, &full)
        {
            *count += 1;
        }
        return Ok(());
    }
    let g = h_gens[g_idx];
    if assigns[g] != usize::MAX {
        return enum_z1_recursive(
            h_mult,
            k_mult,
            k_inv,
            alpha,
            zero_c,
            h_gens,
            g_idx + 1,
            assigns,
            count,
        );
    }
    for k in 0..k_mult.len() {
        assigns[g] = k;
        enum_z1_recursive(
            h_mult,
            k_mult,
            k_inv,
            alpha,
            zero_c,
            h_gens,
            g_idx + 1,
            assigns,
            count,
        )?;
    }
    assigns[g] = usize::MAX;
    Ok(())
}

fn close_crossed_hom(
    h_mult: &[Vec<usize>],
    k_mult: &[Vec<usize>],
    alpha: &[Vec<usize>],
    init: &[usize],
) -> Option<Vec<usize>> {
    let h_len = h_mult.len();
    let mut b = init.to_vec();
    let mut changed = true;
    while changed {
        changed = false;
        for g in 0..h_len {
            if b[g] == usize::MAX {
                continue;
            }
            for h in 0..h_len {
                if b[h] == usize::MAX {
                    continue;
                }
                let gh = h_mult[g][h];
                let val = k_mult[b[g]][alpha[g][b[h]]];
                if b[gh] == usize::MAX {
                    b[gh] = val;
                    changed = true;
                } else if b[gh] != val {
                    return None;
                }
            }
        }
    }
    b.iter().all(|&v| v != usize::MAX).then_some(b)
}

struct AbelianDecomp {
    gens: Vec<usize>,
    orders: Vec<usize>,
    to_coords: Vec<Vec<i64>>,
}

impl AbelianDecomp {
    fn coords_to_elem(&self, coords: &[i64], k_mult: &[Vec<usize>]) -> usize {
        let mut acc = 0usize;
        for (i, &c) in coords.iter().enumerate() {
            let mut step = c % (self.orders[i] as i64);
            if step < 0 {
                step += self.orders[i] as i64;
            }
            for _ in 0..step {
                acc = k_mult[acc][self.gens[i]];
            }
        }
        acc
    }
}

fn elem_pow(k_mult: &[Vec<usize>], mut base: usize, mut exp: usize) -> usize {
    let mut acc = 0usize;
    while exp > 0 {
        if exp & 1 == 1 {
            acc = k_mult[acc][base];
        }
        base = k_mult[base][base];
        exp >>= 1;
    }
    acc
}

fn elem_order(k_mult: &[Vec<usize>], e: usize) -> usize {
    let mut cur = e;
    let mut ord = 1usize;
    while cur != 0 {
        cur = k_mult[cur][e];
        ord += 1;
    }
    ord
}

fn decompose_finite_abelian_group(k_mult: &[Vec<usize>]) -> Result<AbelianDecomp, AlgebraError> {
    let m = k_mult.len();
    let mut primes = Vec::new();
    let mut rem = m;
    let mut p = 2usize;
    while p * p <= rem {
        if rem.is_multiple_of(p) {
            primes.push(p);
            while rem.is_multiple_of(p) {
                rem /= p;
            }
        }
        p += 1;
    }
    if rem > 1 {
        primes.push(rem);
    }

    let mut gens = Vec::new();
    let mut orders = Vec::new();

    for p_val in primes {
        let mut p_pow = 1usize;
        while m.is_multiple_of(p_pow * p_val) {
            p_pow *= p_val;
        }
        // Extract p-primary subgroup via projection x -> x^{m / p_pow}
        let mut sylow: Vec<usize> = (0..m)
            .filter(|&x| elem_pow(k_mult, x, p_pow) == 0)
            .collect();
        let mut covered: BTreeMap<usize, Vec<i64>> = BTreeMap::from([(0, Vec::new())]);
        while covered.len() < sylow.len() {
            // Find element x_quot of maximum order in sylow / covered
            let mut best_elem = 0usize;
            let mut best_q_ord = 1usize;
            for &x in &sylow {
                let mut cur = x;
                let mut q_ord = 1usize;
                while !covered.contains_key(&cur) {
                    cur = k_mult[cur][x];
                    q_ord += 1;
                }
                if q_ord > best_q_ord {
                    best_q_ord = q_ord;
                    best_elem = x;
                }
            }
            // Adjust best_elem inside coset so its exact order equals best_q_ord
            // Since finite abelian p-group maximal coset exponent q_ord divides any extension,
            // solve y^{best_q_ord} == 1 using linear search over covered (fast for finite sylow subgroup).
            let mut chosen = best_elem;
            let tail = elem_pow(k_mult, best_elem, best_q_ord);
            if tail != 0 {
                let k_inv = invert_group_table(k_mult);
                let mut found_lift = None;
                for &c_elem in covered.keys() {
                    if elem_pow(k_mult, c_elem, best_q_ord) == tail {
                        found_lift = Some(k_mult[best_elem][k_inv[c_elem]]);
                        break;
                    }
                }
                if let Some(lift) = found_lift {
                    chosen = lift;
                } else {
                    return Err(AlgebraError::OutOfScope {
                        detail: "failed p-primary direct summand lifting in abelian decomposition"
                            .to_owned(),
                    });
                }
            }
            debug_assert_eq!(elem_order(k_mult, chosen), best_q_ord);
            gens.push(chosen);
            orders.push(best_q_ord);
            let mut next_cov = BTreeMap::new();
            for (el, coords) in &covered {
                let mut step_el = *el;
                for c in 0..best_q_ord {
                    let mut nc = coords.clone();
                    nc.push(c as i64);
                    next_cov.insert(step_el, nc);
                    step_el = k_mult[step_el][chosen];
                }
            }
            covered = next_cov;
            sylow.sort_unstable();
        }
    }

    let r = gens.len();
    let mut to_coords = vec![vec![0i64; r]; m];
    let total_combos = orders.iter().copied().product::<usize>();
    if total_combos != m {
        return Err(AlgebraError::OutOfScope {
            detail: format!(
                "abelian decomposition size mismatch: expected {m}, got {total_combos}"
            ),
        });
    }
    let mut cur_coords = vec![0i64; r];
    fill_coords_table(
        k_mult,
        &gens,
        &orders,
        0,
        0,
        &mut cur_coords,
        &mut to_coords,
    );
    Ok(AbelianDecomp {
        gens,
        orders,
        to_coords,
    })
}

fn fill_coords_table(
    k_mult: &[Vec<usize>],
    gens: &[usize],
    orders: &[usize],
    idx: usize,
    acc_elem: usize,
    coords: &mut [i64],
    out: &mut [Vec<i64>],
) {
    if idx == gens.len() {
        out[acc_elem] = coords.to_vec();
        return;
    }
    let mut cur = acc_elem;
    for c in 0..orders[idx] {
        coords[idx] = c as i64;
        fill_coords_table(k_mult, gens, orders, idx + 1, cur, coords, out);
        cur = k_mult[cur][gens[idx]];
    }
}
