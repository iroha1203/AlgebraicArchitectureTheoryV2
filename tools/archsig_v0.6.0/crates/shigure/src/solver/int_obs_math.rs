//! 第16章 §16.12・付録 C の厳密整数・有理数線形代数・Faddeev–LeVerrier・素数冪分解・CRT 核。

use super::open_repair::map_algebra_err;
use crate::ShigureLimits;
use crate::algebra::artin::rref_field;
use crate::algebra::scalar::{Rat, RingCoeff};
use crate::ir::result::SilenceReason;
use crate::limits::ShigureLimitsExt;
use num_bigint::{BigInt, BigUint};
use num_integer::Integer;
use num_traits::{One, Signed, Zero};

pub(super) fn check_z(
    val: &BigInt,
    limits: &ShigureLimits,
    ctx: &str,
) -> Result<(), SilenceReason> {
    limits.check_bigint_bits(val, ctx).map_err(map_algebra_err)
}

pub(super) fn dot_z(a: &[BigInt], b: &[BigInt]) -> BigInt {
    a.iter().zip(b).map(|(x, y)| x * y).sum()
}

pub(super) fn norm_sq_z(a: &[BigInt]) -> BigInt {
    a.iter().map(|x| x * x).sum()
}

pub(super) fn norm_sq_rat(v: &[Rat]) -> Rat {
    let mut acc = Rat::zero();
    for x in v {
        acc = acc.add_ref(&x.mul_ref(x));
    }
    acc
}

pub(super) fn zero_mat_z(rows: usize, cols: usize) -> Vec<Vec<BigInt>> {
    vec![vec![BigInt::zero(); cols]; rows]
}

pub(super) fn identity_mat_z(n: usize) -> Vec<Vec<BigInt>> {
    (0..n)
        .map(|i| {
            let mut r = vec![BigInt::zero(); n];
            r[i] = BigInt::one();
            r
        })
        .collect()
}

pub(super) fn transpose_z(mat: &[Vec<BigInt>], cols: usize) -> Vec<Vec<BigInt>> {
    let rows = mat.len();
    let mut out = zero_mat_z(cols, rows);
    for (r, row) in mat.iter().enumerate() {
        for (c, val) in row.iter().enumerate() {
            out[c][r] = val.clone();
        }
    }
    out
}

pub(super) fn mat_mul_z(
    a: &[Vec<BigInt>],
    b: &[Vec<BigInt>],
    b_cols: usize,
    limits: &ShigureLimits,
    ctx: &str,
) -> Result<Vec<Vec<BigInt>>, SilenceReason> {
    let mut out = zero_mat_z(a.len(), b_cols);
    for (out_row, a_row) in out.iter_mut().zip(a.iter()) {
        for (c, cell) in out_row.iter_mut().enumerate() {
            let mut acc = BigInt::zero();
            for (k, a_val) in a_row.iter().enumerate() {
                acc += a_val * &b[k][c];
            }
            check_z(&acc, limits, ctx)?;
            *cell = acc;
        }
    }
    Ok(out)
}

pub(super) fn mat_vec_z(
    a: &[Vec<BigInt>],
    v: &[BigInt],
    limits: &ShigureLimits,
    ctx: &str,
) -> Result<Vec<BigInt>, SilenceReason> {
    let mut out = Vec::with_capacity(a.len());
    for row in a {
        let val = dot_z(row, v);
        check_z(&val, limits, ctx)?;
        out.push(val);
    }
    Ok(out)
}

/// 対称／一般グラム行列 `B^T B` の Bareiss 厳密整数行列式を計算する（空基底は `1`）。
pub(super) fn gram_det_z(
    cols_as_vecs: &[Vec<BigInt>],
    limits: &ShigureLimits,
    ctx: &str,
) -> Result<BigInt, SilenceReason> {
    let k = cols_as_vecs.len();
    if k == 0 {
        return Ok(BigInt::one());
    }
    let mut gram = zero_mat_z(k, k);
    for i in 0..k {
        for j in i..k {
            let d = dot_z(&cols_as_vecs[i], &cols_as_vecs[j]);
            check_z(&d, limits, ctx)?;
            gram[i][j] = d.clone();
            gram[j][i] = d;
        }
    }
    bareiss_det_z(&gram, limits, ctx)
}

pub(super) fn bareiss_det_z(
    mat: &[Vec<BigInt>],
    limits: &ShigureLimits,
    ctx: &str,
) -> Result<BigInt, SilenceReason> {
    let n = mat.len();
    if n == 0 {
        return Ok(BigInt::one());
    }
    let mut a = mat.to_vec();
    let mut sign = BigInt::one();
    let mut prev = BigInt::one();
    for k in 0..(n - 1) {
        if a[k][k].is_zero() {
            let Some(swap_row) = ((k + 1)..n).find(|&r| !a[r][k].is_zero()) else {
                return Ok(BigInt::zero());
            };
            a.swap(k, swap_row);
            sign = -sign;
        }
        for i in (k + 1)..n {
            for j in (k + 1)..n {
                let num = &a[i][j] * &a[k][k] - &a[i][k] * &a[k][j];
                let entry = num / &prev;
                check_z(&entry, limits, ctx)?;
                a[i][j] = entry;
            }
        }
        prev = a[k][k].clone();
    }
    let det = sign * &a[n - 1][n - 1];
    check_z(&det, limits, ctx)?;
    Ok(det)
}

/// 単模整数行列 $U \in GL_n(\mathbb{Z})$ の厳密整数逆行列 $U^{-1}$ を求める。
pub(super) fn invert_unimodular_z(
    u: &[Vec<BigInt>],
    limits: &ShigureLimits,
) -> Result<Vec<Vec<BigInt>>, SilenceReason> {
    let n = u.len();
    if n == 0 {
        return Ok(Vec::new());
    }
    let mut aug = Vec::with_capacity(n);
    for (i, row) in u.iter().enumerate() {
        let mut r: Vec<Rat> = row.iter().map(|x| Rat::from_int(x.clone())).collect();
        for j in 0..n {
            r.push(if i == j { Rat::one() } else { Rat::zero() });
        }
        aug.push(r);
    }
    let rref = rref_field(&aug, 2 * n, &Rat::zero()).map_err(map_algebra_err)?;
    if rref.rank != n {
        return Err(SilenceReason::FiniteEnumerationOutOfScope {
            detail: "matrix is not unimodular in invert_unimodular_z".to_owned(),
        });
    }
    let mut inv = zero_mat_z(n, n);
    for (inv_row, rref_row) in inv.iter_mut().zip(rref.matrix.iter()) {
        for (dst, entry) in inv_row.iter_mut().zip(rref_row[n..].iter()) {
            if !entry.den().is_one() {
                return Err(SilenceReason::FiniteEnumerationOutOfScope {
                    detail: "matrix inverse has non-integer entry in invert_unimodular_z"
                        .to_owned(),
                });
            }
            check_z(entry.num(), limits, "invert_unimodular_z")?;
            *dst = entry.num().clone();
        }
    }
    Ok(inv)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct FaddeevResult {
    /// $\det(tI - P) = \sum_{j=0}^b e_j t^j$ ($e_0, \dots, e_b$, $e_b = 1$).
    pub charpoly: Vec<BigInt>,
    pub rank: usize,
    pub det_prime: BigInt,
    pub p_poly: Vec<BigInt>,
    pub q_poly: Vec<BigInt>,
    pub cayley_hamilton_verified: bool,
}

/// 対称 PSD 整数行列 $P$ の特性多項式と補題 C.4 の $p(t), Q(t)$ を Faddeev–LeVerrier で計算する。
pub(super) fn charpoly_faddeev_leverrier(
    p_mat: &[Vec<BigInt>],
    limits: &ShigureLimits,
) -> Result<FaddeevResult, SilenceReason> {
    let b = p_mat.len();
    if b == 0 {
        return Ok(FaddeevResult {
            charpoly: vec![BigInt::one()],
            rank: 0,
            det_prime: BigInt::one(),
            p_poly: vec![BigInt::one()],
            q_poly: Vec::new(),
            cayley_hamilton_verified: true,
        });
    }
    let mut coeffs_desc = Vec::with_capacity(b + 1);
    coeffs_desc.push(BigInt::one());
    let mut b_cur = zero_mat_z(b, b);
    for k in 1..=b {
        crate::control::check_cancelled("faddeev_leverrier").map_err(map_algebra_err)?;
        let mut next_b = mat_mul_z(p_mat, &b_cur, b, limits, "faddeev P*B")?;
        let c_prev = &coeffs_desc[k - 1];
        for (i, row) in next_b.iter_mut().enumerate() {
            row[i] += c_prev;
        }
        let pb = mat_mul_z(p_mat, &next_b, b, limits, "faddeev P*B_k")?;
        let mut trace = BigInt::zero();
        for (i, row) in pb.iter().enumerate() {
            trace += &row[i];
        }
        let k_big = BigInt::from(k);
        let (quot, rem) = (-trace).div_rem(&k_big);
        if !rem.is_zero() {
            return Err(SilenceReason::FiniteEnumerationOutOfScope {
                detail: format!("Faddeev-LeVerrier trace not divisible by k={k}"),
            });
        }
        check_z(&quot, limits, "faddeev coeff")?;
        coeffs_desc.push(quot);
        b_cur = next_b;
    }

    // Cayley-Hamilton 検算: P * B_b + c_b * I_b == 0
    let mut final_m = mat_mul_z(p_mat, &b_cur, b, limits, "faddeev final CH")?;
    let c_b = &coeffs_desc[b];
    for (i, row) in final_m.iter_mut().enumerate() {
        row[i] += c_b;
    }
    let cayley_hamilton_verified = final_m.iter().flatten().all(BigInt::is_zero);

    let mut charpoly = coeffs_desc;
    charpoly.reverse(); // constant term first: e_0, ..., e_b

    let first_nonzero = charpoly.iter().position(|c| !c.is_zero()).unwrap_or(b);
    let rank = b - first_nonzero;
    let p_poly = charpoly[first_nonzero..].to_vec();
    let a0 = &p_poly[0];
    let sign_r = if rank.is_multiple_of(2) {
        BigInt::one()
    } else {
        -BigInt::one()
    };
    let det_prime = &sign_r * a0;
    if det_prime <= BigInt::zero() {
        return Err(SilenceReason::FiniteEnumerationOutOfScope {
            detail: format!("non-positive pseudo-determinant g_n={det_prime} for PSD matrix"),
        });
    }
    let sign_q = -&sign_r; // (-1)^{r+1}
    let q_poly: Vec<BigInt> = p_poly.iter().skip(1).map(|c| &sign_q * c).collect();

    Ok(FaddeevResult {
        charpoly,
        rank,
        det_prime,
        p_poly,
        q_poly,
        cayley_hamilton_verified,
    })
}

fn eval_mat_poly_vec(
    poly: &[BigInt],
    mat: &[Vec<BigInt>],
    vec: &[BigInt],
    limits: &ShigureLimits,
) -> Result<Vec<BigInt>, SilenceReason> {
    let dim = vec.len();
    if poly.is_empty() {
        return Ok(vec![BigInt::zero(); dim]);
    }
    let mut acc = vec![BigInt::zero(); dim];
    for coeff in poly.iter().rev() {
        let mut step = mat_vec_z(mat, &acc, limits, "eval_mat_poly_vec")?;
        for (i, v) in step.iter_mut().enumerate() {
            *v += coeff * &vec[i];
            check_z(v, limits, "eval_mat_poly_vec acc")?;
        }
        acc = step;
    }
    Ok(acc)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct LemmaC4Projection {
    pub faddeev: FaddeevResult,
    pub a_t: Vec<Vec<BigInt>>,
    pub p_mat: Vec<Vec<BigInt>>,
    pub u_vec: Vec<BigInt>,
    pub harmonic: Vec<Rat>,
    pub harmonic_norm_sq: Rat,
    pub rational_repair: Option<Vec<Rat>>,
    pub projection_verified: bool,
}

/// 既に計算済みの $P = A A^\top$ と $Q(P)$ を使って $u = A^\top Q(P) y$ を評価する。
pub(super) fn eval_q_lift_vec(
    a_t: &[Vec<BigInt>],
    p_mat: &[Vec<BigInt>],
    q_poly: &[BigInt],
    y: &[BigInt],
    limits: &ShigureLimits,
) -> Result<Vec<BigInt>, SilenceReason> {
    let q_y = eval_mat_poly_vec(q_poly, p_mat, y, limits)?;
    mat_vec_z(a_t, &q_y, limits, "lemma_c4 u=A^T Q(P) y")
}

/// 補題 C.4 による $g_n = \det'(A^\top A)$・$u = A^\top Q(P) z$・調和射影 $h_n(z)$ を計算・検算する。
pub(super) fn lemma_c4_eliminate_and_project(
    a: &[Vec<BigInt>],
    a_cols: usize,
    z: &[BigInt],
    limits: &ShigureLimits,
) -> Result<LemmaC4Projection, SilenceReason> {
    let b = a.len();
    let a_t = transpose_z(a, a_cols);
    let p_mat = mat_mul_z(a, &a_t, b, limits, "lemma_c4 P=AA^T")?;
    let faddeev = charpoly_faddeev_leverrier(&p_mat, limits)?;
    let q_z = eval_mat_poly_vec(&faddeev.q_poly, &p_mat, z, limits)?;
    let u_vec = mat_vec_z(&a_t, &q_z, limits, "lemma_c4 u=A^T Q(P) z")?;
    let a_u = mat_vec_z(a, &u_vec, limits, "lemma_c4 A*u")?;

    let mut harmonic = Vec::with_capacity(b);
    for i in 0..b {
        let z_i = Rat::from_int(z[i].clone());
        let im_i = Rat::new(a_u[i].clone(), faddeev.det_prime.clone()).ok_or_else(|| {
            SilenceReason::FiniteEnumerationOutOfScope {
                detail: "zero g_n denominator in lemma_c4 harmonic".to_owned(),
            }
        })?;
        let h_i = z_i.sub_ref(&im_i);
        limits
            .check_rat_bits(&h_i, "lemma_c4 harmonic")
            .map_err(map_algebra_err)?;
        harmonic.push(h_i);
    }

    // 検算 1: A^T h_n(z) == 0
    let mut at_h_zero = true;
    for row in &a_t {
        let mut dot = Rat::zero();
        for (a_val, h_val) in row.iter().zip(&harmonic) {
            dot = dot.add_ref(&Rat::from_int(a_val.clone()).mul_ref(h_val));
        }
        if !dot.coeff_is_zero() {
            at_h_zero = false;
            break;
        }
    }

    let harmonic_norm_sq = norm_sq_rat(&harmonic);
    let is_harmonic_zero = harmonic.iter().all(RingCoeff::coeff_is_zero);
    let rational_repair = if is_harmonic_zero {
        let mut sol = Vec::with_capacity(a_cols);
        for val in &u_vec {
            let q = Rat::new(val.clone(), faddeev.det_prime.clone()).ok_or_else(|| {
                SilenceReason::FiniteEnumerationOutOfScope {
                    detail: "zero g_n denominator in lemma_c4 rational_repair".to_owned(),
                }
            })?;
            limits
                .check_rat_bits(&q, "lemma_c4 rational_repair")
                .map_err(map_algebra_err)?;
            sol.push(q);
        }
        Some(sol)
    } else {
        None
    };

    // 検算 2: h_n(z) == 0 なら A * rational_repair == z、そうでなければ A*u == g_n * (z - h)
    let repair_ok = if let Some(sol) = &rational_repair {
        a.iter().zip(z).all(|(row, z_i)| {
            let mut dot = Rat::zero();
            for (c, s) in row.iter().zip(sol) {
                dot = dot.add_ref(&Rat::from_int(c.clone()).mul_ref(s));
            }
            dot == Rat::from_int(z_i.clone())
        })
    } else {
        true
    };

    Ok(LemmaC4Projection {
        projection_verified: faddeev.cayley_hamilton_verified && at_h_zero && repair_ok,
        faddeev,
        a_t,
        p_mat,
        u_vec,
        harmonic,
        harmonic_norm_sq,
        rational_repair,
    })
}

fn factor_error_limit(steps: usize, limits: &ShigureLimits) -> SilenceReason {
    SilenceReason::ResourceLimitExceeded {
        limit_name: "max_prime_factor_steps".to_owned(),
        limit: limits.max_prime_factor_steps as u64,
        observed: steps as u64,
        detail: format!(
            "prime factorization exceeded max_prime_factor_steps ({})",
            limits.max_prime_factor_steps
        ),
    }
}

fn pollard_rho_factor(
    n: &BigUint,
    steps: &mut usize,
    limits: &ShigureLimits,
) -> Result<BigUint, SilenceReason> {
    if n.is_even() {
        return Ok(BigUint::from(2u32));
    }
    let sq = n.sqrt();
    if &(&sq * &sq) == n {
        return Ok(sq);
    }
    for c_val in [1u32, 3, 5, 7, 11, 13, 17, 19, 23, 29] {
        let c = BigUint::from(c_val) % n;
        let mut x = BigUint::from(2u32) % n;
        let mut y = x.clone();
        let mut d = BigUint::one();
        while d.is_one() {
            *steps += 1;
            if *steps > limits.max_prime_factor_steps {
                return Err(factor_error_limit(*steps, limits));
            }
            x = ((&x * &x) + &c) % n;
            y = ((&y * &y) + &c) % n;
            y = ((&y * &y) + &c) % n;
            let diff = if x >= y { &x - &y } else { &y - &x };
            d = diff.gcd(n);
        }
        if &d < n {
            return Ok(d);
        }
    }
    Err(factor_error_limit(
        (*steps).max(limits.max_prime_factor_steps),
        limits,
    ))
}

/// 正整数 $g_n$ を素数冪 $g_n = \prod p^\alpha$ へ厳密分解し、全素数性と積一致を検算する。
pub(crate) fn factor_prime_powers(
    n_signed: &BigInt,
    limits: &ShigureLimits,
) -> Result<Vec<(BigUint, u32)>, SilenceReason> {
    let Some(mut rem) = n_signed.to_biguint() else {
        return Err(SilenceReason::FiniteEnumerationOutOfScope {
            detail: format!("g_n must be positive, got {n_signed}"),
        });
    };
    if rem.is_zero() {
        return Err(SilenceReason::FiniteEnumerationOutOfScope {
            detail: "g_n must be positive".to_owned(),
        });
    }
    let mut factors: Vec<BigUint> = Vec::new();
    let mut steps = 0usize;
    let trial_cap = if limits.max_prime_factor_steps == 0 {
        0
    } else {
        (limits.max_prime_factor_steps / 4).clamp(1, 10_000)
    };

    while rem.is_even() {
        factors.push(BigUint::from(2u32));
        rem >>= 1;
    }

    let mut d = BigUint::from(3u32);
    let two = BigUint::from(2u32);
    while &d * &d <= rem {
        if steps >= trial_cap {
            break;
        }
        steps += 1;
        if (&rem % &d).is_zero() {
            factors.push(d.clone());
            rem /= &d;
        } else {
            d += &two;
        }
    }

    let mut work = Vec::new();
    if rem > BigUint::one() {
        work.push(rem);
    }
    while let Some(cur) = work.pop() {
        if crate::control::is_prime_checked(&cur, "int_obs_factor_prime_powers")
            .map_err(map_algebra_err)?
        {
            factors.push(cur);
        } else {
            let sq = cur.sqrt();
            if (&sq * &sq) == cur {
                work.push(sq.clone());
                work.push(sq);
                continue;
            }
            let split = pollard_rho_factor(&cur, &mut steps, limits)?;
            let other = &cur / &split;
            work.push(split);
            work.push(other);
        }
    }

    factors.sort();
    let mut grouped: Vec<(BigUint, u32)> = Vec::new();
    for p in factors {
        if let Some((last_p, exp)) = grouped.last_mut()
            && *last_p == p
        {
            *exp += 1;
        } else {
            grouped.push((p, 1));
        }
    }
    let mut recon = BigUint::one();
    for (p, exp) in &grouped {
        if !crate::control::is_prime_checked(p, "int_obs_factor_verify")
            .map_err(map_algebra_err)?
        {
            return Err(SilenceReason::FiniteEnumerationOutOfScope {
                detail: format!("non-prime factor `{p}` encountered"),
            });
        }
        recon *= p.pow(*exp);
    }
    if BigInt::from(recon) != *n_signed {
        return Err(SilenceReason::FiniteEnumerationOutOfScope {
            detail: "prime power factorization product mismatch".to_owned(),
        });
    }
    Ok(grouped)
}

pub(super) struct PrimePowerSolveResult {
    pub solvable: bool,
    pub solution: Option<Vec<BigInt>>,
    pub residue_verified: bool,
}

fn mod_pos(a: &BigInt, m: &BigInt) -> BigInt {
    let r = a % m;
    if r.is_negative() { r + m } else { r }
}

fn valuation_mod(a: &BigInt, p: &BigInt, alpha: u32) -> (u32, BigInt) {
    let mut e = 0u32;
    let mut u = a.clone();
    while e < alpha && !u.is_zero() && (&u % p).is_zero() {
        u /= p;
        e += 1;
    }
    (e, u)
}

fn ext_gcd(a: &BigInt, b: &BigInt) -> (BigInt, BigInt, BigInt) {
    if b.is_zero() {
        if a.is_negative() {
            return (-a, -BigInt::one(), BigInt::zero());
        }
        return (a.clone(), BigInt::one(), BigInt::zero());
    }
    let (q, r) = a.div_rem(b);
    let (g, x, y) = ext_gcd(b, &r);
    (g, y.clone(), x - q * y)
}

fn inv_mod(a: &BigInt, m: &BigInt) -> Option<BigInt> {
    let (g, x, _) = ext_gcd(a, m);
    if g.is_one() {
        Some(mod_pos(&x, m))
    } else {
        None
    }
}

/// 局所環 $\mathbb{Z}/p^\alpha\mathbb{Z}$ 上で $A x \equiv z \pmod{p^\alpha}$ を直接解き検算する。
pub(super) fn solve_mod_prime_power(
    a_orig: &[Vec<BigInt>],
    a_cols: usize,
    z_orig: &[BigInt],
    p_u: &BigUint,
    alpha: u32,
) -> PrimePowerSolveResult {
    let rows = a_orig.len();
    let p = BigInt::from(p_u.clone());
    let modulus = p.pow(alpha);

    let mut d: Vec<Vec<BigInt>> = a_orig
        .iter()
        .map(|row| row.iter().map(|v| mod_pos(v, &modulus)).collect())
        .collect();
    let mut u = identity_mat_z(rows);
    let mut v = identity_mat_z(a_cols);
    let mut rhs: Vec<BigInt> = z_orig.iter().map(|val| mod_pos(val, &modulus)).collect();
    let mut diag_exps = Vec::new();

    let mut k = 0usize;
    while k < rows && k < a_cols {
        let mut best: Option<(u32, usize, usize)> = None;
        for (r, row) in d.iter().enumerate().skip(k) {
            for (c, val) in row.iter().enumerate().skip(k) {
                if val.is_zero() {
                    continue;
                }
                let (e, _) = valuation_mod(val, &p, alpha);
                if best.is_none_or(|(be, _, _)| e < be) {
                    best = Some((e, r, c));
                }
            }
        }
        let Some((e, pr, pc)) = best else {
            break;
        };
        d.swap(k, pr);
        u.swap(k, pr);
        rhs.swap(k, pr);
        for row in &mut d {
            row.swap(k, pc);
        }
        for row in &mut v {
            row.swap(k, pc);
        }

        let (e_check, unit) = valuation_mod(&d[k][k], &p, alpha);
        debug_assert_eq!(e, e_check);
        let Some(unit_inv) = inv_mod(&unit, &modulus) else {
            return PrimePowerSolveResult {
                solvable: false,
                solution: None,
                residue_verified: false,
            };
        };
        for val in &mut d[k] {
            *val = mod_pos(&(&*val * &unit_inv), &modulus);
        }
        for val in &mut u[k] {
            *val = mod_pos(&(&*val * &unit_inv), &modulus);
        }
        rhs[k] = mod_pos(&(&rhs[k] * &unit_inv), &modulus);

        let p_e = p.pow(e);
        for r in (k + 1)..rows {
            if d[r][k].is_zero() {
                continue;
            }
            let q = mod_pos(&(&d[r][k] / &p_e), &modulus);
            let piv_d = d[k].clone();
            for (dst, pv) in d[r].iter_mut().zip(&piv_d) {
                let sub = &q * pv;
                *dst = mod_pos(&(&*dst - &sub), &modulus);
            }
            let piv_u = u[k].clone();
            for (dst, pv) in u[r].iter_mut().zip(&piv_u) {
                let sub = &q * pv;
                *dst = mod_pos(&(&*dst - &sub), &modulus);
            }
            let r_sub = &q * &rhs[k];
            rhs[r] = mod_pos(&(&rhs[r] - &r_sub), &modulus);
        }
        for c in (k + 1)..a_cols {
            if d[k][c].is_zero() {
                continue;
            }
            let q = mod_pos(&(&d[k][c] / &p_e), &modulus);
            for row in &mut d {
                let sub = &q * &row[k];
                row[c] = mod_pos(&(&row[c] - &sub), &modulus);
            }
            for row in &mut v {
                let sub = &q * &row[k];
                row[c] = mod_pos(&(&row[c] - &sub), &modulus);
            }
        }
        diag_exps.push(e);
        k += 1;
    }

    let mut y = vec![BigInt::zero(); a_cols];
    for (i, &e) in diag_exps.iter().enumerate() {
        let p_e = p.pow(e);
        if !(&rhs[i] % &p_e).is_zero() {
            let lhs_ok = (0..a_cols).all(|c| {
                let col_dot: BigInt = (0..rows).map(|r| &u[i][r] * &a_orig[r][c]).sum();
                mod_pos(&col_dot, &p_e).is_zero()
            });
            let rhs_dot: BigInt = (0..rows).map(|r| &u[i][r] * &z_orig[r]).sum();
            let rhs_nonzero = !mod_pos(&rhs_dot, &p_e).is_zero();
            return PrimePowerSolveResult {
                solvable: false,
                solution: None,
                residue_verified: lhs_ok && rhs_nonzero,
            };
        }
        y[i] = mod_pos(&(&rhs[i] / &p_e), &modulus);
    }
    for (i, rhs_val) in rhs.iter().enumerate().skip(k) {
        if !rhs_val.is_zero() {
            let lhs_ok = (0..a_cols).all(|c| {
                let col_dot: BigInt = (0..rows).map(|r| &u[i][r] * &a_orig[r][c]).sum();
                mod_pos(&col_dot, &modulus).is_zero()
            });
            let rhs_dot: BigInt = (0..rows).map(|r| &u[i][r] * &z_orig[r]).sum();
            let rhs_nonzero = !mod_pos(&rhs_dot, &modulus).is_zero();
            return PrimePowerSolveResult {
                solvable: false,
                solution: None,
                residue_verified: lhs_ok && rhs_nonzero,
            };
        }
    }

    let x_sol: Vec<BigInt> = (0..a_cols)
        .map(|r| mod_pos(&dot_z(&v[r], &y), &modulus))
        .collect();
    let residue_verified = a_orig
        .iter()
        .zip(z_orig)
        .all(|(row, z_i)| mod_pos(&dot_z(row, &x_sol), &modulus) == mod_pos(z_i, &modulus));

    PrimePowerSolveResult {
        solvable: true,
        solution: Some(x_sol),
        residue_verified,
    }
}

/// 互いに素な法 $\{p_i^{\alpha_i}\}$ 上の解ベクトル列を中国剰余定理で $a_0 \pmod{g_n}$ へ統合する。
pub(super) fn crt_combine_vectors(
    congruences: &[(Vec<BigInt>, BigInt)],
    dim: usize,
    limits: &ShigureLimits,
) -> Result<Vec<BigInt>, SilenceReason> {
    let mut cur_vec = vec![BigInt::zero(); dim];
    let mut cur_mod = BigInt::one();
    for (res_vec, m_i) in congruences {
        let (g, s, _) = ext_gcd(&cur_mod, m_i);
        if !g.is_one() {
            return Err(SilenceReason::FiniteEnumerationOutOfScope {
                detail: "non-coprime moduli in CRT combination".to_owned(),
            });
        }
        let next_mod = &cur_mod * m_i;
        for (idx, cur_val) in cur_vec.iter_mut().enumerate() {
            let diff = &res_vec[idx] - &*cur_val;
            let step = (&diff * &s) % m_i;
            *cur_val = mod_pos(&(&*cur_val + &cur_mod * step), &next_mod);
            check_z(cur_val, limits, "crt_combine")?;
        }
        cur_mod = next_mod;
    }
    Ok(cur_vec)
}
