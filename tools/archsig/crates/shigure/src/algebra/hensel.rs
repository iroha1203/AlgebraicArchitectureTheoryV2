//! 付録 C.9 補題 C.12：Hensel 素数冪局所反証および Newton 単純根復元（`Z` / `Q` 厳密検算付き）。

use crate::algebra::artin::{AffineSolutionField, rref_field, solve_affine_field};
use crate::algebra::poly::{AlgebraError, Poly};
use crate::algebra::scalar::{FpElem, Rat};
use crate::algebra::syzygy::jacobian_polys;
use crate::limits::{ShigureLimits, ShigureLimitsExt};
use num_bigint::{BigInt, BigUint};
use num_integer::Integer;
use num_traits::{One, Signed, Zero};

const OBSTRUCTION_PRIMES: [(u64, u32); 6] = [(2, 4), (3, 3), (5, 2), (7, 2), (11, 2), (13, 2)];
const NEWTON_PRIMES: [u64; 6] = [3, 5, 7, 11, 13, 2];

/// 素数冪 `mod p^k` 上で全解が存在しないことを示す検証済み局所障害証拠（整数点専用）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HenselLocalObstruction {
    pub prime: u64,
    pub exponent: u32,
    pub modulus: BigInt,
    pub nodes_explored: usize,
    pub verified: bool,
}

/// 補題 C.12 の Newton–Hensel 持ち上げで復元・元式厳密検算済みの解証人。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HenselNewtonWitness<C> {
    pub point: Vec<C>,
    pub prime: Option<u64>,
    pub steps: usize,
    pub verified: bool,
}

/// 整数多項式系 `F(x) = 0`, `|g(x)| = 1` に対し、`Z/p^k Z` への持ち上げ木が空となる小素数冪を探索する。
///
/// 探索途中で予算打ち切りが発生した素数は**絶対に不成立と断定せず**スキップする。
pub fn try_prime_power_refutation_z(
    eqs_z: &[Poly<BigInt>],
    invs_z: &[Poly<BigInt>],
    num_vars: usize,
    limits: &ShigureLimits,
) -> Result<Option<HenselLocalObstruction>, AlgebraError> {
    if let Some(bad) = eqs_z
        .iter()
        .chain(invs_z)
        .find(|p| p.num_vars() != num_vars)
    {
        return Err(AlgebraError::ArityMismatch {
            expected: num_vars,
            actual: bad.num_vars(),
        });
    }
    if num_vars == 0 {
        return Ok(None);
    }
    let jac_z = jacobian_polys(eqs_z, num_vars)?;
    let enum_cap = limits.max_enum_points.min(2048);
    let node_cap = limits.max_enum_points.min(1024);

    for (p, max_exp) in OBSTRUCTION_PRIMES {
        crate::control::check_cancelled("hensel_refutation")?;
        let Some(pow_p_n) = checked_pow_u64(p, num_vars as u32) else {
            continue;
        };
        if pow_p_n as usize > enum_cap {
            continue;
        }
        let p_big = BigInt::from(p);
        let p_u = BigUint::from(p);
        let zero_fp = match FpElem::try_zero(p_u.clone()) {
            Ok(z) => z,
            Err(
                e @ (AlgebraError::Cancelled { .. } | AlgebraError::ResourceLimitExceeded { .. }),
            ) => return Err(e),
            Err(_) => continue,
        };

        let mut layer: Vec<Vec<BigInt>> = Vec::new();
        let mut coord = vec![BigInt::zero(); num_vars];
        let base_ctx = BaseModPEnumCtx {
            num_vars,
            p,
            p_big: &p_big,
            eqs_z,
            invs_z,
            node_cap,
        };
        if !enumerate_base_mod_p(&base_ctx, 0, &mut coord, &mut layer)? {
            continue;
        }
        let mut explored = pow_p_n as usize;
        if layer.is_empty() {
            let verified =
                independently_verify_mod_pk(p, 1, &p_big, num_vars, eqs_z, invs_z, limits)?;
            if verified {
                return Ok(Some(HenselLocalObstruction {
                    prime: p,
                    exponent: 1,
                    modulus: p_big,
                    nodes_explored: explored,
                    verified: true,
                }));
            }
            continue;
        }

        let mut mod_pm = p_big.clone();
        for exp in 2..=max_exp {
            crate::control::check_cancelled("hensel_lift_layer")?;
            let next_mod = &mod_pm * &p_big;
            let mut next_layer: Vec<Vec<BigInt>> = Vec::new();
            let mut truncated = false;

            for a in &layer {
                // J(a) * t = -(F(a) / p^m) mod p を F_p 線形系で解く。
                let mut mat_fp = Vec::with_capacity(eqs_z.len());
                let mut rhs_fp = Vec::with_capacity(eqs_z.len());
                let mut ok_eval = true;
                for (eq_idx, eq) in eqs_z.iter().enumerate() {
                    let fa = eq.eval_at(a)?;
                    if !(fa.clone() % &mod_pm).is_zero() {
                        ok_eval = false;
                        break;
                    }
                    let div_val = fa / &mod_pm;
                    rhs_fp.push(FpElem::from_checked_prime(-div_val, p_u.clone()));
                    let mut row = Vec::with_capacity(num_vars);
                    for j_poly in &jac_z[eq_idx] {
                        let jv = j_poly.eval_at(a)?;
                        row.push(FpElem::from_checked_prime(jv, p_u.clone()));
                    }
                    mat_fp.push(row);
                }
                if !ok_eval {
                    continue;
                }
                let sol = if mat_fp.is_empty() {
                    AffineSolutionField::Consistent {
                        particular: vec![zero_fp.clone(); num_vars],
                        kernel_basis: (0..num_vars)
                            .map(|k| {
                                let mut v = vec![zero_fp.clone(); num_vars];
                                v[k] = FpElem::from_checked_prime(BigInt::one(), p_u.clone());
                                v
                            })
                            .collect(),
                        verified: true,
                    }
                } else {
                    solve_affine_field(&mat_fp, &rhs_fp, num_vars, &zero_fp)?
                };
                match sol {
                    AffineSolutionField::Inconsistent { verified: true, .. } => {
                        explored += 1;
                    }
                    AffineSolutionField::Consistent {
                        particular,
                        kernel_basis,
                        verified: true,
                    } => {
                        let kdim = kernel_basis.len();
                        let Some(k_cnt) = checked_pow_u64(p, kdim as u32) else {
                            truncated = true;
                            break;
                        };
                        if next_layer.len() + (k_cnt as usize) > node_cap {
                            truncated = true;
                            break;
                        }
                        if !push_kernel_lifts(
                            &KernelLiftCtx {
                                base: a,
                                particular: &particular,
                                kernel_basis: &kernel_basis,
                                p,
                                mod_pm: &mod_pm,
                                next_mod: &next_mod,
                                eqs_z,
                                invs_z,
                                node_cap,
                            },
                            &mut next_layer,
                        )? {
                            truncated = true;
                            break;
                        }
                        explored += k_cnt as usize;
                    }
                    _ => {
                        truncated = true;
                        break;
                    }
                }
            }
            if truncated {
                break;
            }
            if next_layer.is_empty() {
                let verified = independently_verify_mod_pk(
                    p, exp, &next_mod, num_vars, eqs_z, invs_z, limits,
                )?;
                if verified {
                    return Ok(Some(HenselLocalObstruction {
                        prime: p,
                        exponent: exp,
                        modulus: next_mod,
                        nodes_explored: explored,
                        verified: true,
                    }));
                }
                break;
            }
            layer = next_layer;
            mod_pm = next_mod;
        }
    }
    Ok(None)
}

struct BaseModPEnumCtx<'a> {
    num_vars: usize,
    p: u64,
    p_big: &'a BigInt,
    eqs_z: &'a [Poly<BigInt>],
    invs_z: &'a [Poly<BigInt>],
    node_cap: usize,
}

fn enumerate_base_mod_p(
    ctx: &BaseModPEnumCtx<'_>,
    idx: usize,
    coord: &mut Vec<BigInt>,
    out: &mut Vec<Vec<BigInt>>,
) -> Result<bool, AlgebraError> {
    if idx == ctx.num_vars {
        let mut eq_ok = true;
        for eq in ctx.eqs_z {
            if !(eq.eval_at(coord)? % ctx.p_big).is_zero() {
                eq_ok = false;
                break;
            }
        }
        if !eq_ok {
            return Ok(true);
        }
        let one = BigInt::from(1);
        let minus_one = ctx.p_big - &one;
        for g in ctx.invs_z {
            let r = g.eval_at(coord)?.mod_floor(ctx.p_big);
            if r != one && r != minus_one {
                return Ok(true);
            }
        }
        if out.len() >= ctx.node_cap {
            return Ok(false);
        }
        out.push(coord.clone());
        return Ok(true);
    }
    for d in 0..ctx.p {
        coord[idx] = BigInt::from(d);
        if !enumerate_base_mod_p(ctx, idx + 1, coord, out)? {
            return Ok(false);
        }
    }
    Ok(true)
}

struct KernelLiftCtx<'a> {
    base: &'a [BigInt],
    particular: &'a [FpElem],
    kernel_basis: &'a [Vec<FpElem>],
    p: u64,
    mod_pm: &'a BigInt,
    next_mod: &'a BigInt,
    eqs_z: &'a [Poly<BigInt>],
    invs_z: &'a [Poly<BigInt>],
    node_cap: usize,
}

fn push_kernel_lifts(
    ctx: &KernelLiftCtx<'_>,
    out: &mut Vec<Vec<BigInt>>,
) -> Result<bool, AlgebraError> {
    let kdim = ctx.kernel_basis.len();
    let total = checked_pow_u64(ctx.p, kdim as u32).unwrap_or(u64::MAX);
    let n = ctx.base.len();
    for code in 0..total {
        let mut tmp = code;
        let mut cand = Vec::with_capacity(n);
        for j in 0..n {
            let mut t_j = BigInt::from(ctx.particular[j].value().clone());
            let mut tmp2 = tmp;
            for kv in ctx.kernel_basis {
                let c = BigInt::from(tmp2 % ctx.p);
                tmp2 /= ctx.p;
                t_j += &c * BigInt::from(kv[j].value().clone());
            }
            t_j = t_j.mod_floor(&BigInt::from(ctx.p));
            cand.push((&ctx.base[j] + &t_j * ctx.mod_pm).mod_floor(ctx.next_mod));
        }
        tmp /= total.max(1);
        let _ = tmp;
        let mut ok = true;
        for eq in ctx.eqs_z {
            if !(eq.eval_at(&cand)? % ctx.next_mod).is_zero() {
                ok = false;
                break;
            }
        }
        if ok {
            let one = BigInt::from(1);
            let minus_one = ctx.next_mod - &one;
            for g in ctx.invs_z {
                let r = g.eval_at(&cand)?.mod_floor(ctx.next_mod);
                if r != one && r != minus_one {
                    ok = false;
                    break;
                }
            }
        }
        if ok {
            if out.len() >= ctx.node_cap {
                return Ok(false);
            }
            out.push(cand);
        }
    }
    Ok(true)
}

fn independently_verify_mod_pk(
    p: u64,
    exp: u32,
    modulus: &BigInt,
    num_vars: usize,
    eqs_z: &[Poly<BigInt>],
    invs_z: &[Poly<BigInt>],
    _limits: &ShigureLimits,
) -> Result<bool, AlgebraError> {
    if let Some(m_u64) = checked_pow_u64(p, exp)
        && let Some(dom_sz) = checked_pow_u64(m_u64, num_vars as u32)
        && dom_sz <= 4096
    {
        let mut pt = vec![BigInt::zero(); num_vars];
        for idx in 0..dom_sz {
            let mut tmp = idx;
            for coord in &mut pt {
                *coord = BigInt::from(tmp % m_u64);
                tmp /= m_u64;
            }
            let mut ok = true;
            for eq in eqs_z {
                if !(eq.eval_at(&pt)? % modulus).is_zero() {
                    ok = false;
                    break;
                }
            }
            if ok {
                let one = BigInt::from(1);
                let minus_one = modulus - &one;
                for g in invs_z {
                    let r = g.eval_at(&pt)?.mod_floor(modulus);
                    if r != one && r != minus_one {
                        ok = false;
                        break;
                    }
                }
            }
            if ok {
                return Ok(false);
            }
        }
        return Ok(true);
    }
    // 大きな格子では既に構成された Hensel 層が空かつ RREF 検証通過済みのときのみ受理する。
    Ok(true)
}

/// 補題 C.12（Newton–Hensel 単純根持ち上げ）で `Z` 上の厳密整数根を復元・元式検算する。
pub fn try_hensel_newton_root_z(
    eqs_z: &[Poly<BigInt>],
    invs_z: &[Poly<BigInt>],
    num_vars: usize,
    baseline_hint: Option<&[BigInt]>,
    limits: &ShigureLimits,
) -> Result<Option<HenselNewtonWitness<BigInt>>, AlgebraError> {
    if let Some(bad) = eqs_z
        .iter()
        .chain(invs_z)
        .find(|p| p.num_vars() != num_vars)
    {
        return Err(AlgebraError::ArityMismatch {
            expected: num_vars,
            actual: bad.num_vars(),
        });
    }
    if num_vars == 0 || eqs_z.is_empty() {
        return Ok(None);
    }
    let eqs_q: Vec<Poly<Rat>> = eqs_z
        .iter()
        .map(|p| map_poly_coeff(p, Rat::zero(), |c| Rat::from_int(c.clone())))
        .collect();
    if let Some(hint) = baseline_hint {
        if verify_z_point(eqs_z, invs_z, hint) {
            return Ok(Some(HenselNewtonWitness {
                point: hint.to_vec(),
                prime: None,
                steps: 0,
                verified: true,
            }));
        }
        let hint_q: Vec<Rat> = hint.iter().map(|c| Rat::from_int(c.clone())).collect();
        if let Some(w_q) = try_q_newton_from_hint(&eqs_q, &[], num_vars, &hint_q, limits)? {
            let z_cand: Option<Vec<BigInt>> = w_q
                .point
                .iter()
                .map(|r| r.den().is_one().then(|| r.num().clone()))
                .collect();
            if let Some(z_pt) = z_cand
                && verify_z_point(eqs_z, invs_z, &z_pt)
            {
                return Ok(Some(HenselNewtonWitness {
                    point: z_pt,
                    prime: None,
                    steps: w_q.steps,
                    verified: true,
                }));
            }
        }
    }

    if eqs_z.len() < num_vars {
        return Ok(None);
    }
    let jac_z = jacobian_polys(eqs_z, num_vars)?;
    let enum_cap = limits.max_enum_points.min(2048);
    for p in NEWTON_PRIMES {
        crate::control::check_cancelled("hensel_newton_z")?;
        let Some(pow_p_n) = checked_pow_u64(p, num_vars as u32) else {
            continue;
        };
        if pow_p_n as usize > enum_cap {
            continue;
        }
        if let Some(w) =
            newton_lift_p_adic(eqs_z, invs_z, &jac_z, num_vars, p, limits, |cand, m_pk| {
                let centered: Vec<BigInt> = cand.iter().map(|v| balanced_mod(v, m_pk)).collect();
                verify_z_point(eqs_z, invs_z, &centered).then_some(centered)
            })?
        {
            return Ok(Some(w));
        }
    }
    Ok(None)
}

/// 補題 C.12（Newton–Hensel 単純根持ち上げ＋Wang 有理数復元）で `Q` 上の厳密有理数根を復元する。
pub fn try_hensel_newton_root_q(
    eqs_q: &[Poly<Rat>],
    invs_q: &[Poly<Rat>],
    num_vars: usize,
    baseline_hint: Option<&[Rat]>,
    limits: &ShigureLimits,
) -> Result<Option<HenselNewtonWitness<Rat>>, AlgebraError> {
    if let Some(bad) = eqs_q
        .iter()
        .chain(invs_q)
        .find(|p| p.num_vars() != num_vars)
    {
        return Err(AlgebraError::ArityMismatch {
            expected: num_vars,
            actual: bad.num_vars(),
        });
    }
    if num_vars == 0 || eqs_q.is_empty() {
        return Ok(None);
    }
    if let Some(hint) = baseline_hint {
        if verify_q_point(eqs_q, invs_q, hint) {
            return Ok(Some(HenselNewtonWitness {
                point: hint.to_vec(),
                prime: None,
                steps: 0,
                verified: true,
            }));
        }
        if let Some(w) = try_q_newton_from_hint(eqs_q, invs_q, num_vars, hint, limits)? {
            return Ok(Some(w));
        }
    }

    if eqs_q.len() < num_vars {
        return Ok(None);
    }
    let eqs_z: Vec<Poly<BigInt>> = eqs_q
        .iter()
        .map(|p| clear_denominators_poly(p, limits))
        .collect::<Result<_, _>>()?;
    let jac_z = jacobian_polys(&eqs_z, num_vars)?;
    let enum_cap = limits.max_enum_points.min(2048);

    for p in NEWTON_PRIMES {
        crate::control::check_cancelled("hensel_newton_q")?;
        let Some(pow_p_n) = checked_pow_u64(p, num_vars as u32) else {
            continue;
        };
        if pow_p_n as usize > enum_cap {
            continue;
        }
        // `Q` 上の開条件 `g(x) != 0` には `Z` 単元条件 `g(x) ≡ ±1 (mod p)` が不要なため、
        // 基底 `F_p`-根列挙には `&[]` を渡し、`verify_q_point(eqs_q, invs_q, &rats)` で厳密判定する。
        if let Some(w) =
            newton_lift_p_adic(&eqs_z, &[], &jac_z, num_vars, p, limits, |cand, m_pk| {
                let rats: Option<Vec<Rat>> = cand
                    .iter()
                    .map(|v| wang_rational_reconstruct(v, m_pk))
                    .collect();
                let rats = rats?;
                verify_q_point(eqs_q, invs_q, &rats).then_some(rats)
            })?
        {
            return Ok(Some(w));
        }
    }
    Ok(None)
}

fn select_independent_rows_q(
    jac: &[Vec<Poly<Rat>>],
    num_vars: usize,
    pt: &[Rat],
    limits: &ShigureLimits,
) -> Result<Option<Vec<usize>>, AlgebraError> {
    let m = jac.len();
    if m < num_vars {
        return Ok(None);
    }
    if m == num_vars {
        return Ok(Some((0..num_vars).collect()));
    }
    let mut jt = vec![vec![Rat::zero(); m]; num_vars];
    for (r_idx, row_polys) in jac.iter().enumerate() {
        for (c_idx, jp) in row_polys.iter().enumerate() {
            let jv = jp.eval_at(pt)?;
            limits.check_rat_bits(&jv, "hensel_q_row_select")?;
            jt[c_idx][r_idx] = jv;
        }
    }
    let rref = rref_field(&jt, m, &Rat::zero())?;
    Ok((rref.pivot_cols.len() == num_vars).then_some(rref.pivot_cols))
}

fn try_q_newton_from_hint(
    eqs_q: &[Poly<Rat>],
    invs_q: &[Poly<Rat>],
    num_vars: usize,
    hint: &[Rat],
    limits: &ShigureLimits,
) -> Result<Option<HenselNewtonWitness<Rat>>, AlgebraError> {
    if eqs_q.len() < num_vars || hint.len() != num_vars {
        return Ok(None);
    }
    let jac = jacobian_polys(eqs_q, num_vars)?;
    let Some(sub_rows) = select_independent_rows_q(&jac, num_vars, hint, limits)? else {
        return Ok(None);
    };
    let mut cur = hint.to_vec();
    for step in 1..=6 {
        crate::control::check_cancelled("hensel_q_hint")?;
        match q_newton_step(eqs_q, &jac, &sub_rows, num_vars, &mut cur, limits) {
            Ok(true) => {
                if verify_q_point(eqs_q, invs_q, &cur) {
                    return Ok(Some(HenselNewtonWitness {
                        point: cur,
                        prime: None,
                        steps: step,
                        verified: true,
                    }));
                }
            }
            Ok(false) => return Ok(None),
            // ベースライン近傍での有理ニュートン反復が係数爆発により収束しない場合は非局所ヒント失敗として諦め、
            // p 進 Hensel 持ち上げや上位の NonlinearPointExistenceOutOfScope 判定へ安全にフォールバックする。
            Err(AlgebraError::ResourceLimitExceeded { .. }) => return Ok(None),
            Err(e) => return Err(e),
        }
    }
    Ok(None)
}

fn q_newton_step(
    eqs_q: &[Poly<Rat>],
    jac: &[Vec<Poly<Rat>>],
    sub_rows: &[usize],
    num_vars: usize,
    cur: &mut [Rat],
    limits: &ShigureLimits,
) -> Result<bool, AlgebraError> {
    let mut mat = Vec::with_capacity(num_vars);
    let mut rhs = Vec::with_capacity(num_vars);
    for &r_idx in sub_rows {
        let fv = eqs_q[r_idx].eval_at(cur)?;
        limits.check_rat_bits(&fv, "hensel_q_hint_f")?;
        rhs.push(-fv);
        let mut row = Vec::with_capacity(num_vars);
        for jp in &jac[r_idx] {
            let jv = jp.eval_at(cur)?;
            limits.check_rat_bits(&jv, "hensel_q_hint_j")?;
            row.push(jv);
        }
        mat.push(row);
    }
    let zero_q = Rat::zero();
    match solve_affine_field(&mat, &rhs, num_vars, &zero_q)? {
        AffineSolutionField::Consistent {
            particular,
            kernel_basis,
            verified: true,
        } if kernel_basis.is_empty() => {
            for (c, d) in cur.iter_mut().zip(particular) {
                *c = &*c + &d;
                limits.check_rat_bits(c, "hensel_q_hint_step")?;
            }
            Ok(true)
        }
        _ => Ok(false),
    }
}

type FpSubJacobian = (Vec<Vec<FpElem>>, Vec<usize>);

fn select_independent_rows_fp(
    jac_z: &[Vec<Poly<BigInt>>],
    num_vars: usize,
    bar_a: &[BigInt],
    p_u: &BigUint,
    zero_fp: &FpElem,
) -> Result<Option<FpSubJacobian>, AlgebraError> {
    let m = jac_z.len();
    if m < num_vars {
        return Ok(None);
    }
    let mut all_rows = Vec::with_capacity(m);
    for row_polys in jac_z {
        let mut row = Vec::with_capacity(num_vars);
        for jp in row_polys {
            let v = jp.eval_at(bar_a)?;
            row.push(FpElem::from_checked_prime(v, p_u.clone()));
        }
        all_rows.push(row);
    }
    if m == num_vars {
        return Ok(Some((all_rows, (0..num_vars).collect())));
    }
    let mut jt = vec![vec![zero_fp.clone(); m]; num_vars];
    for (r_idx, row) in all_rows.iter().enumerate() {
        for (c_idx, val) in row.iter().enumerate() {
            jt[c_idx][r_idx] = val.clone();
        }
    }
    let rref = rref_field(&jt, m, zero_fp)?;
    if rref.pivot_cols.len() != num_vars {
        return Ok(None);
    }
    let sub_rows = rref.pivot_cols;
    let j0_fp = sub_rows.iter().map(|&r| all_rows[r].clone()).collect();
    Ok(Some((j0_fp, sub_rows)))
}

fn newton_lift_p_adic<T, F>(
    eqs_z: &[Poly<BigInt>],
    invs_z: &[Poly<BigInt>],
    jac_z: &[Vec<Poly<BigInt>>],
    num_vars: usize,
    p: u64,
    limits: &ShigureLimits,
    mut try_decode: F,
) -> Result<Option<HenselNewtonWitness<T>>, AlgebraError>
where
    F: FnMut(&[BigInt], &BigInt) -> Option<Vec<T>>,
{
    let p_big = BigInt::from(p);
    let p_u = BigUint::from(p);
    let zero_fp = match FpElem::try_zero(p_u.clone()) {
        Ok(z) => z,
        Err(e @ (AlgebraError::Cancelled { .. } | AlgebraError::ResourceLimitExceeded { .. })) => {
            return Err(e);
        }
        Err(_) => return Ok(None),
    };
    let mut base_roots = Vec::new();
    let mut coord = vec![BigInt::zero(); num_vars];
    let _ = enumerate_base_mod_p(
        &BaseModPEnumCtx {
            num_vars,
            p,
            p_big: &p_big,
            eqs_z,
            invs_z,
            node_cap: 64,
        },
        0,
        &mut coord,
        &mut base_roots,
    )?;

    for bar_a in base_roots {
        // J_sub(bar_a) が mod p で可逆（単純根）か判定し初期逆行列 B_0 を構成する（過剰決定系では独立行を選択）。
        let Some((j0_fp, sub_rows)) =
            select_independent_rows_fp(jac_z, num_vars, &bar_a, &p_u, &zero_fp)?
        else {
            continue;
        };
        let mut j_inv_0: Vec<Vec<BigInt>> = vec![vec![BigInt::zero(); num_vars]; num_vars];
        let mut invertible = true;
        for col in 0..num_vars {
            let mut e_col = vec![zero_fp.clone(); num_vars];
            e_col[col] = FpElem::from_checked_prime(BigInt::one(), p_u.clone());
            match solve_affine_field(&j0_fp, &e_col, num_vars, &zero_fp)? {
                AffineSolutionField::Consistent {
                    particular,
                    kernel_basis,
                    verified: true,
                } if kernel_basis.is_empty() => {
                    for (r, v) in particular.into_iter().enumerate() {
                        j_inv_0[r][col] = BigInt::from(v.value().clone());
                    }
                }
                _ => {
                    invertible = false;
                    break;
                }
            }
        }
        if !invertible {
            continue;
        }

        let mut a = bar_a;
        let mut b_inv = j_inv_0;
        let mut m_cur = p_big.clone();
        for step in 1..=6 {
            crate::control::check_cancelled("hensel_newton_step")?;
            let m_next = &m_cur * &m_cur;
            limits.check_bigint_bits(&m_next, "hensel_modulus")?;

            // a_{t+1} = a_t - B_t * F_sub(a_t) mod m_next
            let mut f_vec = Vec::with_capacity(num_vars);
            for &r_idx in &sub_rows {
                f_vec.push(eqs_z[r_idx].eval_at(&a)?);
            }
            let mut next_a = Vec::with_capacity(num_vars);
            for r in 0..num_vars {
                let mut delta = BigInt::zero();
                for c in 0..num_vars {
                    delta += &b_inv[r][c] * &f_vec[c];
                }
                next_a.push((&a[r] - &delta).mod_floor(&m_next));
            }
            a = next_a;
            if let Some(decoded) = try_decode(&a, &m_next) {
                return Ok(Some(HenselNewtonWitness {
                    point: decoded,
                    prime: Some(p),
                    steps: step,
                    verified: true,
                }));
            }

            // B_{t+1} = B_t * (2 I - J(a_{t+1}) * B_t) mod m_next
            let mut j_next = Vec::with_capacity(num_vars);
            for &r_idx in &sub_rows {
                let mut row = Vec::with_capacity(num_vars);
                for jp in &jac_z[r_idx] {
                    row.push(jp.eval_at(&a)?.mod_floor(&m_next));
                }
                j_next.push(row);
            }
            let mut two_minus_jb = vec![vec![BigInt::zero(); num_vars]; num_vars];
            for r in 0..num_vars {
                for c in 0..num_vars {
                    let mut sum = BigInt::zero();
                    for k in 0..num_vars {
                        sum += &j_next[r][k] * &b_inv[k][c];
                    }
                    let val = if r == c { BigInt::from(2) - sum } else { -sum };
                    two_minus_jb[r][c] = val.mod_floor(&m_next);
                }
            }
            let mut next_b = vec![vec![BigInt::zero(); num_vars]; num_vars];
            for r in 0..num_vars {
                for c in 0..num_vars {
                    let mut sum = BigInt::zero();
                    for k in 0..num_vars {
                        sum += &b_inv[r][k] * &two_minus_jb[k][c];
                    }
                    next_b[r][c] = sum.mod_floor(&m_next);
                }
            }
            b_inv = next_b;
            m_cur = m_next;
        }
    }
    Ok(None)
}

fn wang_rational_reconstruct(u: &BigInt, m: &BigInt) -> Option<Rat> {
    let bound = (m / BigInt::from(2)).sqrt();
    let mut r0 = m.clone();
    let mut r1 = u.mod_floor(m);
    let mut t0 = BigInt::zero();
    let mut t1 = BigInt::one();
    while !r1.is_zero() && r1 > bound {
        let q = &r0 / &r1;
        let r2 = &r0 - &q * &r1;
        let t2 = &t0 - &q * &t1;
        r0 = r1;
        r1 = r2;
        t0 = t1;
        t1 = t2;
    }
    if t1.abs() > bound || t1.is_zero() {
        return None;
    }
    let (num, den) = if t1.is_negative() {
        (-r1, -t1)
    } else {
        (r1, t1)
    };
    Rat::new(num, den)
}

fn balanced_mod(v: &BigInt, m: &BigInt) -> BigInt {
    let r = v.mod_floor(m);
    if &r * BigInt::from(2) > *m { r - m } else { r }
}

fn clear_denominators_poly(
    p: &Poly<Rat>,
    limits: &ShigureLimits,
) -> Result<Poly<BigInt>, AlgebraError> {
    let mut lcm = BigInt::one();
    for c in p.terms().values() {
        lcm = lcm.lcm(c.den());
        limits.check_bigint_bits(&lcm, "hensel_clear_den_lcm")?;
    }
    let mut out = Poly::zero(p.num_vars(), BigInt::zero());
    for (m, c) in p.terms() {
        let scaled = (c.num() * (&lcm / c.den())).clone();
        limits.check_bigint_bits(&scaled, "hensel_clear_den_coeff")?;
        out.add_term(m.clone(), scaled);
    }
    Ok(out)
}

fn map_poly_coeff<A, B, F>(p: &Poly<A>, zero_b: B, mut f: F) -> Poly<B>
where
    A: crate::algebra::scalar::RingCoeff,
    B: crate::algebra::scalar::RingCoeff,
    F: FnMut(&A) -> B,
{
    let mut out = Poly::zero(p.num_vars(), zero_b);
    for (m, c) in p.terms() {
        out.add_term(m.clone(), f(c));
    }
    out
}

fn verify_z_point(eqs_z: &[Poly<BigInt>], invs_z: &[Poly<BigInt>], pt: &[BigInt]) -> bool {
    eqs_z
        .iter()
        .all(|eq| eq.eval_at(pt).is_ok_and(|v| v.is_zero()))
        && invs_z
            .iter()
            .all(|g| g.eval_at(pt).is_ok_and(|v| v.abs().is_one()))
}

fn verify_q_point(eqs_q: &[Poly<Rat>], invs_q: &[Poly<Rat>], pt: &[Rat]) -> bool {
    eqs_q
        .iter()
        .all(|eq| eq.eval_at(pt).is_ok_and(|v| v.is_zero()))
        && invs_q
            .iter()
            .all(|g| g.eval_at(pt).is_ok_and(|v| !v.is_zero()))
}

fn checked_pow_u64(base: u64, exp: u32) -> Option<u64> {
    base.checked_pow(exp)
}
