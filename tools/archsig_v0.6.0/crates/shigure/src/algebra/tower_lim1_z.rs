//! AAT 第13章 §13.3–13.5 整数環 $\mathbb{Z}$ 上の反復連接塔解析（Mittag–Leffler / $p$-進 Čech 捩れ障害 / 単模一意延長）。

use super::tower_lim1::{
    PeriodicTowerSpec, TowerLim1Report, TowerLim1Status, compose_period, convert_step_z, i_minus_m,
    identity_mat_ring, mat_mul_ring, mat_vec_ring, unimodular_nonperiodic_report,
    verify_finite_stages, verify_fitting_stable_image_injective_field,
    verify_non_uniqueness_witness, verify_periodic_cycle,
};
use crate::algebra::linear::{
    AffineSolutionQ, AffineSolutionZ, smith_normal_form_z_with_limits, solve_affine_q,
    solve_affine_z_with_limits,
};
use crate::algebra::poly::AlgebraError;
use crate::algebra::scalar::{Rat, RingCoeff};
use crate::algebra::syzygy::FieldCoeff;
use crate::ir::provenance::MathClause;
use crate::ir::term::CoeffDomain;
use crate::limits::ShigureLimits;
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};

pub(super) fn analyze_z_tower(
    spec: &PeriodicTowerSpec,
    limits: &ShigureLimits,
) -> Result<TowerLim1Report, AlgebraError> {
    let d = spec.stage_dim;
    let period = spec.period_steps.len();
    let zero = BigInt::zero();
    let mut mats = Vec::with_capacity(period);
    let mut forcings = Vec::with_capacity(period);
    for st in &spec.period_steps {
        let (m, f) = convert_step_z(st)?;
        mats.push(m);
        forcings.push(f);
    }

    let check_n = (period + 2).max(4);
    let (stages_checked, finite_ok, finite_verified) =
        verify_finite_stages(&mats, &forcings, d, &zero, check_n, limits)?;
    let (m_per, a_per) = compose_period(&mats, &forcings, d, &zero, limits)?;
    let ml_holds = z_mittag_leffler_holds(&m_per, d, limits)?;
    let steps_unimodular = check_unimodular_steps_z(&mats, d, limits)?;

    let i_minus = i_minus_m(&m_per, d, &zero);
    if let AffineSolutionZ::Consistent { particular, .. } =
        solve_affine_z_with_limits(&i_minus, &a_per, d, limits)?
    {
        let (cycle, base_ok) =
            verify_periodic_cycle(&mats, &forcings, &particular, d, &zero, limits)?;
        let periodic_fmt: Vec<Vec<String>> = cycle
            .iter()
            .map(|v| v.iter().map(ToString::to_string).collect())
            .collect();
        let mut pow_d = identity_mat_ring(d, &zero);
        for _ in 0..d {
            pow_d = mat_mul_ring(&pow_d, &m_per, d, &zero, limits)?;
        }
        let pow_d_zero = pow_d.iter().all(|r| r.iter().all(|v| v.is_zero()));
        let z_singleton_contraction = d == 1 && m_per[0][0].abs() > BigInt::one();

        let (det_stage, unique, non_uniq, verified) = if spec.free_tail_dim > 0 {
            let mut a: Vec<String> = particular.iter().map(ToString::to_string).collect();
            let mut b = a.clone();
            a.extend(vec!["0".to_owned(); spec.free_tail_dim]);
            b.extend(vec!["1".to_owned(); spec.free_tail_dim]);
            let witness_ok = verify_non_uniqueness_witness(&a, &b, d, spec.free_tail_dim, base_ok);
            (None, false, Some((a, b)), witness_ok)
        } else {
            let m_per_q: Vec<Vec<Rat>> = m_per
                .iter()
                .map(|r| r.iter().map(|v| Rat::from_int(v.clone())).collect())
                .collect();
            let unique_cert = (ml_holds && steps_unimodular)
                || pow_d_zero
                || z_singleton_contraction
                || verify_fitting_stable_image_injective_field(&m_per_q, d, &Rat::zero(), limits)?;
            if unique_cert {
                (Some(0), true, None, base_ok && unique_cert)
            } else {
                return Ok(TowerLim1Report {
                    domain: CoeffDomain::Z,
                    stage_dim: d,
                    period,
                    degreewise_surjective: true,
                    finite_stages_checked: stages_checked,
                    finite_stages_solvable: finite_ok,
                    finite_stage_witnesses_verified: finite_verified,
                    mittag_leffler_holds: ml_holds,
                    lim1_status: TowerLim1Status::Undetermined {
                        detail: "Z periodic tower has a periodic solution but unique extension from stage 0 could not be certified"
                            .to_owned(),
                    },
                    math_clauses: vec![MathClause::AatCh13Thm13Dot5, MathClause::AatAppCSecCDot4],
                });
            }
        };
        let mut clauses = vec![MathClause::AatCh13Thm13Dot5, MathClause::AatAppCSecCDot4];
        clauses.push(if unique {
            MathClause::AatCh13Prop13Dot9
        } else {
            MathClause::AatCh13Prop13Dot7
        });
        return Ok(TowerLim1Report {
            domain: CoeffDomain::Z,
            stage_dim: d,
            period,
            degreewise_surjective: true,
            finite_stages_checked: stages_checked,
            finite_stages_solvable: finite_ok,
            finite_stage_witnesses_verified: finite_verified,
            mittag_leffler_holds: ml_holds,
            lim1_status: TowerLim1Status::VanishesGlobalExists {
                periodic_solution: periodic_fmt,
                finite_determination_stage: det_stage,
                unique_global_extension: unique,
                non_uniqueness_witness: non_uniq,
                verified,
            },
            math_clauses: clauses,
        });
    }

    if !ml_holds && let Some(obs) = try_detect_z_lim1_obstruction(&m_per, &a_per, d, limits)? {
        return Ok(TowerLim1Report {
            domain: CoeffDomain::Z,
            stage_dim: d,
            period,
            degreewise_surjective: true,
            finite_stages_checked: stages_checked,
            finite_stages_solvable: finite_ok,
            finite_stage_witnesses_verified: finite_verified,
            mittag_leffler_holds: false,
            lim1_status: obs,
            math_clauses: vec![
                MathClause::AatCh13Thm13Dot5,
                MathClause::AatCh13Prop13Dot7,
                MathClause::AatAppCSecCDot4,
            ],
        });
    }

    if steps_unimodular && finite_verified {
        let forward_ok = verify_forward_unimodular_period_z(&mats, &forcings, d, limits)?;
        let det_stage = (ml_holds && spec.free_tail_dim == 0).then_some(0);
        return Ok(unimodular_nonperiodic_report(
            CoeffDomain::Z,
            d,
            period,
            stages_checked,
            finite_ok,
            finite_verified,
            forward_ok,
            det_stage,
            spec.free_tail_dim,
        ));
    }

    Ok(TowerLim1Report {
        domain: CoeffDomain::Z,
        stage_dim: d,
        period,
        degreewise_surjective: true,
        finite_stages_checked: stages_checked,
        finite_stages_solvable: finite_ok,
        finite_stage_witnesses_verified: finite_verified,
        mittag_leffler_holds: ml_holds,
        lim1_status: TowerLim1Status::Undetermined {
            detail: "Z periodic tower could not establish a global periodic extension or certified lim1 obstruction"
                .to_owned(),
        },
        math_clauses: vec![MathClause::AatCh13Thm13Dot5, MathClause::AatAppCSecCDot4],
    })
}

fn z_mittag_leffler_holds(
    m_per: &[Vec<BigInt>],
    d: usize,
    limits: &ShigureLimits,
) -> Result<bool, AlgebraError> {
    let mut pow_d = identity_mat_ring(d, &BigInt::zero());
    for _ in 0..d {
        pow_d = mat_mul_ring(&pow_d, m_per, d, &BigInt::zero(), limits)?;
    }
    let pow_d1 = mat_mul_ring(&pow_d, m_per, d, &BigInt::zero(), limits)?;
    for col in 0..d {
        let rhs: Vec<BigInt> = pow_d.iter().take(d).map(|row| row[col].clone()).collect();
        match solve_affine_z_with_limits(&pow_d1, &rhs, d, limits)? {
            AffineSolutionZ::Consistent { .. } => {}
            AffineSolutionZ::Inconsistent { .. } => return Ok(false),
        }
    }
    Ok(true)
}

fn check_unimodular_steps_z(
    mats: &[Vec<Vec<BigInt>>],
    d: usize,
    limits: &ShigureLimits,
) -> Result<bool, AlgebraError> {
    let one = BigInt::one();
    for m in mats {
        let snf = smith_normal_form_z_with_limits(m, d, limits)?;
        if snf.rank != d
            || snf.diagonals.len() < d
            || snf.diagonals[..d].iter().any(|v| v.abs() != one)
        {
            return Ok(false);
        }
    }
    Ok(true)
}

fn extract_small_primes_from_snf(diagonals: &[BigInt]) -> Vec<u64> {
    let mut primes = Vec::new();
    for diag in diagonals {
        let mut x = match diag.abs().to_u64() {
            Some(v) if v > 1 => v,
            _ => continue,
        };
        let mut p = 2u64;
        while p.saturating_mul(p) <= x && p <= 1021 {
            if x % p == 0 {
                if !primes.contains(&p) {
                    primes.push(p);
                }
                while x % p == 0 {
                    x /= p;
                }
            }
            p += if p == 2 { 1 } else { 2 };
        }
        if x > 1 && x <= 1_000_003 && !primes.contains(&x) {
            primes.push(x);
        }
    }
    primes
}

fn try_detect_z_lim1_obstruction(
    m_per: &[Vec<BigInt>],
    a_per: &[BigInt],
    d: usize,
    limits: &ShigureLimits,
) -> Result<Option<TowerLim1Status>, AlgebraError> {
    let mut pow_d = identity_mat_ring(d, &BigInt::zero());
    for _ in 0..d {
        pow_d = mat_mul_ring(&pow_d, m_per, d, &BigInt::zero(), limits)?;
    }
    let snf = smith_normal_form_z_with_limits(m_per, d, limits)?;
    let primes = extract_small_primes_from_snf(&snf.diagonals);

    // Case A: 全成分が mod p で nilpotent かつ有理平衡解 c* が Z に属さず分母 D が p と互いに素
    let m_q: Vec<Vec<Rat>> = m_per
        .iter()
        .map(|r| r.iter().map(|v| Rat::from_int(v.clone())).collect())
        .collect();
    let a_q: Vec<Rat> = a_per.iter().map(|v| Rat::from_int(v.clone())).collect();
    let i_minus_q = i_minus_m(&m_q, d, &Rat::zero());
    if let AffineSolutionQ::Consistent {
        particular: c_star,
        kernel_basis,
        ..
    } = solve_affine_q(&i_minus_q, &a_q, d)?
        && kernel_basis.is_empty()
    {
        for &p_val in &primes {
            let p_big = BigInt::from(p_val);
            let nilpotent_mod_p = pow_d
                .iter()
                .all(|row| row.iter().all(|v| (v % &p_big).is_zero()));
            if !nilpotent_mod_p {
                continue;
            }
            let snf_p_unit = snf.rank == d
                && snf
                    .diagonals
                    .iter()
                    .take(d)
                    .all(|diag| only_prime_factor(diag, &p_big));
            if !snf_p_unit {
                continue;
            }
            for (coord_idx, c_val) in c_star.iter().enumerate() {
                if let Some(den_u64) = c_val.den().to_u64()
                    && den_u64 > 1
                    && den_u64.gcd(&p_val) == 1
                {
                    let mut proj = vec!["0".to_owned(); d];
                    proj[coord_idx] = "1".to_owned();
                    let factor = if d == 1 {
                        m_per[0][0].to_string()
                    } else {
                        "period_monodromy".to_owned()
                    };
                    return Ok(Some(TowerLim1Status::ObstructionDetected {
                        prime: p_val,
                        cech_torsion_order: den_u64,
                        residue_class: c_val.to_string(),
                        cech_cover: (format!("D({p_val})"), format!("D({den_u64})")),
                        projection_vector: proj,
                        scaling_factor: factor,
                        verified: true,
                    }));
                }
            }
        }
    }

    // Case B: 1D 左固有ベクトル w^T M_per = mu w^T への射影（mu = +- p^k かつ全体 SNF / 有理平衡解が両開集合を共有する場合のみ）
    let full_c_star = if let AffineSolutionQ::Consistent { particular, .. } =
        solve_affine_q(&i_minus_q, &a_q, d)?
    {
        Some(particular)
    } else {
        None
    };
    for coord_idx in 0..d {
        let off_diag_zero = (0..d).all(|j| j == coord_idx || m_per[coord_idx][j].is_zero());
        let mu = &m_per[coord_idx][coord_idx];
        if !off_diag_zero || mu.abs() <= BigInt::one() {
            continue;
        }
        let mu_primes = extract_small_primes_from_snf(std::slice::from_ref(mu));
        let Some(&p_val) = mu_primes.first() else {
            continue;
        };
        let p_big = BigInt::from(p_val);
        if !only_prime_factor(mu, &p_big) {
            continue;
        }
        let snf_p_unit = snf.rank == d
            && snf
                .diagonals
                .iter()
                .take(d)
                .all(|diag| only_prime_factor(diag, &p_big));
        if !snf_p_unit {
            continue;
        }
        let rhs = Rat::from_int(a_per[coord_idx].clone());
        let denom = Rat::from_int(BigInt::one() - mu);
        let Some(denom_inv) = denom.coeff_inv() else {
            continue;
        };
        let y_star = rhs.mul_ref(&denom_inv);
        if let Some(den_u64) = y_star.den().to_u64()
            && den_u64 > 1
            && den_u64.gcd(&p_val) == 1
        {
            let full_periodic_cover = full_c_star.as_ref().is_some_and(|c_full| {
                c_full
                    .iter()
                    .all(|cv| all_prime_factors_divide(cv.den(), den_u64))
            });
            let minor_cover = minor_invertible_over_base(m_per, coord_idx, d, den_u64, limits)?;
            if d > 1 && !full_periodic_cover && !minor_cover {
                continue;
            }
            let mut proj = vec!["0".to_owned(); d];
            proj[coord_idx] = "1".to_owned();
            return Ok(Some(TowerLim1Status::ObstructionDetected {
                prime: p_val,
                cech_torsion_order: den_u64,
                residue_class: y_star.to_string(),
                cech_cover: (format!("D({p_val})"), format!("D({den_u64})")),
                projection_vector: proj,
                scaling_factor: mu.to_string(),
                verified: true,
            }));
        }
    }

    Ok(None)
}

fn verify_forward_unimodular_period_z(
    mats: &[Vec<Vec<BigInt>>],
    forcings: &[Vec<BigInt>],
    d: usize,
    limits: &ShigureLimits,
) -> Result<bool, AlgebraError> {
    let zero = BigInt::zero();
    let mut cur = vec![BigInt::zero(); d];
    for (m_j, f_j) in mats.iter().zip(forcings) {
        let rhs: Vec<BigInt> = (0..d).map(|i| &cur[i] - &f_j[i]).collect();
        let next = match solve_affine_z_with_limits(m_j, &rhs, d, limits)? {
            AffineSolutionZ::Consistent { particular, .. } => particular,
            AffineSolutionZ::Inconsistent { .. } => return Ok(false),
        };
        let mn = mat_vec_ring(m_j, &next, &zero, limits)?;
        if (0..d).any(|i| &cur[i] - &mn[i] != f_j[i]) {
            return Ok(false);
        }
        cur = next;
    }
    Ok(true)
}

fn minor_invertible_over_base(
    m: &[Vec<BigInt>],
    skip_idx: usize,
    d: usize,
    base: u64,
    limits: &ShigureLimits,
) -> Result<bool, AlgebraError> {
    if d <= 1 {
        return Ok(true);
    }
    let mut sub = Vec::with_capacity(d - 1);
    for (r, row) in m.iter().enumerate() {
        if r == skip_idx {
            continue;
        }
        let mut srow = Vec::with_capacity(d - 1);
        for (c, v) in row.iter().enumerate() {
            if c != skip_idx {
                srow.push(v.clone());
            }
        }
        sub.push(srow);
    }
    let snf = smith_normal_form_z_with_limits(&sub, d - 1, limits)?;
    Ok(snf.rank == d - 1
        && snf.diagonals.len() >= d - 1
        && snf.diagonals[..(d - 1)]
            .iter()
            .all(|diag| all_prime_factors_divide(diag, base)))
}

fn all_prime_factors_divide(v: &BigInt, base: u64) -> bool {
    let mut cur = v.abs();
    if cur.is_one() {
        return true;
    }
    if cur.is_zero() || base <= 1 {
        return false;
    }
    for &p in &extract_small_primes_from_snf(&[BigInt::from(base)]) {
        let pb = BigInt::from(p);
        while (&cur % &pb).is_zero() {
            cur /= &pb;
        }
    }
    cur.is_one()
}

fn only_prime_factor(v: &BigInt, p: &BigInt) -> bool {
    let mut cur = v.abs();
    if cur.is_zero() || *p <= BigInt::one() {
        return false;
    }
    while (&cur % p).is_zero() {
        cur /= p;
    }
    cur.is_one()
}
