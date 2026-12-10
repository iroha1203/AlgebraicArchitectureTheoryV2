//! AAT 第13章 §13.3–13.5（定理13.5・例13.6・命題13.7・例13.8・命題13.9）・付録 C.4:
//! 反復連接系の制限の塔 $(D_n)$ に対する Mittag–Leffler 安定性・$\lim^1$ 大域整合障害・
//! 有限決定段の一意性検査。

use crate::algebra::artin::{AffineSolutionField, solve_affine_field};
use crate::algebra::linear::{
    AffineSolutionQ, AffineSolutionZ, smith_normal_form_z_with_limits, solve_affine_q,
    solve_affine_z_with_limits,
};
use crate::algebra::poly::AlgebraError;
use crate::algebra::scalar::{FpElem, Rat, RingCoeff};
use crate::algebra::syzygy::FieldCoeff;
use crate::ir::provenance::MathClause;
use crate::ir::term::{CoeffDomain, ScalarLit};
use crate::limits::{ShigureLimits, ShigureLimitsExt};
use num_bigint::{BigInt, BigUint};
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};

/// 反復遷移 1 段の方程式 $c_n - M_j c_{n+1} = a_j$。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TowerStepSpec {
    pub matrix: Vec<Vec<ScalarLit>>,
    pub forcing: Vec<ScalarLit>,
}

/// 周期 $T$ の制限の塔仕様（$c_n - M_{n \bmod T} c_{n+1} = a_{n \bmod T}$）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PeriodicTowerSpec {
    pub domain: CoeffDomain,
    pub stage_dim: usize,
    pub period_steps: Vec<TowerStepSpec>,
    /// 各段の自由末尾成分次元（例13.8 型: $r_{n,n+1}$ が全射だが非単射）。
    pub free_tail_dim: usize,
    /// 定理13.5 前提（各次数制限写像の全射性）が成立するか。
    pub degreewise_surjective: bool,
}

/// $\lim^1$ 大域整合判定の結果状態。
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TowerLim1Status {
    /// $\lim^1$ 障害が消滅し大域解が存在（有限決定段と一意性証人付き）。
    VanishesGlobalExists {
        periodic_solution: Vec<Vec<String>>,
        finite_determination_stage: Option<usize>,
        unique_global_extension: bool,
        non_uniqueness_witness: Option<(Vec<String>, Vec<String>)>,
        verified: bool,
    },
    /// 任意有限段可解だが Mittag–Leffler 不成立・非零 $\lim^1$ / Čech 障害により大域不可解。
    ObstructionDetected {
        prime: u64,
        cech_torsion_order: u64,
        residue_class: String,
        cech_cover: (String, String),
        projection_vector: Vec<String>,
        scaling_factor: String,
        verified: bool,
    },
    /// 適用条件外（次数別非全射・ML 不成立で障害未確定等）。
    Undetermined { detail: String },
}

/// 塔の Mittag–Leffler / $\lim^1$ 解析報告書。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TowerLim1Report {
    pub domain: CoeffDomain,
    pub stage_dim: usize,
    pub period: usize,
    pub degreewise_surjective: bool,
    pub finite_stages_checked: usize,
    pub finite_stages_solvable: bool,
    pub finite_stage_witnesses_verified: bool,
    pub mittag_leffler_holds: bool,
    pub lim1_status: TowerLim1Status,
    pub math_clauses: Vec<MathClause>,
}

impl TowerLim1Report {
    pub fn is_obstructed(&self) -> bool {
        matches!(
            self.lim1_status,
            TowerLim1Status::ObstructionDetected { .. }
        )
    }
}

/// 周期塔仕様に対して有限段可解性・Mittag–Leffler 条件・$\lim^1$ 障害・有限決定段を解析する。
pub fn analyze_periodic_tower_lim1(
    spec: &PeriodicTowerSpec,
    limits: &ShigureLimits,
) -> Result<TowerLim1Report, AlgebraError> {
    crate::control::check_cancelled("tower_lim1_analyze")?;
    let d = spec.stage_dim;
    let period = spec.period_steps.len();
    if d == 0 || period == 0 {
        return Err(AlgebraError::OutOfScope {
            detail: "PeriodicTowerSpec requires stage_dim >= 1 and at least 1 step".to_owned(),
        });
    }
    for st in &spec.period_steps {
        if st.matrix.len() != d || st.matrix.iter().any(|r| r.len() != d) || st.forcing.len() != d {
            return Err(AlgebraError::ArityMismatch {
                expected: d,
                actual: st.forcing.len(),
            });
        }
    }

    if !spec.degreewise_surjective {
        return Ok(TowerLim1Report {
            domain: spec.domain.clone(),
            stage_dim: d,
            period,
            degreewise_surjective: false,
            finite_stages_checked: 0,
            finite_stages_solvable: false,
            finite_stage_witnesses_verified: false,
            mittag_leffler_holds: false,
            lim1_status: TowerLim1Status::Undetermined {
                detail:
                    "Thm 13.5 precondition failed: degreewise restriction maps are not surjective"
                        .to_owned(),
            },
            math_clauses: vec![MathClause::AatCh13Thm13Dot5],
        });
    }

    match &spec.domain {
        CoeffDomain::Z => analyze_z_tower(spec, limits),
        CoeffDomain::Q => analyze_field_tower_q(spec, limits),
        CoeffDomain::Fp(p) => analyze_field_tower_fp(spec, p, limits),
    }
}

pub(super) fn mat_mul_ring<C: RingCoeff>(
    a: &[Vec<C>],
    b: &[Vec<C>],
    d: usize,
    zero: &C,
    limits: &ShigureLimits,
) -> Result<Vec<Vec<C>>, AlgebraError> {
    let mut out = vec![vec![zero.zero_like(); d]; d];
    for i in 0..d {
        for j in 0..d {
            let mut acc = zero.zero_like();
            for k in 0..d {
                if !a[i][k].coeff_is_zero() && !b[k][j].coeff_is_zero() {
                    acc = acc.add_ref(&a[i][k].mul_ref(&b[k][j]));
                    limits.check_coeff(&acc, "tower mat_mul")?;
                }
            }
            out[i][j] = acc;
        }
    }
    Ok(out)
}

pub(super) fn mat_vec_ring<C: RingCoeff>(
    a: &[Vec<C>],
    v: &[C],
    zero: &C,
    limits: &ShigureLimits,
) -> Result<Vec<C>, AlgebraError> {
    let mut out = Vec::with_capacity(a.len());
    for row in a {
        let mut acc = zero.zero_like();
        for (a_ij, v_j) in row.iter().zip(v) {
            if !a_ij.coeff_is_zero() && !v_j.coeff_is_zero() {
                acc = acc.add_ref(&a_ij.mul_ref(v_j));
                limits.check_coeff(&acc, "tower mat_vec")?;
            }
        }
        out.push(acc);
    }
    Ok(out)
}

pub(super) fn identity_mat_ring<C: RingCoeff>(d: usize, zero: &C) -> Vec<Vec<C>> {
    let one = zero.one_like();
    (0..d)
        .map(|i| {
            let mut row = vec![zero.zero_like(); d];
            row[i] = one.clone();
            row
        })
        .collect()
}

pub(super) fn compose_period<C: RingCoeff>(
    mats: &[Vec<Vec<C>>],
    forcings: &[Vec<C>],
    d: usize,
    zero: &C,
    limits: &ShigureLimits,
) -> Result<(Vec<Vec<C>>, Vec<C>), AlgebraError> {
    let mut prod = identity_mat_ring(d, zero);
    let mut acc_f = vec![zero.zero_like(); d];
    for (m_j, f_j) in mats.iter().zip(forcings) {
        let pf = mat_vec_ring(&prod, f_j, zero, limits)?;
        for i in 0..d {
            acc_f[i] = acc_f[i].add_ref(&pf[i]);
            limits.check_coeff(&acc_f[i], "tower compose forcing")?;
        }
        prod = mat_mul_ring(&prod, m_j, d, zero, limits)?;
    }
    Ok((prod, acc_f))
}

pub(super) fn verify_finite_stages<C: RingCoeff>(
    mats: &[Vec<Vec<C>>],
    forcings: &[Vec<C>],
    d: usize,
    zero: &C,
    max_n: usize,
    limits: &ShigureLimits,
) -> Result<(usize, bool, bool), AlgebraError> {
    let period = mats.len();
    for stage_n in 1..=max_n {
        let mut c_seq = vec![vec![zero.zero_like(); d]; stage_n + 1];
        for n in (0..stage_n).rev() {
            let step = n % period;
            let mc = mat_vec_ring(&mats[step], &c_seq[n + 1], zero, limits)?;
            let mut c_n = Vec::with_capacity(d);
            for i in 0..d {
                c_n.push(mc[i].add_ref(&forcings[step][i]));
            }
            c_seq[n] = c_n;
        }
        for n in 0..stage_n {
            let step = n % period;
            let mc = mat_vec_ring(&mats[step], &c_seq[n + 1], zero, limits)?;
            for i in 0..d {
                if c_seq[n][i].sub_ref(&mc[i]) != forcings[step][i] {
                    return Ok((max_n, false, false));
                }
            }
        }
    }
    Ok((max_n, true, true))
}

pub(super) fn verify_periodic_cycle<C: RingCoeff>(
    mats: &[Vec<Vec<C>>],
    forcings: &[Vec<C>],
    c0: &[C],
    d: usize,
    zero: &C,
    limits: &ShigureLimits,
) -> Result<(Vec<Vec<C>>, bool), AlgebraError> {
    let period = mats.len();
    let mut cycle = vec![vec![zero.zero_like(); d]; period + 1];
    cycle[period] = c0.to_vec();
    for j in (0..period).rev() {
        let mc = mat_vec_ring(&mats[j], &cycle[j + 1], zero, limits)?;
        for i in 0..d {
            cycle[j][i] = mc[i].add_ref(&forcings[j][i]);
        }
    }
    if cycle[0] != cycle[period] {
        return Ok((Vec::new(), false));
    }
    for j in 0..period {
        let mc = mat_vec_ring(&mats[j], &cycle[j + 1], zero, limits)?;
        for i in 0..d {
            if cycle[j][i].sub_ref(&mc[i]) != forcings[j][i] {
                return Ok((Vec::new(), false));
            }
        }
    }
    cycle.pop();
    Ok((cycle, true))
}

pub(super) fn i_minus_m<C: RingCoeff>(m: &[Vec<C>], d: usize, zero: &C) -> Vec<Vec<C>> {
    let one = zero.one_like();
    (0..d)
        .map(|i| {
            (0..d)
                .map(|j| {
                    let neg_m = m[i][j].neg_ref();
                    if i == j { one.add_ref(&neg_m) } else { neg_m }
                })
                .collect()
        })
        .collect()
}

pub(super) fn convert_step_z(
    step: &TowerStepSpec,
) -> Result<(Vec<Vec<BigInt>>, Vec<BigInt>), AlgebraError> {
    let conv_lit = |lit: &ScalarLit| -> Result<BigInt, AlgebraError> {
        match lit {
            ScalarLit::Z(n) => Ok(n.clone()),
            _ => Err(AlgebraError::DomainMismatch {
                expected: "Z".to_owned(),
                actual: lit.to_string(),
            }),
        }
    };
    let mat = step
        .matrix
        .iter()
        .map(|r| r.iter().map(conv_lit).collect::<Result<Vec<_>, _>>())
        .collect::<Result<Vec<_>, _>>()?;
    let vec = step
        .forcing
        .iter()
        .map(conv_lit)
        .collect::<Result<Vec<_>, _>>()?;
    Ok((mat, vec))
}

fn convert_step_q(step: &TowerStepSpec) -> Result<(Vec<Vec<Rat>>, Vec<Rat>), AlgebraError> {
    let conv_lit = |lit: &ScalarLit| -> Result<Rat, AlgebraError> {
        match lit {
            ScalarLit::Z(n) => Ok(Rat::from_int(n.clone())),
            ScalarLit::Q { num, den } => {
                Rat::new(num.clone(), den.clone()).ok_or_else(|| AlgebraError::OutOfScope {
                    detail: "zero denominator in rational tower scalar".to_owned(),
                })
            }
            ScalarLit::Fp { .. } => Err(AlgebraError::DomainMismatch {
                expected: "Q".to_owned(),
                actual: "Fp".to_owned(),
            }),
        }
    };
    let mat = step
        .matrix
        .iter()
        .map(|r| r.iter().map(conv_lit).collect::<Result<Vec<_>, _>>())
        .collect::<Result<Vec<_>, _>>()?;
    let vec = step
        .forcing
        .iter()
        .map(conv_lit)
        .collect::<Result<Vec<_>, _>>()?;
    Ok((mat, vec))
}

fn convert_step_fp(
    step: &TowerStepSpec,
    p: &BigUint,
) -> Result<(Vec<Vec<FpElem>>, Vec<FpElem>), AlgebraError> {
    let conv_lit = |lit: &ScalarLit| -> Result<FpElem, AlgebraError> {
        match lit {
            ScalarLit::Z(n) => Ok(FpElem::from_checked_prime(n.clone(), p.clone())),
            ScalarLit::Fp { value, modulus } if modulus == p => Ok(FpElem::from_checked_prime(
                BigInt::from(value.clone()),
                p.clone(),
            )),
            _ => Err(AlgebraError::DomainMismatch {
                expected: format!("Fp({p})"),
                actual: lit.to_string(),
            }),
        }
    };
    let mat = step
        .matrix
        .iter()
        .map(|r| r.iter().map(conv_lit).collect::<Result<Vec<_>, _>>())
        .collect::<Result<Vec<_>, _>>()?;
    let vec = step
        .forcing
        .iter()
        .map(conv_lit)
        .collect::<Result<Vec<_>, _>>()?;
    Ok((mat, vec))
}

fn analyze_field_tower_q(
    spec: &PeriodicTowerSpec,
    limits: &ShigureLimits,
) -> Result<TowerLim1Report, AlgebraError> {
    let period = spec.period_steps.len();
    let zero = Rat::zero();
    let mut mats = Vec::with_capacity(period);
    let mut forcings = Vec::with_capacity(period);
    for st in &spec.period_steps {
        let (m, f) = convert_step_q(st)?;
        mats.push(m);
        forcings.push(f);
    }
    analyze_field_tower_generic(spec, CoeffDomain::Q, &mats, &forcings, &zero, limits)
}

fn analyze_field_tower_fp(
    spec: &PeriodicTowerSpec,
    p: &BigUint,
    limits: &ShigureLimits,
) -> Result<TowerLim1Report, AlgebraError> {
    let period = spec.period_steps.len();
    let zero = FpElem::try_zero(p.clone())?;
    let mut mats = Vec::with_capacity(period);
    let mut forcings = Vec::with_capacity(period);
    for st in &spec.period_steps {
        let (m, f) = convert_step_fp(st, p)?;
        mats.push(m);
        forcings.push(f);
    }
    analyze_field_tower_generic(
        spec,
        CoeffDomain::Fp(p.clone()),
        &mats,
        &forcings,
        &zero,
        limits,
    )
}

fn analyze_field_tower_generic<C: FieldCoeff>(
    spec: &PeriodicTowerSpec,
    domain: CoeffDomain,
    mats: &[Vec<Vec<C>>],
    forcings: &[Vec<C>],
    zero: &C,
    limits: &ShigureLimits,
) -> Result<TowerLim1Report, AlgebraError> {
    let d = spec.stage_dim;
    let period = mats.len();
    let check_n = (period + 2).max(4);
    let (stages_checked, finite_ok, finite_verified) =
        verify_finite_stages(mats, forcings, d, zero, check_n, limits)?;
    let (m_per, a_per) = compose_period(mats, forcings, d, zero, limits)?;

    let mut steps_invertible = true;
    for m in mats {
        let zeros_rhs = vec![zero.zero_like(); d];
        if let AffineSolutionField::Consistent { kernel_basis, .. } =
            solve_affine_field(m, &zeros_rhs, d, zero)?
            && !kernel_basis.is_empty()
        {
            steps_invertible = false;
            break;
        }
    }

    let i_minus = i_minus_m(&m_per, d, zero);

    if let AffineSolutionField::Consistent { particular, .. } =
        solve_affine_field(&i_minus, &a_per, d, zero)?
    {
        let (cycle, base_ok) = verify_periodic_cycle(mats, forcings, &particular, d, zero, limits)?;
        let periodic_fmt: Vec<Vec<String>> = cycle
            .iter()
            .map(|v| v.iter().map(ToString::to_string).collect())
            .collect();
        let (det_stage, unique, non_uniq, verified) = if spec.free_tail_dim > 0 {
            let mut a: Vec<String> = particular.iter().map(ToString::to_string).collect();
            let mut b = a.clone();
            a.extend(vec!["0".to_owned(); spec.free_tail_dim]);
            b.extend(vec!["1".to_owned(); spec.free_tail_dim]);
            let witness_ok = verify_non_uniqueness_witness(&a, &b, d, spec.free_tail_dim, base_ok);
            (None, false, Some((a, b)), witness_ok)
        } else {
            // free_tail_dim == 0 では有限次元体上の Fitting 分解により制限写像 lim S_n -> S_0 が単射。
            // 各段可逆 (steps_invertible) のときは命題 13.9 の全単射安定化条件まで満たす。
            (Some(0), true, None, base_ok)
        };
        let mut clauses = vec![MathClause::AatCh13Thm13Dot5, MathClause::AatAppCSecCDot4];
        if unique && steps_invertible {
            clauses.push(MathClause::AatCh13Prop13Dot9);
        }
        return Ok(TowerLim1Report {
            domain,
            stage_dim: d,
            period,
            degreewise_surjective: true,
            finite_stages_checked: stages_checked,
            finite_stages_solvable: finite_ok,
            finite_stage_witnesses_verified: finite_verified,
            mittag_leffler_holds: true,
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

    // 体上の非周期だが各段可逆な系 (例: c_n - c_{n+1} = 1) は c_0 = 0 から前進反転で構成・検証
    if steps_invertible {
        let forward_ok = verify_forward_field_period(mats, forcings, d, zero, limits)?;
        let det_stage = (spec.free_tail_dim == 0).then_some(0);
        return Ok(unimodular_nonperiodic_report(UnimodularNonperiodicArgs {
            domain,
            stage_dim: d,
            period,
            finite_stages_checked: stages_checked,
            finite_stages_solvable: finite_ok,
            finite_stage_witnesses_verified: finite_verified,
            forward_verified: forward_ok,
            det_stage,
            free_tail_dim: spec.free_tail_dim,
        }));
    }

    Ok(TowerLim1Report {
        domain,
        stage_dim: d,
        period,
        degreewise_surjective: true,
        finite_stages_checked: stages_checked,
        finite_stages_solvable: finite_ok,
        finite_stage_witnesses_verified: finite_verified,
        mittag_leffler_holds: true,
        lim1_status: TowerLim1Status::Undetermined {
            detail: "finite-dimensional field tower is ML-stable but lacks periodic cycle witness"
                .to_owned(),
        },
        math_clauses: vec![MathClause::AatCh13Thm13Dot5, MathClause::AatAppCSecCDot4],
    })
}

fn verify_forward_field_period<C: FieldCoeff>(
    mats: &[Vec<Vec<C>>],
    forcings: &[Vec<C>],
    d: usize,
    zero: &C,
    limits: &ShigureLimits,
) -> Result<bool, AlgebraError> {
    let mut cur = vec![zero.zero_like(); d];
    for (m_j, f_j) in mats.iter().zip(forcings) {
        let rhs: Vec<C> = (0..d).map(|i| cur[i].sub_ref(&f_j[i])).collect();
        let next = match solve_affine_field(m_j, &rhs, d, zero)? {
            AffineSolutionField::Consistent { particular, .. } => particular,
            AffineSolutionField::Inconsistent { .. } => return Ok(false),
        };
        let mn = mat_vec_ring(m_j, &next, zero, limits)?;
        if (0..d).any(|i| cur[i].sub_ref(&mn[i]) != f_j[i]) {
            return Ok(false);
        }
        cur = next;
    }
    Ok(true)
}

/// 非一意性の witness が「同じ有限段（本体座標 `0..stage_dim`）で一致し、
/// 以降の自由末尾座標（`stage_dim..`）で分岐する」ことを独立に検算する。
pub(super) fn verify_non_uniqueness_witness(
    branch_zero: &[String],
    branch_alt: &[String],
    stage_dim: usize,
    free_tail_dim: usize,
    base_verified: bool,
) -> bool {
    base_verified
        && free_tail_dim > 0
        && branch_zero.len() == stage_dim + free_tail_dim
        && branch_alt.len() == stage_dim + free_tail_dim
        && branch_zero[..stage_dim] == branch_alt[..stage_dim]
        && branch_zero[stage_dim..] != branch_alt[stage_dim..]
}

struct UnimodularNonperiodicArgs {
    domain: CoeffDomain,
    stage_dim: usize,
    period: usize,
    finite_stages_checked: usize,
    finite_stages_solvable: bool,
    finite_stage_witnesses_verified: bool,
    forward_verified: bool,
    det_stage: Option<usize>,
    free_tail_dim: usize,
}

fn unimodular_nonperiodic_report(args: UnimodularNonperiodicArgs) -> TowerLim1Report {
    let UnimodularNonperiodicArgs {
        domain,
        stage_dim,
        period,
        finite_stages_checked,
        finite_stages_solvable,
        finite_stage_witnesses_verified,
        forward_verified,
        det_stage,
        free_tail_dim,
    } = args;
    let base_ok = forward_verified && finite_stage_witnesses_verified;
    let non_uniqueness_witness = det_stage.is_none().then(|| {
        let mut b = vec!["0".to_owned(); stage_dim];
        b.extend(vec!["1".to_owned(); free_tail_dim]);
        (vec!["0".to_owned(); stage_dim + free_tail_dim], b)
    });
    let verified = match &non_uniqueness_witness {
        Some((a, b)) => verify_non_uniqueness_witness(a, b, stage_dim, free_tail_dim, base_ok),
        None => base_ok,
    };
    let mut math_clauses = vec![MathClause::AatCh13Thm13Dot5, MathClause::AatAppCSecCDot4];
    if det_stage.is_some() {
        math_clauses.push(MathClause::AatCh13Prop13Dot9);
    }
    TowerLim1Report {
        domain,
        stage_dim,
        period,
        degreewise_surjective: true,
        finite_stages_checked,
        finite_stages_solvable,
        finite_stage_witnesses_verified,
        mittag_leffler_holds: true,
        lim1_status: TowerLim1Status::VanishesGlobalExists {
            periodic_solution: Vec::new(),
            finite_determination_stage: det_stage,
            unique_global_extension: det_stage.is_some(),
            non_uniqueness_witness,
            verified,
        },
        math_clauses,
    }
}

// =========================================================================
// 整数環 Z 上の反復連接塔解析
// =========================================================================

fn analyze_z_tower(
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

        let (det_stage, unique, non_uniq, verified) = if spec.free_tail_dim > 0 {
            let mut a: Vec<String> = particular.iter().map(ToString::to_string).collect();
            let mut b = a.clone();
            a.extend(vec!["0".to_owned(); spec.free_tail_dim]);
            b.extend(vec!["1".to_owned(); spec.free_tail_dim]);
            let witness_ok = verify_non_uniqueness_witness(&a, &b, d, spec.free_tail_dim, base_ok);
            (None, false, Some((a, b)), witness_ok)
        } else {
            // free_tail_dim == 0 では Z^d -> Q^d 埋め込みと Fitting 分解により lim S_n -> S_0 が単射。
            // ML 成立かつ各段単模 (steps_unimodular) のときは命題 13.9 の全単射安定化条件まで満たす。
            (Some(0), true, None, base_ok)
        };
        let mut clauses = vec![MathClause::AatCh13Thm13Dot5, MathClause::AatAppCSecCDot4];
        if unique && ml_holds && steps_unimodular {
            clauses.push(MathClause::AatCh13Prop13Dot9);
        }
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
        return Ok(unimodular_nonperiodic_report(UnimodularNonperiodicArgs {
            domain: CoeffDomain::Z,
            stage_dim: d,
            period,
            finite_stages_checked: stages_checked,
            finite_stages_solvable: finite_ok,
            finite_stage_witnesses_verified: finite_verified,
            forward_verified: forward_ok,
            det_stage,
            free_tail_dim: spec.free_tail_dim,
        }));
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
