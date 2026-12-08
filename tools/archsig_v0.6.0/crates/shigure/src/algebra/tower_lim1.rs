//! AAT 第13章 §13.3–13.5（定理13.5・例13.6・命題13.7・例13.8・命題13.9）・付録 C.4:
//! 反復連接系の制限の塔 $(D_n)$ に対する Mittag–Leffler 安定性・$\lim^1$ 大域整合障害・
//! 有限決定段の一意性検査。

use super::tower_lim1_z::analyze_z_tower;
use crate::algebra::artin::{AffineSolutionField, solve_affine_field};
use crate::algebra::poly::AlgebraError;
use crate::algebra::scalar::{FpElem, Rat, RingCoeff};
use crate::algebra::syzygy::FieldCoeff;
use crate::ir::provenance::MathClause;
use crate::ir::term::{CoeffDomain, ScalarLit};
use crate::limits::{ShigureLimits, ShigureLimitsExt};
use archsig_common::canonical::{Json, JsonObject};
use num_bigint::{BigInt, BigUint};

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

    pub fn to_json(&self) -> Json {
        let mut obj = JsonObject::from([
            ("domain".into(), Json::str(format!("{:?}", self.domain))),
            ("stage_dim".into(), Json::Nat(self.stage_dim as u64)),
            ("period".into(), Json::Nat(self.period as u64)),
            (
                "degreewise_surjective".into(),
                Json::Bool(self.degreewise_surjective),
            ),
            (
                "finite_stages_checked".into(),
                Json::Nat(self.finite_stages_checked as u64),
            ),
            (
                "finite_stages_solvable".into(),
                Json::Bool(self.finite_stages_solvable),
            ),
            (
                "finite_stage_witnesses_verified".into(),
                Json::Bool(self.finite_stage_witnesses_verified),
            ),
            (
                "mittag_leffler_holds".into(),
                Json::Bool(self.mittag_leffler_holds),
            ),
            (
                "clauses".into(),
                Json::Arr(
                    self.math_clauses
                        .iter()
                        .map(|c| Json::str(c.stable_id()))
                        .collect(),
                ),
            ),
        ]);
        match &self.lim1_status {
            TowerLim1Status::VanishesGlobalExists {
                periodic_solution,
                finite_determination_stage,
                unique_global_extension,
                non_uniqueness_witness,
                verified,
            } => {
                obj.insert("status".into(), Json::str("vanishes_global_exists"));
                obj.insert(
                    "periodic_solution".into(),
                    Json::Arr(
                        periodic_solution
                            .iter()
                            .map(|v| Json::Arr(v.iter().map(Json::str).collect()))
                            .collect(),
                    ),
                );
                obj.insert(
                    "finite_determination_stage".into(),
                    finite_determination_stage.map_or(Json::Null, |n| Json::Nat(n as u64)),
                );
                obj.insert(
                    "unique_global_extension".into(),
                    Json::Bool(*unique_global_extension),
                );
                if let Some((a, b)) = non_uniqueness_witness {
                    obj.insert(
                        "non_uniqueness_witness".into(),
                        Json::obj([
                            ("branch_zero", Json::Arr(a.iter().map(Json::str).collect())),
                            ("branch_alt", Json::Arr(b.iter().map(Json::str).collect())),
                        ]),
                    );
                }
                obj.insert("verified".into(), Json::Bool(*verified));
            }
            TowerLim1Status::ObstructionDetected {
                prime,
                cech_torsion_order,
                residue_class,
                cech_cover,
                projection_vector,
                scaling_factor,
                verified,
            } => {
                obj.insert("status".into(), Json::str("lim1_obstruction_detected"));
                obj.insert("prime".into(), Json::Nat(*prime));
                obj.insert("cech_torsion_order".into(), Json::Nat(*cech_torsion_order));
                obj.insert("residue_class".into(), Json::str(residue_class));
                obj.insert(
                    "cech_cover".into(),
                    Json::Arr(vec![Json::str(&cech_cover.0), Json::str(&cech_cover.1)]),
                );
                obj.insert(
                    "projection_vector".into(),
                    Json::Arr(projection_vector.iter().map(Json::str).collect()),
                );
                obj.insert("scaling_factor".into(), Json::str(scaling_factor));
                obj.insert("verified".into(), Json::Bool(*verified));
            }
            TowerLim1Status::Undetermined { detail } => {
                obj.insert("status".into(), Json::str("undetermined"));
                obj.insert("detail".into(), Json::str(detail));
            }
        }
        Json::Obj(obj)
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
                actual: format!("{lit:?}"),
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
            ScalarLit::Z(n) => FpElem::new(n.clone(), p.clone())
                .ok_or(AlgebraError::InvalidPrimeModulus { modulus: p.clone() }),
            ScalarLit::Fp { value, modulus } if modulus == p => {
                FpElem::new(BigInt::from(value.clone()), p.clone())
                    .ok_or(AlgebraError::InvalidPrimeModulus { modulus: p.clone() })
            }
            _ => Err(AlgebraError::DomainMismatch {
                expected: format!("Fp({p})"),
                actual: format!("{lit:?}"),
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
    let zero = FpElem::zero(p.clone())
        .ok_or_else(|| AlgebraError::InvalidPrimeModulus { modulus: p.clone() })?;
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
    let mut pow_d = identity_mat_ring(d, zero);
    for _ in 0..d {
        pow_d = mat_mul_ring(&pow_d, &m_per, d, zero, limits)?;
    }
    let pow_d_zero = pow_d.iter().all(|r| r.iter().all(|v| v.coeff_is_zero()));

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
            let unique_cert = steps_invertible
                || pow_d_zero
                || verify_fitting_stable_image_injective_field(&m_per, d, zero, limits)?;
            if unique_cert {
                (Some(0), true, None, base_ok && unique_cert)
            } else {
                return Ok(TowerLim1Report {
                    domain,
                    stage_dim: d,
                    period,
                    degreewise_surjective: true,
                    finite_stages_checked: stages_checked,
                    finite_stages_solvable: finite_ok,
                    finite_stage_witnesses_verified: finite_verified,
                    mittag_leffler_holds: true,
                    lim1_status: TowerLim1Status::Undetermined {
                        detail: "periodic solution found but unique extension from stage 0 could not be certified"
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
            MathClause::AatCh13Thm13Dot5
        });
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
        return Ok(unimodular_nonperiodic_report(
            domain,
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

/// 有限次元体上の Fitting 分解により $W = \operatorname{im}(M_{\text{per}}^d)$ 上で
/// $M_{\text{per}}|_W$ が単射であること（$\operatorname{rank}(M_{\text{per}}^{d+1}) = \operatorname{rank}(M_{\text{per}}^d)$）を検算する。
/// これにより `free_tail_dim == 0` の任意の大域解は第 0 段の値から一意に延長される。
pub(super) fn verify_fitting_stable_image_injective_field<C: FieldCoeff>(
    m_per: &[Vec<C>],
    d: usize,
    zero: &C,
    limits: &ShigureLimits,
) -> Result<bool, AlgebraError> {
    let mut pow_d = identity_mat_ring(d, zero);
    for _ in 0..d {
        pow_d = mat_mul_ring(&pow_d, m_per, d, zero, limits)?;
    }
    let pow_d1 = mat_mul_ring(&pow_d, m_per, d, zero, limits)?;
    let zeros_rhs = vec![zero.zero_like(); d];
    let rank_d = match solve_affine_field(&pow_d, &zeros_rhs, d, zero)? {
        AffineSolutionField::Consistent { kernel_basis, .. } => {
            d.saturating_sub(kernel_basis.len())
        }
        AffineSolutionField::Inconsistent { .. } => return Ok(false),
    };
    let rank_d1 = match solve_affine_field(&pow_d1, &zeros_rhs, d, zero)? {
        AffineSolutionField::Consistent { kernel_basis, .. } => {
            d.saturating_sub(kernel_basis.len())
        }
        AffineSolutionField::Inconsistent { .. } => return Ok(false),
    };
    Ok(rank_d == rank_d1)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn unimodular_nonperiodic_report(
    domain: CoeffDomain,
    stage_dim: usize,
    period: usize,
    finite_stages_checked: usize,
    finite_stages_solvable: bool,
    finite_stage_witnesses_verified: bool,
    forward_verified: bool,
    det_stage: Option<usize>,
    free_tail_dim: usize,
) -> TowerLim1Report {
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
        math_clauses: vec![
            MathClause::AatCh13Thm13Dot5,
            MathClause::AatCh13Prop13Dot9,
            MathClause::AatAppCSecCDot4,
        ],
    }
}
