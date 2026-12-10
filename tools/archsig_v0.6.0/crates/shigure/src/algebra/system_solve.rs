//! `Z` / `Q` / `F_p` 3 係数域の多項式連立ソルバカスケード統合モジュール。
//!
//! アフィン判定・線形求解（SNF / RREF）・Rabinowitsch 消去・Hensel/素数冪局所反証・
//! `F_p` 代数/全列挙の各求解段を純粋計算として 1 本化する。

use crate::ShigureLimits;
use crate::algebra::fp_solve::{FpAlgebraicOutcome, solve_fp_algebraic};
use crate::algebra::groebner::rabinowitsch_solve;
use crate::algebra::hensel::{
    HenselLocalObstruction, try_hensel_newton_root_q, try_hensel_newton_root_z,
    try_prime_power_refutation_z,
};
use crate::algebra::linear::{
    AffineSolutionQ, AffineSolutionZ, SystemPointOutcome, solve_affine_q, solve_affine_z,
    solve_fp_enumeration, solve_polynomial_system_q,
};
use crate::algebra::poly::{AlgebraError, ExprBindings, Poly, VarOrder, try_affine_rows};
use crate::algebra::scalar::{FpElem, Rat, RingCoeff};
use crate::control::check_cancelled;
use crate::ir::change::PointDomain;
use crate::ir::result::{EmptyWitness, SilenceReason};
use crate::ir::term::{CoeffDomain, PolyExpr};
use crate::limits::ShigureLimitsExt;
use num_bigint::{BigInt, BigUint};
use num_traits::{One, Signed};

/// `Fp` 係数域での求解戦略。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FpSolveMode {
    /// Gröbner + Cantor-Zassenhaus 代数求解（`solve`, `coalgebra` 用）。
    Algebraic,
    /// 有界有限体全解列挙（`why-not` 複数候補評価用）。
    FullEnumeration,
}

/// 3 係数域連立求解カスケードの動作オプション。
#[derive(Clone, Debug)]
pub struct SystemCascadeOptions<'a> {
    pub max_candidates: usize,
    pub max_enum_points: usize,
    pub max_fp_points: usize,
    pub fp_mode: FpSolveMode,
    pub enable_hensel: bool,
    pub enable_prime_power_refutation_z: bool,
    pub baseline_hint_z: Option<&'a [BigInt]>,
    pub baseline_hint_q: Option<&'a [Rat]>,
    pub check_unique_z_invertibles: bool,
    pub allow_q_affine_with_invs: bool,
}

impl Default for SystemCascadeOptions<'_> {
    fn default() -> Self {
        Self {
            max_candidates: 8,
            max_enum_points: 10_000,
            max_fp_points: 10_000,
            fp_mode: FpSolveMode::Algebraic,
            enable_hensel: true,
            enable_prime_power_refutation_z: true,
            baseline_hint_z: None,
            baseline_hint_q: None,
            check_unique_z_invertibles: true,
            allow_q_affine_with_invs: false,
        }
    }
}

/// `Z` 求解成功時の解法証跡種別。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SystemZSuccessWitness {
    AffineUniqueUnit,
    AffineWithFreedom { kernel_dim: usize, verified: bool },
    HenselLift { prime: Option<u64>, steps: usize },
}

/// `Q` 求解成功時の解法証跡種別。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SystemQSuccessWitness {
    AffineQ { kernel_dim: usize, verified: bool },
    RabinowitschAffineQ { kernel_dim: usize },
    HenselLift { prime: Option<u64>, steps: usize },
}

/// 不整合反証時の証跡。
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SystemEmptyWitness {
    Snf {
        row_certificate: Vec<BigInt>,
        divisor: Option<BigInt>,
        rhs_value: BigInt,
        verified: bool,
    },
    UniqueZNonUnit {
        candidate: Vec<BigInt>,
    },
    AffineQ {
        certificate: Vec<Rat>,
        verified: bool,
    },
    Nullstellensatz {
        empty_witness: Option<EmptyWitness>,
    },
    HenselObstruction(HenselLocalObstruction),
    FpEmpty {
        witness: Option<EmptyWitness>,
    },
    Generic,
}

/// 3 係数域連立求解カスケードの統一結果。
#[derive(Clone, Debug)]
pub enum SystemCascadeOutcome {
    SolutionsZ {
        points: Vec<Vec<BigInt>>,
        has_freedom: bool,
        witness: SystemZSuccessWitness,
    },
    SolutionsQ {
        points: Vec<Vec<Rat>>,
        has_freedom: bool,
        witness: SystemQSuccessWitness,
    },
    SolutionsFp {
        solutions: Vec<Vec<FpElem>>,
        has_freedom: bool,
        total_found: usize,
        enumerated: bool,
    },
    Inconsistent(SystemEmptyWitness),
    Undetermined(SilenceReason),
}

/// `Q` アフィン解空間（`particular + span(kernel_basis)`）から可逆多項式を乱さない点を複数サンプリングする。
pub fn sample_affine_points_q(
    particular: &[Rat],
    kernel_basis: &[Vec<Rat>],
    invs_q: &[Poly<Rat>],
    max_candidates: usize,
) -> Vec<Vec<Rat>> {
    let mut samples = Vec::new();
    let satisfies_invs = |pt: &[Rat]| -> bool {
        invs_q
            .iter()
            .all(|g| g.eval_at(pt).is_ok_and(|v| !v.coeff_is_zero()))
    };
    if satisfies_invs(particular) {
        samples.push(particular.to_vec());
    }
    if kernel_basis.is_empty() {
        return samples;
    }
    let shifts = [1i64, -1, 2, -2, 3, -3, 4, -4, 5, -5, 6, -6];
    'outer: for vec in kernel_basis {
        for &k in &shifts {
            if samples.len() >= max_candidates {
                break 'outer;
            }
            let cand: Vec<Rat> = particular
                .iter()
                .zip(vec)
                .map(|(a, b)| a.clone() + Rat::from_int(BigInt::from(k)) * b.clone())
                .collect();
            if satisfies_invs(&cand) && !samples.iter().any(|p| p == &cand) {
                samples.push(cand);
            }
        }
    }
    samples
}

/// `Z` アフィン解空間（`particular + Z-span(kernel_basis)`）から整数点候補を複数サンプリングする。
pub fn sample_affine_points_z(
    particular: &[BigInt],
    kernel_basis: &[Vec<BigInt>],
    max_candidates: usize,
) -> Vec<Vec<BigInt>> {
    let mut samples = vec![particular.to_vec()];
    let shifts = [1i64, -1, 2, -2];
    'outer: for vec in kernel_basis {
        for &k in &shifts {
            if samples.len() >= max_candidates {
                break 'outer;
            }
            let cand: Vec<BigInt> = particular
                .iter()
                .zip(vec)
                .map(|(a, b)| a + BigInt::from(k) * b)
                .collect();
            if !samples.iter().any(|p| p == &cand) {
                samples.push(cand);
            }
        }
    }
    samples
}

fn lift_poly_z_to_q(p: &Poly<BigInt>) -> Poly<Rat> {
    let mut out = Poly::zero(p.num_vars(), Rat::zero());
    for (m, c) in p.terms() {
        out.add_term(m.clone(), Rat::from_int(c.clone()));
    }
    out
}

/// `Z` 上の連立等式・可逆制約を SNF → Rabinowitsch → 素数冪反証 → Hensel-Newton 順で解く。
pub fn solve_z_system_cascade(
    eqs_z: &[Poly<BigInt>],
    invs_z: &[Poly<BigInt>],
    var_order: &VarOrder,
    opts: &SystemCascadeOptions<'_>,
    limits: &ShigureLimits,
) -> Result<SystemCascadeOutcome, AlgebraError> {
    let num_vars = var_order.len();
    if eqs_z.iter().all(Poly::is_affine)
        && let Some((mat, rhs)) = try_affine_rows(eqs_z, num_vars)
    {
        match solve_affine_z(&mat, &rhs, num_vars)? {
            AffineSolutionZ::Inconsistent {
                row_certificate,
                divisor,
                rhs_value,
                verified,
            } => {
                return Ok(SystemCascadeOutcome::Inconsistent(
                    SystemEmptyWitness::Snf {
                        row_certificate,
                        divisor,
                        rhs_value,
                        verified,
                    },
                ));
            }
            AffineSolutionZ::Consistent {
                particular,
                kernel_basis,
                verified,
                ..
            } => {
                if invs_z.is_empty() {
                    let points =
                        sample_affine_points_z(&particular, &kernel_basis, opts.max_candidates);
                    return Ok(SystemCascadeOutcome::SolutionsZ {
                        points,
                        has_freedom: !kernel_basis.is_empty(),
                        witness: SystemZSuccessWitness::AffineWithFreedom {
                            kernel_dim: kernel_basis.len(),
                            verified,
                        },
                    });
                }
                if kernel_basis.is_empty() {
                    if !opts.check_unique_z_invertibles {
                        return Ok(SystemCascadeOutcome::SolutionsZ {
                            points: vec![particular],
                            has_freedom: false,
                            witness: SystemZSuccessWitness::AffineUniqueUnit,
                        });
                    }
                    let mut all_units = true;
                    for g in invs_z {
                        check_cancelled("z_affine_invertible")?;
                        let val = g.eval_at(&particular)?;
                        limits.check_bigint_bits(&val, "z_affine_invertible")?;
                        if !val.abs().is_one() {
                            all_units = false;
                            break;
                        }
                    }
                    if all_units {
                        return Ok(SystemCascadeOutcome::SolutionsZ {
                            points: vec![particular],
                            has_freedom: false,
                            witness: SystemZSuccessWitness::AffineUniqueUnit,
                        });
                    }
                    return Ok(SystemCascadeOutcome::Inconsistent(
                        SystemEmptyWitness::UniqueZNonUnit {
                            candidate: particular,
                        },
                    ));
                }
            }
        }
    }

    let eqs_q: Vec<Poly<Rat>> = eqs_z.iter().map(lift_poly_z_to_q).collect();
    let invs_q: Vec<Poly<Rat>> = invs_z.iter().map(lift_poly_z_to_q).collect();
    let rab = rabinowitsch_solve(&eqs_q, &invs_q, var_order)?;
    if rab.is_empty_over_closure {
        return Ok(SystemCascadeOutcome::Inconsistent(
            SystemEmptyWitness::Nullstellensatz {
                empty_witness: rab.empty_witness,
            },
        ));
    }

    if opts.enable_prime_power_refutation_z
        && let Some(obs) = try_prime_power_refutation_z(eqs_z, invs_z, num_vars, limits)?
        && obs.verified
    {
        return Ok(SystemCascadeOutcome::Inconsistent(
            SystemEmptyWitness::HenselObstruction(obs),
        ));
    }

    if opts.enable_hensel
        && let Some(w) =
            try_hensel_newton_root_z(eqs_z, invs_z, num_vars, opts.baseline_hint_z, limits)?
        && w.verified
    {
        return Ok(SystemCascadeOutcome::SolutionsZ {
            points: vec![w.point],
            has_freedom: false,
            witness: SystemZSuccessWitness::HenselLift {
                prime: w.prime,
                steps: w.steps,
            },
        });
    }

    Ok(SystemCascadeOutcome::Undetermined(
        SilenceReason::NonLinearRationalOrIntegerExistence {
            point_domain: PointDomain::IntegerPoints,
            detail: "ideal is nonempty over algebraic closure, but Q/Z point existence for nonlinear system is out of scope".to_owned(),
        },
    ))
}

/// `Q` 上の連立等式・可逆制約を線形 RREF → Rabinowitsch → Hensel-Newton 順で解く。
pub fn solve_q_system_cascade(
    eqs_q: &[Poly<Rat>],
    invs_q: &[Poly<Rat>],
    var_order: &VarOrder,
    opts: &SystemCascadeOptions<'_>,
    limits: &ShigureLimits,
) -> Result<SystemCascadeOutcome, AlgebraError> {
    let num_vars = var_order.len();
    if opts.allow_q_affine_with_invs
        && eqs_q.iter().all(Poly::is_affine)
        && let Some((mat, rhs)) = try_affine_rows(eqs_q, num_vars)
    {
        match solve_affine_q(&mat, &rhs, num_vars)? {
            AffineSolutionQ::Inconsistent {
                certificate,
                verified,
            } => {
                return Ok(SystemCascadeOutcome::Inconsistent(
                    SystemEmptyWitness::AffineQ {
                        certificate,
                        verified,
                    },
                ));
            }
            AffineSolutionQ::Consistent {
                particular,
                kernel_basis,
                verified,
            } => {
                let is_unique = kernel_basis.is_empty();
                if invs_q.is_empty() || is_unique {
                    let points = sample_affine_points_q(
                        &particular,
                        &kernel_basis,
                        &[],
                        opts.max_candidates,
                    );
                    return Ok(SystemCascadeOutcome::SolutionsQ {
                        points,
                        has_freedom: !is_unique,
                        witness: SystemQSuccessWitness::AffineQ {
                            kernel_dim: kernel_basis.len(),
                            verified,
                        },
                    });
                }
                let pts = sample_affine_points_q(
                    &particular,
                    &kernel_basis,
                    invs_q,
                    opts.max_enum_points,
                );
                if !pts.is_empty() {
                    return Ok(SystemCascadeOutcome::SolutionsQ {
                        points: pts,
                        has_freedom: true,
                        witness: SystemQSuccessWitness::AffineQ {
                            kernel_dim: kernel_basis.len(),
                            verified,
                        },
                    });
                }
            }
        }
    } else if invs_q.is_empty() && eqs_q.iter().all(Poly::is_affine) {
        match solve_polynomial_system_q(eqs_q, &[], var_order, &PointDomain::RationalPoints) {
            SystemPointOutcome::AffineQ(AffineSolutionQ::Consistent {
                particular,
                kernel_basis,
                verified,
            }) => {
                let points =
                    sample_affine_points_q(&particular, &kernel_basis, &[], opts.max_candidates);
                return Ok(SystemCascadeOutcome::SolutionsQ {
                    points,
                    has_freedom: !kernel_basis.is_empty(),
                    witness: SystemQSuccessWitness::AffineQ {
                        kernel_dim: kernel_basis.len(),
                        verified,
                    },
                });
            }
            SystemPointOutcome::AffineQ(AffineSolutionQ::Inconsistent {
                certificate,
                verified,
            }) => {
                return Ok(SystemCascadeOutcome::Inconsistent(
                    SystemEmptyWitness::AffineQ {
                        certificate,
                        verified,
                    },
                ));
            }
            SystemPointOutcome::Empty { witness } => {
                return Ok(SystemCascadeOutcome::Inconsistent(
                    SystemEmptyWitness::Nullstellensatz {
                        empty_witness: witness,
                    },
                ));
            }
            SystemPointOutcome::Undetermined(reason) => {
                return Ok(SystemCascadeOutcome::Undetermined(reason));
            }
            _ => {}
        }
    }

    if !invs_q.is_empty() || !eqs_q.iter().all(Poly::is_affine) {
        let rab = rabinowitsch_solve(eqs_q, invs_q, var_order)?;
        if rab.is_empty_over_closure {
            return Ok(SystemCascadeOutcome::Inconsistent(
                SystemEmptyWitness::Nullstellensatz {
                    empty_witness: rab.empty_witness,
                },
            ));
        }

        if let Some((mat, rhs)) = try_affine_rows(&rab.parameter_equations, num_vars)
            && let AffineSolutionQ::Consistent {
                particular,
                kernel_basis,
                ..
            } = solve_affine_q(&mat, &rhs, num_vars)?
        {
            let pts =
                sample_affine_points_q(&particular, &kernel_basis, invs_q, opts.max_candidates);
            if !pts.is_empty() {
                return Ok(SystemCascadeOutcome::SolutionsQ {
                    points: pts,
                    has_freedom: !kernel_basis.is_empty(),
                    witness: SystemQSuccessWitness::RabinowitschAffineQ {
                        kernel_dim: kernel_basis.len(),
                    },
                });
            }
        }
    }

    if opts.enable_hensel
        && let Some(w) =
            try_hensel_newton_root_q(eqs_q, invs_q, num_vars, opts.baseline_hint_q, limits)?
        && w.verified
    {
        return Ok(SystemCascadeOutcome::SolutionsQ {
            points: vec![w.point],
            has_freedom: false,
            witness: SystemQSuccessWitness::HenselLift {
                prime: w.prime,
                steps: w.steps,
            },
        });
    }

    Ok(SystemCascadeOutcome::Undetermined(
        SilenceReason::NonLinearRationalOrIntegerExistence {
            point_domain: PointDomain::RationalPoints,
            detail: "ideal is nonempty over algebraic closure, but Q/Z point existence for nonlinear system is out of scope".to_owned(),
        },
    ))
}

/// `F_p` 上の連立等式・可逆制約を指定モード（代数求解 vs 全解列挙）で解く。
pub fn solve_fp_system_cascade(
    eqs_fp: &[Poly<FpElem>],
    invs_fp: &[Poly<FpElem>],
    var_order: &VarOrder,
    modulus: &BigUint,
    opts: &SystemCascadeOptions<'_>,
    limits: &ShigureLimits,
) -> Result<SystemCascadeOutcome, AlgebraError> {
    match opts.fp_mode {
        FpSolveMode::Algebraic => {
            match solve_fp_algebraic(
                eqs_fp,
                invs_fp,
                var_order,
                modulus,
                opts.max_candidates,
                limits,
            ) {
                Ok(FpAlgebraicOutcome::Empty { witness }) => Ok(
                    SystemCascadeOutcome::Inconsistent(SystemEmptyWitness::FpEmpty { witness }),
                ),
                Ok(FpAlgebraicOutcome::Solutions(sols)) => {
                    let total_found = sols.len();
                    let has_freedom = total_found > 1;
                    let solutions: Vec<_> = sols.into_iter().take(opts.max_candidates).collect();
                    Ok(SystemCascadeOutcome::SolutionsFp {
                        solutions,
                        has_freedom,
                        total_found,
                        enumerated: false,
                    })
                }
                Err(reason) => Ok(SystemCascadeOutcome::Undetermined(reason)),
            }
        }
        FpSolveMode::FullEnumeration => {
            match solve_fp_enumeration(
                eqs_fp,
                invs_fp,
                var_order.len(),
                modulus,
                opts.max_fp_points,
            ) {
                Ok(res) if res.solutions.is_empty() => Ok(SystemCascadeOutcome::Inconsistent(
                    SystemEmptyWitness::Generic,
                )),
                Ok(res) => {
                    let total_found = res.solutions.len();
                    Ok(SystemCascadeOutcome::SolutionsFp {
                        solutions: res.solutions,
                        has_freedom: total_found > 1,
                        total_found,
                        enumerated: true,
                    })
                }
                Err(reason) => Ok(SystemCascadeOutcome::Undetermined(reason)),
            }
        }
    }
}

/// `PolyExpr` 列を係数域 `domain` に展開して 3 係数域連立求解カスケードを直接実行する。
pub fn solve_poly_expr_system_cascade(
    domain: &CoeffDomain,
    eq_exprs: &[PolyExpr],
    inv_exprs: &[PolyExpr],
    var_order: &VarOrder,
    bindings: &ExprBindings,
    opts: &SystemCascadeOptions<'_>,
    limits: &ShigureLimits,
) -> Result<SystemCascadeOutcome, AlgebraError> {
    match domain {
        CoeffDomain::Z => {
            let eqs_z: Vec<Poly<BigInt>> = eq_exprs
                .iter()
                .map(|p| Poly::from_expr_z(p, bindings))
                .collect::<Result<_, _>>()?;
            let invs_z: Vec<Poly<BigInt>> = inv_exprs
                .iter()
                .map(|p| Poly::from_expr_z(p, bindings))
                .collect::<Result<_, _>>()?;
            solve_z_system_cascade(&eqs_z, &invs_z, var_order, opts, limits)
        }
        CoeffDomain::Q => {
            let eqs_q: Vec<Poly<Rat>> = eq_exprs
                .iter()
                .map(|p| Poly::from_expr_q(p, bindings))
                .collect::<Result<_, _>>()?;
            let invs_q: Vec<Poly<Rat>> = inv_exprs
                .iter()
                .map(|p| Poly::from_expr_q(p, bindings))
                .collect::<Result<_, _>>()?;
            solve_q_system_cascade(&eqs_q, &invs_q, var_order, opts, limits)
        }
        CoeffDomain::Fp(modulus) => {
            let eqs_fp: Vec<Poly<FpElem>> = eq_exprs
                .iter()
                .map(|p| Poly::from_expr_fp(p, bindings, modulus))
                .collect::<Result<_, _>>()?;
            let invs_fp: Vec<Poly<FpElem>> = inv_exprs
                .iter()
                .map(|p| Poly::from_expr_fp(p, bindings, modulus))
                .collect::<Result<_, _>>()?;
            solve_fp_system_cascade(&eqs_fp, &invs_fp, var_order, modulus, opts, limits)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::ScalarLit;

    #[test]
    fn system_solve_cascade_across_z_q_fp() {
        let vo = VarOrder::new(vec!["x".to_owned()]).unwrap();
        let bindings = ExprBindings::params_only(&vo);
        let limits = ShigureLimits::default();
        let opts = SystemCascadeOptions::default();

        // Z: x - 3 = 0, inv: x - 2 is unit (±1) -> x = 3 (AffineUniqueUnit)
        let eq_z = vec![PolyExpr::diff(PolyExpr::param("x"), PolyExpr::int(3))];
        let inv_z = vec![PolyExpr::diff(PolyExpr::param("x"), PolyExpr::int(2))];
        match solve_poly_expr_system_cascade(
            &CoeffDomain::Z,
            &eq_z,
            &inv_z,
            &vo,
            &bindings,
            &opts,
            &limits,
        )
        .unwrap()
        {
            SystemCascadeOutcome::SolutionsZ {
                points, witness, ..
            } => {
                assert_eq!(points, vec![vec![BigInt::from(3)]]);
                assert_eq!(witness, SystemZSuccessWitness::AffineUniqueUnit);
            }
            other => panic!("expected Z solution, got {other:?}"),
        }

        // Q: 2x - 1 = 0, inv: x != 0 -> x = 1/2
        let eq_q = vec![PolyExpr::diff(
            PolyExpr::prod(PolyExpr::rat(2, 1).unwrap(), PolyExpr::param("x")),
            PolyExpr::rat(1, 1).unwrap(),
        )];
        let inv_q = vec![PolyExpr::param("x")];
        match solve_poly_expr_system_cascade(
            &CoeffDomain::Q,
            &eq_q,
            &inv_q,
            &vo,
            &bindings,
            &opts,
            &limits,
        )
        .unwrap()
        {
            SystemCascadeOutcome::SolutionsQ { points, .. } => {
                assert_eq!(
                    points,
                    vec![vec![Rat::new(BigInt::from(1), BigInt::from(2)).unwrap()]]
                );
            }
            other => panic!("expected Q solution, got {other:?}"),
        }

        // F_5: x^2 - 1 = 0 -> {1, 4} under FullEnumeration
        let p5 = BigUint::from(5u32);
        let eq_fp = vec![PolyExpr::diff(
            PolyExpr::prod(PolyExpr::param("x"), PolyExpr::param("x")),
            PolyExpr::constant(ScalarLit::fp(BigInt::from(1), p5.clone()).unwrap()),
        )];
        let enum_opts = SystemCascadeOptions {
            fp_mode: FpSolveMode::FullEnumeration,
            ..SystemCascadeOptions::default()
        };
        match solve_poly_expr_system_cascade(
            &CoeffDomain::Fp(p5),
            &eq_fp,
            &[],
            &vo,
            &bindings,
            &enum_opts,
            &limits,
        )
        .unwrap()
        {
            SystemCascadeOutcome::SolutionsFp {
                total_found,
                enumerated,
                ..
            } => {
                assert!(enumerated);
                assert_eq!(total_found, 2);
            }
            other => panic!("expected Fp solutions, got {other:?}"),
        }
    }
}
