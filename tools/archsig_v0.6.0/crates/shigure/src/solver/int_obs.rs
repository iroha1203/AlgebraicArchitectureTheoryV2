//! AAT 第16章 §16.12・付録 C §C.5–C.7（整数障害の有限素数冪判定・元の比較写像の零性反映・調和レギュレータ）計算核。

use super::int_obs_invariants::compute_period_bound_and_invariants;
use super::int_obs_math::{
    check_z, crt_combine_vectors, eval_q_lift_vec, factor_prime_powers,
    lemma_c4_eliminate_and_project, mat_vec_z, solve_mod_prime_power, zero_mat_z,
};
use super::open_repair::{map_algebra_err, push_clause_unique};
use crate::ShigureLimits;
use crate::algebra::scalar::RingCoeff;
use crate::algebra::snf::SnfFactorizationZ;
use crate::ir::change::PointDomain;
use crate::ir::int_obs::{CheckedIntObsTask, IntObsComplexSpec};
use crate::ir::provenance::MathClause;
use crate::ir::result::{ApplicabilityCheck, SilenceReason, SolverDetail, SolverOutcome, Verdict};
use crate::ir::result::int_obs::{
    IntObsOutcomeDetail, IntObsRepairCheckDetail, IntObsZeroReflectionDetail, NonReflectionWitness,
    PrimePowerCheckEntry,
};
use crate::ir::term::{CoeffDomain, ScalarLit};
use num_bigint::BigInt;
use num_traits::Zero;
use std::collections::BTreeMap;

fn silence_detail(r: &SilenceReason) -> String {
    r.code().to_owned()
}

fn undetermined(
    task: &CheckedIntObsTask,
    checks: Vec<ApplicabilityCheck>,
    clauses: Vec<MathClause>,
    reason: SilenceReason,
) -> SolverOutcome {
    let mut prov = task.provenance().clone();
    prov.clauses.extend(clauses);
    SolverOutcome::empty_fields(
        Verdict::Undetermined(reason),
        task.coeff_domain().clone(),
        PointDomain::IntegerPoints,
        checks,
        prov,
    )
}

fn convert_z_lit(lit: &ScalarLit, limits: &ShigureLimits) -> Result<BigInt, SilenceReason> {
    let val = match lit {
        ScalarLit::Z(n) => n.clone(),
        ScalarLit::Q { num, den } if *den == BigInt::from(1) => num.clone(),
        ScalarLit::Q { .. } | ScalarLit::Fp { .. } => {
            return Err(SilenceReason::UnsupportedCoeffRing {
                domain: CoeffDomain::Z,
                detail: "integer_obstruction requires integer scalar literals".to_owned(),
            });
        }
    };
    check_z(&val, limits, "integer_obstruction scalar")?;
    Ok(val)
}

fn convert_z_vec(vec: &[ScalarLit], limits: &ShigureLimits) -> Result<Vec<BigInt>, SilenceReason> {
    vec.iter().map(|v| convert_z_lit(v, limits)).collect()
}

fn convert_z_mat(
    mat: &[Vec<ScalarLit>],
    limits: &ShigureLimits,
) -> Result<Vec<Vec<BigInt>>, SilenceReason> {
    mat.iter().map(|r| convert_z_vec(r, limits)).collect()
}

fn check_complex_limits_and_cochain(
    c: &IntObsComplexSpec,
    limits: &ShigureLimits,
    label: &str,
) -> Result<BTreeMap<usize, Vec<Vec<BigInt>>>, SilenceReason> {
    for (deg, &d) in c.dims.iter().enumerate() {
        if d > limits.max_int_obs_dim {
            return Err(SilenceReason::ResourceLimitExceeded {
                limit_name: "max_int_obs_dim".to_owned(),
                limit: limits.max_int_obs_dim as u64,
                observed: d as u64,
                detail: format!(
                    "{label} dim[{deg}]={d} exceeds max_int_obs_dim ({})",
                    limits.max_int_obs_dim
                ),
            });
        }
    }
    let mut diffs = BTreeMap::new();
    for (&k, mat) in &c.diffs {
        diffs.insert(k, convert_z_mat(mat, limits)?);
    }
    for k in 0..c.dims.len().saturating_sub(2) {
        if let (Some(dk), Some(dk1)) = (diffs.get(&k), diffs.get(&(k + 1))) {
            let prod =
                super::int_obs_math::mat_mul_z(dk1, dk, c.dims[k], limits, "cochain d^{k+1}*d^k")?;
            if prod.iter().flatten().any(|x| !x.is_zero()) {
                return Err(SilenceReason::ApplicabilityConditionNotMet {
                    condition: "cochain_d_squared_zero".to_owned(),
                    detail: format!("{label}: cochain condition d^{}*d^{k} != 0", k + 1),
                });
            }
        }
    }
    Ok(diffs)
}

fn run_repair_check(
    dims: &[usize],
    diffs: &BTreeMap<usize, Vec<Vec<BigInt>>>,
    degree: usize,
    z: &[BigInt],
    limits: &ShigureLimits,
) -> Result<IntObsRepairCheckDetail, SilenceReason> {
    if let Some(dn) = diffs.get(&degree) {
        let dz = mat_vec_z(dn, z, limits, "cocycle d^n z")?;
        if dz.iter().any(|x| !x.is_zero()) {
            return Err(SilenceReason::ApplicabilityConditionNotMet {
                condition: "repair_check_cocycle".to_owned(),
                detail: format!("repair_check cocycle fails d^{degree} z == 0"),
            });
        }
    }
    let b = dims[degree];
    let prev_dim = if degree == 0 { 0 } else { dims[degree - 1] };
    let a = if degree == 0 {
        zero_mat_z(b, 0)
    } else {
        diffs
            .get(&(degree - 1))
            .cloned()
            .unwrap_or_else(|| zero_mat_z(b, prev_dim))
    };

    let proj = lemma_c4_eliminate_and_project(&a, prev_dim, z, limits)?;
    let g_n = proj.faddeev.det_prime.clone();
    let snf =
        SnfFactorizationZ::compute_with_limits(&a, prev_dim, limits).map_err(map_algebra_err)?;
    let snf_sol = snf.solve_rhs(&a, z).map_err(map_algebra_err)?;
    let rank_ok = proj.faddeev.rank == snf.rank;

    let mut prime_power_checks = Vec::new();
    let mut crt_solution = None;
    let mut integer_repair = None;
    let mut all_residues_verified = true;

    if g_n > BigInt::from(1) {
        let factors = factor_prime_powers(&g_n, limits)?;
        let mut congruences = Vec::new();
        for (p, alpha) in factors {
            let mod_val = BigInt::from(p.pow(alpha));
            let res = solve_mod_prime_power(&a, prev_dim, z, &p, alpha);
            all_residues_verified &= res.residue_verified;
            if let Some(sol) = &res.solution {
                congruences.push((sol.clone(), mod_val.clone()));
            }
            prime_power_checks.push(PrimePowerCheckEntry {
                prime: p.to_string(),
                exponent: alpha,
                modulus: mod_val.to_string(),
                solvable: res.solvable,
                solution_mod_p_alpha: res
                    .solution
                    .map(|v| v.into_iter().map(|x| x.to_string()).collect()),
                residue_verified: res.residue_verified,
            });
        }
        let all_mod_solvable = prime_power_checks.iter().all(|e| e.solvable);
        if proj.harmonic_norm_sq.coeff_is_zero() && all_mod_solvable {
            let a0 = crt_combine_vectors(&congruences, prev_dim, limits)?;
            let aa0 = mat_vec_z(&a, &a0, limits, "A * a0")?;
            let mut y = Vec::with_capacity(b);
            for (z_i, aa0_i) in z.iter().zip(&aa0) {
                let diff = z_i - aa0_i;
                let (q, r) = num_integer::Integer::div_rem(&diff, &g_n);
                if !r.is_zero() {
                    return Err(SilenceReason::FiniteEnumerationOutOfScope {
                        detail: "CRT lift remainder non-zero despite mod g_n solvability"
                            .to_owned(),
                    });
                }
                y.push(q);
            }
            let v_lift = eval_q_lift_vec(&proj.a_t, &proj.p_mat, &proj.faddeev.q_poly, &y, limits)?;
            let repair: Vec<BigInt> = a0.iter().zip(&v_lift).map(|(x, v)| x + v).collect();
            crt_solution = Some(a0.into_iter().map(|x| x.to_string()).collect());
            integer_repair = Some(repair);
        }
    } else if proj.harmonic_norm_sq.coeff_is_zero() {
        crt_solution = Some(vec!["0".to_owned(); prev_dim]);
        integer_repair = Some(proj.u_vec.clone());
    }

    let repair_verified = if let Some(rep) = &integer_repair {
        let a_rep = mat_vec_z(&a, rep, limits, "A * repair")?;
        a_rep == z
    } else {
        true
    };
    let crt_agrees_with_snf =
        integer_repair.is_some() == snf_sol.solvable && snf_sol.reeval_verified;
    let reeval_verified = proj.projection_verified
        && rank_ok
        && all_residues_verified
        && repair_verified
        && crt_agrees_with_snf;

    Ok(IntObsRepairCheckDetail {
        degree,
        rank: proj.faddeev.rank,
        g_n: g_n.to_string(),
        characteristic_poly: proj
            .faddeev
            .charpoly
            .into_iter()
            .map(|c| c.to_string())
            .collect(),
        q_poly: proj
            .faddeev
            .q_poly
            .into_iter()
            .map(|c| c.to_string())
            .collect(),
        harmonic_projection: proj.harmonic.into_iter().map(|r| r.to_string()).collect(),
        harmonic_norm_sq: proj.harmonic_norm_sq.to_string(),
        rational_repair: proj
            .rational_repair
            .map(|v| v.into_iter().map(|r| r.to_string()).collect()),
        prime_power_checks,
        crt_solution,
        integer_repair: integer_repair.map(|v| v.into_iter().map(|x| x.to_string()).collect()),
        snf_solvable: snf_sol.solvable,
        crt_agrees_with_snf,
        reeval_verified,
    })
}

fn run_zero_reflection(
    c_spec: &IntObsComplexSpec,
    c_diffs: &BTreeMap<usize, Vec<Vec<BigInt>>>,
    d_spec: &IntObsComplexSpec,
    d_diffs: &BTreeMap<usize, Vec<Vec<BigInt>>>,
    degree: usize,
    raw_maps: &BTreeMap<usize, Vec<Vec<ScalarLit>>>,
    limits: &ShigureLimits,
) -> Result<IntObsZeroReflectionDetail, SilenceReason> {
    let mut maps = BTreeMap::new();
    for (&k, mat) in raw_maps {
        maps.insert(k, convert_z_mat(mat, limits)?);
    }
    for k in 0..c_spec.dims.len().saturating_sub(1) {
        let fk = maps
            .get(&k)
            .cloned()
            .unwrap_or_else(|| zero_mat_z(d_spec.dims[k], c_spec.dims[k]));
        let fk1 = maps
            .get(&(k + 1))
            .cloned()
            .unwrap_or_else(|| zero_mat_z(d_spec.dims[k + 1], c_spec.dims[k + 1]));
        let dc = c_diffs
            .get(&k)
            .cloned()
            .unwrap_or_else(|| zero_mat_z(c_spec.dims[k + 1], c_spec.dims[k]));
        let dd = d_diffs
            .get(&k)
            .cloned()
            .unwrap_or_else(|| zero_mat_z(d_spec.dims[k + 1], d_spec.dims[k]));
        let lhs = super::int_obs_math::mat_mul_z(&fk1, &dc, c_spec.dims[k], limits, "F d_C")?;
        let rhs = super::int_obs_math::mat_mul_z(&dd, &fk, c_spec.dims[k], limits, "d_D F")?;
        if lhs != rhs {
            return Err(SilenceReason::ApplicabilityConditionNotMet {
                condition: "chain_map_commutes".to_owned(),
                detail: format!("chain map relation F^{}*d_C^{k} != d_D^{k}*F^{k}", k + 1),
            });
        }
    }

    let dim_cn = c_spec.dims[degree];
    let dim_c_next = if degree + 1 < c_spec.dims.len() {
        c_spec.dims[degree + 1]
    } else {
        0
    };
    let dim_c_prev = if degree == 0 {
        0
    } else {
        c_spec.dims[degree - 1]
    };
    let dim_dn = d_spec.dims[degree];
    let dim_d_prev = if degree == 0 {
        0
    } else {
        d_spec.dims[degree - 1]
    };

    let d_cn = c_diffs
        .get(&degree)
        .cloned()
        .unwrap_or_else(|| zero_mat_z(dim_c_next, dim_cn));
    let d_c_prev = if degree == 0 {
        zero_mat_z(dim_cn, 0)
    } else {
        c_diffs
            .get(&(degree - 1))
            .cloned()
            .unwrap_or_else(|| zero_mat_z(dim_cn, dim_c_prev))
    };
    let d_d_prev = if degree == 0 {
        zero_mat_z(dim_dn, 0)
    } else {
        d_diffs
            .get(&(degree - 1))
            .cloned()
            .unwrap_or_else(|| zero_mat_z(dim_dn, dim_d_prev))
    };
    let f_n = maps
        .get(&degree)
        .cloned()
        .unwrap_or_else(|| zero_mat_z(dim_dn, dim_cn));

    // M_F^n = [ d_C^n   0 ; F^n  -d_D^{n-1} ]
    let total_cols = dim_cn + dim_d_prev;
    let mut cone_mat = Vec::with_capacity(dim_c_next + dim_dn);
    for row in &d_cn {
        let mut r = row.clone();
        r.extend(vec![BigInt::zero(); dim_d_prev]);
        cone_mat.push(r);
    }
    for (f_row, d_row) in f_n.iter().zip(&d_d_prev) {
        let mut r = f_row.clone();
        for x in d_row {
            r.push(-x);
        }
        cone_mat.push(r);
    }

    let snf_cone = SnfFactorizationZ::compute_with_limits(&cone_mat, total_cols, limits)
        .map_err(map_algebra_err)?;
    let snf_c_prev = SnfFactorizationZ::compute_with_limits(&d_c_prev, dim_c_prev, limits)
        .map_err(map_algebra_err)?;

    let mut all_basis_verified = snf_cone.umv_verified
        && snf_cone.unimodular_verified
        && snf_c_prev.umv_verified
        && snf_c_prev.unimodular_verified;
    let mut witness = None;
    for kb in &snf_cone.kernel_basis {
        let z_part = kb[..dim_cn].to_vec();
        let b_part = kb[dim_cn..].to_vec();
        let dz = mat_vec_z(&d_cn, &z_part, limits, "cone check d_C z")?;
        let fz = mat_vec_z(&f_n, &z_part, limits, "cone check F z")?;
        let db = mat_vec_z(&d_d_prev, &b_part, limits, "cone check d_D b")?;
        let cocycle_ok = dz.iter().all(BigInt::is_zero);
        let cone_ok = fz == db;
        all_basis_verified &= cocycle_ok && cone_ok;

        let sol = snf_c_prev
            .solve_rhs(&d_c_prev, &z_part)
            .map_err(map_algebra_err)?;
        all_basis_verified &= sol.reeval_verified;
        if !sol.solvable && witness.is_none() {
            witness = Some(NonReflectionWitness {
                cocycle_z: z_part.into_iter().map(|x| x.to_string()).collect(),
                coboundary_b: b_part.into_iter().map(|x| x.to_string()).collect(),
                c_cocycle_verified: cocycle_ok,
                cone_relation_verified: cone_ok,
                not_coboundary_verified: sol.reeval_verified,
            });
        }
    }

    Ok(IntObsZeroReflectionDetail {
        degree,
        map_matrix: f_n
            .iter()
            .map(|r| r.iter().map(ToString::to_string).collect())
            .collect(),
        cone_matrix: cone_mat
            .iter()
            .map(|r| r.iter().map(ToString::to_string).collect())
            .collect(),
        cone_kernel_basis: snf_cone
            .kernel_basis
            .iter()
            .map(|r| r.iter().map(ToString::to_string).collect())
            .collect(),
        zero_reflecting: witness.is_none(),
        non_reflection_witness: witness,
        reeval_verified: all_basis_verified,
    })
}

/// 第16章 §16.12・付録 C §C.5–C.7 の `integer_obstruction` タスクを実行する。
pub fn solve_integer_obstruction_task(task: &CheckedIntObsTask) -> SolverOutcome {
    let spec = task.spec();
    let limits = crate::limits::active_limits();

    if *task.coeff_domain() != CoeffDomain::Z {
        let reason = SilenceReason::UnsupportedCoeffRing {
            domain: task.coeff_domain().clone(),
            detail: "integer_obstruction requires integer ring Z".to_owned(),
        };
        return undetermined(
            task,
            vec![ApplicabilityCheck::failed(
                "coeff_domain_Z",
                MathClause::AatAppCThmCDot5,
                "integer_obstruction requires integer ring Z",
            )],
            vec![MathClause::AatAppCThmCDot5],
            reason,
        );
    }
    if !spec.unobserved_slots.is_empty() {
        let reason = SilenceReason::UnobservedDependency {
            slots: spec.unobserved_slots.clone(),
        };
        return undetermined(
            task,
            vec![ApplicabilityCheck::failed(
                "all_inputs_observed",
                MathClause::AatCh16Ex16Dot30,
                format!("unobserved slots: {}", spec.unobserved_slots.join(", ")),
            )],
            vec![MathClause::AatCh16Ex16Dot30],
            reason,
        );
    }

    let c_diffs = match check_complex_limits_and_cochain(&spec.complex, &limits, "complex") {
        Ok(d) => d,
        Err(reason) => {
            let msg = silence_detail(&reason);
            return undetermined(
                task,
                vec![ApplicabilityCheck::failed(
                    "complex_cochain_and_limits",
                    MathClause::AatAppCLemCDot4,
                    msg,
                )],
                vec![MathClause::AatAppCLemCDot4],
                reason,
            );
        }
    };

    let mut clauses = Vec::new();
    let mut checks = vec![
        ApplicabilityCheck::passed("coeff_domain_Z", MathClause::AatAppCThmCDot5),
        ApplicabilityCheck::passed("all_inputs_observed", MathClause::AatCh16Ex16Dot30),
        ApplicabilityCheck::passed("complex_cochain", MathClause::AatAppCLemCDot4),
    ];

    let repair_detail = if let Some(rc) = &spec.repair_check {
        for cl in [
            MathClause::AatCh16Ex16Dot30,
            MathClause::AatAppCLemCDot4,
            MathClause::AatAppCThmCDot5,
        ] {
            push_clause_unique(&mut clauses, cl);
        }
        let z = match convert_z_vec(&rc.cocycle, &limits) {
            Ok(v) => v,
            Err(r) => return undetermined(task, checks, clauses, r),
        };
        match run_repair_check(&spec.complex.dims, &c_diffs, rc.degree, &z, &limits) {
            Ok(det) => {
                checks.push(ApplicabilityCheck::passed(
                    "lemma_c4_and_thm_c5_repair_check",
                    MathClause::AatAppCThmCDot5,
                ));
                Some(det)
            }
            Err(r) => return undetermined(task, checks, clauses, r),
        }
    } else {
        None
    };

    let zr_detail = if let (Some(zr), Some(d_spec)) = (&spec.zero_reflection, &spec.target_complex)
    {
        for cl in [
            MathClause::AatCh16Const16Dot28,
            MathClause::AatCh16Thm16Dot29,
            MathClause::AatCh16Ex16Dot30,
        ] {
            push_clause_unique(&mut clauses, cl);
        }
        let d_diffs = match check_complex_limits_and_cochain(d_spec, &limits, "target_complex") {
            Ok(d) => d,
            Err(r) => return undetermined(task, checks, clauses, r),
        };
        match run_zero_reflection(
            &spec.complex,
            &c_diffs,
            d_spec,
            &d_diffs,
            zr.degree,
            &zr.maps,
            &limits,
        ) {
            Ok(det) => {
                checks.push(ApplicabilityCheck::passed(
                    "thm_16_29_mapping_cone",
                    MathClause::AatCh16Thm16Dot29,
                ));
                Some(det)
            }
            Err(r) => return undetermined(task, checks, clauses, r),
        }
    } else {
        None
    };

    let pb_detail = if let Some(pb) = &spec.period_bound {
        for cl in [
            MathClause::AatAppCLemCDot6,
            MathClause::AatAppCThmCDot7,
            MathClause::AatAppCPropCDot9,
        ] {
            push_clause_unique(&mut clauses, cl);
        }
        let z = match &pb.cocycle {
            Some(v) => match convert_z_vec(v, &limits) {
                Ok(vz) => {
                    if let Some(dn) = c_diffs.get(&pb.degree) {
                        match mat_vec_z(dn, &vz, &limits, "period_bound cocycle d^n z") {
                            Ok(dz) if dz.iter().any(|x| !x.is_zero()) => {
                                return undetermined(
                                    task,
                                    checks,
                                    clauses,
                                    SilenceReason::ApplicabilityConditionNotMet {
                                        condition: "period_bound_cocycle".to_owned(),
                                        detail: format!(
                                            "period_bound cocycle fails d^{} z == 0",
                                            pb.degree
                                        ),
                                    },
                                );
                            }
                            Ok(_) => {}
                            Err(r) => return undetermined(task, checks, clauses, r),
                        }
                    }
                    Some(vz)
                }
                Err(r) => return undetermined(task, checks, clauses, r),
            },
            None => None,
        };
        let basis = match &pb.cycle_basis {
            Some(mat) => match convert_z_mat(mat, &limits) {
                Ok(m) => Some(m),
                Err(r) => return undetermined(task, checks, clauses, r),
            },
            None => None,
        };
        match compute_period_bound_and_invariants(
            &spec.complex.dims,
            &c_diffs,
            pb.degree,
            z.as_deref(),
            basis.as_deref(),
            &limits,
        ) {
            Ok(det) => {
                checks.push(ApplicabilityCheck::passed(
                    "thm_c7_laplacian_and_prop_c9_period",
                    MathClause::AatAppCThmCDot7,
                ));
                Some(det)
            }
            Err(r) => return undetermined(task, checks, clauses, r),
        }
    } else {
        None
    };

    let all_reeval_verified = repair_detail.as_ref().is_none_or(|d| d.reeval_verified)
        && zr_detail.as_ref().is_none_or(|d| d.reeval_verified)
        && pb_detail.as_ref().is_none_or(|d| d.reeval_verified);

    if !all_reeval_verified {
        return undetermined(
            task,
            checks,
            clauses,
            SilenceReason::FiniteEnumerationOutOfScope {
                detail: "independent re-evaluation verification failed in integer_obstruction"
                    .to_owned(),
            },
        );
    }

    let refuted = repair_detail
        .as_ref()
        .is_some_and(|d| d.integer_repair.is_none())
        || zr_detail.as_ref().is_some_and(|d| !d.zero_reflecting)
        || pb_detail
            .as_ref()
            .is_some_and(|d| d.lower_bound_satisfied == Some(false));

    let verdict = if refuted {
        Verdict::Refuted
    } else {
        Verdict::Established
    };

    let mut prov = task.provenance().clone();
    prov.clauses.extend(clauses);
    let mut out = SolverOutcome::empty_fields(
        verdict,
        CoeffDomain::Z,
        PointDomain::IntegerPoints,
        checks,
        prov,
    );
    out.detail = SolverDetail::IntegerObstruction(Box::new(IntObsOutcomeDetail {
        task_name: spec.name.clone(),
        repair_check: repair_detail,
        zero_reflection: zr_detail,
        period_bound: pb_detail,
        all_reeval_verified,
    }));
    out
}
