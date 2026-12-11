//! 整数診断複体 $C_\Lambda$・Law 値別分解・係数変更・診断層 $B_\pi$・
//! 値合流 Mayer–Vietoris・診断次元実現の計算核（G-142 A–D・W1–W2 / AC5・AC7）。

use crate::algebra::cochain::{CochainComplex, CohomologyGroup};
use crate::algebra::scalar::{FpElem, Rat};
use crate::algebra::syzygy::FieldCoeff;
use crate::ir::change::PointDomain;
use crate::ir::diagnostics::{
    CheckedDiagnosticsTask, DiagnosticsReadoutSpec, DiagnosticsTaskSpec, SupportedNerveSpec,
};
use crate::ir::provenance::{MathClause, Provenance};
use crate::ir::result::deformation_artin::{DiagnosticsOutcomeDetail, LawValueBlockSummary};
use crate::ir::result::{ApplicabilityCheck, SilenceReason, SolverDetail, SolverOutcome, Verdict};
use crate::ir::term::{CoeffDomain, ScalarLit};
use crate::solver::diagnostics_change::{compute_coeff_change, compute_coeff_change_by_blocks};
use crate::solver::diagnostics_collision::{compute_collision_mv, compute_dimension_realization};
use crate::solver::diagnostics_strat::{
    compute_polynomial_stratification, compute_r_point_contrast, detect_upper_semicontinuity,
};
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Zero};
use std::collections::{BTreeMap, BTreeSet};

/// 診断複体（単一ブロックまたは全体複体）のセル次元上限を事前検査する。
///
/// `vec![vec![BigInt::zero(); dim_c]; dim_r]` の巨大密行列確保前に `max_int_obs_dim` で弾く。
pub(crate) fn check_diag_complex_dims(
    label: &str,
    dim0: usize,
    dim1: usize,
    dim2: usize,
) -> Result<(), SilenceReason> {
    let max_dim = crate::control::limit_get(|l| l.max_int_obs_dim);
    for (deg, d) in [(0usize, dim0), (1, dim1), (2, dim2)] {
        if d > max_dim {
            return Err(SilenceReason::ResourceLimitExceeded {
                limit_name: "max_int_obs_dim".to_owned(),
                limit: max_dim as u64,
                observed: d as u64,
                detail: format!("{label} dim[{deg}]={d} exceeds max_int_obs_dim ({max_dim})"),
            });
        }
    }
    Ok(())
}

fn check_diag_ctrl(ctx: &'static str) -> Result<(), SilenceReason> {
    crate::control::check_cancelled_silence(ctx)
}

/// 有限生成アーベル群の直和 torsion 因子群 `⊕ Z/d_i` を昇順整除鎖（不変因子列）へ正規化する。
fn normalize_torsion_invariants(mut divs: Vec<BigInt>) -> Vec<BigInt> {
    divs.retain(|d| *d > BigInt::one());
    let n = divs.len();
    for i in 0..n {
        for j in (i + 1)..n {
            let g = divs[i].gcd(&divs[j]);
            if g != divs[i] {
                let l = (&divs[i] / &g) * &divs[j];
                divs[i] = g;
                divs[j] = l;
            }
        }
    }
    divs.retain(|d| *d > BigInt::one());
    divs
}

fn ring_label_for_domain(domain: &CoeffDomain) -> String {
    match domain {
        CoeffDomain::Z => "Z".to_owned(),
        CoeffDomain::Q => "Q".to_owned(),
        CoeffDomain::Fp(p) => format!("F_{p}"),
    }
}

/// ブロック別コホモロジー結果の直和から全体 `DiagCohomologySummary` を厳密合成する。
fn combine_block_summaries(
    block_sums: &[DiagCohomologySummary],
    domain: &CoeffDomain,
) -> DiagCohomologySummary {
    let mut h0_free = 0usize;
    let mut h1_free = 0usize;
    let mut h2_free = 0usize;
    let mut raw_h1_torsion: Vec<BigInt> = Vec::new();
    let mut raw_h2_torsion: Vec<BigInt> = Vec::new();
    for b in block_sums {
        h0_free += b.h0_free_rank;
        h1_free += b.h1_free_rank;
        h2_free += b.h2_free_rank;
        for t in &b.h1_torsion {
            if let Ok(d) = t.parse::<BigInt>() {
                raw_h1_torsion.push(d);
            }
        }
        for t in &b.h2_torsion {
            if let Ok(d) = t.parse::<BigInt>() {
                raw_h2_torsion.push(d);
            }
        }
    }
    let h1_torsion_invs = if matches!(domain, CoeffDomain::Z) {
        normalize_torsion_invariants(raw_h1_torsion)
    } else {
        Vec::new()
    };
    let h2_torsion_invs = if matches!(domain, CoeffDomain::Z) {
        normalize_torsion_invariants(raw_h2_torsion)
    } else {
        Vec::new()
    };
    let label = ring_label_for_domain(domain);
    let h0_grp = CohomologyGroup::free(h0_free);
    let h1_grp = CohomologyGroup {
        free_rank: h1_free,
        torsion_invariants: h1_torsion_invs.clone(),
    };
    let h2_grp = CohomologyGroup {
        free_rank: h2_free,
        torsion_invariants: h2_torsion_invs.clone(),
    };
    DiagCohomologySummary {
        d1_d0_zero_verified: true,
        h0_summary: h0_grp.display(&label),
        h1_summary: h1_grp.display(&label),
        h2_summary: h2_grp.display(&label),
        h0_free_rank: h0_free,
        h1_free_rank: h1_free,
        h1_torsion: h1_torsion_invs.iter().map(ToString::to_string).collect(),
        h2_free_rank: h2_free,
        h2_torsion: h2_torsion_invs.iter().map(ToString::to_string).collect(),
    }
}

/// 交差支持を計算済みの K1 `TargetSupportedNerve`。
#[derive(Clone, Debug)]
pub(crate) struct ComputedNerve {
    pub(crate) chart_names: Vec<String>,
    pub(crate) chart_supports: Vec<BTreeSet<String>>,
    pub(crate) edges: Vec<ComputedNerveEdge>,
    pub(crate) faces: Vec<ComputedNerveFace>,
}

#[derive(Clone, Debug)]
pub(crate) struct ComputedNerveEdge {
    pub(crate) left_idx: usize,
    pub(crate) right_idx: usize,
    pub(crate) support: BTreeSet<String>,
}

#[derive(Clone, Debug)]
pub(crate) struct ComputedNerveFace {
    pub(crate) e0_idx: usize,
    pub(crate) e1_idx: usize,
    pub(crate) e2_idx: usize,
    pub(crate) support: BTreeSet<String>,
}

/// セル次数ごとの `(law_name, value_label)` 座標系と整数微分行列（0, 1, -1）。
#[derive(Clone, Debug)]
pub(crate) struct DiagnosticComplexData {
    pub(crate) coords0: Vec<(usize, String, String)>,
    pub(crate) coords1: Vec<(usize, String, String)>,
    pub(crate) coords2: Vec<(usize, String, String)>,
    pub(crate) d0_z: Vec<Vec<BigInt>>,
    pub(crate) d1_z: Vec<Vec<BigInt>>,
}

/// 任意の診断係数環 `Λ ∈ {Z, Q, F_p}` 上のコホモロジー要約。
#[derive(Clone, Debug)]
pub(crate) struct DiagCohomologySummary {
    pub(crate) d1_d0_zero_verified: bool,
    pub(crate) h0_summary: String,
    pub(crate) h1_summary: String,
    pub(crate) h2_summary: String,
    pub(crate) h0_free_rank: usize,
    pub(crate) h1_free_rank: usize,
    pub(crate) h1_torsion: Vec<String>,
    pub(crate) h2_free_rank: usize,
    pub(crate) h2_torsion: Vec<String>,
}

/// `CheckedDiagnosticsTask` を実行し、診断複体・係数変更・層別・合流・次元実現を返す。
pub fn solve_diagnostics_task(task: &CheckedDiagnosticsTask) -> SolverOutcome {
    let spec = task.spec();
    let coeff_domain = spec.diagnostic_coeff.clone();
    let point_domain = match &spec.readout {
        DiagnosticsReadoutSpec::Static { .. } => PointDomain::UniversalRing,
        DiagnosticsReadoutSpec::Polynomial { .. } => PointDomain::AlgebraicClosure,
    };
    let mut provenance = spec.provenance.clone();
    for clause in [
        MathClause::G142A1,
        MathClause::G142A2,
        MathClause::G142A3,
        MathClause::G142C1,
    ] {
        if !provenance.clauses.contains(&clause) {
            provenance.clauses.push(clause);
        }
    }
    let mut runner = crate::solver::runner::TaskRunner::from_provenance(
        "diagnostics",
        coeff_domain.clone(),
        point_domain,
        provenance,
    );
    if let Err(reason) = runner.check_cancelled() {
        return runner.undetermined(reason);
    }

    if let CoeffDomain::Fp(p) = &coeff_domain {
        match crate::control::is_prime_checked(p, "diagnostics_coeff_domain") {
            Ok(true) => {}
            Ok(false) => {
                let detail = format!("modulus {p} is not prime");
                runner.check_failed("diagnostic_coeff_valid", MathClause::G142A1, detail.clone());
                return runner.undetermined(SilenceReason::UnsupportedCoeffRing {
                    domain: coeff_domain,
                    detail,
                });
            }
            Err(e) => {
                let reason = SilenceReason::from_algebra_with(e, |err| {
                    SilenceReason::UnsupportedCoeffRing {
                        domain: coeff_domain.clone(),
                        detail: err.to_string(),
                    }
                });
                runner.check_failed("diagnostic_coeff_valid", MathClause::G142A1, reason.code());
                return runner.undetermined(reason);
            }
        }
    }
    runner.check_passed("diagnostic_coeff_valid", MathClause::G142A1);

    let nerve = match compute_nerve(&spec.nerve) {
        Ok(n) => {
            runner.check_passed("k1_supported_nerve_valid", MathClause::G142A1);
            n
        }
        Err(reason) => {
            runner.check_failed(
                "k1_supported_nerve_valid",
                MathClause::G142A1,
                reason.code(),
            );
            return runner.undetermined(reason);
        }
    };
    let (point_domain, _, checks, provenance) = runner.into_parts();

    let ctx = DiagnosticsRunContext {
        spec,
        nerve: &nerve,
        coeff_domain,
        point_domain,
        checks,
        provenance,
    };

    match &spec.readout {
        DiagnosticsReadoutSpec::Static { reading, laws, .. } => {
            solve_static_diagnostics(ctx, reading, laws)
        }
        DiagnosticsReadoutSpec::Polynomial { .. } => solve_polynomial_diagnostics(ctx),
    }
}

struct DiagnosticsRunContext<'a> {
    spec: &'a DiagnosticsTaskSpec,
    nerve: &'a ComputedNerve,
    coeff_domain: CoeffDomain,
    point_domain: PointDomain,
    checks: Vec<ApplicabilityCheck>,
    provenance: Provenance,
}

fn solve_static_diagnostics(
    ctx: DiagnosticsRunContext<'_>,
    reading: &[(String, String)],
    laws: &[crate::ir::diagnostics::StaticLawReadoutSpec],
) -> SolverOutcome {
    let DiagnosticsRunContext {
        spec,
        nerve,
        coeff_domain,
        point_domain,
        mut checks,
        provenance,
    } = ctx;
    let reading_map: BTreeMap<&str, &str> = reading
        .iter()
        .map(|(s, t)| (s.as_str(), t.as_str()))
        .collect();

    // Adequacy 検査: q(x) == q(y) => eval_l(x) == eval_l(y)
    let mut target_law_values: BTreeMap<String, BTreeMap<String, String>> = BTreeMap::new();
    let mut target_law_lits: BTreeMap<String, BTreeMap<String, ScalarLit>> = BTreeMap::new();
    for law in laws {
        let mut by_target: BTreeMap<String, ScalarLit> = BTreeMap::new();
        for (src, lit) in &law.values {
            let tgt = reading_map[src.as_str()].to_owned();
            if let Some(prev) = by_target.get(&tgt) {
                if prev != lit {
                    checks.push(ApplicabilityCheck::failed(
                        "reading_adequacy",
                        MathClause::G142A1,
                        format!(
                            "law `{}` assigns distinct values `{prev}` and `{lit}` to target `{tgt}`",
                            law.law_name
                        ),
                    ));
                    return diag_undetermined(
                        coeff_domain,
                        point_domain,
                        checks,
                        provenance,
                        SilenceReason::ApplicabilityConditionNotMet {
                            condition: "reading_adequacy".to_owned(),
                            detail: format!(
                                "reading q is not adequate for law `{}` at target `{tgt}`: `{prev}` != `{lit}`",
                                law.law_name
                            ),
                        },
                    );
                }
            } else {
                by_target.insert(tgt, lit.clone());
            }
        }
        let str_map: BTreeMap<String, String> = by_target
            .iter()
            .map(|(t, lit)| (t.clone(), lit.to_string()))
            .collect();
        target_law_values.insert(law.law_name.clone(), str_map);
        target_law_lits.insert(law.law_name.clone(), by_target);
    }
    checks.push(ApplicabilityCheck::passed(
        "reading_adequacy",
        MathClause::G142A1,
    ));

    // 診断複体は (law_name, value) ごとの直和 ⊕ K_{l,v} であるため、
    // 巨大モノリシック密行列を構築せずブロック単位で計算して直和合成する。
    let (block_decomposition, summary) =
        match compute_block_decomposition_and_summary(nerve, &target_law_values, &coeff_domain) {
            Ok(pair) => pair,
            Err(reason) => {
                return diag_undetermined(coeff_domain, point_domain, checks, provenance, reason);
            }
        };
    checks.push(ApplicabilityCheck::passed(
        "cochain_d1_d0_zero",
        MathClause::G142A1,
    ));

    let coeff_change = if let Some(cc) = &spec.coeff_change {
        match compute_coeff_change_by_blocks(
            &coeff_domain,
            cc,
            nerve,
            &target_law_values,
            Some(&target_law_lits),
            &mut checks,
        ) {
            Ok(res) => Some(res),
            Err(reason) => {
                return diag_undetermined(coeff_domain, point_domain, checks, provenance, reason);
            }
        }
    } else {
        None
    };

    let mut collisions = Vec::new();
    for col in &spec.collisions {
        match compute_collision_mv(col, nerve, Some(&reading_map), &coeff_domain) {
            Ok(res) => collisions.push(res),
            Err(reason) => {
                return diag_undetermined(coeff_domain, point_domain, checks, provenance, reason);
            }
        }
    }

    let dimension_realization = if let Some(dr) = &spec.dimension_realization {
        match compute_dimension_realization(dr, &coeff_domain) {
            Ok(res) => Some(res),
            Err(reason) => {
                return diag_undetermined(coeff_domain, point_domain, checks, provenance, reason);
            }
        }
    } else {
        None
    };

    let total_dims = [
        block_decomposition.iter().map(|b| b.cell_dims[0]).sum(),
        block_decomposition.iter().map(|b| b.cell_dims[1]).sum(),
        block_decomposition.iter().map(|b| b.cell_dims[2]).sum(),
    ];
    let detail = DiagnosticsOutcomeDetail {
        diagnostic_coeff_label: coeff_domain.to_string(),
        reading_adequate: true,
        d1_d0_zero_verified: summary.d1_d0_zero_verified,
        cell_dims: total_dims,
        h0_summary: summary.h0_summary,
        h1_summary: summary.h1_summary,
        h2_summary: summary.h2_summary,
        h0_free_rank: summary.h0_free_rank,
        h1_free_rank: summary.h1_free_rank,
        h1_torsion: summary.h1_torsion,
        h2_free_rank: summary.h2_free_rank,
        block_decomposition,
        coeff_change,
        strata: Vec::new(),
        collisions,
        upper_semicontinuity_refutation: None,
        r_point_contrast: None,
        dimension_realization,
    };

    diag_outcome(
        Verdict::Established,
        coeff_domain,
        point_domain,
        checks,
        provenance,
        detail,
    )
}

fn solve_polynomial_diagnostics(ctx: DiagnosticsRunContext<'_>) -> SolverOutcome {
    let DiagnosticsRunContext {
        spec,
        nerve,
        coeff_domain,
        point_domain,
        mut checks,
        mut provenance,
    } = ctx;
    for clause in [
        MathClause::G142B1,
        MathClause::G142B2,
        MathClause::G142B3,
        MathClause::G142B5,
        MathClause::G142C2,
        MathClause::G142C3,
    ] {
        if !provenance.clauses.contains(&clause) {
            provenance.clauses.push(clause);
        }
    }

    let strat_out = match compute_polynomial_stratification(spec, nerve, &coeff_domain) {
        Ok(s) => {
            checks.push(ApplicabilityCheck::passed(
                "polynomial_partition_stratification",
                MathClause::G142B5,
            ));
            s
        }
        Err(reason) => {
            checks.push(ApplicabilityCheck::failed(
                "polynomial_partition_stratification",
                MathClause::G142B5,
                reason.code(),
            ));
            return diag_undetermined(coeff_domain, point_domain, checks, provenance, reason);
        }
    };

    let upper_refutation = match detect_upper_semicontinuity(&strat_out) {
        Ok(r) => {
            if r.is_some() && !provenance.clauses.contains(&MathClause::G142D3) {
                provenance.clauses.push(MathClause::G142D3);
            }
            r
        }
        Err(reason) => {
            return diag_undetermined(coeff_domain, point_domain, checks, provenance, reason);
        }
    };

    let r_point_contrast = if let Some(rp) = &spec.r_point_probe {
        match compute_r_point_contrast(spec, rp, nerve, &coeff_domain) {
            Ok(res) => Some(res),
            Err(reason) => {
                return diag_undetermined(coeff_domain, point_domain, checks, provenance, reason);
            }
        }
    } else {
        None
    };

    let mut collisions = Vec::new();
    for col in &spec.collisions {
        match compute_collision_mv(col, nerve, None, &coeff_domain) {
            Ok(res) => collisions.push(res),
            Err(reason) => {
                return diag_undetermined(coeff_domain, point_domain, checks, provenance, reason);
            }
        }
    }

    let dimension_realization = if let Some(dr) = &spec.dimension_realization {
        match compute_dimension_realization(dr, &coeff_domain) {
            Ok(res) => Some(res),
            Err(reason) => {
                return diag_undetermined(coeff_domain, point_domain, checks, provenance, reason);
            }
        }
    } else {
        None
    };

    let coeff_change = if let Some(cc) = &spec.coeff_change {
        match compute_coeff_change(
            &coeff_domain,
            cc,
            nerve,
            &strat_out.generic_complex,
            None,
            &mut checks,
        ) {
            Ok(res) => Some(res),
            Err(reason) => {
                return diag_undetermined(coeff_domain, point_domain, checks, provenance, reason);
            }
        }
    } else {
        None
    };

    let detail = DiagnosticsOutcomeDetail {
        diagnostic_coeff_label: coeff_domain.to_string(),
        reading_adequate: true,
        d1_d0_zero_verified: strat_out.generic_summary.d1_d0_zero_verified,
        cell_dims: [
            strat_out.generic_complex.coords0.len(),
            strat_out.generic_complex.coords1.len(),
            strat_out.generic_complex.coords2.len(),
        ],
        h0_summary: strat_out.generic_summary.h0_summary,
        h1_summary: strat_out.generic_summary.h1_summary,
        h2_summary: strat_out.generic_summary.h2_summary,
        h0_free_rank: strat_out.generic_summary.h0_free_rank,
        h1_free_rank: strat_out.generic_summary.h1_free_rank,
        h1_torsion: strat_out.generic_summary.h1_torsion,
        h2_free_rank: strat_out.generic_summary.h2_free_rank,
        block_decomposition: strat_out.generic_blocks,
        coeff_change,
        strata: strat_out.strata,
        collisions,
        upper_semicontinuity_refutation: upper_refutation,
        r_point_contrast,
        dimension_realization,
    };

    diag_outcome(
        Verdict::Established,
        coeff_domain,
        point_domain,
        checks,
        provenance,
        detail,
    )
}

/// K1 nerve の交差支持（edge = S_left ∩ S_right, face = S_e0 ∩ S_e1 ∩ S_e2）を計算する。
pub(crate) fn compute_nerve(spec: &SupportedNerveSpec) -> Result<ComputedNerve, SilenceReason> {
    let mut chart_idx: BTreeMap<&str, usize> = BTreeMap::new();
    let mut chart_names = Vec::with_capacity(spec.charts.len());
    let mut chart_supports = Vec::with_capacity(spec.charts.len());
    for (i, ch) in spec.charts.iter().enumerate() {
        chart_idx.insert(ch.name.as_str(), i);
        chart_names.push(ch.name.clone());
        chart_supports.push(ch.support.iter().cloned().collect::<BTreeSet<String>>());
    }

    let mut edge_idx: BTreeMap<&str, usize> = BTreeMap::new();
    let mut edges = Vec::with_capacity(spec.edges.len());
    for (i, e) in spec.edges.iter().enumerate() {
        let Some(&l) = chart_idx.get(e.left.as_str()) else {
            return Err(SilenceReason::ApplicabilityConditionNotMet {
                condition: "nerve_edge_endpoint".to_owned(),
                detail: format!("unknown left chart `{}`", e.left),
            });
        };
        let Some(&r) = chart_idx.get(e.right.as_str()) else {
            return Err(SilenceReason::ApplicabilityConditionNotMet {
                condition: "nerve_edge_endpoint".to_owned(),
                detail: format!("unknown right chart `{}`", e.right),
            });
        };
        let support: BTreeSet<String> = chart_supports[l]
            .intersection(&chart_supports[r])
            .cloned()
            .collect();
        edge_idx.insert(e.name.as_str(), i);
        edges.push(ComputedNerveEdge {
            left_idx: l,
            right_idx: r,
            support,
        });
    }

    let mut faces = Vec::with_capacity(spec.faces.len());
    for f in &spec.faces {
        let (Some(&e0), Some(&e1), Some(&e2)) = (
            edge_idx.get(f.e0.as_str()),
            edge_idx.get(f.e1.as_str()),
            edge_idx.get(f.e2.as_str()),
        ) else {
            return Err(SilenceReason::ApplicabilityConditionNotMet {
                condition: "nerve_face_edges".to_owned(),
                detail: format!("unknown edge in face `{}`", f.name),
            });
        };
        let support: BTreeSet<String> = edges[e0]
            .support
            .intersection(&edges[e1].support)
            .filter(|t| edges[e2].support.contains(*t))
            .cloned()
            .collect();
        faces.push(ComputedNerveFace {
            e0_idx: e0,
            e1_idx: e1,
            e2_idx: e2,
            support,
        });
    }

    Ok(ComputedNerve {
        chart_names,
        chart_supports,
        edges,
        faces,
    })
}

/// 任意の target ごとの `(law_name -> value_label)` 割当てから K0/K1 診断複体（整数行列）を構築する（A1）。
pub(crate) fn build_diagnostic_complex(
    nerve: &ComputedNerve,
    target_law_values: &BTreeMap<String, BTreeMap<String, String>>,
) -> Result<DiagnosticComplexData, SilenceReason> {
    let mut coords0 = Vec::new();
    let mut idx0: BTreeMap<(usize, String, String), usize> = BTreeMap::new();
    for (ci, sup) in nerve.chart_supports.iter().enumerate() {
        for (law_name, val_map) in target_law_values {
            let mut vals = BTreeSet::new();
            for t in sup {
                if let Some(v) = val_map.get(t) {
                    vals.insert(v.clone());
                }
            }
            for v in vals {
                let key = (ci, law_name.clone(), v);
                idx0.insert(key.clone(), coords0.len());
                coords0.push(key);
            }
        }
    }

    let mut coords1 = Vec::new();
    let mut idx1: BTreeMap<(usize, String, String), usize> = BTreeMap::new();
    for (ei, edge) in nerve.edges.iter().enumerate() {
        for (law_name, val_map) in target_law_values {
            let mut vals = BTreeSet::new();
            for t in &edge.support {
                if let Some(v) = val_map.get(t) {
                    vals.insert(v.clone());
                }
            }
            for v in vals {
                let key = (ei, law_name.clone(), v);
                idx1.insert(key.clone(), coords1.len());
                coords1.push(key);
            }
        }
    }

    let mut coords2 = Vec::new();
    for (fi, face) in nerve.faces.iter().enumerate() {
        for (law_name, val_map) in target_law_values {
            let mut vals = BTreeSet::new();
            for t in &face.support {
                if let Some(v) = val_map.get(t) {
                    vals.insert(v.clone());
                }
            }
            for v in vals {
                coords2.push((fi, law_name.clone(), v));
            }
        }
    }

    let dim0 = coords0.len();
    let dim1 = coords1.len();
    let dim2 = coords2.len();
    check_diag_complex_dims("diagnostic_complex", dim0, dim1, dim2)?;
    let mut d0_z = vec![vec![BigInt::zero(); dim0]; dim1];
    for (row, (ei, law, val)) in coords1.iter().enumerate() {
        let edge = &nerve.edges[*ei];
        if let Some(&r_col) = idx0.get(&(edge.right_idx, law.clone(), val.clone())) {
            d0_z[row][r_col] += BigInt::one();
        }
        if let Some(&l_col) = idx0.get(&(edge.left_idx, law.clone(), val.clone())) {
            d0_z[row][l_col] -= BigInt::one();
        }
    }

    let mut d1_z = vec![vec![BigInt::zero(); dim1]; dim2];
    for (row, (fi, law, val)) in coords2.iter().enumerate() {
        let face = &nerve.faces[*fi];
        if let Some(&c0) = idx1.get(&(face.e0_idx, law.clone(), val.clone())) {
            d1_z[row][c0] += BigInt::one();
        }
        if let Some(&c1) = idx1.get(&(face.e1_idx, law.clone(), val.clone())) {
            d1_z[row][c1] -= BigInt::one();
        }
        if let Some(&c2) = idx1.get(&(face.e2_idx, law.clone(), val.clone())) {
            d1_z[row][c2] += BigInt::one();
        }
    }

    Ok(DiagnosticComplexData {
        coords0,
        coords1,
        coords2,
        d0_z,
        d1_z,
    })
}

pub(crate) type BlockComplexRaw = (
    Vec<usize>,
    Vec<usize>,
    Vec<usize>,
    Vec<Vec<BigInt>>,
    Vec<Vec<BigInt>>,
);

/// 単一 Law 値 block `K_a` 上の診断部分複体（C1）を次元上限検査付きで構築する。
pub(crate) fn build_block_complex_checked(
    nerve: &ComputedNerve,
    active_targets: &BTreeSet<String>,
) -> Result<BlockComplexRaw, SilenceReason> {
    check_diag_ctrl("build_block_complex")?;
    let mut charts = Vec::new();
    let mut c_pos = BTreeMap::new();
    for (ci, sup) in nerve.chart_supports.iter().enumerate() {
        if sup.iter().any(|t| active_targets.contains(t)) {
            c_pos.insert(ci, charts.len());
            charts.push(ci);
        }
    }
    let mut edges = Vec::new();
    let mut e_pos = BTreeMap::new();
    for (ei, edge) in nerve.edges.iter().enumerate() {
        if edge.support.iter().any(|t| active_targets.contains(t)) {
            e_pos.insert(ei, edges.len());
            edges.push(ei);
        }
    }
    let mut faces = Vec::new();
    for (fi, face) in nerve.faces.iter().enumerate() {
        if face.support.iter().any(|t| active_targets.contains(t)) {
            faces.push(fi);
        }
    }
    check_diag_complex_dims("diagnostic_block", charts.len(), edges.len(), faces.len())?;
    let mut d0 = vec![vec![BigInt::zero(); charts.len()]; edges.len()];
    for (row, &ei) in edges.iter().enumerate() {
        let edge = &nerve.edges[ei];
        if let Some(&r_col) = c_pos.get(&edge.right_idx) {
            d0[row][r_col] += BigInt::one();
        }
        if let Some(&l_col) = c_pos.get(&edge.left_idx) {
            d0[row][l_col] -= BigInt::one();
        }
    }
    let mut d1 = vec![vec![BigInt::zero(); edges.len()]; faces.len()];
    for (row, &fi) in faces.iter().enumerate() {
        let face = &nerve.faces[fi];
        if let Some(&c0) = e_pos.get(&face.e0_idx) {
            d1[row][c0] += BigInt::one();
        }
        if let Some(&c1) = e_pos.get(&face.e1_idx) {
            d1[row][c1] -= BigInt::one();
        }
        if let Some(&c2) = e_pos.get(&face.e2_idx) {
            d1[row][c2] += BigInt::one();
        }
    }
    Ok((charts, edges, faces, d0, d1))
}

/// C1: Law 値別部分複体分解 `C^\bullet \cong \bigoplus_{\ell, a} C^\bullet(K_{\ell, a}; \Lambda)` と
/// 全体コホモロジー要約をブロック直和として厳密計算する。
pub(crate) fn compute_block_decomposition_and_summary(
    nerve: &ComputedNerve,
    target_law_values: &BTreeMap<String, BTreeMap<String, String>>,
    domain: &CoeffDomain,
) -> Result<(Vec<LawValueBlockSummary>, DiagCohomologySummary), SilenceReason> {
    let mut out = Vec::new();
    let mut block_sums = Vec::new();
    for (law_name, val_map) in target_law_values {
        check_diag_ctrl("compute_block_decomposition")?;
        let mut by_val: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for (tgt, val) in val_map {
            by_val.entry(val.clone()).or_default().insert(tgt.clone());
        }
        for (val_label, targets) in by_val {
            check_diag_ctrl("compute_block_decomposition_block")?;
            let (c, e, f, d0, d1) = build_block_complex_checked(nerve, &targets)?;
            let data = DiagnosticComplexData {
                coords0: c
                    .iter()
                    .map(|&i| (i, law_name.clone(), val_label.clone()))
                    .collect(),
                coords1: e
                    .iter()
                    .map(|&i| (i, law_name.clone(), val_label.clone()))
                    .collect(),
                coords2: f
                    .iter()
                    .map(|&i| (i, law_name.clone(), val_label.clone()))
                    .collect(),
                d0_z: d0,
                d1_z: d1,
            };
            let sum = evaluate_complex_over_domain(&data, domain)?;
            out.push(LawValueBlockSummary {
                law_name: law_name.clone(),
                value_label: val_label,
                cell_dims: [c.len(), e.len(), f.len()],
                h0_free_rank: sum.h0_free_rank,
                h1_free_rank: sum.h1_free_rank,
                h1_torsion: sum.h1_torsion.clone(),
            });
            block_sums.push(sum);
        }
    }
    let combined = combine_block_summaries(&block_sums, domain);
    Ok((out, combined))
}

/// C1: Law 値別部分複体分解 `C^\bullet \cong \bigoplus_{\ell, a} C^\bullet(K_{\ell, a}; \Lambda)` を計算する。
pub(crate) fn compute_block_decomposition(
    nerve: &ComputedNerve,
    target_law_values: &BTreeMap<String, BTreeMap<String, String>>,
    domain: &CoeffDomain,
) -> Result<Vec<LawValueBlockSummary>, SilenceReason> {
    compute_block_decomposition_and_summary(nerve, target_law_values, domain).map(|(b, _)| b)
}

/// 整数行列複体を指定診断係数環 `Λ` へ写して `d^1 d^0 == 0` と `H^0, H^1, H^2` を計算する。
pub(crate) fn evaluate_complex_over_domain(
    data: &DiagnosticComplexData,
    domain: &CoeffDomain,
) -> Result<DiagCohomologySummary, SilenceReason> {
    check_diag_ctrl("evaluate_complex_over_domain")?;
    let dim0 = data.coords0.len();
    let dim1 = data.coords1.len();
    let dim2 = data.coords2.len();
    check_diag_complex_dims("diagnostic_complex", dim0, dim1, dim2)?;
    match domain {
        CoeffDomain::Z => {
            let cpx = CochainComplex::new(
                dim0,
                dim1,
                dim2,
                data.d0_z.clone(),
                data.d1_z.clone(),
                BigInt::zero(),
            )
            .map_err(map_diag_alg_err)?;
            let coh = cpx.cohomology_z().map_err(map_diag_alg_err)?;
            Ok(DiagCohomologySummary {
                d1_d0_zero_verified: true,
                h0_summary: coh.h0.display("Z"),
                h1_summary: coh.h1.display("Z"),
                h2_summary: coh.h2.display("Z"),
                h0_free_rank: coh.h0.free_rank,
                h1_free_rank: coh.h1.free_rank,
                h1_torsion: coh
                    .h1
                    .torsion_invariants
                    .iter()
                    .map(ToString::to_string)
                    .collect(),
                h2_free_rank: coh.h2.free_rank,
                h2_torsion: coh
                    .h2
                    .torsion_invariants
                    .iter()
                    .map(ToString::to_string)
                    .collect(),
            })
        }
        CoeffDomain::Q => {
            let d0 = lift_mat_z_to_q(&data.d0_z);
            let d1 = lift_mat_z_to_q(&data.d1_z);
            evaluate_field_complex(dim0, dim1, dim2, d0, d1, Rat::zero(), "Q")
        }
        CoeffDomain::Fp(p) => {
            let zero_fp = FpElem::try_zero(p.clone()).map_err(|e| {
                SilenceReason::from_algebra_with(e, |_| SilenceReason::UnsupportedCoeffRing {
                    domain: domain.clone(),
                    detail: format!("modulus {p} is not prime"),
                })
            })?;
            let d0 = lift_mat_z_to_fp(&data.d0_z, p);
            let d1 = lift_mat_z_to_fp(&data.d1_z, p);
            let label = format!("F_{p}");
            evaluate_field_complex(dim0, dim1, dim2, d0, d1, zero_fp, &label)
        }
    }
}

fn evaluate_field_complex<C: FieldCoeff>(
    dim0: usize,
    dim1: usize,
    dim2: usize,
    d0: Vec<Vec<C>>,
    d1: Vec<Vec<C>>,
    zero: C,
    ring_label: &str,
) -> Result<DiagCohomologySummary, SilenceReason> {
    let cpx = CochainComplex::new(dim0, dim1, dim2, d0, d1, zero).map_err(map_diag_alg_err)?;
    let coh = cpx.cohomology_field().map_err(map_diag_alg_err)?;
    Ok(DiagCohomologySummary {
        d1_d0_zero_verified: true,
        h0_summary: CohomologyGroup::free(coh.h0_dim).display(ring_label),
        h1_summary: CohomologyGroup::free(coh.h1_dim).display(ring_label),
        h2_summary: CohomologyGroup::free(coh.h2_dim).display(ring_label),
        h0_free_rank: coh.h0_dim,
        h1_free_rank: coh.h1_dim,
        h1_torsion: Vec::new(),
        h2_free_rank: coh.h2_dim,
        h2_torsion: Vec::new(),
    })
}

pub(crate) fn lift_mat_z_to_q(mat: &[Vec<BigInt>]) -> Vec<Vec<Rat>> {
    mat.iter()
        .map(|row| row.iter().map(|v| Rat::from_int(v.clone())).collect())
        .collect()
}

pub(crate) fn lift_mat_z_to_fp(mat: &[Vec<BigInt>], p: &num_bigint::BigUint) -> Vec<Vec<FpElem>> {
    mat.iter()
        .map(|row| {
            row.iter()
                .map(|v| FpElem::from_checked_prime(v.clone(), p.clone()))
                .collect()
        })
        .collect()
}

pub(crate) fn map_diag_alg_err(err: crate::algebra::poly::AlgebraError) -> SilenceReason {
    SilenceReason::from_algebra_with(err, |err| match err {
        crate::algebra::poly::AlgebraError::UnobservedDependency { slots } => {
            SilenceReason::UnobservedDependency { slots }
        }
        other => SilenceReason::DiagnosticsStratificationOutOfScope {
            detail: other.to_string(),
        },
    })
}

fn diag_outcome(
    verdict: Verdict,
    coeff_domain: CoeffDomain,
    point_domain: PointDomain,
    applicability: Vec<ApplicabilityCheck>,
    provenance: Provenance,
    detail: DiagnosticsOutcomeDetail,
) -> SolverOutcome {
    SolverOutcome {
        verdict,
        coeff_domain,
        point_domain,
        applicability,
        provenance,
        residual_ideal: Vec::new(),
        empty_witness: None,
        restored: None,
        interaction: None,
        detail: SolverDetail::Diagnostics(Box::new(detail)),
    }
}

fn diag_undetermined(
    coeff_domain: CoeffDomain,
    point_domain: PointDomain,
    applicability: Vec<ApplicabilityCheck>,
    provenance: Provenance,
    reason: SilenceReason,
) -> SolverOutcome {
    SolverOutcome {
        verdict: Verdict::Undetermined(reason),
        coeff_domain,
        point_domain,
        applicability,
        provenance,
        residual_ideal: Vec::new(),
        empty_witness: None,
        restored: None,
        interaction: None,
        detail: SolverDetail::None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn combine_block_summaries_preserves_and_normalizes_h1_and_h2_torsion() {
        // ブロック 1: H^1 = Z/2, H^2 = Z/2; ブロック 2: H^1 = Z/3, H^2 = Z/3 + Z
        // 直和正規化: H^1 = Z/6, H^2 = Z + Z/6
        let b1 = DiagCohomologySummary {
            d1_d0_zero_verified: true,
            h0_summary: "Z".to_owned(),
            h1_summary: "Z/2".to_owned(),
            h2_summary: "Z/2".to_owned(),
            h0_free_rank: 1,
            h1_free_rank: 0,
            h1_torsion: vec!["2".to_owned()],
            h2_free_rank: 0,
            h2_torsion: vec!["2".to_owned()],
        };
        let b2 = DiagCohomologySummary {
            d1_d0_zero_verified: true,
            h0_summary: "Z".to_owned(),
            h1_summary: "Z/3".to_owned(),
            h2_summary: "Z + Z/3".to_owned(),
            h0_free_rank: 1,
            h1_free_rank: 0,
            h1_torsion: vec!["3".to_owned()],
            h2_free_rank: 1,
            h2_torsion: vec!["3".to_owned()],
        };
        let combined = combine_block_summaries(&[b1, b2], &CoeffDomain::Z);
        assert_eq!(combined.h0_free_rank, 2);
        assert_eq!(combined.h1_torsion, vec!["6".to_owned()]);
        assert_eq!(combined.h1_summary, "Z/6");
        assert_eq!(combined.h2_free_rank, 1);
        assert_eq!(combined.h2_torsion, vec!["6".to_owned()]);
        assert_eq!(combined.h2_summary, "Z + Z/6");
    }

    #[test]
    fn build_diagnostic_complex_propagates_max_int_obs_dim_limit_error() {
        let mut chart_names = Vec::new();
        let mut chart_supports = Vec::new();
        let mut vals = BTreeMap::new();
        for i in 0..40 {
            let t = format!("t_{i}");
            chart_names.push(format!("c_{i}"));
            chart_supports.push(BTreeSet::from([t.clone()]));
            vals.insert(t, format!("v_{i}"));
        }
        let nerve = ComputedNerve {
            chart_names,
            chart_supports,
            edges: Vec::new(),
            faces: Vec::new(),
        };
        let mut target_law_values = BTreeMap::new();
        target_law_values.insert("law".to_owned(), vals);
        let err = build_diagnostic_complex(&nerve, &target_law_values)
            .expect_err("dim0=40 > default max_int_obs_dim=32 must return Err");
        match err {
            SilenceReason::ResourceLimitExceeded { limit_name, .. } => {
                assert_eq!(limit_name, "max_int_obs_dim");
            }
            other => panic!("expected ResourceLimitExceeded(max_int_obs_dim), got {other:?}"),
        }
    }
}
