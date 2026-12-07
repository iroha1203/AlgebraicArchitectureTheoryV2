//! AAT 第23章 §23.4（有限ハンケル表からの最小線形実現復元・有界長同型比較）計算核入口・共通幾何・語列挙。

use super::hankel_field::{
    check_minimality_field, compare_realizations_field, synthesize_hankel_field,
};
use crate::limits::ShigureLimitsExt;
use super::hankel_z::{check_minimality_z, compare_realizations_z, synthesize_hankel_z};
use super::open_repair::{OpenRepairField, convert_lit, map_algebra_err, push_clause_unique};
use crate::ShigureLimits;
use crate::algebra::poly_expr::AlgebraError;
use crate::algebra::scalar::{FpElem, Rat};
use crate::control::check_cancelled;
use crate::ir::change::PointDomain;
use crate::ir::hankel::{CheckedHankelTask, HankelSortSpec, HankelTableEntrySpec, HankelTaskSpec};
use crate::ir::provenance::{MathClause, Provenance};
use crate::ir::result::{ApplicabilityCheck, SilenceReason, SolverDetail, SolverOutcome, Verdict};
use crate::ir::result::hankel::HankelOutcomeDetail;
use crate::ir::term::{CoeffDomain, ScalarLit};
use num_bigint::BigInt;
use std::collections::BTreeMap;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct TypedWord {
    pub len: usize,
    pub src: String,
    pub dst: String,
    pub path: Vec<String>,
}

pub(super) type HankelTableMap<'a> =
    BTreeMap<(String, String, Vec<String>), &'a HankelTableEntrySpec>;

pub(super) struct HankelWordAtlas {
    pub total_n: usize,
    pub d_bound: usize,
    pub max_word_len: usize,
    pub words_all: Vec<TypedWord>,
    pub sort_map: BTreeMap<String, HankelSortSpec>,
}

pub(super) fn convert_z_lit(
    lit: &ScalarLit,
    limits: &ShigureLimits,
) -> Result<BigInt, SilenceReason> {
    let val = match lit {
        ScalarLit::Z(n) => n.clone(),
        ScalarLit::Q { num, den } if *den == BigInt::from(1) => num.clone(),
        ScalarLit::Q { .. } | ScalarLit::Fp { .. } => {
            return Err(SilenceReason::UnsupportedCoeffRing {
                domain: CoeffDomain::Z,
                detail: "incompatible non-integer scalar literal in Z hankel_realization task"
                    .to_owned(),
            });
        }
    };
    limits
        .check_bigint_bits(&val, "hankel_realization z literal")
        .map_err(map_algebra_err)?;
    Ok(val)
}

pub(super) fn check_dim_limit(
    observed: usize,
    limits: &ShigureLimits,
    what: &str,
) -> Result<(), SilenceReason> {
    if observed > limits.max_hankel_dim {
        return Err(SilenceReason::ResourceLimitExceeded {
            limit_name: "max_hankel_dim".to_owned(),
            limit: limits.max_hankel_dim as u64,
            observed: observed as u64,
            detail: format!(
                "{what} ({observed}) exceeds max_hankel_dim ({})",
                limits.max_hankel_dim
            ),
        });
    }
    Ok(())
}

pub(super) fn build_word_atlas(
    spec: &HankelTaskSpec,
    limits: &ShigureLimits,
) -> Result<HankelWordAtlas, SilenceReason> {
    let mut sort_map = BTreeMap::new();
    let mut total_n = 0usize;
    for s in &spec.sorts {
        check_dim_limit(s.state_dim, limits, &format!("sort `{}` state_dim", s.name))?;
        check_dim_limit(s.input_dim, limits, &format!("sort `{}` input_dim", s.name))?;
        check_dim_limit(
            s.output_dim,
            limits,
            &format!("sort `{}` output_dim", s.name),
        )?;
        total_n = total_n.checked_add(s.state_dim).ok_or_else(|| {
            SilenceReason::FiniteEnumerationOutOfScope {
                detail: "total state_dim N overflow".to_owned(),
            }
        })?;
        sort_map.insert(s.name.clone(), s.clone());
    }
    check_dim_limit(total_n, limits, "total state_dim N")?;
    let d_bound = total_n.saturating_sub(1);
    let max_word_len = 2usize
        .checked_mul(total_n)
        .and_then(|v| v.checked_sub(1))
        .ok_or_else(|| SilenceReason::FiniteEnumerationOutOfScope {
            detail: "2*N - 1 overflow".to_owned(),
        })?;

    let mut frontier: Vec<TypedWord> = spec
        .sorts
        .iter()
        .map(|s| TypedWord {
            len: 0,
            src: s.name.clone(),
            dst: s.name.clone(),
            path: Vec::new(),
        })
        .collect();
    frontier.sort();
    let mut words_all = Vec::new();
    let mut push_word = |w: TypedWord| -> Result<(), SilenceReason> {
        if words_all.len() >= limits.max_hankel_words {
            return Err(SilenceReason::ResourceLimitExceeded {
                limit_name: "max_hankel_words".to_owned(),
                limit: limits.max_hankel_words as u64,
                observed: (words_all.len() + 1) as u64,
                detail: format!(
                    "word count exceeds max_hankel_words ({})",
                    limits.max_hankel_words
                ),
            });
        }
        words_all.push(w);
        Ok(())
    };
    for w in &frontier {
        push_word(w.clone())?;
    }

    for next_len in 1..=max_word_len {
        check_cancelled("hankel_enumerate_words").map_err(map_algebra_err)?;
        let mut next_layer = Vec::new();
        for w in &frontier {
            for op in &spec.ops {
                if op.src == w.dst {
                    let mut p = Vec::with_capacity(next_len);
                    p.push(op.name.clone());
                    p.extend(w.path.iter().cloned());
                    let nw = TypedWord {
                        len: next_len,
                        src: w.src.clone(),
                        dst: op.dst.clone(),
                        path: p,
                    };
                    next_layer.push(nw);
                }
            }
        }
        next_layer.sort();
        next_layer.dedup();
        for w in &next_layer {
            push_word(w.clone())?;
        }
        frontier = next_layer;
        if frontier.is_empty() {
            break;
        }
    }

    Ok(HankelWordAtlas {
        total_n,
        d_bound,
        max_word_len,
        words_all,
        sort_map,
    })
}

pub(super) fn col_words_for_sort<'a>(atlas: &'a HankelWordAtlas, sort: &str) -> Vec<&'a TypedWord> {
    atlas
        .words_all
        .iter()
        .filter(|w| w.len <= atlas.d_bound && w.dst == sort)
        .collect()
}

pub(super) fn row_words_for_sort<'a>(atlas: &'a HankelWordAtlas, sort: &str) -> Vec<&'a TypedWord> {
    atlas
        .words_all
        .iter()
        .filter(|w| w.len <= atlas.d_bound && w.src == sort)
        .collect()
}

pub(super) fn check_table_completeness<'a>(
    table: &'a [HankelTableEntrySpec],
    atlas: &HankelWordAtlas,
) -> Result<HankelTableMap<'a>, Vec<String>> {
    let mut map = BTreeMap::new();
    for e in table {
        map.insert((e.src.clone(), e.dst.clone(), e.path.clone()), e);
    }
    let mut missing = Vec::new();
    for w in &atlas.words_all {
        let src_p = atlas.sort_map[&w.src].input_dim;
        let dst_q = atlas.sort_map[&w.dst].output_dim;
        if src_p > 0
            && dst_q > 0
            && !map.contains_key(&(w.src.clone(), w.dst.clone(), w.path.clone()))
        {
            missing.push(format!(
                "hankel_table entry [{}] : {} -> {}",
                w.path.join(", "),
                w.src,
                w.dst
            ));
        }
    }
    if missing.is_empty() {
        Ok(map)
    } else {
        Err(missing)
    }
}

pub(super) fn compose_paths(v: &[String], w: &[String]) -> Vec<String> {
    let mut out = Vec::with_capacity(v.len() + w.len());
    out.extend(v.iter().cloned());
    out.extend(w.iter().cloned());
    out
}

pub(super) fn compose_op_paths(v: &[String], e: &str, w: &[String]) -> Vec<String> {
    let mut out = Vec::with_capacity(v.len() + 1 + w.len());
    out.extend(v.iter().cloned());
    out.push(e.to_owned());
    out.extend(w.iter().cloned());
    out
}

pub(super) fn table_block<'a>(
    map: &'a BTreeMap<(String, String, Vec<String>), &HankelTableEntrySpec>,
    src: &str,
    dst: &str,
    path: &[String],
    rows: usize,
    cols: usize,
) -> Option<&'a [Vec<ScalarLit>]> {
    if rows == 0 || cols == 0 {
        return None;
    }
    map.get(&(src.to_owned(), dst.to_owned(), path.to_vec()))
        .map(|e| e.matrix.as_slice())
}

/// 第23章 §23.4 `shigure_hankel_realization` 計算入口。
pub fn solve_hankel_realization_task(task: &CheckedHankelTask) -> SolverOutcome {
    let spec = task.spec();
    let domain = task.coeff_domain().clone();
    let point_domain = match &domain {
        CoeffDomain::Z => PointDomain::IntegerPoints,
        CoeffDomain::Q => PointDomain::RationalPoints,
        CoeffDomain::Fp(p) => PointDomain::FiniteFieldPoints(p.clone()),
    };
    let origins = task.provenance().origins.clone();
    let mut clauses = Vec::new();
    let mut checks = Vec::new();
    push_clause_unique(&mut clauses, MathClause::AatCh23Setting23Dot7);

    if !spec.unobserved_slots.is_empty() {
        checks.push(ApplicabilityCheck::failed(
            "unobserved_slots_absent",
            MathClause::G140P0Dot1,
            format!("missing slots: {}", spec.unobserved_slots.join(", ")),
        ));
        return build_outcome(
            Verdict::Undetermined(SilenceReason::UnobservedDependency {
                slots: spec.unobserved_slots.clone(),
            }),
            domain,
            point_domain,
            checks,
            Provenance::new(origins, clauses),
            None,
        );
    }
    checks.push(ApplicabilityCheck::passed(
        "unobserved_slots_absent",
        MathClause::G140P0Dot1,
    ));

    if spec.nonlinear_out_of_scope {
        let msg =
            "hankel_realization requires unary linear operations; nonlinear operations fall outside scope"
                .to_owned();
        checks.push(ApplicabilityCheck::failed(
            "unary_linear_operations",
            MathClause::AatCh23Setting23Dot7,
            &msg,
        ));
        return build_outcome(
            Verdict::Undetermined(SilenceReason::ApplicabilityConditionNotMet {
                condition: "unary_linear_operations".to_owned(),
                detail: msg,
            }),
            domain,
            point_domain,
            checks,
            Provenance::new(origins, clauses),
            None,
        );
    }
    checks.push(ApplicabilityCheck::passed(
        "unary_linear_operations",
        MathClause::AatCh23Setting23Dot7,
    ));

    let limits = crate::limits::active_limits();
    let atlas = match build_word_atlas(spec, &limits) {
        Ok(a) => a,
        Err(reason) => {
            return build_outcome(
                Verdict::Undetermined(reason),
                domain,
                point_domain,
                checks,
                Provenance::new(origins, clauses),
                None,
            );
        }
    };

    if let Some(table) = &spec.hankel_table
        && let Err(missing) = check_table_completeness(table, &atlas)
    {
        checks.push(ApplicabilityCheck::failed(
            "hankel_table_complete_up_to_2N_minus_1",
            MathClause::AatCh23Thm23Dot10,
            format!("missing hankel_table entries: {}", missing.join("; ")),
        ));
        return build_outcome(
            Verdict::Undetermined(SilenceReason::UnobservedDependency { slots: missing }),
            domain,
            point_domain,
            checks,
            Provenance::new(origins, clauses),
            None,
        );
    }

    match &domain {
        CoeffDomain::Z => run_z(
            spec,
            &atlas,
            &domain,
            point_domain,
            origins,
            clauses,
            checks,
            &limits,
        ),
        CoeffDomain::Q => {
            let zero = Rat::from_int(BigInt::from(0));
            run_field(
                spec,
                &atlas,
                &domain,
                point_domain,
                origins,
                clauses,
                checks,
                &zero,
                &limits,
            )
        }
        CoeffDomain::Fp(p) => match FpElem::zero(p.clone()) {
            Some(zero) => run_field(
                spec,
                &atlas,
                &domain,
                point_domain,
                origins,
                clauses,
                checks,
                &zero,
                &limits,
            ),
            None => {
                let err = map_algebra_err(AlgebraError::InvalidPrimeModulus { modulus: p.clone() });
                build_outcome(
                    Verdict::Undetermined(err),
                    domain,
                    point_domain,
                    checks,
                    Provenance::new(origins, clauses),
                    None,
                )
            }
        },
    }
}

#[allow(clippy::too_many_arguments)]
fn run_field<C: OpenRepairField>(
    spec: &HankelTaskSpec,
    atlas: &HankelWordAtlas,
    domain: &CoeffDomain,
    point_domain: PointDomain,
    origins: Vec<crate::ir::provenance::SourceRef>,
    mut clauses: Vec<MathClause>,
    mut checks: Vec<ApplicabilityCheck>,
    zero: &C,
    limits: &ShigureLimits,
) -> SolverOutcome {
    let mut all_ok = true;
    let mut minimality = None;
    let mut synthesis = None;
    let mut comparison = None;

    if let Some(body) = &spec.minimality_check {
        push_clause_unique(&mut clauses, MathClause::AatCh23Lem23Dot8);
        match check_minimality_field(spec, body, atlas, domain, zero, limits, &mut checks) {
            Ok((detail, ok)) => {
                if !ok {
                    all_ok = false;
                }
                minimality = Some(detail);
            }
            Err(reason) => {
                return build_outcome(
                    Verdict::Undetermined(reason),
                    domain.clone(),
                    point_domain,
                    checks,
                    Provenance::new(origins, clauses),
                    None,
                );
            }
        }
    }

    if let Some(table) = &spec.hankel_table {
        push_clause_unique(&mut clauses, MathClause::AatCh23Thm23Dot10);
        push_clause_unique(&mut clauses, MathClause::AatCh23Lem23Dot8);
        match synthesize_hankel_field(spec, table, atlas, domain, zero, limits) {
            Ok((detail, ok)) => {
                if !ok {
                    all_ok = false;
                }
                checks.push(if detail.condition1_satisfied {
                    ApplicabilityCheck::passed(
                        "hankel_condition1_rank_minor",
                        MathClause::AatCh23Thm23Dot10,
                    )
                } else {
                    ApplicabilityCheck::failed(
                        "hankel_condition1_rank_minor",
                        MathClause::AatCh23Thm23Dot10,
                        detail.condition1_failures.join("; "),
                    )
                });
                synthesis = Some(detail);
            }
            Err(reason) => {
                return build_outcome(
                    Verdict::Undetermined(reason),
                    domain.clone(),
                    point_domain,
                    checks,
                    Provenance::new(origins, clauses),
                    None,
                );
            }
        }
    }

    if let Some(cmp) = &spec.compare_realizations {
        push_clause_unique(&mut clauses, MathClause::AatCh23Thm23Dot9);
        push_clause_unique(&mut clauses, MathClause::AatCh23Lem23Dot8);
        if atlas.total_n >= 1 && spec.ops.len() == 1 && spec.sorts.len() == 1 {
            push_clause_unique(&mut clauses, MathClause::AatCh23Ex23Dot11);
        }
        match compare_realizations_field(spec, cmp, atlas, domain, zero, limits, &mut checks) {
            Ok((detail, ok)) => {
                if !ok {
                    all_ok = false;
                }
                comparison = Some(detail);
            }
            Err(reason) => {
                return build_outcome(
                    Verdict::Undetermined(reason),
                    domain.clone(),
                    point_domain,
                    checks,
                    Provenance::new(origins, clauses),
                    None,
                );
            }
        }
    }

    let detail = HankelOutcomeDetail {
        minimality,
        synthesis,
        comparison,
    };
    let verdict = if all_ok {
        Verdict::Established
    } else {
        Verdict::Refuted
    };
    build_outcome(
        verdict,
        domain.clone(),
        point_domain,
        checks,
        Provenance::new(origins, clauses),
        Some(detail),
    )
}

#[allow(clippy::too_many_arguments)]
fn run_z(
    spec: &HankelTaskSpec,
    atlas: &HankelWordAtlas,
    domain: &CoeffDomain,
    point_domain: PointDomain,
    origins: Vec<crate::ir::provenance::SourceRef>,
    mut clauses: Vec<MathClause>,
    mut checks: Vec<ApplicabilityCheck>,
    limits: &ShigureLimits,
) -> SolverOutcome {
    let mut all_ok = true;
    let mut minimality = None;
    let mut synthesis = None;
    let mut comparison = None;

    if let Some(body) = &spec.minimality_check {
        push_clause_unique(&mut clauses, MathClause::AatCh23Lem23Dot8);
        match check_minimality_z(spec, body, atlas, limits, &mut checks) {
            Ok((detail, ok)) => {
                if !ok {
                    all_ok = false;
                }
                minimality = Some(detail);
            }
            Err(reason) => {
                return build_outcome(
                    Verdict::Undetermined(reason),
                    domain.clone(),
                    point_domain,
                    checks,
                    Provenance::new(origins, clauses),
                    None,
                );
            }
        }
    }

    if let Some(table) = &spec.hankel_table {
        push_clause_unique(&mut clauses, MathClause::AatCh23Thm23Dot10);
        push_clause_unique(&mut clauses, MathClause::AatCh23Lem23Dot8);
        match synthesize_hankel_z(spec, table, atlas, limits) {
            Ok((detail, ok)) => {
                if !ok {
                    all_ok = false;
                }
                checks.push(if detail.condition1_satisfied {
                    ApplicabilityCheck::passed(
                        "hankel_condition1_rank_minor",
                        MathClause::AatCh23Thm23Dot10,
                    )
                } else {
                    ApplicabilityCheck::failed(
                        "hankel_condition1_rank_minor",
                        MathClause::AatCh23Thm23Dot10,
                        detail.condition1_failures.join("; "),
                    )
                });
                synthesis = Some(detail);
            }
            Err(reason) => {
                return build_outcome(
                    Verdict::Undetermined(reason),
                    domain.clone(),
                    point_domain,
                    checks,
                    Provenance::new(origins, clauses),
                    None,
                );
            }
        }
    }

    if let Some(cmp) = &spec.compare_realizations {
        push_clause_unique(&mut clauses, MathClause::AatCh23Thm23Dot9);
        push_clause_unique(&mut clauses, MathClause::AatCh23Lem23Dot8);
        if atlas.total_n >= 1 && spec.ops.len() == 1 && spec.sorts.len() == 1 {
            push_clause_unique(&mut clauses, MathClause::AatCh23Ex23Dot11);
        }
        match compare_realizations_z(spec, cmp, atlas, limits, &mut checks) {
            Ok((detail, ok)) => {
                if !ok {
                    all_ok = false;
                }
                comparison = Some(detail);
            }
            Err(reason) => {
                return build_outcome(
                    Verdict::Undetermined(reason),
                    domain.clone(),
                    point_domain,
                    checks,
                    Provenance::new(origins, clauses),
                    None,
                );
            }
        }
    }

    let detail = HankelOutcomeDetail {
        minimality,
        synthesis,
        comparison,
    };
    let verdict = if all_ok {
        Verdict::Established
    } else {
        Verdict::Refuted
    };
    build_outcome(
        verdict,
        domain.clone(),
        point_domain,
        checks,
        Provenance::new(origins, clauses),
        Some(detail),
    )
}

pub(super) fn check_matrix_limits_z(
    mat: &[Vec<BigInt>],
    limits: &ShigureLimits,
    ctx: &str,
) -> Result<(), SilenceReason> {
    for row in mat {
        for v in row {
            limits.check_bigint_bits(v, ctx).map_err(map_algebra_err)?;
        }
    }
    Ok(())
}

pub(super) fn convert_field_matrix<C: OpenRepairField>(
    raw: &[Vec<ScalarLit>],
    domain: &CoeffDomain,
    limits: &ShigureLimits,
) -> Result<Vec<Vec<C>>, SilenceReason> {
    let mut out = Vec::with_capacity(raw.len());
    for row in raw {
        let mut r = Vec::with_capacity(row.len());
        for lit in row {
            let v = convert_lit::<C>(lit, domain)?;
            limits
                .check_coeff(&v, "hankel_realization matrix entry")
                .map_err(map_algebra_err)?;
            r.push(v);
        }
        out.push(r);
    }
    Ok(out)
}

pub(super) fn build_outcome(
    verdict: Verdict,
    coeff_domain: CoeffDomain,
    point_domain: PointDomain,
    applicability: Vec<ApplicabilityCheck>,
    provenance: Provenance,
    hankel_realization: Option<HankelOutcomeDetail>,
) -> SolverOutcome {
    let mut out = SolverOutcome::empty_fields(
        verdict,
        coeff_domain,
        point_domain,
        applicability,
        provenance,
    );
    out.detail = hankel_realization.map_or(SolverDetail::None, |d| {
        SolverDetail::HankelRealization(Box::new(d))
    });
    out
}
