//! AAT 第23章 §23.4（有限ハンケル表からの最小線形実現復元・有界長同型比較）計算核入口・共通幾何・語列挙。

use super::hankel_field::{
    check_minimality_field, compare_realizations_field, synthesize_hankel_field,
};
use super::hankel_z::{check_minimality_z, compare_realizations_z, synthesize_hankel_z};
use super::open_repair::map_algebra_err;
use super::open_repair::push_clause_unique;
use crate::ShigureLimits;
use crate::algebra::matrix::{
    fmt_mat, mat_add_bounded, mat_id, mat_is_zero, mat_mul_bounded, mat_scale_bounded, mat_zero,
};
use crate::algebra::scalar::{FpElem, Rat, RingCoeff};
use crate::algebra::syzygy::FieldCoeff;
use crate::control::check_cancelled;
use crate::ir::change::PointDomain;
use crate::ir::hankel::{
    CheckedHankelTask, HankelLawKind, HankelLawSpec, HankelRealizationBodySpec, HankelSortSpec,
    HankelTableEntrySpec, HankelTaskSpec,
};
use crate::ir::provenance::{MathClause, Provenance};
use crate::ir::result::hankel::{HankelOutcomeDetail, HankelSeparatingWord};
use crate::ir::result::{ApplicabilityCheck, SilenceReason, SolverDetail, SolverOutcome, Verdict};
use crate::ir::term::{CoeffDomain, ScalarLit};
use crate::limits::ShigureLimitsExt;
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
    let mut runner = crate::solver::runner::TaskRunner::with_empty_clauses(
        "hankel",
        domain.clone(),
        task.provenance(),
    );
    runner.add_clause(MathClause::AatCh23Setting23Dot7);
    if let Err(reason) = runner.check_cancelled() {
        return runner.undetermined(reason);
    }

    if let Err(reason) = runner.require_observed(&spec.unobserved_slots, MathClause::G140P0Dot1) {
        return runner.undetermined(reason);
    }

    if spec.nonlinear_out_of_scope {
        let msg =
            "hankel_realization requires unary linear operations; nonlinear operations fall outside scope"
                .to_owned();
        runner.check_failed(
            "unary_linear_operations",
            MathClause::AatCh23Setting23Dot7,
            &msg,
        );
        return runner.undetermined(SilenceReason::ApplicabilityConditionNotMet {
            condition: "unary_linear_operations".to_owned(),
            detail: msg,
        });
    }
    runner.check_passed("unary_linear_operations", MathClause::AatCh23Setting23Dot7);

    let limits = runner.limits().clone();
    let atlas = match build_word_atlas(spec, &limits) {
        Ok(a) => a,
        Err(reason) => return runner.undetermined(reason),
    };

    if let Some(table) = &spec.hankel_table
        && let Err(missing) = check_table_completeness(table, &atlas)
    {
        runner.check_failed(
            "hankel_table_complete_up_to_2N_minus_1",
            MathClause::AatCh23Thm23Dot10,
            format!("missing hankel_table entries: {}", missing.join("; ")),
        );
        return runner.undetermined(SilenceReason::UnobservedDependency { slots: missing });
    }

    let (point_domain, _, checks, provenance) = runner.into_parts();
    let ctx = HankelRunCtx {
        spec,
        atlas: &atlas,
        domain: &domain,
        point_domain,
        provenance,
        checks,
        limits: &limits,
    };

    match &domain {
        CoeffDomain::Z => run_z(ctx),
        CoeffDomain::Q => {
            let zero = Rat::from_int(BigInt::from(0));
            run_field(ctx, &zero)
        }
        CoeffDomain::Fp(p) => match FpElem::try_zero(p.clone()) {
            Ok(zero) => run_field(ctx, &zero),
            Err(err) => build_outcome(
                Verdict::Undetermined(map_algebra_err(err)),
                domain.clone(),
                ctx.point_domain,
                ctx.checks,
                ctx.provenance,
                None,
            ),
        },
    }
}

struct HankelRunCtx<'a> {
    spec: &'a HankelTaskSpec,
    atlas: &'a HankelWordAtlas,
    domain: &'a CoeffDomain,
    point_domain: PointDomain,
    provenance: Provenance,
    checks: Vec<ApplicabilityCheck>,
    limits: &'a ShigureLimits,
}

fn run_field<C: FieldCoeff>(mut ctx: HankelRunCtx<'_>, zero: &C) -> SolverOutcome {
    let mut all_ok = true;
    let mut minimality = None;
    let mut synthesis = None;
    let mut comparison = None;

    if let Some(body) = &ctx.spec.minimality_check {
        push_clause_unique(&mut ctx.provenance.clauses, MathClause::AatCh23Lem23Dot8);
        match check_minimality_field(
            ctx.spec,
            body,
            ctx.atlas,
            ctx.domain,
            zero,
            ctx.limits,
            &mut ctx.checks,
        ) {
            Ok((detail, ok)) => {
                if !ok {
                    all_ok = false;
                }
                minimality = Some(detail);
            }
            Err(reason) => {
                return build_outcome(
                    Verdict::Undetermined(reason),
                    ctx.domain.clone(),
                    ctx.point_domain,
                    ctx.checks,
                    ctx.provenance,
                    None,
                );
            }
        }
    }

    if let Some(table) = &ctx.spec.hankel_table {
        push_clause_unique(&mut ctx.provenance.clauses, MathClause::AatCh23Thm23Dot10);
        push_clause_unique(&mut ctx.provenance.clauses, MathClause::AatCh23Lem23Dot8);
        match synthesize_hankel_field(ctx.spec, table, ctx.atlas, ctx.domain, zero, ctx.limits) {
            Ok((detail, ok)) => {
                if !ok {
                    all_ok = false;
                }
                ctx.checks.push(if detail.condition1_satisfied {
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
                    ctx.domain.clone(),
                    ctx.point_domain,
                    ctx.checks,
                    ctx.provenance,
                    None,
                );
            }
        }
    }

    if let Some(cmp) = &ctx.spec.compare_realizations {
        push_clause_unique(&mut ctx.provenance.clauses, MathClause::AatCh23Thm23Dot9);
        push_clause_unique(&mut ctx.provenance.clauses, MathClause::AatCh23Lem23Dot8);
        if ctx.atlas.total_n >= 1 && ctx.spec.ops.len() == 1 && ctx.spec.sorts.len() == 1 {
            push_clause_unique(&mut ctx.provenance.clauses, MathClause::AatCh23Ex23Dot11);
        }
        match compare_realizations_field(
            ctx.spec,
            cmp,
            ctx.atlas,
            ctx.domain,
            zero,
            ctx.limits,
            &mut ctx.checks,
        ) {
            Ok((detail, ok)) => {
                if !ok {
                    all_ok = false;
                }
                comparison = Some(detail);
            }
            Err(reason) => {
                return build_outcome(
                    Verdict::Undetermined(reason),
                    ctx.domain.clone(),
                    ctx.point_domain,
                    ctx.checks,
                    ctx.provenance,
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
        ctx.domain.clone(),
        ctx.point_domain,
        ctx.checks,
        ctx.provenance,
        Some(detail),
    )
}

fn run_z(mut ctx: HankelRunCtx<'_>) -> SolverOutcome {
    let spec = ctx.spec;
    let atlas = ctx.atlas;
    let domain = ctx.domain;
    let point_domain = ctx.point_domain;
    let limits = ctx.limits;
    let mut all_ok = true;
    let mut minimality = None;
    let mut synthesis = None;
    let mut comparison = None;

    if let Some(body) = &spec.minimality_check {
        push_clause_unique(&mut ctx.provenance.clauses, MathClause::AatCh23Lem23Dot8);
        match check_minimality_z(spec, body, atlas, limits, &mut ctx.checks) {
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
                    ctx.checks,
                    ctx.provenance,
                    None,
                );
            }
        }
    }

    if let Some(table) = &spec.hankel_table {
        push_clause_unique(&mut ctx.provenance.clauses, MathClause::AatCh23Thm23Dot10);
        push_clause_unique(&mut ctx.provenance.clauses, MathClause::AatCh23Lem23Dot8);
        match synthesize_hankel_z(spec, table, atlas, limits) {
            Ok((detail, ok)) => {
                if !ok {
                    all_ok = false;
                }
                ctx.checks.push(if detail.condition1_satisfied {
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
                    ctx.checks,
                    ctx.provenance,
                    None,
                );
            }
        }
    }

    if let Some(cmp) = &spec.compare_realizations {
        push_clause_unique(&mut ctx.provenance.clauses, MathClause::AatCh23Thm23Dot9);
        push_clause_unique(&mut ctx.provenance.clauses, MathClause::AatCh23Lem23Dot8);
        if atlas.total_n >= 1 && spec.ops.len() == 1 && spec.sorts.len() == 1 {
            push_clause_unique(&mut ctx.provenance.clauses, MathClause::AatCh23Ex23Dot11);
        }
        match compare_realizations_z(spec, cmp, atlas, limits, &mut ctx.checks) {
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
                    ctx.checks,
                    ctx.provenance,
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
        ctx.checks,
        ctx.provenance,
        Some(detail),
    )
}

pub(super) struct LinearRealization<C: RingCoeff> {
    pub inputs: BTreeMap<String, Vec<Vec<C>>>,
    pub outputs: BTreeMap<String, Vec<Vec<C>>>,
    pub ops: BTreeMap<String, Vec<Vec<C>>>,
}

pub(super) fn convert_scalar_in_domain<C: RingCoeff>(
    lit: &ScalarLit,
    domain: &CoeffDomain,
    zero: &C,
    limits: &ShigureLimits,
) -> Result<C, SilenceReason> {
    let val = if matches!(domain, CoeffDomain::Z) {
        zero.cast_scalar_lit_integral(lit)
    } else {
        zero.cast_scalar_lit(lit)
    }
    .map_err(|err| match err {
        crate::algebra::poly::AlgebraError::DomainMismatch { .. } => {
            SilenceReason::UnsupportedCoeffRing {
                domain: domain.clone(),
                detail: format!(
                    "incompatible scalar literal in {domain:?} hankel_realization task"
                ),
            }
        }
        other => map_algebra_err(other),
    })?;
    limits
        .check_coeff(&val, "hankel_realization literal")
        .map_err(map_algebra_err)?;
    Ok(val)
}

pub(super) fn convert_matrix<C: RingCoeff>(
    raw: &[Vec<ScalarLit>],
    domain: &CoeffDomain,
    zero: &C,
    limits: &ShigureLimits,
) -> Result<Vec<Vec<C>>, SilenceReason> {
    let mut out = Vec::with_capacity(raw.len());
    for row in raw {
        let mut r = Vec::with_capacity(row.len());
        for lit in row {
            r.push(convert_scalar_in_domain(lit, domain, zero, limits)?);
        }
        out.push(r);
    }
    Ok(out)
}

pub(super) fn lower_body<C: RingCoeff>(
    body: &HankelRealizationBodySpec,
    domain: &CoeffDomain,
    zero: &C,
    limits: &ShigureLimits,
) -> Result<LinearRealization<C>, SilenceReason> {
    let mut inputs = BTreeMap::new();
    for (k, mat) in &body.inputs {
        inputs.insert(k.clone(), convert_matrix(mat, domain, zero, limits)?);
    }
    let mut outputs = BTreeMap::new();
    for (k, mat) in &body.outputs {
        outputs.insert(k.clone(), convert_matrix(mat, domain, zero, limits)?);
    }
    let mut ops = BTreeMap::new();
    for (k, mat) in &body.op_matrices {
        ops.insert(k.clone(), convert_matrix(mat, domain, zero, limits)?);
    }
    Ok(LinearRealization {
        inputs,
        outputs,
        ops,
    })
}

pub(super) fn h_mat_mul<C: RingCoeff>(
    a: &[Vec<C>],
    b: &[Vec<C>],
    b_cols: usize,
    zero: &C,
    limits: &ShigureLimits,
) -> Result<Vec<Vec<C>>, SilenceReason> {
    mat_mul_bounded(a, b, b_cols, zero, limits, "hankel mat_mul").map_err(map_algebra_err)
}

pub(super) fn eval_word_op<C: RingCoeff>(
    real: &LinearRealization<C>,
    atlas: &HankelWordAtlas,
    src: &str,
    path: &[String],
    zero: &C,
    limits: &ShigureLimits,
) -> Result<Vec<Vec<C>>, SilenceReason> {
    let n_src = atlas.sort_map[src].state_dim;
    let mut cur = mat_id(n_src, zero);
    for op_name in path.iter().rev() {
        let cur_cols = cur.first().map_or(n_src, Vec::len);
        cur = h_mat_mul(&real.ops[op_name], &cur, cur_cols, zero, limits)?;
    }
    Ok(cur)
}

pub(super) fn eval_word_action<C: RingCoeff>(
    real: &LinearRealization<C>,
    atlas: &HankelWordAtlas,
    src: &str,
    dst: &str,
    path: &[String],
    zero: &C,
    limits: &ShigureLimits,
) -> Result<Vec<Vec<C>>, SilenceReason> {
    let t_w = eval_word_op(real, atlas, src, path, zero, limits)?;
    let p_src = atlas.sort_map[src].input_dim;
    let t_i = h_mat_mul(&t_w, &real.inputs[src], p_src, zero, limits)?;
    h_mat_mul(&real.outputs[dst], &t_i, p_src, zero, limits)
}

pub(super) type HankelBlocks<C> = (Vec<Vec<C>>, usize, Vec<Vec<C>>, usize);

pub(super) fn build_r_and_o<C: RingCoeff>(
    real: &LinearRealization<C>,
    atlas: &HankelWordAtlas,
    sort: &str,
    zero: &C,
    limits: &ShigureLimits,
) -> Result<HankelBlocks<C>, SilenceReason> {
    let n_s = atlas.sort_map[sort].state_dim;
    let col_words = col_words_for_sort(atlas, sort);
    let total_c: usize = col_words
        .iter()
        .map(|w| atlas.sort_map[&w.src].input_dim)
        .sum();
    check_dim_limit(total_c, limits, &format!("R_{{{sort},d}} column count"))?;
    let mut r_mat = mat_zero(n_s, total_c, zero);
    let mut c_off = 0usize;
    for w in col_words {
        let p_u = atlas.sort_map[&w.src].input_dim;
        let t_w = eval_word_op(real, atlas, &w.src, &w.path, zero, limits)?;
        let blk = h_mat_mul(&t_w, &real.inputs[&w.src], p_u, zero, limits)?;
        for r in 0..n_s {
            for c in 0..p_u {
                r_mat[r][c_off + c] = blk[r][c].clone();
            }
        }
        c_off += p_u;
    }

    let row_words = row_words_for_sort(atlas, sort);
    let total_r: usize = row_words
        .iter()
        .map(|v| atlas.sort_map[&v.dst].output_dim)
        .sum();
    check_dim_limit(total_r, limits, &format!("O_{{{sort},d}} row count"))?;
    let mut o_mat = mat_zero(total_r, n_s, zero);
    let mut r_off = 0usize;
    for v in row_words {
        let q_t = atlas.sort_map[&v.dst].output_dim;
        let t_v = eval_word_op(real, atlas, &v.src, &v.path, zero, limits)?;
        let blk = h_mat_mul(&real.outputs[&v.dst], &t_v, n_s, zero, limits)?;
        for r in 0..q_t {
            for c in 0..n_s {
                o_mat[r_off + r][c] = blk[r][c].clone();
            }
        }
        r_off += q_t;
    }
    Ok((r_mat, total_c, o_mat, total_r))
}

pub(super) fn eval_laws<C: RingCoeff>(
    laws: &[HankelLawSpec],
    real: &LinearRealization<C>,
    atlas: &HankelWordAtlas,
    domain: &CoeffDomain,
    zero: &C,
    limits: &ShigureLimits,
) -> Result<Vec<String>, SilenceReason> {
    let mut failures = Vec::new();
    for law in laws {
        check_cancelled("hankel_eval_laws").map_err(map_algebra_err)?;
        let n_src = atlas.sort_map[&law.src].state_dim;
        let n_dst = atlas.sort_map[&law.dst].state_dim;
        let mut t_comb = mat_zero(n_dst, n_src, zero);
        for term in &law.terms {
            let mut scalar = convert_scalar_in_domain(&term.coeff, domain, zero, limits)?;
            if term.negated {
                scalar = scalar.neg_ref();
            }
            let t_w = eval_word_op(real, atlas, &law.src, &term.path, zero, limits)?;
            let scaled = mat_scale_bounded(&scalar, &t_w, limits, "hankel mat_scale")
                .map_err(map_algebra_err)?;
            t_comb = mat_add_bounded(&t_comb, &scaled, limits, "hankel mat_add")
                .map_err(map_algebra_err)?;
        }
        let res = match law.kind {
            HankelLawKind::State => t_comb,
            HankelLawKind::Input => {
                let p_src = atlas.sort_map[&law.src].input_dim;
                h_mat_mul(&t_comb, &real.inputs[&law.src], p_src, zero, limits)?
            }
            HankelLawKind::Output => {
                h_mat_mul(&real.outputs[&law.dst], &t_comb, n_src, zero, limits)?
            }
            HankelLawKind::Io => {
                let p_src = atlas.sort_map[&law.src].input_dim;
                let t_i = h_mat_mul(&t_comb, &real.inputs[&law.src], p_src, zero, limits)?;
                h_mat_mul(&real.outputs[&law.dst], &t_i, p_src, zero, limits)?
            }
        };
        if !mat_is_zero(&res) {
            failures.push(format!("law `{}` has nonzero residual", law.name));
        }
    }
    Ok(failures)
}

pub(super) fn find_separating_word<C: RingCoeff>(
    left_real: &LinearRealization<C>,
    right_real: &LinearRealization<C>,
    atlas: &HankelWordAtlas,
    zero: &C,
    limits: &ShigureLimits,
) -> Result<(usize, Option<HankelSeparatingWord>), SilenceReason> {
    for w in &atlas.words_all {
        let l_val = eval_word_action(left_real, atlas, &w.src, &w.dst, &w.path, zero, limits)?;
        let r_val = eval_word_action(right_real, atlas, &w.src, &w.dst, &w.path, zero, limits)?;
        if l_val != r_val {
            let agrees_up_to = w.len.saturating_sub(1);
            let sep_word = HankelSeparatingWord {
                path: w.path.clone(),
                src: w.src.clone(),
                dst: w.dst.clone(),
                length: w.len,
                left_value: fmt_mat(&l_val),
                right_value: fmt_mat(&r_val),
            };
            return Ok((agrees_up_to, Some(sep_word)));
        }
    }
    Ok((0, None))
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
