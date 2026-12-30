//! AAT 第23章 §23.4（有限ハンケル表からの最小線形実現復元・有界長同型比較）計算核入口・共通幾何・語列挙。

use super::hankel_field::HankelFieldBackend;
use super::hankel_z::HankelZBackend;
use super::open_repair::{map_algebra_err, push_clause_unique};
use crate::ShigureLimits;
use crate::algebra::matrix::{
    fmt_mat, mat_add_bounded, mat_id, mat_is_zero, mat_mul_bounded, mat_scale_bounded, mat_zero,
};
use crate::algebra::scalar::{FpElem, Rat, RingCoeff};
use crate::control::check_cancelled;
use crate::ir::change::PointDomain;
use crate::ir::hankel::{
    CheckedHankelTask, HankelCompareSpec, HankelLawKind, HankelLawSpec, HankelOpSpec,
    HankelRealizationBodySpec, HankelSortSpec, HankelTableEntrySpec, HankelTaskSpec,
};
use crate::ir::provenance::{MathClause, Provenance};
use crate::ir::result::hankel::{
    HankelComparisonDetail, HankelIsoSortEntry, HankelMinimalityDetail, HankelOutcomeDetail,
    HankelSeparatingWord, HankelSortMinimalityEntry, HankelSynthesisDetail,
    ReconstructedOpRealization, ReconstructedSortRealization,
};
use crate::ir::result::{
    ApplicabilityCheck, ReevalCheck, SilenceReason, SolverDetail, SolverOutcome, Verdict,
};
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
        CoeffDomain::Z => {
            let backend = HankelZBackend::new();
            run_with_backend(ctx, &backend)
        }
        CoeffDomain::Q => {
            let backend = HankelFieldBackend::new(Rat::from_int(BigInt::from(0)));
            run_with_backend(ctx, &backend)
        }
        CoeffDomain::Fp(p) => match FpElem::try_zero(p.clone()) {
            Ok(zero) => {
                let backend = HankelFieldBackend::new(zero);
                run_with_backend(ctx, &backend)
            }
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

pub(super) struct SortDecompEntry<C: RingCoeff, D> {
    pub state_dim: usize,
    pub h_s: Vec<Vec<C>>,
    pub total_c: usize,
    pub total_r: usize,
    pub snf_diagonals: Vec<String>,
    pub u1: Vec<Vec<C>>,
    pub v2_kernel: Vec<Vec<C>>,
    pub row_words: Vec<TypedWord>,
    pub col_words: Vec<TypedWord>,
    pub extra: D,
}

pub(super) struct IsoReachInputs<'a, C, Cache> {
    pub r_l: &'a [Vec<C>],
    pub r_r: &'a [Vec<C>],
    pub total_c: usize,
    pub left_cache: &'a Cache,
    pub right_cache: &'a Cache,
}

pub(super) struct SortIsoResult<C> {
    pub phi: Vec<Vec<C>>,
    pub phi_inv: Vec<Vec<C>>,
    pub ok: bool,
}

pub(super) enum SortDecompOutcome<C: RingCoeff, D> {
    Ok {
        snf_diagonals: Vec<String>,
        u1: Vec<Vec<C>>,
        v2_kernel: Vec<Vec<C>>,
        extra: D,
    },
    Failed {
        failure_msg: String,
        rank: usize,
        snf_diagonals: Vec<String>,
    },
}

pub(super) trait HankelRingBackend<C: RingCoeff> {
    type ReachCache;
    type SortExtra;

    fn zero(&self) -> &C;
    fn cancel_tag_minimality(&self) -> &'static str;
    fn cancel_tag_cond1(&self) -> &'static str;
    fn cancel_tag_cond2(&self) -> &'static str;
    fn cond1_fail_detail(&self) -> &'static str;
    fn cond2_fail_detail(&self) -> &'static str;
    fn synthesis_reeval_detail(&self, checked_entries: usize, matched: bool) -> String;
    fn non_minimal_compare_msg(&self, left_ok: bool, right_ok: bool) -> String;
    fn sep_word_detail(&self) -> &'static str;
    fn iso_reeval_detail(&self, reeval_ok: bool) -> &'static str;

    fn check_sort_minimality(
        &self,
        s: &HankelSortSpec,
        r_mat: &[Vec<C>],
        total_c: usize,
        o_mat: &[Vec<C>],
        total_r: usize,
        limits: &ShigureLimits,
    ) -> Result<(HankelSortMinimalityEntry, bool, Self::ReachCache), SilenceReason>;

    fn decompose_hankel_sort(
        &self,
        s: &HankelSortSpec,
        h_s: &[Vec<C>],
        total_r: usize,
        total_c: usize,
        limits: &ShigureLimits,
    ) -> Result<SortDecompOutcome<C, Self::SortExtra>, SilenceReason>;

    fn check_im_and_extract_op(
        &self,
        op: &HankelOpSpec,
        ds: &SortDecompEntry<C, Self::SortExtra>,
        dt: &SortDecompEntry<C, Self::SortExtra>,
        h_e: &[Vec<C>],
        limits: &ShigureLimits,
        cond2_failures: &mut Vec<String>,
    ) -> Result<Vec<Vec<C>>, SilenceReason>;

    fn extract_output_matrix(
        &self,
        s: &HankelSortSpec,
        d: &SortDecompEntry<C, Self::SortExtra>,
        limits: &ShigureLimits,
    ) -> Result<Vec<Vec<C>>, SilenceReason>;

    fn build_sort_isomorphism(
        &self,
        s: &HankelSortSpec,
        inputs: IsoReachInputs<'_, C, Self::ReachCache>,
        limits: &ShigureLimits,
    ) -> Result<SortIsoResult<C>, SilenceReason>;
}

fn run_with_backend<C: RingCoeff, B: HankelRingBackend<C>>(
    mut ctx: HankelRunCtx<'_>,
    backend: &B,
) -> SolverOutcome {
    let mut all_ok = true;
    let mut minimality = None;
    let mut synthesis = None;
    let mut comparison = None;

    if let Some(body) = &ctx.spec.minimality_check {
        push_clause_unique(&mut ctx.provenance.clauses, MathClause::AatCh23Lem23Dot8);
        match check_minimality(
            ctx.spec,
            body,
            ctx.atlas,
            ctx.domain,
            backend,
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
        match synthesize_hankel(ctx.spec, table, ctx.atlas, ctx.domain, backend, ctx.limits) {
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
        match compare_realizations(
            ctx.spec,
            cmp,
            ctx.atlas,
            ctx.domain,
            backend,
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

type MinimalityCheckResult<Cache> = (
    Vec<HankelSortMinimalityEntry>,
    bool,
    BTreeMap<String, Cache>,
);

fn check_realization_minimality<C: RingCoeff, B: HankelRingBackend<C>>(
    spec: &HankelTaskSpec,
    real: &LinearRealization<C>,
    atlas: &HankelWordAtlas,
    backend: &B,
    limits: &ShigureLimits,
) -> Result<MinimalityCheckResult<B::ReachCache>, SilenceReason> {
    let mut entries = Vec::with_capacity(spec.sorts.len());
    let mut caches = BTreeMap::new();
    let mut all_minimal = true;
    for s in &spec.sorts {
        check_cancelled(backend.cancel_tag_minimality()).map_err(map_algebra_err)?;
        let (r_mat, total_c, o_mat, total_r) =
            build_r_and_o(real, atlas, &s.name, backend.zero(), limits)?;
        let (entry, is_min, cache) =
            backend.check_sort_minimality(s, &r_mat, total_c, &o_mat, total_r, limits)?;
        if !is_min {
            all_minimal = false;
        }
        caches.insert(s.name.clone(), cache);
        entries.push(entry);
    }
    Ok((entries, all_minimal, caches))
}

fn check_laws_or_fail(
    law_fails: &[String],
    checks: &mut Vec<ApplicabilityCheck>,
) -> Result<(), SilenceReason> {
    if !law_fails.is_empty() {
        let msg = law_fails.join("; ");
        checks.push(ApplicabilityCheck::failed(
            "realization_laws_satisfied",
            MathClause::AatCh23Setting23Dot7,
            &msg,
        ));
        return Err(SilenceReason::ApplicabilityConditionNotMet {
            condition: "realization_laws_satisfied".to_owned(),
            detail: msg,
        });
    }
    checks.push(ApplicabilityCheck::passed(
        "realization_laws_satisfied",
        MathClause::AatCh23Setting23Dot7,
    ));
    Ok(())
}

fn check_minimality<C: RingCoeff, B: HankelRingBackend<C>>(
    spec: &HankelTaskSpec,
    body: &HankelRealizationBodySpec,
    atlas: &HankelWordAtlas,
    domain: &CoeffDomain,
    backend: &B,
    limits: &ShigureLimits,
    checks: &mut Vec<ApplicabilityCheck>,
) -> Result<(HankelMinimalityDetail, bool), SilenceReason> {
    let real = lower_body(body, domain, backend.zero(), limits)?;
    let law_fails = eval_laws(&spec.laws, &real, atlas, domain, backend.zero(), limits)?;
    check_laws_or_fail(&law_fails, checks)?;
    let (per_sort, all_minimal, _) =
        check_realization_minimality(spec, &real, atlas, backend, limits)?;
    Ok((
        HankelMinimalityDetail {
            all_minimal,
            word_bound_d: atlas.d_bound,
            per_sort,
        },
        all_minimal,
    ))
}

struct BlockPlace<'a> {
    r_off: usize,
    c_off: usize,
    src: &'a str,
    dst_sort: &'a str,
    path: &'a [String],
    rows: usize,
    cols: usize,
}

fn fill_hankel_block<C: RingCoeff>(
    dst: &mut [Vec<C>],
    place: &BlockPlace<'_>,
    table_map: &HankelTableMap<'_>,
    domain: &CoeffDomain,
    zero: &C,
    limits: &ShigureLimits,
) -> Result<(), SilenceReason> {
    if let Some(raw) = table_block(
        table_map,
        place.src,
        place.dst_sort,
        place.path,
        place.rows,
        place.cols,
    ) {
        let conv = convert_matrix::<C>(raw, domain, zero, limits)?;
        for (r, conv_row) in conv.iter().enumerate().take(place.rows) {
            for (c, val) in conv_row.iter().enumerate().take(place.cols) {
                dst[place.r_off + r][place.c_off + c] = val.clone();
            }
        }
    }
    Ok(())
}

struct HankelTableCtx<'a, C: RingCoeff> {
    atlas: &'a HankelWordAtlas,
    table_map: &'a HankelTableMap<'a>,
    domain: &'a CoeffDomain,
    zero: &'a C,
    limits: &'a ShigureLimits,
}

fn assemble_hankel_matrix<C: RingCoeff>(
    row_words: &[TypedWord],
    col_words: &[TypedWord],
    total_r: usize,
    total_c: usize,
    op_name: Option<&str>,
    tctx: &HankelTableCtx<'_, C>,
) -> Result<Vec<Vec<C>>, SilenceReason> {
    let mut mat = mat_zero(total_r, total_c, tctx.zero);
    let mut r_off = 0usize;
    for v in row_words {
        let q_t = tctx.atlas.sort_map[&v.dst].output_dim;
        let mut c_off = 0usize;
        for w in col_words {
            let p_u = tctx.atlas.sort_map[&w.src].input_dim;
            let path = match op_name {
                Some(e) => compose_op_paths(&v.path, e, &w.path),
                None => compose_paths(&v.path, &w.path),
            };
            let place = BlockPlace {
                r_off,
                c_off,
                src: &w.src,
                dst_sort: &v.dst,
                path: &path,
                rows: q_t,
                cols: p_u,
            };
            fill_hankel_block(
                &mut mat,
                &place,
                tctx.table_map,
                tctx.domain,
                tctx.zero,
                tctx.limits,
            )?;
            c_off += p_u;
        }
        r_off += q_t;
    }
    Ok(mat)
}

fn synthesize_hankel<C: RingCoeff, B: HankelRingBackend<C>>(
    spec: &HankelTaskSpec,
    table: &[HankelTableEntrySpec],
    atlas: &HankelWordAtlas,
    domain: &CoeffDomain,
    backend: &B,
    limits: &ShigureLimits,
) -> Result<(HankelSynthesisDetail, bool), SilenceReason> {
    let zero = backend.zero();
    let table_map: HankelTableMap<'_> = table
        .iter()
        .map(|e| ((e.src.clone(), e.dst.clone(), e.path.clone()), e))
        .collect();
    let tctx = HankelTableCtx {
        atlas,
        table_map: &table_map,
        domain,
        zero,
        limits,
    };

    let mut decomps = BTreeMap::new();
    let mut cond1_failures = Vec::new();
    let mut rec_sorts = Vec::with_capacity(spec.sorts.len());

    for s in &spec.sorts {
        check_cancelled(backend.cancel_tag_cond1()).map_err(map_algebra_err)?;
        let col_words: Vec<TypedWord> = col_words_for_sort(atlas, &s.name)
            .into_iter()
            .cloned()
            .collect();
        let row_words: Vec<TypedWord> = row_words_for_sort(atlas, &s.name)
            .into_iter()
            .cloned()
            .collect();
        let total_c: usize = col_words
            .iter()
            .map(|w| atlas.sort_map[&w.src].input_dim)
            .sum();
        let total_r: usize = row_words
            .iter()
            .map(|v| atlas.sort_map[&v.dst].output_dim)
            .sum();
        check_dim_limit(total_c, limits, &format!("H_{} column count", s.name))?;
        check_dim_limit(total_r, limits, &format!("H_{} row count", s.name))?;

        let h_s = assemble_hankel_matrix(&row_words, &col_words, total_r, total_c, None, &tctx)?;

        match backend.decompose_hankel_sort(s, &h_s, total_r, total_c, limits)? {
            SortDecompOutcome::Failed {
                failure_msg,
                rank,
                snf_diagonals,
            } => {
                cond1_failures.push(failure_msg);
                rec_sorts.push(ReconstructedSortRealization {
                    sort: s.name.clone(),
                    hankel_rank: rank,
                    snf_diagonals,
                    input_matrix: Vec::new(),
                    output_matrix: Vec::new(),
                });
            }
            SortDecompOutcome::Ok {
                snf_diagonals,
                u1,
                v2_kernel,
                extra,
            } => {
                decomps.insert(
                    s.name.clone(),
                    SortDecompEntry {
                        state_dim: s.state_dim,
                        h_s,
                        total_c,
                        total_r,
                        snf_diagonals,
                        u1,
                        v2_kernel,
                        row_words,
                        col_words,
                        extra,
                    },
                );
            }
        }
    }

    if !cond1_failures.is_empty() {
        return Ok((
            HankelSynthesisDetail {
                condition1_satisfied: false,
                condition2_satisfied: false,
                condition3_satisfied: false,
                condition1_failures: cond1_failures,
                condition2_failures: Vec::new(),
                condition3_failures: Vec::new(),
                reconstructed_sorts: rec_sorts,
                reconstructed_ops: Vec::new(),
                table_entries_checked: 0,
                reevaluation: ReevalCheck {
                    checked: true,
                    matched: true,
                    detail: backend.cond1_fail_detail().to_owned(),
                },
            },
            false,
        ));
    }

    let mut cond2_failures = Vec::new();
    let mut rec_ops_mat = BTreeMap::new();
    for op in &spec.ops {
        check_cancelled(backend.cancel_tag_cond2()).map_err(map_algebra_err)?;
        let ds = &decomps[&op.src];
        let dt = &decomps[&op.dst];
        let h_e = assemble_hankel_matrix(
            &dt.row_words,
            &ds.col_words,
            dt.total_r,
            ds.total_c,
            Some(&op.name),
            &tctx,
        )?;
        let kv = ds.v2_kernel.first().map_or(0, Vec::len);
        let ker_prod = h_mat_mul(&h_e, &ds.v2_kernel, kv, zero, limits)?;
        if !mat_is_zero(&ker_prod) {
            cond2_failures.push(format!(
                "op `{}` violates H_e(ker H_{}) = 0",
                op.name, op.src
            ));
        }
        let t_op =
            backend.check_im_and_extract_op(op, ds, dt, &h_e, limits, &mut cond2_failures)?;
        rec_ops_mat.insert(op.name.clone(), t_op);
    }

    if !cond2_failures.is_empty() {
        return Ok((
            HankelSynthesisDetail {
                condition1_satisfied: true,
                condition2_satisfied: false,
                condition3_satisfied: false,
                condition1_failures: Vec::new(),
                condition2_failures: cond2_failures,
                condition3_failures: Vec::new(),
                reconstructed_sorts: Vec::new(),
                reconstructed_ops: Vec::new(),
                table_entries_checked: 0,
                reevaluation: ReevalCheck {
                    checked: true,
                    matched: true,
                    detail: backend.cond2_fail_detail().to_owned(),
                },
            },
            false,
        ));
    }

    let mut rec_inputs = BTreeMap::new();
    let mut rec_outputs = BTreeMap::new();
    for s in &spec.sorts {
        let d = &decomps[&s.name];
        let mut h_empty = mat_zero(d.total_r, s.input_dim, zero);
        for (dst_row, src_row) in h_empty.iter_mut().zip(&d.h_s).take(d.total_r) {
            for (dst_cell, src_cell) in dst_row.iter_mut().zip(src_row).take(s.input_dim) {
                *dst_cell = src_cell.clone();
            }
        }
        let i_s = h_mat_mul(&d.u1, &h_empty, s.input_dim, zero, limits)?;
        let o_s = backend.extract_output_matrix(s, d, limits)?;
        rec_sorts.push(ReconstructedSortRealization {
            sort: s.name.clone(),
            hankel_rank: s.state_dim,
            snf_diagonals: d.snf_diagonals.clone(),
            input_matrix: fmt_mat(&i_s),
            output_matrix: fmt_mat(&o_s),
        });
        rec_inputs.insert(s.name.clone(), i_s);
        rec_outputs.insert(s.name.clone(), o_s);
    }
    let rec_ops: Vec<ReconstructedOpRealization> = spec
        .ops
        .iter()
        .map(|op| ReconstructedOpRealization {
            op: op.name.clone(),
            src: op.src.clone(),
            dst: op.dst.clone(),
            matrix: fmt_mat(&rec_ops_mat[&op.name]),
        })
        .collect();

    let real = LinearRealization {
        inputs: rec_inputs,
        outputs: rec_outputs,
        ops: rec_ops_mat,
    };
    let cond3_failures = eval_laws(&spec.laws, &real, atlas, domain, zero, limits)?;
    let cond3_ok = cond3_failures.is_empty();

    let (checked_entries, table_match) = verify_table_entries(&real, &tctx)?;
    let (_, recon_minimal, _) = check_realization_minimality(spec, &real, atlas, backend, limits)?;
    let reeval_matched = table_match && recon_minimal;

    Ok((
        HankelSynthesisDetail {
            condition1_satisfied: true,
            condition2_satisfied: true,
            condition3_satisfied: cond3_ok,
            condition1_failures: Vec::new(),
            condition2_failures: Vec::new(),
            condition3_failures: cond3_failures,
            reconstructed_sorts: rec_sorts,
            reconstructed_ops: rec_ops,
            table_entries_checked: checked_entries,
            reevaluation: ReevalCheck {
                checked: true,
                matched: reeval_matched,
                detail: backend.synthesis_reeval_detail(checked_entries, reeval_matched),
            },
        },
        cond3_ok && reeval_matched,
    ))
}

fn verify_table_entries<C: RingCoeff>(
    real: &LinearRealization<C>,
    tctx: &HankelTableCtx<'_, C>,
) -> Result<(usize, bool), SilenceReason> {
    let mut checked_entries = 0usize;
    let mut table_match = true;
    for w in &tctx.atlas.words_all {
        let p_u = tctx.atlas.sort_map[&w.src].input_dim;
        let q_t = tctx.atlas.sort_map[&w.dst].output_dim;
        if p_u == 0 || q_t == 0 {
            continue;
        }
        checked_entries += 1;
        let got = eval_word_action(
            real,
            tctx.atlas,
            &w.src,
            &w.dst,
            &w.path,
            tctx.zero,
            tctx.limits,
        )?;
        let Some(raw) = table_block(tctx.table_map, &w.src, &w.dst, &w.path, q_t, p_u) else {
            table_match = false;
            continue;
        };
        let expected = convert_matrix::<C>(raw, tctx.domain, tctx.zero, tctx.limits)?;
        if got != expected {
            table_match = false;
        }
    }
    Ok((checked_entries, table_match))
}

fn compare_realizations<C: RingCoeff, B: HankelRingBackend<C>>(
    spec: &HankelTaskSpec,
    cmp: &HankelCompareSpec,
    atlas: &HankelWordAtlas,
    domain: &CoeffDomain,
    backend: &B,
    limits: &ShigureLimits,
    checks: &mut Vec<ApplicabilityCheck>,
) -> Result<(HankelComparisonDetail, bool), SilenceReason> {
    let zero = backend.zero();
    let left_real = lower_body(&cmp.left, domain, zero, limits)?;
    let right_real = lower_body(&cmp.right, domain, zero, limits)?;

    let mut law_fails = eval_laws(&spec.laws, &left_real, atlas, domain, zero, limits)?;
    for f in eval_laws(&spec.laws, &right_real, atlas, domain, zero, limits)? {
        law_fails.push(format!("right: {f}"));
    }
    check_laws_or_fail(&law_fails, checks)?;

    let (left_min, left_ok, left_caches) =
        check_realization_minimality(spec, &left_real, atlas, backend, limits)?;
    let (right_min, right_ok, right_caches) =
        check_realization_minimality(spec, &right_real, atlas, backend, limits)?;
    if !left_ok || !right_ok {
        let msg = backend.non_minimal_compare_msg(left_ok, right_ok);
        checks.push(ApplicabilityCheck::failed(
            "minimal_realizations",
            MathClause::AatCh23Thm23Dot9,
            &msg,
        ));
        return Err(SilenceReason::ApplicabilityConditionNotMet {
            condition: "minimal_realizations".to_owned(),
            detail: msg,
        });
    }
    checks.push(ApplicabilityCheck::passed(
        "minimal_realizations",
        MathClause::AatCh23Thm23Dot9,
    ));

    let (agrees_up_to, sep_word) =
        find_separating_word(&left_real, &right_real, atlas, zero, limits)?;

    if sep_word.is_some() {
        return Ok((
            HankelComparisonDetail {
                left_minimal: true,
                right_minimal: true,
                left_minimality: left_min,
                right_minimality: right_min,
                word_bound_2n_minus_1: atlas.max_word_len,
                agrees_up_to_length: agrees_up_to,
                isomorphic: false,
                isomorphisms: Vec::new(),
                shortest_separating_word: sep_word,
                reevaluation: ReevalCheck {
                    checked: true,
                    matched: true,
                    detail: backend.sep_word_detail().to_owned(),
                },
            },
            false,
        ));
    }

    let mut phi_map = BTreeMap::new();
    let mut iso_entries = Vec::with_capacity(spec.sorts.len());
    let mut reeval_ok = true;

    for s in &spec.sorts {
        let n_s = s.state_dim;
        let (r_l, total_c, o_l, _) = build_r_and_o(&left_real, atlas, &s.name, zero, limits)?;
        let (r_r, _, o_r, _) = build_r_and_o(&right_real, atlas, &s.name, zero, limits)?;
        let SortIsoResult {
            phi: phi_s,
            phi_inv: phi_inv_s,
            ok: build_ok,
        } = backend.build_sort_isomorphism(
            s,
            IsoReachInputs {
                r_l: &r_l,
                r_r: &r_r,
                total_c,
                left_cache: &left_caches[&s.name],
                right_cache: &right_caches[&s.name],
            },
            limits,
        )?;
        if !build_ok {
            reeval_ok = false;
        }
        let id_s = mat_id(n_s, zero);
        if h_mat_mul(&phi_s, &phi_inv_s, n_s, zero, limits)? != id_s
            || h_mat_mul(&phi_inv_s, &phi_s, n_s, zero, limits)? != id_s
            || h_mat_mul(&phi_s, &r_l, total_c, zero, limits)? != r_r
            || h_mat_mul(&o_r, &phi_s, n_s, zero, limits)? != o_l
            || h_mat_mul(
                &phi_s,
                &left_real.inputs[&s.name],
                s.input_dim,
                zero,
                limits,
            )? != right_real.inputs[&s.name]
            || h_mat_mul(&right_real.outputs[&s.name], &phi_s, n_s, zero, limits)?
                != left_real.outputs[&s.name]
        {
            reeval_ok = false;
        }
        iso_entries.push(HankelIsoSortEntry {
            sort: s.name.clone(),
            phi_matrix: fmt_mat(&phi_s),
            phi_inv_matrix: fmt_mat(&phi_inv_s),
        });
        phi_map.insert(s.name.clone(), phi_s);
    }

    for op in &spec.ops {
        let n_src = atlas.sort_map[&op.src].state_dim;
        let lhs = h_mat_mul(
            &phi_map[&op.dst],
            &left_real.ops[&op.name],
            n_src,
            zero,
            limits,
        )?;
        let rhs = h_mat_mul(
            &right_real.ops[&op.name],
            &phi_map[&op.src],
            n_src,
            zero,
            limits,
        )?;
        if lhs != rhs {
            reeval_ok = false;
        }
    }

    Ok((
        HankelComparisonDetail {
            left_minimal: true,
            right_minimal: true,
            left_minimality: left_min,
            right_minimality: right_min,
            word_bound_2n_minus_1: atlas.max_word_len,
            agrees_up_to_length: atlas.max_word_len,
            isomorphic: reeval_ok,
            isomorphisms: iso_entries,
            shortest_separating_word: None,
            reevaluation: ReevalCheck {
                checked: true,
                matched: reeval_ok,
                detail: backend.iso_reeval_detail(reeval_ok).to_owned(),
            },
        },
        reeval_ok,
    ))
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
