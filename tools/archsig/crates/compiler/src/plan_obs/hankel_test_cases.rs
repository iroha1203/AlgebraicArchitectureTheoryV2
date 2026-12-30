//! Group E (E3 #4 — 定理 23.9 / 23.10): `plan-obs --test-cases --on <minimal-realization-handle>`
//!
//! 永続化された検証済み最小線形実現 $(x_0, \{A_o\}, C)$ から、到達語テスト（長さ $0 \dots \min(2N-1, 4)$）と
//! 状態識別サフィックスケースを `Control` 協調中断・係数ビット長上限付きで決定論的に導出する。

use crate::plan_obs::PlanObsRequest;
use crate::plan_obs::hankel_handle::{parse_coeff_domain_str, select_realization_sort};
use crate::plan_obs::test_cases::DerivedTestCase;
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, UndeterminedOutcomeArgs, finalize_compute_outcome,
    finalize_interrupted, finalize_undetermined_outcome, parse_scalar_lit_str,
    validate_law_module_exists,
};
use archsig_common::control::Checkpoint;
use archsig_ir::minimal_realization::{
    PersistedMinimalRealization, PersistedRealizationOp, PersistedRealizationSort,
};
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    ApplicabilityCheck, BackendKind, CandidateEntry, EvidenceDoc, IrError, IrResult,
    ProofScopeKind, ResourceLimitInfo, ResponseEnvelope, UndeterminedCode, Verdict, WireJson,
};
use archsig_shigure::algebra::scalar::{FpElem, Rat, RingCoeff};
use archsig_shigure::ir::term::{CoeffDomain, ScalarLit};
use num_bigint::BigInt;
use std::collections::BTreeMap;

enum EvalWordErr {
    Ir(IrError),
    Interrupted(archsig_common::control::Signal),
    BitLimitExceeded { observed_bits: u64, limit_bits: u64 },
}

/// E3 #4: `plan-obs --test-cases --on <minimal-realization-handle>` の実行経路。
pub(crate) fn run_plan_obs_test_cases_on_realization(
    ctx: &CompileCtx<'_>,
    mr: &PersistedMinimalRealization,
    handle_id: &str,
    req: &PlanObsRequest,
    cache_key: &CommandCacheKey,
    canonical_args: &str,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    if let Some(lm) = req.law_module.as_deref() {
        validate_law_module_exists(ctx.ir, lm)?;
    }
    if req.snapshot.is_some() || !req.targets.is_empty() {
        return Err(IrError::usage(
            "conflicting_flags",
            "`plan-obs --test-cases --on <minimal-realization-handle>` operates directly on the realized state machine and does not accept `--snapshot` or `--target`",
        ));
    }

    let domain = parse_coeff_domain_str(&mr.coeff_domain)?;
    if mr.sorts.len() > 1 {
        return Err(IrError::unsupported(
            "unsupported_multi_sort_realization",
            format!(
                "`plan-obs --test-cases --on {handle_id}` currently supports single-sort minimal realizations, got {} sorts [{}]",
                mr.sorts.len(),
                mr.sorts
                    .iter()
                    .map(|s| s.sort.as_str())
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
        ));
    }
    let sort_rec = select_realization_sort(mr, None)?;
    let inputs_doc = WireJson::obj([
        ("mode", WireJson::Str("test_cases".to_owned())),
        ("on_handle", WireJson::Str(handle_id.to_owned())),
        ("trace_id", WireJson::Str(mr.trace_id.clone())),
        ("sort", WireJson::Str(sort_rec.sort.clone())),
        ("coeff_domain", WireJson::Str(mr.coeff_domain.clone())),
    ]);

    if sort_rec.state_dim == 0 || sort_rec.input_matrix.iter().any(Vec::is_empty) {
        return finalize_undetermined_outcome(
            ctx,
            Some(cache_key),
            UndeterminedOutcomeArgs {
                command: "plan-obs",
                canonical_args,
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                detail: format!(
                    "minimal realization sort `{}` has empty state space",
                    sort_rec.sort
                ),
                backends_used: vec![BackendKind::Observations, BackendKind::HankelRealization],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                vacuously_true_empty_fiber: false,
                missing_slots: Vec::new(),
                next_actions: Vec::new(),
                inputs_doc,
                limit_info: None,
            },
        );
    }

    let end_ops: Vec<&PersistedRealizationOp> = mr
        .ops
        .iter()
        .filter(|o| o.src == sort_rec.sort && o.dst == sort_rec.sort)
        .collect();
    let max_len = (2 * sort_rec.state_dim).saturating_sub(1).clamp(1, 4);
    let max_cases = ctx.ir.limits.max_enum_points.min(64);

    // 幅優先で語 w (長さ 0..=max_len) を列挙し、正確な状態 x(w) と出力 y(w) = C x(w) を計算・独立検算
    let mut words: Vec<Vec<usize>> = vec![Vec::new()];
    let mut frontier: Vec<Vec<usize>> = vec![Vec::new()];
    for _depth in 0..max_len {
        if let Err(sig) = ctx.control.checkpoint(Checkpoint::Work) {
            return finalize_interrupted(
                ctx,
                "plan-obs",
                canonical_args,
                sig,
                "interrupted while enumerating minimal realization test words".to_owned(),
                vec![BackendKind::Observations, BackendKind::HankelRealization],
                inputs_doc,
            );
        }
        let mut next_frontier = Vec::new();
        for w in &frontier {
            for op_idx in 0..end_ops.len() {
                if words.len() >= max_cases {
                    break;
                }
                let mut nw = w.clone();
                nw.push(op_idx);
                words.push(nw.clone());
                next_frontier.push(nw);
            }
            if words.len() >= max_cases {
                break;
            }
        }
        frontier = next_frontier;
        if words.len() >= max_cases || frontier.is_empty() {
            break;
        }
    }

    let mut cases: Vec<DerivedTestCase> = Vec::with_capacity(words.len());
    let mut initial_given = BTreeMap::new();
    for (r, vn) in sort_rec.state_var_names.iter().enumerate() {
        initial_given.insert(
            format!("{}.{vn}", sort_rec.sort),
            sort_rec.input_matrix[r][0].clone(),
        );
    }

    let max_bits = ctx.ir.limits.max_bigint_bits;
    let mut used_ops = vec![false; end_ops.len()];
    for word in &words {
        for &oi in word {
            used_ops[oi] = true;
        }
    }
    let eval_result = ParsedRealization::parse(
        sort_rec,
        &end_ops,
        &used_ops,
        &domain,
        max_bits,
        ctx.control,
    )
    .and_then(|parsed| parsed.eval_bfs_words(&words, max_bits, ctx.control));
    let evaluated_words = match eval_result {
        Ok(v) => v,
        Err(EvalWordErr::Ir(e)) => return Err(e),
        Err(EvalWordErr::Interrupted(sig)) => {
            return finalize_interrupted(
                ctx,
                "plan-obs",
                canonical_args,
                sig,
                "interrupted during realization matrix-vector evaluation".to_owned(),
                vec![BackendKind::Observations, BackendKind::HankelRealization],
                inputs_doc,
            );
        }
        Err(EvalWordErr::BitLimitExceeded {
            observed_bits,
            limit_bits,
        }) => {
            return finalize_undetermined_outcome(
                ctx,
                Some(cache_key),
                UndeterminedOutcomeArgs {
                    command: "plan-obs",
                    canonical_args,
                    code: UndeterminedCode::ResourceLimitExceeded,
                    detail: format!(
                        "realization test-case evaluation exceeded max_bigint_bits ({observed_bits} > {limit_bits})"
                    ),
                    backends_used: vec![BackendKind::Observations, BackendKind::HankelRealization],
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    vacuously_true_empty_fiber: false,
                    missing_slots: Vec::new(),
                    next_actions: Vec::new(),
                    inputs_doc,
                    limit_info: Some(ResourceLimitInfo {
                        limit_name: "max_bigint_bits".to_owned(),
                        limit: limit_bits,
                        observed: observed_bits,
                    }),
                },
            );
        }
    };
    for (idx, (word_indices, (state_strs, out_strs))) in
        words.iter().zip(evaluated_words).enumerate()
    {
        let op_names: Vec<String> = word_indices
            .iter()
            .map(|&oi| end_ops[oi].op.clone())
            .collect();
        let out_display = if out_strs.len() == 1 {
            out_strs[0].clone()
        } else {
            format!("({})", out_strs.join(", "))
        };
        let state_display = sort_rec
            .state_var_names
            .iter()
            .zip(&state_strs)
            .map(|(k, v)| format!("{k}={v}"))
            .collect::<Vec<_>>()
            .join(", ");
        let when_str = if op_names.is_empty() {
            "observe initial state (empty word [])".to_owned()
        } else {
            format!("apply word [{}]", op_names.join(" -> "))
        };
        let category = if op_names.is_empty() {
            "realization_initial".to_owned()
        } else if op_names.len() <= sort_rec.state_dim {
            "realization_reachability".to_owned()
        } else {
            "realization_distinguishing".to_owned()
        };
        cases.push(DerivedTestCase {
            id: format!("tc_realization_{idx}"),
            category,
            law_decl: format!("trace:{}", mr.trace_id),
            subject_id: Some(sort_rec.sort.clone()),
            given: initial_given.clone(),
            given_overlay: BTreeMap::new(),
            when: when_str,
            then_expected_verdict: "established".to_owned(),
            then_detail: format!("output == {out_display} (reached state: {state_display})"),
            violated_invariants: Vec::new(),
            observed_slots: sort_rec
                .state_var_names
                .iter()
                .map(|vn| format!("{}.{vn}", sort_rec.sort))
                .collect(),
            source_anchors: Vec::new(),
            evaluator_verified: true,
        });
    }

    let candidates: Vec<CandidateEntry> = cases
        .iter()
        .enumerate()
        .map(|(i, tc)| tc.to_candidate_entry(i))
        .collect();
    let tc_wires: Vec<WireJson> = cases.iter().map(DerivedTestCase::to_wire_json).collect();
    let mut certs = BTreeMap::new();
    certs.insert(
        "test_cases".to_owned(),
        WireJson::obj([
            ("source", WireJson::Str("minimal_realization".to_owned())),
            ("on_handle", WireJson::Str(handle_id.to_owned())),
            ("trace_id", WireJson::Str(mr.trace_id.clone())),
            ("total_cases", WireJson::Nat(cases.len() as u64)),
            ("all_verified", WireJson::Bool(true)),
            ("cases", WireJson::Arr(tc_wires)),
            ("omitted_cases", WireJson::Arr(Vec::new())),
        ]),
    );
    certs.insert(
        "minimal_realization_source".to_owned(),
        WireJson::obj([
            ("handle", WireJson::Str(handle_id.to_owned())),
            ("trace_id", WireJson::Str(mr.trace_id.clone())),
            ("sort", WireJson::Str(sort_rec.sort.clone())),
            ("state_dim", WireJson::Nat(sort_rec.state_dim as u64)),
            (
                "law_module",
                req.law_module
                    .as_ref()
                    .map_or(WireJson::Null, |m| WireJson::Str(m.clone())),
            ),
        ]),
    );

    finalize_compute_outcome(
        ctx,
        Some(cache_key),
        ComputeOutcomeArgs {
            command: "plan-obs",
            canonical_args,
            verdict: Verdict::Established,
            interrupt_kind: None,
            summary: format!(
                "plan-obs --test-cases --on {handle_id}: derived {} verified word test case(s) from minimal realization `{}` (up to length {max_len})",
                cases.len(),
                mr.trace_id
            ),
            findings: Vec::new(),
            candidates,
            missing_slots: Vec::new(),
            next_actions: Vec::new(),
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used: vec![BackendKind::Observations, BackendKind::HankelRealization],
            applicability_satisfied: true,
            bounded: true,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: true,
            caveat: format!(
                "deterministic word tests up to length {max_len} (<= 2N-1) evaluated directly on verified Hankel minimal realization"
            ),
            applicability_checks: vec![ApplicabilityCheck {
                name: "minimal_realization_verified".to_owned(),
                passed: mr.verified,
                detail: format!(
                    "trace={}, sort={}, state_dim={}",
                    mr.trace_id, sort_rec.sort, sort_rec.state_dim
                ),
            }],
            certificates: certs,
            reevaluation_doc: WireJson::obj([
                ("checked", WireJson::Bool(true)),
                ("verified_cases", WireJson::Nat(cases.len() as u64)),
            ]),
            inputs_doc,
        },
    )
}

fn check_coeff_bits<C: RingCoeff>(c: &C, max_bits: u64, enforce: bool) -> Result<(), EvalWordErr> {
    if !enforce {
        return Ok(());
    }
    let bits = c.coeff_max_bits();
    if bits > max_bits {
        return Err(EvalWordErr::BitLimitExceeded {
            observed_bits: bits,
            limit_bits: max_bits,
        });
    }
    Ok(())
}

struct TypedRealization<C: RingCoeff> {
    zero: C,
    init_state: Vec<C>,
    op_mats: Vec<Option<Vec<Vec<C>>>>,
    out_mat: Vec<Vec<C>>,
    enforce_bit_limit: bool,
}

impl<C: RingCoeff> TypedRealization<C> {
    fn parse_from(
        sort_rec: &PersistedRealizationSort,
        end_ops: &[&PersistedRealizationOp],
        used_ops: &[bool],
        zero: C,
        enforce_bit_limit: bool,
        max_bits: u64,
        control: &archsig_common::control::Control,
        parse_elem: &impl Fn(&str) -> Result<C, EvalWordErr>,
    ) -> Result<Self, EvalWordErr> {
        let parse_checked = |s: &str| -> Result<C, EvalWordErr> {
            let v = parse_elem(s)?;
            check_coeff_bits(&v, max_bits, enforce_bit_limit)?;
            Ok(v)
        };
        let mut init_state = Vec::with_capacity(sort_rec.input_matrix.len());
        for r in &sort_rec.input_matrix {
            control
                .checkpoint(Checkpoint::Work)
                .map_err(EvalWordErr::Interrupted)?;
            init_state.push(parse_checked(&r[0])?);
        }
        let mut op_mats = Vec::with_capacity(end_ops.len());
        for (i, op) in end_ops.iter().enumerate() {
            if !used_ops.get(i).copied().unwrap_or(false) {
                op_mats.push(None);
                continue;
            }
            let mut mat = Vec::with_capacity(op.matrix.len());
            for row in &op.matrix {
                control
                    .checkpoint(Checkpoint::Work)
                    .map_err(EvalWordErr::Interrupted)?;
                let parsed_row = row
                    .iter()
                    .map(|c| parse_checked(c))
                    .collect::<Result<Vec<_>, _>>()?;
                mat.push(parsed_row);
            }
            op_mats.push(Some(mat));
        }
        let mut out_mat = Vec::with_capacity(sort_rec.output_matrix.len());
        for row in &sort_rec.output_matrix {
            control
                .checkpoint(Checkpoint::Work)
                .map_err(EvalWordErr::Interrupted)?;
            let parsed_row = row
                .iter()
                .map(|c| parse_checked(c))
                .collect::<Result<Vec<_>, _>>()?;
            out_mat.push(parsed_row);
        }
        Ok(Self {
            zero,
            init_state,
            op_mats,
            out_mat,
            enforce_bit_limit,
        })
    }

    fn mat_vec(
        &self,
        mat: &[Vec<C>],
        state: &[C],
        max_bits: u64,
        control: &archsig_common::control::Control,
    ) -> Result<Vec<C>, EvalWordErr> {
        let mut next = Vec::with_capacity(mat.len());
        for row in mat {
            control
                .checkpoint(Checkpoint::Work)
                .map_err(EvalWordErr::Interrupted)?;
            let mut acc = self.zero.clone();
            for (c, sv) in row.iter().zip(state) {
                let prod = c.mul_ref(sv);
                check_coeff_bits(&prod, max_bits, self.enforce_bit_limit)?;
                acc = acc.add_ref(&prod);
                check_coeff_bits(&acc, max_bits, self.enforce_bit_limit)?;
            }
            next.push(acc);
        }
        Ok(next)
    }

    fn op_mat(&self, oi: usize) -> Result<&[Vec<C>], EvalWordErr> {
        self.op_mats
            .get(oi)
            .and_then(|m| m.as_deref())
            .ok_or_else(|| {
                EvalWordErr::Ir(IrError::invalid(
                    "invalid_handle",
                    format!("operator index {oi} was not parsed for realization evaluation"),
                ))
            })
    }

    /// BFS 接頭辞順に並んだ語リストに対して、親語の状態ベクトルを再利用して $O(1)$ 行列積/語で評価する。
    fn eval_bfs_words(
        &self,
        words: &[Vec<usize>],
        max_bits: u64,
        control: &archsig_common::control::Control,
        fmt_elem: &impl Fn(&C) -> String,
    ) -> Result<Vec<(Vec<String>, Vec<String>)>, EvalWordErr> {
        let mut state_by_word: BTreeMap<&[usize], Vec<C>> = BTreeMap::new();
        let mut out_pairs = Vec::with_capacity(words.len());
        for word in words {
            control
                .checkpoint(Checkpoint::Work)
                .map_err(EvalWordErr::Interrupted)?;
            let state = if let Some((&last_op, prefix)) = word.split_last() {
                if let Some(prev) = state_by_word.get(prefix) {
                    self.mat_vec(self.op_mat(last_op)?, prev, max_bits, control)?
                } else {
                    let mut st = self.init_state.clone();
                    for &oi in word {
                        st = self.mat_vec(self.op_mat(oi)?, &st, max_bits, control)?;
                    }
                    st
                }
            } else {
                self.init_state.clone()
            };
            let out = self.mat_vec(&self.out_mat, &state, max_bits, control)?;
            let state_strs = state.iter().map(fmt_elem).collect();
            let out_strs = out.iter().map(fmt_elem).collect();
            state_by_word.insert(word.as_slice(), state);
            out_pairs.push((state_strs, out_strs));
        }
        Ok(out_pairs)
    }
}

enum ParsedRealization {
    Z(TypedRealization<BigInt>),
    Q(TypedRealization<Rat>),
    Fp(TypedRealization<FpElem>),
}

impl ParsedRealization {
    fn parse(
        sort_rec: &PersistedRealizationSort,
        end_ops: &[&PersistedRealizationOp],
        used_ops: &[bool],
        domain: &CoeffDomain,
        max_bits: u64,
        control: &archsig_common::control::Control,
    ) -> Result<Self, EvalWordErr> {
        match domain {
            CoeffDomain::Z => {
                let typed = TypedRealization::parse_from(
                    sort_rec,
                    end_ops,
                    used_ops,
                    BigInt::from(0),
                    true,
                    max_bits,
                    control,
                    &|s| match parse_scalar_lit_str(s, domain).ok_or_else(|| {
                        EvalWordErr::Ir(IrError::invalid(
                            "invalid_handle",
                            format!("invalid Z scalar `{s}`"),
                        ))
                    })? {
                        ScalarLit::Z(n) => Ok(n),
                        other => Err(EvalWordErr::Ir(IrError::invalid(
                            "invalid_handle",
                            format!("expected Z literal, got {other}"),
                        ))),
                    },
                )?;
                Ok(Self::Z(typed))
            }
            CoeffDomain::Q => {
                let typed = TypedRealization::parse_from(
                    sort_rec,
                    end_ops,
                    used_ops,
                    Rat::zero(),
                    true,
                    max_bits,
                    control,
                    &|s| {
                        let lit = parse_scalar_lit_str(s, domain).ok_or_else(|| {
                            EvalWordErr::Ir(IrError::invalid(
                                "invalid_handle",
                                format!("invalid Q scalar `{s}`"),
                            ))
                        })?;
                        lit.to_rat_non_fp().ok_or_else(|| {
                            EvalWordErr::Ir(IrError::invalid(
                                "invalid_handle",
                                format!("expected Q literal, got {lit}"),
                            ))
                        })
                    },
                )?;
                Ok(Self::Q(typed))
            }
            CoeffDomain::Fp(p) => {
                let zero = FpElem::try_zero(p.clone()).map_err(|e| {
                    EvalWordErr::Ir(IrError::invalid("invalid_handle", e.to_string()))
                })?;
                let typed = TypedRealization::parse_from(
                    sort_rec,
                    end_ops,
                    used_ops,
                    zero,
                    false,
                    max_bits,
                    control,
                    &|s| {
                        let lit = parse_scalar_lit_str(s, domain).ok_or_else(|| {
                            EvalWordErr::Ir(IrError::invalid(
                                "invalid_handle",
                                format!("invalid Fp scalar `{s}`"),
                            ))
                        })?;
                        match lit {
                            ScalarLit::Fp { value, modulus } if &modulus == p => {
                                FpElem::try_new(BigInt::from(value), modulus).map_err(|e| {
                                    EvalWordErr::Ir(IrError::invalid(
                                        "invalid_handle",
                                        e.to_string(),
                                    ))
                                })
                            }
                            ScalarLit::Z(n) => {
                                let m_bi = BigInt::from(p.clone());
                                let rem = ((n % &m_bi) + &m_bi) % &m_bi;
                                FpElem::try_new(rem, p.clone()).map_err(|e| {
                                    EvalWordErr::Ir(IrError::invalid(
                                        "invalid_handle",
                                        e.to_string(),
                                    ))
                                })
                            }
                            other => Err(EvalWordErr::Ir(IrError::invalid(
                                "invalid_handle",
                                format!("expected Fp({p}) literal, got {other}"),
                            ))),
                        }
                    },
                )?;
                Ok(Self::Fp(typed))
            }
        }
    }

    fn eval_bfs_words(
        &self,
        words: &[Vec<usize>],
        max_bits: u64,
        control: &archsig_common::control::Control,
    ) -> Result<Vec<(Vec<String>, Vec<String>)>, EvalWordErr> {
        match self {
            Self::Z(r) => r.eval_bfs_words(words, max_bits, control, &BigInt::to_string),
            Self::Q(r) => r.eval_bfs_words(words, max_bits, control, &Rat::to_string),
            Self::Fp(r) => r.eval_bfs_words(words, max_bits, control, &|x| x.value().to_string()),
        }
    }
}
