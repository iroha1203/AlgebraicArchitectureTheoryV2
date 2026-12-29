//! 開領域の全称網羅検査・`.archmap` `complete` 宣言との照合・SHIGURE `OpenDomainSpec` 接続。

use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, UndeterminedOutcomeArgs, actions_for_undetermined,
    build_shigure_provenance, eval_err_to_ir, finalize_compute_outcome,
    finalize_undetermined_outcome, run_shigure_guarded, run_shigure_validated,
    shigure_checks_to_ir,
};
use crate::verify::open_domain_scan::{
    FiberFilterSpec, OpenQuantKind, collect_quantifiers_in_expr,
};
use archsig_common::control::Signal;
use archsig_eval::EvalError;
use archsig_ir::model::IrCompleteDecl;
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    ApplicabilityCheck, BackendKind, EvidenceDoc, Finding, FindingCode, FindingKind, IrError,
    IrInvariant, IrResult, IrSnapshot, IrValue, MissingSlot, NextAction, ProofScopeKind,
    ResourceLimitInfo, ResponseEnvelope, Severity, UndeterminedCode, UnifiedIr, Verdict, WireJson,
    provenance_to_location,
};
use archsig_shigure::ir::partial::{
    AffineRestrictionSpec, FiberCoverageCheckSpec, OpenDomainSpec, OpenOpTable, OpenRelTable,
    PartialEvalLawSpec, PartialFormula, PartialTerm, validate_open_domain_task,
};
use archsig_shigure::ir::provenance::MathClause;
use archsig_shigure::ir::result::Verdict as ShVerdict;
use archsig_shigure::ir::result::occurrence_partial::OpenDomainResultDetail;
use archsig_shigure::ir::term::{CoeffDomain, ScalarLit};
use archsig_shigure::solve_open_domain_task;
use std::collections::{BTreeMap, BTreeSet};

const SCOPE_SORT: &str = "__Scope";
const SCOPE_ELEM: &str = "__observed_domain";
const UNIT_SORT: &str = "__Unit";
const UNIT_ELEM: &str = "__unit";
const WITNESS_REL: &str = "__positive_witness";

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct MissingCompleteSpec {
    pub(crate) invariant: String,
    pub(crate) type_qname: String,
    pub(crate) filter: Option<(String, String)>,
}

#[derive(Clone, Debug)]
pub(crate) struct OpenDomainReport {
    pub(crate) has_any_forall: bool,
    pub(crate) has_type_wide_forall: bool,
    pub(crate) all_covered: bool,
    pub(crate) collection_count: usize,
    pub(crate) owned_count: usize,
    pub(crate) type_wide_count: usize,
    pub(crate) covered_completes: Vec<String>,
    pub(crate) missing_completes: Vec<MissingCompleteSpec>,
    pub(crate) open_domain_result: Option<OpenDomainResultDetail>,
    pub(crate) checks: Vec<ApplicabilityCheck>,
    pub(crate) interrupted: Option<(Signal, String)>,
    pub(crate) undetermined: Option<(UndeterminedCode, Option<ResourceLimitInfo>, String)>,
}

impl OpenDomainReport {
    pub(crate) fn to_certificate_wire_json(&self, refutation_preserved: bool) -> WireJson {
        let missing_docs: Vec<WireJson> = self
            .missing_completes
            .iter()
            .map(|m| {
                let filter_wire = match &m.filter {
                    Some((field, subj)) => WireJson::Str(format!("{field} == {subj}")),
                    None => WireJson::Null,
                };
                WireJson::obj([
                    ("invariant", WireJson::Str(m.invariant.clone())),
                    ("type_qname", WireJson::Str(m.type_qname.clone())),
                    ("filter", filter_wire),
                ])
            })
            .collect();
        let shigure_doc = match &self.open_domain_result {
            Some(od) => WireJson::obj([
                (
                    "is_full_substructure",
                    WireJson::Bool(od.is_full_substructure),
                ),
                (
                    "all_fibers_locally_exhaustive",
                    WireJson::Bool(od.all_fibers_locally_exhaustive),
                ),
                (
                    "uncovered_fibers",
                    WireJson::Arr(
                        od.uncovered_fibers
                            .iter()
                            .cloned()
                            .map(WireJson::Str)
                            .collect(),
                    ),
                ),
                ("sub_law_eval", WireJson::Str(od.sub_law_eval.clone())),
                (
                    "ambient_law_eval",
                    WireJson::Str(od.ambient_law_eval.clone()),
                ),
                ("positive_preserved", WireJson::Bool(od.positive_preserved)),
                (
                    "law_evaluations_match",
                    WireJson::Bool(od.law_evaluations_match),
                ),
                (
                    "reevaluation_matched",
                    WireJson::Bool(od.reevaluation.as_ref().is_some_and(|r| r.matched)),
                ),
            ]),
            None => WireJson::Null,
        };
        WireJson::obj([
            ("has_any_forall", WireJson::Bool(self.has_any_forall)),
            (
                "has_type_wide_forall",
                WireJson::Bool(self.has_type_wide_forall),
            ),
            ("all_covered", WireJson::Bool(self.all_covered)),
            (
                "collection_foralls",
                WireJson::Nat(self.collection_count as u64),
            ),
            ("owned_foralls", WireJson::Nat(self.owned_count as u64)),
            (
                "type_wide_foralls",
                WireJson::Nat(self.type_wide_count as u64),
            ),
            (
                "completes_used",
                WireJson::Arr(
                    self.covered_completes
                        .iter()
                        .cloned()
                        .map(WireJson::Str)
                        .collect(),
                ),
            ),
            ("missing_completes", WireJson::Arr(missing_docs)),
            ("refutation_preserved", WireJson::Bool(refutation_preserved)),
            ("shigure_open_domain", shigure_doc),
        ])
    }

    pub(crate) fn build_next_actions(&self, snap_id: &str) -> Vec<NextAction> {
        let mut seen = BTreeSet::new();
        let mut actions = Vec::new();
        for m in &self.missing_completes {
            let cmd = match &m.filter {
                Some((field, subj)) => format!(
                    "archsig record --snapshot {snap_id} --complete {} --where {field}=={subj} --origin <origin>",
                    m.type_qname
                ),
                None => format!(
                    "archsig record --snapshot {snap_id} --complete {} --origin <origin>",
                    m.type_qname
                ),
            };
            if seen.insert(cmd.clone()) {
                actions.push(NextAction::RunCommand {
                    command: cmd,
                    reason: format!(
                        "invariant `{}` uses type-wide `forall` over `{}` without a complete observation record",
                        m.invariant, m.type_qname
                    ),
                });
            }
        }
        actions
    }
}

/// 対象不変条件群について開領域の全称網羅検査を実行し、必要時は SHIGURE `OpenDomainSpec` を検証・実行する。
pub(crate) fn evaluate_open_domain_coverage(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    invs: &[&IrInvariant],
) -> IrResult<OpenDomainReport> {
    evaluate_open_domain_coverage_with_polarity(ctx, snap_id, invs, true)
}

/// 極性指定付き開領域網羅検査（`initial_positive = true` で成立保証、`false` で反証保存の網羅要求を検査）。
pub(crate) fn evaluate_open_domain_coverage_with_polarity(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    invs: &[&IrInvariant],
    initial_positive: bool,
) -> IrResult<OpenDomainReport> {
    let snap = ctx.ir.object_model.snapshots.get(snap_id).ok_or_else(|| {
        IrError::usage(
            "unknown_snapshot",
            format!("unknown snapshot `{snap_id}` in open-domain coverage evaluation"),
        )
    })?;

    let mut collection_count = 0usize;
    let mut owned_count = 0usize;
    let mut type_wide_specs: Vec<(String, String, Option<FiberFilterSpec>)> = Vec::new();
    let mut has_pos_quantifier = false;

    for inv in invs {
        let mut collected = Vec::new();
        // `invariant when W { B }` は `W => B` なので `when_expr` の極性は `!initial_positive`。
        if let Some(when_e) = &inv.when_expr {
            collect_quantifiers_in_expr(
                ctx.ir,
                snap,
                inv,
                when_e,
                !initial_positive,
                &mut collected,
            );
        }
        collect_quantifiers_in_expr(
            ctx.ir,
            snap,
            inv,
            &inv.body,
            initial_positive,
            &mut collected,
        );

        for q in collected {
            match q {
                OpenQuantKind::OwnedCollection { .. } => owned_count += 1,
                OpenQuantKind::Collection { .. } => collection_count += 1,
                OpenQuantKind::TypeWide { type_qname, filter } => {
                    type_wide_specs.push((inv.qname.clone(), type_qname, filter));
                }
            }
        }

        if !initial_positive {
            let mut pos_collected = Vec::new();
            if let Some(when_e) = &inv.when_expr {
                collect_quantifiers_in_expr(ctx.ir, snap, inv, when_e, false, &mut pos_collected);
            }
            collect_quantifiers_in_expr(ctx.ir, snap, inv, &inv.body, true, &mut pos_collected);
            if !pos_collected.is_empty() {
                has_pos_quantifier = true;
            }
        }
    }

    let type_wide_count = type_wide_specs.len();
    let has_type_wide_forall = type_wide_count > 0;
    let has_active_forall = has_type_wide_forall || owned_count > 0 || collection_count > 0;
    let has_any_forall = has_active_forall || has_pos_quantifier;

    if !has_active_forall {
        return Ok(OpenDomainReport {
            has_any_forall,
            has_type_wide_forall: false,
            all_covered: true,
            collection_count: 0,
            owned_count: 0,
            type_wide_count: 0,
            covered_completes: Vec::new(),
            missing_completes: Vec::new(),
            open_domain_result: None,
            checks: Vec::new(),
            interrupted: None,
            undetermined: None,
        });
    }

    let (covered_set, missing_completes) =
        collect_missing_completes_for_specs(snap, &type_wide_specs);

    let od_spec =
        build_open_domain_spec_from_quantifiers(snap, &type_wide_specs, &missing_completes);
    let exec = execute_shigure_open_domain(ctx, invs, od_spec, "open_domain_coverage")?;
    let OpenDomainShigureExec {
        detail: open_domain_result,
        checks,
        interrupted,
        undetermined,
    } = exec;
    let shigure_covered = interrupted.is_none()
        && undetermined.is_none()
        && open_domain_result.as_ref().is_some_and(|od| {
            od.is_full_substructure
                && od.all_fibers_locally_exhaustive
                && od.law_evaluations_match
                && od.reevaluation.as_ref().is_none_or(|r| r.matched)
        });
    let all_covered = missing_completes.is_empty() && shigure_covered;

    Ok(OpenDomainReport {
        has_any_forall,
        has_type_wide_forall,
        all_covered,
        collection_count,
        owned_count,
        type_wide_count,
        covered_completes: covered_set.into_iter().collect(),
        missing_completes,
        open_domain_result,
        checks,
        interrupted,
        undetermined,
    })
}

/// 反証された不変条件ごとに開領域での反証保存性を判定したフィルタ結果。
pub(crate) enum OpenDomainRefutationFilter {
    Interrupted(Signal, String),
    Preserved {
        findings: Vec<Finding>,
        report: OpenDomainReport,
    },
    AllUnpreserved {
        report: OpenDomainReport,
    },
}

/// 実際に反証された不変条件ごとに `initial_positive = false` で開領域反証保存性を検査し、
/// 開領域拡張でも反証が保存される違反だけを抽出する。
/// 保存される違反が 1 件でも残れば `Preserved`、すべて非保存の場合のみ `AllUnpreserved` を返す。
pub(crate) fn filter_open_domain_preserved_refutations(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    findings_with_inv: Vec<(String, Finding)>,
) -> IrResult<OpenDomainRefutationFilter> {
    let mut seen_qnames: BTreeSet<String> = BTreeSet::new();
    let mut unique_qnames: Vec<String> = Vec::new();
    for (qname, _) in &findings_with_inv {
        if seen_qnames.insert(qname.clone()) {
            unique_qnames.push(qname.clone());
        }
    }

    let mut preserved_qnames: BTreeSet<String> = BTreeSet::new();
    let mut preserved_invs: Vec<&IrInvariant> = Vec::new();
    let mut unpreserved_invs: Vec<&IrInvariant> = Vec::new();

    for qname in &unique_qnames {
        let Some(inv) = ctx.ir.constraint_system.invariants.get(qname) else {
            preserved_qnames.insert(qname.clone());
            continue;
        };
        let rep = evaluate_open_domain_coverage_with_polarity(ctx, snap_id, &[inv], false)?;
        if let Some((sig, detail)) = rep.interrupted {
            return Ok(OpenDomainRefutationFilter::Interrupted(sig, detail));
        }
        if rep.undetermined.is_none() && (!rep.has_type_wide_forall || rep.all_covered) {
            preserved_qnames.insert(qname.clone());
            preserved_invs.push(inv);
        } else {
            unpreserved_invs.push(inv);
        }
    }

    let preserved_findings: Vec<Finding> = findings_with_inv
        .into_iter()
        .filter(|(qname, _)| preserved_qnames.contains(qname))
        .map(|(_, f)| f)
        .collect();

    if !preserved_findings.is_empty() {
        let report =
            evaluate_open_domain_coverage_with_polarity(ctx, snap_id, &preserved_invs, false)?;
        if let Some((sig, detail)) = report.interrupted {
            return Ok(OpenDomainRefutationFilter::Interrupted(sig, detail));
        }
        return Ok(OpenDomainRefutationFilter::Preserved {
            findings: preserved_findings,
            report,
        });
    }

    let report =
        evaluate_open_domain_coverage_with_polarity(ctx, snap_id, &unpreserved_invs, false)?;
    if let Some((sig, detail)) = report.interrupted {
        return Ok(OpenDomainRefutationFilter::Interrupted(sig, detail));
    }
    Ok(OpenDomainRefutationFilter::AllUnpreserved { report })
}

impl OpenDomainReport {
    /// 2 つの開領域検査結果（例: 負極性反証検査と正極性成立検査）を未網羅情報を落とさず統合する。
    pub(crate) fn merge_uncovered(mut self, other: Self) -> Self {
        self.has_any_forall |= other.has_any_forall;
        self.has_type_wide_forall |= other.has_type_wide_forall;
        self.all_covered &= other.all_covered;
        self.collection_count += other.collection_count;
        self.owned_count += other.owned_count;
        self.type_wide_count += other.type_wide_count;
        for c in other.covered_completes {
            if !self.covered_completes.contains(&c) {
                self.covered_completes.push(c);
            }
        }
        for m in other.missing_completes {
            let dup = self.missing_completes.iter().any(|x| {
                x.invariant == m.invariant && x.type_qname == m.type_qname && x.filter == m.filter
            });
            if !dup {
                self.missing_completes.push(m);
            }
        }
        self.checks.extend(other.checks);
        if self.open_domain_result.is_none() {
            self.open_domain_result = other.open_domain_result;
        }
        if self.undetermined.is_none() {
            self.undetermined = other.undetermined;
        }
        self
    }

    /// 開領域未網羅の `Finding` を構築する。
    pub(crate) fn build_uncovered_finding(
        &self,
        ctx: &CompileCtx<'_>,
        snap_id: &str,
        missing_slots: &[MissingSlot],
    ) -> Finding {
        let missing_labels: Vec<String> = self
            .missing_completes
            .iter()
            .map(|m| match &m.filter {
                Some((field, subj)) => format!("complete:{}[{field}=={subj}]", m.type_qname),
                None => format!("complete:{}", m.type_qname),
            })
            .collect();
        let detail = if missing_labels.is_empty() {
            format!(
                "type-wide universal quantifier on snapshot `{snap_id}` failed open-domain coverage"
            )
        } else {
            format!(
                "type-wide universal quantifier on snapshot `{snap_id}` lacks complete observation coverage: {}",
                missing_labels.join(", ")
            )
        };
        let first_inv = self
            .missing_completes
            .first()
            .map(|m| m.invariant.clone())
            .unwrap_or_default();
        let mut locs: Vec<_> = ctx
            .ir
            .object_model
            .snapshots
            .get(snap_id)
            .and_then(|s| provenance_to_location(&s.provenance))
            .into_iter()
            .collect();
        for m in missing_slots {
            locs.extend(m.suggested_locations.clone());
        }
        Finding {
            id: "f_open_domain_uncovered".to_owned(),
            kind: FindingKind::UndeterminedReason,
            severity: Severity::Blocking,
            code: FindingCode::Undetermined(UndeterminedCode::UnobservedDependency),
            title: detail.clone(),
            detail: archsig_ir::finding_detail::unobserved_dependency_detail(
                detail,
                missing_labels,
                &[("invariant", WireJson::Str(first_inv))],
            ),
            locations: locs,
        }
    }
}

/// 開領域未網羅が判明したときに `Undetermined` (`UnobservedDependency`) 応答を確定する共通ヘルパ。
pub(crate) struct OpenDomainUndetArgs<'a> {
    pub(crate) snap_id: &'a str,
    pub(crate) canonical_args: &'a str,
    pub(crate) cache_key: Option<&'a CommandCacheKey>,
    pub(crate) open_report: OpenDomainReport,
    pub(crate) certificates: BTreeMap<String, WireJson>,
    pub(crate) extra_checks: Vec<ApplicabilityCheck>,
    pub(crate) backends_used: Vec<BackendKind>,
    pub(crate) missing_slots: Vec<MissingSlot>,
    pub(crate) extra_findings: Vec<Finding>,
    pub(crate) extra_next_actions: Vec<NextAction>,
    pub(crate) include_optional: bool,
}

/// 他の未決 finding・推奨行動を併記しつつ開領域未網羅の `Undetermined` 応答を確定する共通ヘルパ。
pub(crate) fn finalize_open_domain_undetermined_with_extra(
    ctx: &CompileCtx<'_>,
    args: OpenDomainUndetArgs<'_>,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let OpenDomainUndetArgs {
        snap_id,
        canonical_args,
        cache_key,
        open_report,
        mut certificates,
        mut extra_checks,
        backends_used,
        missing_slots,
        extra_findings,
        extra_next_actions,
        include_optional,
    } = args;
    let open_inputs_doc = || -> WireJson {
        if include_optional {
            WireJson::obj([
                ("snapshot", WireJson::Str(snap_id.to_owned())),
                ("include_optional", WireJson::Bool(true)),
            ])
        } else {
            WireJson::obj([("snapshot", WireJson::Str(snap_id.to_owned()))])
        }
    };
    if let Some((code, limit_info, detail)) = open_report.undetermined {
        let next_actions = actions_for_undetermined(code, limit_info.as_ref(), &detail);
        let opt_warnings: Vec<Finding> = extra_findings
            .into_iter()
            .filter(|f| f.severity == Severity::Warning)
            .collect();
        if opt_warnings.is_empty() {
            return finalize_undetermined_outcome(
                ctx,
                None,
                UndeterminedOutcomeArgs {
                    command: "verify",
                    canonical_args,
                    code,
                    limit_info,
                    detail,
                    backends_used,
                    scope_kind: ProofScopeKind::PartialEvaluation,
                    vacuously_true_empty_fiber: false,
                    missing_slots,
                    next_actions,
                    inputs_doc: open_inputs_doc(),
                },
            );
        }
        let primary_detail = if let Some(info) = &limit_info {
            archsig_ir::finding_detail::undetermined_detail_with_extras(
                code,
                &detail,
                &[
                    ("limit_name", WireJson::Str(info.limit_name.clone())),
                    ("limit", WireJson::Nat(info.limit)),
                    ("observed", WireJson::Nat(info.observed)),
                ],
            )
        } else {
            archsig_ir::finding_detail::undetermined_detail_with_extras(code, &detail, &[])
        };
        let mut findings = vec![Finding {
            id: "f_open_domain_undet".to_owned(),
            kind: FindingKind::UndeterminedReason,
            severity: Severity::Blocking,
            code: FindingCode::Undetermined(code),
            title: detail.clone(),
            detail: primary_detail,
            locations: Vec::new(),
        }];
        findings.extend(opt_warnings);
        return finalize_compute_outcome(
            ctx,
            None,
            ComputeOutcomeArgs {
                command: "verify",
                canonical_args,
                verdict: Verdict::Undetermined,
                interrupt_kind: None,
                summary: detail,
                findings,
                candidates: Vec::new(),
                missing_slots,
                next_actions,
                scope_kind: ProofScopeKind::PartialEvaluation,
                backends_used,
                applicability_satisfied: false,
                bounded: false,
                vacuously_true_empty_fiber: false,
                reevaluation_verified: false,
                caveat: "open-domain coverage evaluation hit undetermined boundary".to_owned(),
                applicability_checks: extra_checks,
                certificates,
                reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(false))]),
                inputs_doc: open_inputs_doc(),
            },
        );
    }
    certificates.insert(
        "open_domain".to_owned(),
        open_report.to_certificate_wire_json(false),
    );
    let primary = open_report.build_uncovered_finding(ctx, snap_id, &missing_slots);
    let summary = primary.title.clone();
    let mut findings = vec![primary];
    // 非ブロッキングの optional warning が `applicability_satisfied` を誤反転させないよう Blocking のみ判定する（R3 Minor-3）。
    let has_extra_undet = extra_findings
        .iter()
        .any(|f| f.severity == Severity::Blocking);
    findings.extend(extra_findings);
    let mut next_actions = open_report.build_next_actions(snap_id);
    next_actions.extend(extra_next_actions);
    let applicability_ok = !has_extra_undet
        && extra_checks.iter().all(|c| c.passed)
        && open_report.checks.iter().all(|c| c.passed);
    extra_checks.extend(open_report.checks);
    finalize_compute_outcome(
        ctx,
        cache_key,
        ComputeOutcomeArgs {
            command: "verify",
            canonical_args,
            verdict: Verdict::Undetermined,
            interrupt_kind: None,
            summary,
            findings,
            candidates: Vec::new(),
            missing_slots,
            next_actions,
            scope_kind: ProofScopeKind::PartialEvaluation,
            backends_used,
            applicability_satisfied: applicability_ok,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: false,
            caveat: "open-domain universal quantifier lacks matching `complete` observation"
                .to_owned(),
            applicability_checks: extra_checks,
            certificates,
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(false))]),
            inputs_doc: open_inputs_doc(),
        },
    )
}

fn collect_missing_completes_for_specs(
    snap: &IrSnapshot,
    type_wide_specs: &[(String, String, Option<FiberFilterSpec>)],
) -> (BTreeSet<String>, Vec<MissingCompleteSpec>) {
    let mut covered_set = BTreeSet::new();
    let mut missing_completes = Vec::new();
    let mut missing_seen = BTreeSet::new();
    let mut push_missing = |inv_qname: &str, type_qname: &str, filter: Option<(String, String)>| {
        let key = (inv_qname.to_owned(), type_qname.to_owned(), filter);
        if missing_seen.insert(key.clone()) {
            missing_completes.push(MissingCompleteSpec {
                invariant: key.0,
                type_qname: key.1,
                filter: key.2,
            });
        }
    };

    for (inv_qname, type_qname, filter) in type_wide_specs {
        if let Some(decl) = find_unfiltered_complete(&snap.completes, type_qname) {
            covered_set.insert(format_complete_decl(decl));
            continue;
        }
        match filter {
            Some(ff) if !ff.unresolved_target => {
                if ff.required_targets.is_empty() {
                    if let Some(target_ty) = &ff.target_type_qname {
                        if let Some(decl) = find_unfiltered_complete(&snap.completes, target_ty) {
                            covered_set.insert(format_complete_decl(decl));
                        } else {
                            push_missing(inv_qname, target_ty, None);
                        }
                    } else {
                        push_missing(inv_qname, type_qname, None);
                    }
                } else {
                    for target_subj in &ff.required_targets {
                        if let Some(decl) = find_filtered_complete(
                            &snap.completes,
                            type_qname,
                            &ff.field,
                            target_subj,
                        ) {
                            covered_set.insert(format_complete_decl(decl));
                        } else {
                            push_missing(
                                inv_qname,
                                type_qname,
                                Some((ff.field.clone(), target_subj.clone())),
                            );
                        }
                    }
                }
            }
            _ => push_missing(inv_qname, type_qname, None),
        }
    }

    (covered_set, missing_completes)
}

/// 単一不変条件から `partial_lower` 用の `OpenDomainSpec` を構築する。
pub(crate) fn build_partial_open_domain_spec(
    ir: &UnifiedIr,
    snap_id: &str,
    inv: &IrInvariant,
    affine_restriction: Option<AffineRestrictionSpec>,
) -> Option<OpenDomainSpec> {
    let snap = ir.object_model.snapshots.get(snap_id)?;
    let mut collected = Vec::new();
    if let Some(when_e) = &inv.when_expr {
        collect_quantifiers_in_expr(ir, snap, inv, when_e, false, &mut collected);
    }
    collect_quantifiers_in_expr(ir, snap, inv, &inv.body, true, &mut collected);

    let mut type_wide_specs = Vec::new();
    for q in collected {
        if let OpenQuantKind::TypeWide { type_qname, filter } = q {
            type_wide_specs.push((inv.qname.clone(), type_qname, filter));
        }
    }
    if type_wide_specs.is_empty() && affine_restriction.is_none() {
        return None;
    }

    let (_, missing) = collect_missing_completes_for_specs(snap, &type_wide_specs);
    let mut od = build_open_domain_spec_from_quantifiers(snap, &type_wide_specs, &missing);
    od.affine_restriction = affine_restriction;
    Some(od)
}

struct OpenDomainShigureExec {
    detail: Option<OpenDomainResultDetail>,
    checks: Vec<ApplicabilityCheck>,
    interrupted: Option<(Signal, String)>,
    undetermined: Option<(UndeterminedCode, Option<ResourceLimitInfo>, String)>,
}

fn execute_shigure_open_domain(
    ctx: &CompileCtx<'_>,
    invs: &[&IrInvariant],
    od: OpenDomainSpec,
    task_suffix: &str,
) -> IrResult<OpenDomainShigureExec> {
    let name = invs.first().map_or_else(
        || task_suffix.to_owned(),
        |i| format!("{}#{task_suffix}", i.qname),
    );
    let prov = build_shigure_provenance(ctx.ir, vec![MathClause::AatCh18Thm18Dot16]);
    let outcome =
        match run_shigure_validated(ctx.ir, ctx.control, "open_domain_validation_failed", || {
            validate_open_domain_task(name, od, prov)
        })
        .and_then(|checked| {
            run_shigure_guarded(ctx.ir, ctx.control, || solve_open_domain_task(&checked))
        }) {
            Ok(o) => o,
            Err(EvalError::Interrupted { signal, detail }) => {
                return Ok(OpenDomainShigureExec {
                    detail: None,
                    checks: Vec::new(),
                    interrupted: Some((signal, detail)),
                    undetermined: None,
                });
            }
            Err(EvalError::Undetermined {
                code,
                limit_info,
                detail,
                ..
            }) => {
                return Ok(OpenDomainShigureExec {
                    detail: None,
                    checks: Vec::new(),
                    interrupted: None,
                    undetermined: Some((code, limit_info, detail)),
                });
            }
            Err(e) => return Err(eval_err_to_ir(e)),
        };

    let checks = shigure_checks_to_ir(&outcome.applicability);
    match &outcome.verdict {
        ShVerdict::Undetermined(reason) => {
            let (code, detail, _) = crate::shigure_bridge::map_silence_reason(reason);
            let limit_info = crate::shigure_bridge::silence_reason_limit_info(reason);
            Ok(OpenDomainShigureExec {
                detail: None,
                checks,
                interrupted: None,
                undetermined: Some((code, limit_info, detail)),
            })
        }
        ShVerdict::Established | ShVerdict::Refuted => match outcome.partial() {
            Some(detail) => Ok(OpenDomainShigureExec {
                detail: detail.open_domain.clone(),
                checks,
                interrupted: None,
                undetermined: None,
            }),
            None => Err(IrError::internal(
                "open_domain_unexpected_detail",
                format!(
                    "unexpected shigure detail kind for open-domain task: {:?}",
                    outcome.detail
                ),
            )),
        },
    }
}

fn build_open_domain_spec_from_quantifiers(
    snap: &IrSnapshot,
    type_wide_specs: &[(String, String, Option<FiberFilterSpec>)],
    missing_completes: &[MissingCompleteSpec],
) -> OpenDomainSpec {
    let mut sub_carriers: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut amb_carriers: BTreeMap<String, Vec<String>> = BTreeMap::new();
    sub_carriers.insert(UNIT_SORT.to_owned(), vec![UNIT_ELEM.to_owned()]);
    amb_carriers.insert(UNIT_SORT.to_owned(), vec![UNIT_ELEM.to_owned()]);
    sub_carriers.insert(SCOPE_SORT.to_owned(), vec![SCOPE_ELEM.to_owned()]);
    amb_carriers.insert(SCOPE_SORT.to_owned(), vec![SCOPE_ELEM.to_owned()]);

    let uncovered_types: BTreeSet<&str> = missing_completes
        .iter()
        .map(|m| m.type_qname.as_str())
        .collect();

    let mut seen_sorts = BTreeSet::new();
    for (_, type_qname, filter) in type_wide_specs {
        seen_sorts.insert(type_qname.clone());
        if let Some(ff) = filter
            && let Some(tsort) = &ff.target_type_qname
        {
            seen_sorts.insert(tsort.clone());
        }
    }

    for (idx, sort_qname) in seen_sorts.into_iter().enumerate() {
        let obs = snap
            .subjects_by_type
            .get(&sort_qname)
            .cloned()
            .unwrap_or_default();
        let mut amb = obs.clone();
        if uncovered_types.contains(sort_qname.as_str()) {
            amb.push(format!("__unobserved_external_{idx}"));
        }
        sub_carriers.insert(sort_qname.clone(), obs);
        amb_carriers.insert(sort_qname, amb);
    }

    let mut sub_ops = Vec::new();
    let mut amb_ops = Vec::new();
    let mut fiber_checks = Vec::new();
    let mut added_op_names = BTreeSet::new();

    for (idx, (_inv_qname, type_qname, filter)) in type_wide_specs.iter().enumerate() {
        let mut handled_fiber = false;
        if let Some(ff) = filter
            && !ff.unresolved_target
            && let Some(target_sort) = &ff.target_type_qname
        {
            let known_targets: Vec<String> = ff
                .required_targets
                .iter()
                .filter(|t| {
                    sub_carriers
                        .get(target_sort)
                        .is_some_and(|vec| vec.contains(t))
                })
                .cloned()
                .collect();
            if !known_targets.is_empty() {
                let op_name = format!("fiber_{}_{}_{}", sanitize_ident(type_qname), ff.field, idx);
                if added_op_names.insert(op_name.clone()) {
                    let mut sub_entries = BTreeMap::new();
                    for sid in &sub_carriers[type_qname] {
                        let mapped = snap
                            .subjects
                            .get(sid)
                            .and_then(|s| s.fields.get(&ff.field))
                            .and_then(|fs| match fs {
                                archsig_ir::FieldState::Known {
                                    value:
                                        IrValue::SubjectRef { subject, .. }
                                        | IrValue::SelfSubjectRef(subject),
                                    ..
                                } if sub_carriers
                                    .get(target_sort)
                                    .is_some_and(|v| v.contains(subject)) =>
                                {
                                    Some(subject.clone())
                                }
                                _ => None,
                            });
                        sub_entries.insert(vec![sid.clone()], mapped);
                    }
                    let mut amb_entries = sub_entries.clone();
                    let missing_for_this_type = missing_completes.iter().any(|m| {
                        m.type_qname == *type_qname
                            && m.filter
                                .as_ref()
                                .is_some_and(|(f, t)| f == &ff.field && known_targets.contains(t))
                    });
                    let missing_target = missing_completes
                        .iter()
                        .find(|m| {
                            m.type_qname == *type_qname
                                && m.filter.as_ref().is_some_and(|(f, _)| f == &ff.field)
                        })
                        .and_then(|m| m.filter.as_ref().map(|(_, t)| t.clone()))
                        .unwrap_or_else(|| known_targets[0].clone());
                    for elem in &amb_carriers[type_qname] {
                        if !sub_carriers[type_qname].contains(elem) {
                            let val = if missing_for_this_type {
                                Some(missing_target.clone())
                            } else {
                                None
                            };
                            amb_entries.insert(vec![elem.clone()], val);
                        }
                    }

                    sub_ops.push(OpenOpTable {
                        name: op_name.clone(),
                        arg_sorts: vec![type_qname.clone()],
                        out_sort: target_sort.clone(),
                        entries: sub_entries,
                    });
                    amb_ops.push(OpenOpTable {
                        name: op_name.clone(),
                        arg_sorts: vec![type_qname.clone()],
                        out_sort: target_sort.clone(),
                        entries: amb_entries,
                    });
                    fiber_checks.push(FiberCoverageCheckSpec {
                        op_name,
                        arg_sort: type_qname.clone(),
                        target_sort: target_sort.clone(),
                        known_targets,
                    });
                    handled_fiber = true;
                }
            }
        }

        if !handled_fiber {
            // 0-subject filter target のときは検査対象側（target_type_qname）キャリアを scope として検査する。
            let scope_sort = match filter {
                Some(ff) if !ff.unresolved_target && ff.required_targets.is_empty() => ff
                    .target_type_qname
                    .as_deref()
                    .unwrap_or(type_qname.as_str()),
                _ => type_qname.as_str(),
            };
            let op_name = format!("scope_{}_{}", sanitize_ident(scope_sort), idx);
            if added_op_names.insert(op_name.clone()) {
                let mut sub_entries = BTreeMap::new();
                for sid in &sub_carriers[scope_sort] {
                    sub_entries.insert(vec![sid.clone()], Some(SCOPE_ELEM.to_owned()));
                }
                let mut amb_entries = sub_entries.clone();
                let is_uncovered = missing_completes.iter().any(|m| m.type_qname == scope_sort);
                for elem in &amb_carriers[scope_sort] {
                    if !sub_carriers[scope_sort].contains(elem) {
                        amb_entries.insert(
                            vec![elem.clone()],
                            if is_uncovered {
                                Some(SCOPE_ELEM.to_owned())
                            } else {
                                None
                            },
                        );
                    }
                }
                sub_ops.push(OpenOpTable {
                    name: op_name.clone(),
                    arg_sorts: vec![scope_sort.to_owned()],
                    out_sort: SCOPE_SORT.to_owned(),
                    entries: sub_entries,
                });
                amb_ops.push(OpenOpTable {
                    name: op_name.clone(),
                    arg_sorts: vec![scope_sort.to_owned()],
                    out_sort: SCOPE_SORT.to_owned(),
                    entries: amb_entries,
                });
                fiber_checks.push(FiberCoverageCheckSpec {
                    op_name,
                    arg_sort: scope_sort.to_owned(),
                    target_sort: SCOPE_SORT.to_owned(),
                    known_targets: vec![SCOPE_ELEM.to_owned()],
                });
            }
        }
    }

    let witness_rel = OpenRelTable {
        name: WITNESS_REL.to_owned(),
        arg_sorts: vec![UNIT_SORT.to_owned()],
        entries: BTreeSet::from([vec![UNIT_ELEM.to_owned()]]),
    };

    let positive_or_law = PartialEvalLawSpec {
        name: "open_domain_positive_witness".to_owned(),
        antecedent: None,
        conclusion: PartialFormula::Exists {
            var: "u".to_owned(),
            sort: UNIT_SORT.to_owned(),
            restricted_domain: None,
            body: Box::new(PartialFormula::Rel {
                rel_name: WITNESS_REL.to_owned(),
                args: vec![PartialTerm::Var("u".to_owned())],
            }),
        },
        is_required_law: false,
    };

    OpenDomainSpec {
        substructure_carriers: sub_carriers,
        ambient_carriers: amb_carriers,
        substructure_ops: sub_ops,
        ambient_ops: amb_ops,
        substructure_rels: vec![witness_rel.clone()],
        ambient_rels: vec![witness_rel],
        fiber_checks,
        positive_or_law,
        affine_restriction: None,
    }
}

fn find_unfiltered_complete<'a>(
    completes: &'a [IrCompleteDecl],
    type_qname: &str,
) -> Option<&'a IrCompleteDecl> {
    completes
        .iter()
        .find(|c| c.type_qname == type_qname && c.filter.is_none())
}

fn find_filtered_complete<'a>(
    completes: &'a [IrCompleteDecl],
    type_qname: &str,
    field: &str,
    subject: &str,
) -> Option<&'a IrCompleteDecl> {
    completes.iter().find(|c| {
        c.type_qname == type_qname
            && c.filter
                .as_ref()
                .is_some_and(|(f, s)| f == field && s == subject)
    })
}

fn format_complete_decl(c: &IrCompleteDecl) -> String {
    match &c.filter {
        Some((f, s)) => format!("complete {} where {f} == {s}", c.type_qname),
        None => format!("complete {}", c.type_qname),
    }
}

fn sanitize_ident(s: &str) -> String {
    s.chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect()
}

/// アフィン部分提示から `AffineRestrictionSpec`（定理 18.18）を構築する。
pub(crate) fn build_affine_restriction_spec(
    domain: CoeffDomain,
    num_vars: usize,
    eval_equations: &[(String, Vec<ScalarLit>, ScalarLit)],
    record_rows: &[(String, Vec<ScalarLit>, ScalarLit)],
) -> Option<AffineRestrictionSpec> {
    if num_vars == 0 || eval_equations.is_empty() || record_rows.is_empty() {
        return None;
    }
    Some(AffineRestrictionSpec {
        coeff_domain: domain,
        m_matrix: eval_equations.iter().map(|(_, r, _)| r.clone()).collect(),
        b_rhs: eval_equations.iter().map(|(_, _, b)| b.clone()).collect(),
        r_matrix: record_rows.iter().map(|(_, r, _)| r.clone()).collect(),
        num_vars,
    })
}
