//! 開領域の全称網羅検査・`.archmap` `complete` 宣言との照合・SHIGURE `OpenDomainSpec` 接続。

use crate::shigure_bridge::{
    CompileCtx, build_shigure_provenance, eval_err_to_ir, map_silence_reason, run_shigure_guarded,
    shigure_checks_to_ir,
};
use crate::verify::open_domain_scan::{
    FiberFilterSpec, OpenQuantKind, collect_quantifiers_in_expr,
};
use archsig_ir::model::IrCompleteDecl;
use archsig_ir::{
    ApplicabilityCheck, IrError, IrInvariant, IrResult, IrSnapshot, IrValue, NextAction,
    UnifiedIr, WireJson,
};
use archsig_shigure::ir::partial::{
    AffineRestrictionSpec, FiberCoverageCheckSpec, OpenDomainSpec, OpenOpTable, OpenRelTable,
    PartialEvalLawSpec, PartialFormula, PartialRepresentation, PartialTaskSpec, PartialTerm,
    validate_partial_task,
};
use archsig_shigure::ir::provenance::MathClause;
use archsig_shigure::ir::result::occurrence_partial::OpenDomainResultDetail;
use archsig_shigure::ir::result::Verdict as ShVerdict;
use archsig_shigure::ir::term::{CoeffDomain, ScalarLit};
use archsig_shigure::solve_partial_task;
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
            ("collection_foralls", WireJson::Nat(self.collection_count as u64)),
            ("owned_foralls", WireJson::Nat(self.owned_count as u64)),
            ("type_wide_foralls", WireJson::Nat(self.type_wide_count as u64)),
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
                    "archsig record --snapshot {snap_id} --complete {} --where {field}=={subj} --by <origin>",
                    m.type_qname
                ),
                None => format!(
                    "archsig record --snapshot {snap_id} --complete {} --by <origin>",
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
    let snap = ctx.ir.object_model.snapshots.get(snap_id).ok_or_else(|| {
        IrError::usage(
            "unknown_snapshot",
            format!("unknown snapshot `{snap_id}` in open-domain coverage evaluation"),
        )
    })?;

    let mut collection_count = 0usize;
    let mut owned_count = 0usize;
    let mut type_wide_specs: Vec<(String, String, Option<FiberFilterSpec>)> = Vec::new();

    for inv in invs {
        let mut collected = Vec::new();
        let mut visited_views = BTreeSet::new();
        if let Some(when_e) = &inv.when_expr {
            collect_quantifiers_in_expr(
                ctx.ir,
                snap,
                inv,
                when_e,
                true,
                &mut visited_views,
                &mut collected,
            );
        }
        collect_quantifiers_in_expr(
            ctx.ir,
            snap,
            inv,
            &inv.body,
            true,
            &mut visited_views,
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
    }

    let type_wide_count = type_wide_specs.len();
    let has_type_wide_forall = type_wide_count > 0;
    let has_any_forall = has_type_wide_forall || owned_count > 0 || collection_count > 0;

    if !has_any_forall {
        return Ok(OpenDomainReport {
            has_any_forall: false,
            has_type_wide_forall: false,
            all_covered: true,
            collection_count: 0,
            owned_count: 0,
            type_wide_count: 0,
            covered_completes: Vec::new(),
            missing_completes: Vec::new(),
            open_domain_result: None,
            checks: Vec::new(),
        });
    }

    let mut covered_set = BTreeSet::new();
    let mut missing_completes = Vec::new();
    let mut missing_seen = BTreeSet::new();

    for (inv_qname, type_qname, filter) in &type_wide_specs {
        if let Some(decl) = find_unfiltered_complete(&snap.completes, type_qname) {
            covered_set.insert(format_complete_decl(decl));
            continue;
        }
        match filter {
            Some(ff) if !ff.unresolved_target => {
                for target_subj in &ff.required_targets {
                    if let Some(decl) =
                        find_filtered_complete(&snap.completes, type_qname, &ff.field, target_subj)
                    {
                        covered_set.insert(format_complete_decl(decl));
                    } else {
                        let key = (
                            inv_qname.clone(),
                            type_qname.clone(),
                            Some((ff.field.clone(), target_subj.clone())),
                        );
                        if missing_seen.insert(key.clone()) {
                            missing_completes.push(MissingCompleteSpec {
                                invariant: key.0,
                                type_qname: key.1,
                                filter: key.2,
                            });
                        }
                    }
                }
            }
            _ => {
                let key = (inv_qname.clone(), type_qname.clone(), None);
                if missing_seen.insert(key.clone()) {
                    missing_completes.push(MissingCompleteSpec {
                        invariant: key.0,
                        type_qname: key.1,
                        filter: None,
                    });
                }
            }
        }
    }

    let all_covered = missing_completes.is_empty();
    let od_spec = build_open_domain_spec_from_quantifiers(snap, &type_wide_specs, &missing_completes);
    let (open_domain_result, checks) =
        execute_shigure_open_domain(ctx, invs, od_spec, "open_domain_coverage")?;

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
    })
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
    let mut visited_views = BTreeSet::new();
    if let Some(when_e) = &inv.when_expr {
        collect_quantifiers_in_expr(ir, snap, inv, when_e, true, &mut visited_views, &mut collected);
    }
    collect_quantifiers_in_expr(ir, snap, inv, &inv.body, true, &mut visited_views, &mut collected);

    let mut type_wide_specs = Vec::new();
    for q in collected {
        if let OpenQuantKind::TypeWide { type_qname, filter } = q {
            type_wide_specs.push((inv.qname.clone(), type_qname, filter));
        }
    }
    if type_wide_specs.is_empty() && affine_restriction.is_none() {
        return None;
    }

    let mut missing = Vec::new();
    for (inv_qname, type_qname, filter) in &type_wide_specs {
        if find_unfiltered_complete(&snap.completes, type_qname).is_some() {
            continue;
        }
        match filter {
            Some(ff) if !ff.unresolved_target => {
                for target_subj in &ff.required_targets {
                    if find_filtered_complete(&snap.completes, type_qname, &ff.field, target_subj)
                        .is_none()
                    {
                        missing.push(MissingCompleteSpec {
                            invariant: inv_qname.clone(),
                            type_qname: type_qname.clone(),
                            filter: Some((ff.field.clone(), target_subj.clone())),
                        });
                    }
                }
            }
            _ => missing.push(MissingCompleteSpec {
                invariant: inv_qname.clone(),
                type_qname: type_qname.clone(),
                filter: None,
            }),
        }
    }

    let mut od = build_open_domain_spec_from_quantifiers(snap, &type_wide_specs, &missing);
    od.affine_restriction = affine_restriction;
    Some(od)
}

fn execute_shigure_open_domain(
    ctx: &CompileCtx<'_>,
    invs: &[&IrInvariant],
    od: OpenDomainSpec,
    task_suffix: &str,
) -> IrResult<(Option<OpenDomainResultDetail>, Vec<ApplicabilityCheck>)> {
    let name = invs
        .first()
        .map_or_else(|| task_suffix.to_owned(), |i| format!("{}#{task_suffix}", i.qname));
    let prov = build_shigure_provenance(ctx.ir, vec![MathClause::AatCh18Thm18Dot16]);
    let spec = PartialTaskSpec {
        name,
        representation: PartialRepresentation::FiniteTable(
            archsig_shigure::ir::partial::FinitePartialPresentation {
                sorts: BTreeMap::from([(
                    UNIT_SORT.to_owned(),
                    vec![UNIT_ELEM.to_owned()],
                )]),
                operations: Vec::new(),
                relations: Vec::new(),
                slots: Vec::new(),
                background_constraints: Vec::new(),
                records: Vec::new(),
                max_completions: ctx.ir.limits.max_enum_points.max(1),
            },
        ),
        eval_laws: Vec::new(),
        quantifier_spec: None,
        open_domain: Some(od),
        provenance: prov,
        undeclared_unobserved_slots: Vec::new(),
    };

    let checked = validate_partial_task(spec).map_err(|e| {
        IrError::internal(
            "open_domain_validation_failed",
            format!("open-domain partial validation failed: {e}"),
        )
    })?;
    let outcome = run_shigure_guarded(ctx.ir, ctx.control, || solve_partial_task(&checked))
        .map_err(eval_err_to_ir)?;

    let checks = shigure_checks_to_ir(&outcome.applicability);
    match &outcome.verdict {
        ShVerdict::Undetermined(reason) => {
            let (_code, msg, _) = map_silence_reason(reason);
            Err(IrError::internal(
                "open_domain_shigure_undetermined",
                format!("open-domain shigure evaluation returned undetermined: {msg}"),
            ))
        }
        ShVerdict::Established | ShVerdict::Refuted => match outcome.partial() {
            Some(detail) => Ok((detail.open_domain.clone(), checks)),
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
                                    value: IrValue::SubjectRef { subject, .. },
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
                        .find(|m| m.type_qname == *type_qname)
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
            let op_name = format!("scope_{}_{}", sanitize_ident(type_qname), idx);
            if added_op_names.insert(op_name.clone()) {
                let mut sub_entries = BTreeMap::new();
                for sid in &sub_carriers[type_qname] {
                    sub_entries.insert(vec![sid.clone()], Some(SCOPE_ELEM.to_owned()));
                }
                let mut amb_entries = sub_entries.clone();
                let is_uncovered = missing_completes
                    .iter()
                    .any(|m| m.type_qname == *type_qname);
                for elem in &amb_carriers[type_qname] {
                    if !sub_carriers[type_qname].contains(elem) {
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
                    arg_sorts: vec![type_qname.clone()],
                    out_sort: SCOPE_SORT.to_owned(),
                    entries: sub_entries,
                });
                amb_ops.push(OpenOpTable {
                    name: op_name.clone(),
                    arg_sorts: vec![type_qname.clone()],
                    out_sort: SCOPE_SORT.to_owned(),
                    entries: amb_entries,
                });
                fiber_checks.push(FiberCoverageCheckSpec {
                    op_name,
                    arg_sort: type_qname.clone(),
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
    let m_matrix: Vec<Vec<ScalarLit>> = eval_equations
        .iter()
        .map(|(_, row, _)| row.clone())
        .collect();
    let b_rhs: Vec<ScalarLit> = eval_equations
        .iter()
        .map(|(_, _, rhs)| rhs.clone())
        .collect();
    let r_matrix: Vec<Vec<ScalarLit>> = record_rows.iter().map(|(_, row, _)| row.clone()).collect();
    Some(AffineRestrictionSpec {
        coeff_domain: domain,
        m_matrix,
        b_rhs,
        r_matrix,
        num_vars,
    })
}
