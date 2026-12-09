//! 解の量化 4 階層 $E/U/G/Q$・$G \iff U \wedge Q$ 検証・必要スロット極小横断集合の計算接続。

use crate::shigure_bridge::{
    CompileCtx, build_shigure_provenance, eval_err_to_ir, run_shigure_guarded,
    run_shigure_validated, shigure_checks_to_ir,
};
use archsig_eval::{
    FiniteRepairOptions, FiniteRepairSolution, FiniteRepairStatus, InvariantStatus, SlotKey,
    SnapshotOverlay, VerifyEvalOptions, enumerate_domain_values, evaluate_invariants,
    format_ir_value, solve_finite_repair_with_options,
};
use archsig_ir::model::FieldState;
use archsig_ir::{
    ApplicabilityCheck, IrError, IrInvariant, IrResult, IrValue, UnifiedIr, WireJson,
};
use archsig_shigure::ir::partial::{
    FinitePartialPresentation, PartialRepresentation, PartialTaskSpec, QuantifierCompletionSpec,
    QuantifierHierarchySpec, validate_partial_task,
};
use archsig_shigure::ir::provenance::MathClause;
use archsig_shigure::ir::result::Verdict as ShVerdict;
use archsig_shigure::ir::result::occurrence_partial::QuantifierHierarchyDetail;
use archsig_shigure::solve_partial_task;
use std::collections::{BTreeMap, BTreeSet};

const UNIT_SORT: &str = "__Unit";
const UNIT_ELEM: &str = "__unit";

#[derive(Clone, Debug)]
pub(crate) struct QuantifierHierarchyReport {
    pub(crate) detail: QuantifierHierarchyDetail,
    pub(crate) checks: Vec<ApplicabilityCheck>,
    pub(crate) completion_count: usize,
    pub(crate) all_infeasible: bool,
    pub(crate) common_unique_solution: Option<FiniteRepairSolution>,
}

impl QuantifierHierarchyReport {
    pub(crate) fn to_wire_json(&self) -> WireJson {
        let req_sets = self
            .detail
            .required_slot_sets
            .iter()
            .map(|s| WireJson::Arr(s.iter().cloned().map(WireJson::Str).collect()))
            .collect();
        let witness = match &self.detail.insufficiency_witness {
            Some(w) => WireJson::Str(w.clone()),
            None => WireJson::Null,
        };
        WireJson::obj([
            ("E", WireJson::Bool(self.detail.e_holds)),
            ("U", WireJson::Bool(self.detail.u_holds)),
            ("G", WireJson::Bool(self.detail.g_holds)),
            ("Q", WireJson::Bool(self.detail.q_holds)),
            (
                "g_iff_u_and_q_verified",
                WireJson::Bool(self.detail.g_iff_u_and_q_verified),
            ),
            (
                "completion_count",
                WireJson::Nat(self.completion_count as u64),
            ),
            ("required_slot_sets", WireJson::Arr(req_sets)),
            ("insufficiency_witness", witness),
            ("all_infeasible", WireJson::Bool(self.all_infeasible)),
        ])
    }
}

pub(crate) enum QuantifierReportOutcome {
    Ready(Box<QuantifierHierarchyReport>),
    Unavailable,
    Interrupted(archsig_common::control::Signal, String),
}

pub(crate) enum QuantifierBuildOutcome<T> {
    Ready(T),
    Unavailable,
    Interrupted(archsig_common::control::Signal, String),
}

/// 修復タスク（`change` 付き）に対して欠測スロットの有限補完族を列挙し、
/// 4 階層 $E/U/G/Q$・$G \iff U \wedge Q$ 検証・必要スロット極小横断集合を計算する。
pub(crate) fn analyze_repair_quantifier_hierarchy(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    change_qname: &str,
    targets: &[String],
    bindings: &BTreeMap<String, (String, String)>,
    missing_slots: &BTreeSet<SlotKey>,
) -> IrResult<QuantifierReportOutcome> {
    let slots_with_domains = match collect_finite_slot_domains(ctx, snap_id, missing_slots) {
        QuantifierBuildOutcome::Ready(d) => d,
        QuantifierBuildOutcome::Unavailable => return Ok(QuantifierReportOutcome::Unavailable),
        QuantifierBuildOutcome::Interrupted(sig, detail) => {
            return Ok(QuantifierReportOutcome::Interrupted(sig, detail));
        }
    };
    let completions_list = match enumerate_completion_assignments(&slots_with_domains, ctx) {
        QuantifierBuildOutcome::Ready(c) => c,
        QuantifierBuildOutcome::Unavailable => return Ok(QuantifierReportOutcome::Unavailable),
        QuantifierBuildOutcome::Interrupted(sig, detail) => {
            return Ok(QuantifierReportOutcome::Interrupted(sig, detail));
        }
    };

    let mut all_candidates = BTreeSet::new();
    let mut solution_catalog: BTreeMap<String, FiniteRepairSolution> = BTreeMap::new();
    let mut completion_specs = Vec::with_capacity(completions_list.len());
    let mut common_candidates: Option<BTreeSet<String>> = None;
    let mut all_infeasible = true;
    let mut completed_ir = ctx.ir.clone();
    let prov = completion_snapshot_provenance(ctx.ir, snap_id)?;
    let ty_map: BTreeMap<&SlotKey, &archsig_lang::check::schema::ResolvedType> =
        slots_with_domains.iter().map(|(k, ty, _)| (k, ty)).collect();

    for (idx, assign) in completions_list.iter().enumerate() {
        apply_completion_in_place(&mut completed_ir, snap_id, &prov, &ty_map, assign)?;
        let out = solve_finite_repair_with_options(
            &completed_ir,
            change_qname,
            Some(snap_id),
            targets,
            bindings,
            FiniteRepairOptions::default(),
            Some(ctx.control),
        );
        let (valid_candidates, output_value) = match out {
            Ok(outcome) => match outcome.status {
                FiniteRepairStatus::Established { solutions, .. } => {
                    let mut keys = Vec::with_capacity(solutions.len());
                    for sol in solutions {
                        let key = format_solution_key(&sol);
                        all_candidates.insert(key.clone());
                        solution_catalog.entry(key.clone()).or_insert(sol);
                        keys.push(key);
                    }
                    keys.sort();
                    keys.dedup();
                    if !keys.is_empty() {
                        all_infeasible = false;
                    }
                    let out_str = keys.join("|");
                    (keys, out_str)
                }
                FiniteRepairStatus::Refuted { .. } => (Vec::new(), "refuted".to_owned()),
                FiniteRepairStatus::Undetermined { .. } => {
                    return Ok(QuantifierReportOutcome::Unavailable);
                }
            },
            Err(archsig_eval::EvalError::Interrupted { signal, detail }) => {
                return Ok(QuantifierReportOutcome::Interrupted(signal, detail));
            }
            Err(archsig_eval::EvalError::Undetermined { .. }) => {
                return Ok(QuantifierReportOutcome::Unavailable);
            }
            Err(e) => return Err(eval_err_to_ir(e)),
        };

        let cand_set: BTreeSet<String> = valid_candidates.iter().cloned().collect();
        common_candidates = Some(match common_candidates {
            Some(prev) => prev.intersection(&cand_set).cloned().collect(),
            None => cand_set,
        });

        let slot_values = assign
            .iter()
            .map(|(k, v)| (slot_label(k), format_ir_value(v)))
            .collect();
        completion_specs.push(QuantifierCompletionSpec {
            id: format!("completion_{idx}"),
            slot_values,
            valid_candidates,
            output_value,
        });
    }

    if all_candidates.is_empty() {
        all_candidates.insert("__no_valid_repair".to_owned());
    }
    let q_spec = QuantifierHierarchySpec {
        candidates: all_candidates.into_iter().collect(),
        completions: completion_specs,
        max_steps: ctx.ir.limits.max_hitting_set_steps.max(1024),
    };
    let (detail, checks) = match execute_quantifier_spec(
        ctx,
        format!("{change_qname}#quantifier_hierarchy"),
        q_spec,
    ) {
        QuantifierSpecExec::Ready(qh, checks) => (qh, checks),
        QuantifierSpecExec::Unavailable => return Ok(QuantifierReportOutcome::Unavailable),
        QuantifierSpecExec::Interrupted(sig, detail) => {
            return Ok(QuantifierReportOutcome::Interrupted(sig, detail));
        }
    };
    let common_unique_solution = if detail.q_holds {
        common_candidates
            .and_then(|mut s| s.pop_first())
            .and_then(|k| solution_catalog.remove(&k))
    } else {
        None
    };

    Ok(QuantifierReportOutcome::Ready(Box::new(
        QuantifierHierarchyReport {
            detail,
            checks,
            completion_count: completions_list.len(),
            all_infeasible,
            common_unique_solution,
        },
    )))
}

/// 検証タスク（`change` なし）または `plan-obs` 向けに 4 階層 $E/U/G/Q$ を計算する。
pub(crate) fn analyze_verify_quantifier_hierarchy(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    targets: &[String],
    missing_slots: &BTreeSet<SlotKey>,
) -> IrResult<QuantifierReportOutcome> {
    let q_spec = match build_verify_quantifier_spec(ctx, snap_id, targets, missing_slots, None)? {
        QuantifierBuildOutcome::Ready(s) => s,
        QuantifierBuildOutcome::Unavailable => return Ok(QuantifierReportOutcome::Unavailable),
        QuantifierBuildOutcome::Interrupted(sig, detail) => {
            return Ok(QuantifierReportOutcome::Interrupted(sig, detail));
        }
    };
    let completion_count = q_spec.completions.len();
    let all_infeasible = q_spec
        .completions
        .iter()
        .all(|c| c.valid_candidates.is_empty());
    let (qh_opt, _checks) = match execute_quantifier_spec(
        ctx,
        format!("verify:{snap_id}#quantifier_hierarchy"),
        q_spec,
    ) {
        QuantifierSpecExec::Ready(qh, checks) => (Some(qh), checks),
        QuantifierSpecExec::Unavailable => return Ok(QuantifierReportOutcome::Unavailable),
        QuantifierSpecExec::Interrupted(sig, detail) => {
            return Ok(QuantifierReportOutcome::Interrupted(sig, detail));
        }
    };
    Ok(QuantifierReportOutcome::Ready(Box::new(
        QuantifierHierarchyReport {
            detail: qh_opt.expect("qh detail"),
            checks: _checks,
            completion_count,
            all_infeasible,
            common_unique_solution: None,
        },
    )))
}

/// 有限部分提示タスク（`partial_lower`）用の `QuantifierHierarchySpec` を構築する。
pub(crate) fn build_verify_quantifier_spec(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    targets: &[String],
    missing_slots: &BTreeSet<SlotKey>,
    overlay: Option<&SnapshotOverlay>,
) -> IrResult<QuantifierBuildOutcome<QuantifierHierarchySpec>> {
    if missing_slots.is_empty() {
        return Ok(QuantifierBuildOutcome::Unavailable);
    }
    let slots_with_domains = match collect_finite_slot_domains(ctx, snap_id, missing_slots) {
        QuantifierBuildOutcome::Ready(d) => d,
        QuantifierBuildOutcome::Unavailable => return Ok(QuantifierBuildOutcome::Unavailable),
        QuantifierBuildOutcome::Interrupted(sig, detail) => {
            return Ok(QuantifierBuildOutcome::Interrupted(sig, detail));
        }
    };
    let completions_list = match enumerate_completion_assignments(&slots_with_domains, ctx) {
        QuantifierBuildOutcome::Ready(c) => c,
        QuantifierBuildOutcome::Unavailable => return Ok(QuantifierBuildOutcome::Unavailable),
        QuantifierBuildOutcome::Interrupted(sig, detail) => {
            return Ok(QuantifierBuildOutcome::Interrupted(sig, detail));
        }
    };
    let mut completion_specs = Vec::with_capacity(completions_list.len());
    let base_overlay = match overlay {
        Some(ov) if ov.snapshot_id.as_deref().is_none_or(|s| s == snap_id) => ov.clone(),
        _ => SnapshotOverlay::for_snapshot(snap_id),
    };
    let mut opts = VerifyEvalOptions {
        snapshot: Some(snap_id.to_owned()),
        targets: targets.to_vec(),
        overlay: None,
        ..VerifyEvalOptions::default()
    };

    for (idx, assign) in completions_list.iter().enumerate() {
        let mut comp_ov = base_overlay.clone();
        if comp_ov.snapshot_id.is_none() {
            comp_ov.snapshot_id = Some(snap_id.to_owned());
        }
        for (sk, val) in assign {
            comp_ov.insert_known((sk.1.clone(), sk.2.clone()), val.clone());
        }
        opts.overlay = Some(comp_ov);
        let eval_res = match evaluate_invariants(ctx.ir, &opts, Some(ctx.control)) {
            Ok(r) => r,
            Err(archsig_eval::EvalError::Interrupted { signal, detail }) => {
                return Ok(QuantifierBuildOutcome::Interrupted(signal, detail));
            }
            Err(archsig_eval::EvalError::Undetermined { .. }) => {
                return Ok(QuantifierBuildOutcome::Unavailable);
            }
            Err(e) => return Err(eval_err_to_ir(e)),
        };
        let all_ok = eval_res
            .iter()
            .all(|o| matches!(o.status, InvariantStatus::Established { .. }));
        let has_refuted = eval_res
            .iter()
            .any(|o| matches!(o.status, InvariantStatus::Refuted { .. }));
        let (valid_candidates, output_value) = if all_ok {
            (vec!["holds".to_owned()], "holds".to_owned())
        } else if has_refuted {
            (Vec::new(), "refuted".to_owned())
        } else {
            return Ok(QuantifierBuildOutcome::Unavailable);
        };
        let slot_values = assign
            .iter()
            .map(|(k, v)| (slot_label(k), format_ir_value(v)))
            .collect();
        completion_specs.push(QuantifierCompletionSpec {
            id: format!("completion_{idx}"),
            slot_values,
            valid_candidates,
            output_value,
        });
    }

    Ok(QuantifierBuildOutcome::Ready(QuantifierHierarchySpec {
        candidates: vec!["holds".to_owned()],
        completions: completion_specs,
        max_steps: ctx.ir.limits.max_hitting_set_steps.max(1024),
    }))
}

pub(crate) fn collect_inv_missing_slots(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    inv: &IrInvariant,
    overlay: Option<&SnapshotOverlay>,
) -> BTreeSet<SlotKey> {
    let mut out = BTreeSet::new();
    let Some(snap) = ctx.ir.object_model.snapshots.get(snap_id) else {
        return out;
    };
    let ov_applies = overlay
        .is_some_and(|ov| ov.snapshot_id.is_none() || ov.snapshot_id.as_deref() == Some(snap_id));
    for (sid, subj) in &snap.subjects {
        for (fname, fstate) in &subj.fields {
            if !inv
                .support_fields
                .contains(&(subj.type_qname.clone(), fname.clone()))
            {
                continue;
            }
            let is_missing = if ov_applies
                && let Some(entry) = overlay.and_then(|ov| ov.get_override(sid, fname))
            {
                entry.is_missing()
            } else {
                matches!(fstate, FieldState::Missing { .. })
            };
            if is_missing {
                out.insert((snap_id.to_owned(), sid.clone(), fname.clone()));
            }
        }
    }
    out
}

enum QuantifierSpecExec {
    Ready(QuantifierHierarchyDetail, Vec<ApplicabilityCheck>),
    Unavailable,
    Interrupted(archsig_common::control::Signal, String),
}

fn execute_quantifier_spec(
    ctx: &CompileCtx<'_>,
    name: String,
    q_spec: QuantifierHierarchySpec,
) -> QuantifierSpecExec {
    let prov = build_shigure_provenance(ctx.ir, vec![MathClause::AatCh18Prop18Dot11]);
    let spec = PartialTaskSpec {
        name,
        representation: PartialRepresentation::FiniteTable(FinitePartialPresentation {
            sorts: BTreeMap::from([(UNIT_SORT.to_owned(), vec![UNIT_ELEM.to_owned()])]),
            operations: Vec::new(),
            relations: Vec::new(),
            slots: Vec::new(),
            background_constraints: Vec::new(),
            records: Vec::new(),
            max_completions: ctx.ir.limits.max_enum_points.max(1),
        }),
        eval_laws: Vec::new(),
        quantifier_spec: Some(q_spec),
        open_domain: None,
        provenance: prov,
        undeclared_unobserved_slots: Vec::new(),
    };

    let checked = match run_shigure_validated(ctx.ir, ctx.control, "partial_quantifier", || {
        validate_partial_task(spec)
    }) {
        Ok(c) => c,
        Err(archsig_eval::EvalError::Interrupted { signal, detail }) => {
            return QuantifierSpecExec::Interrupted(signal, detail);
        }
        Err(_) => return QuantifierSpecExec::Unavailable,
    };
    let outcome = match run_shigure_guarded(ctx.ir, ctx.control, || solve_partial_task(&checked)) {
        Ok(o) => o,
        Err(archsig_eval::EvalError::Interrupted { signal, detail }) => {
            return QuantifierSpecExec::Interrupted(signal, detail);
        }
        Err(_) => return QuantifierSpecExec::Unavailable,
    };
    let checks = shigure_checks_to_ir(&outcome.applicability);
    match &outcome.verdict {
        ShVerdict::Undetermined(_) => QuantifierSpecExec::Unavailable,
        ShVerdict::Established | ShVerdict::Refuted => match outcome.partial() {
            Some(detail) => match &detail.quantifier_hierarchy {
                Some(qh) => QuantifierSpecExec::Ready(qh.clone(), checks),
                None => QuantifierSpecExec::Unavailable,
            },
            None => QuantifierSpecExec::Unavailable,
        },
    }
}

type SlotDomainVec = Vec<(
    SlotKey,
    archsig_lang::check::schema::ResolvedType,
    Vec<IrValue>,
)>;

fn collect_finite_slot_domains(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    missing_slots: &BTreeSet<SlotKey>,
) -> QuantifierBuildOutcome<SlotDomainVec> {
    if missing_slots.is_empty() {
        return QuantifierBuildOutcome::Unavailable;
    }
    let Some(snap) = ctx.ir.object_model.snapshots.get(snap_id) else {
        return QuantifierBuildOutcome::Unavailable;
    };
    let max_pts = ctx.ir.limits.max_enum_points.max(1);
    let mut total = 1usize;
    let mut domains = Vec::with_capacity(missing_slots.len());

    for sk in missing_slots {
        if sk.0 != snap_id {
            continue;
        }
        let Some(subj) = snap.subjects.get(&sk.1) else {
            return QuantifierBuildOutcome::Unavailable;
        };
        let Some(FieldState::Missing { ty }) = subj.fields.get(&sk.2) else {
            return QuantifierBuildOutcome::Unavailable;
        };
        let vals = match enumerate_domain_values(ctx.ir, snap_id, ty, Some(ctx.control)) {
            Ok(vs) if !vs.is_empty() => vs,
            Ok(_) => return QuantifierBuildOutcome::Unavailable,
            Err(archsig_eval::EvalError::Interrupted { signal, detail }) => {
                return QuantifierBuildOutcome::Interrupted(signal, detail);
            }
            Err(_) => return QuantifierBuildOutcome::Unavailable,
        };
        total = total.saturating_mul(vals.len());
        if total > max_pts {
            return QuantifierBuildOutcome::Unavailable;
        }
        domains.push((sk.clone(), ty.clone(), vals));
    }

    if domains.is_empty() {
        QuantifierBuildOutcome::Unavailable
    } else {
        QuantifierBuildOutcome::Ready(domains)
    }
}

fn enumerate_completion_assignments(
    domains: &SlotDomainVec,
    ctx: &CompileCtx<'_>,
) -> QuantifierBuildOutcome<Vec<BTreeMap<SlotKey, IrValue>>> {
    let mut acc: Vec<BTreeMap<SlotKey, IrValue>> = vec![BTreeMap::new()];
    for (sk, _ty, vals) in domains {
        if let Err(s) = ctx
            .control
            .checkpoint(archsig_common::control::Checkpoint::FiniteIteration)
        {
            return QuantifierBuildOutcome::Interrupted(
                s,
                "quantifier completion enumeration cancelled".to_owned(),
            );
        }
        let mut next = Vec::with_capacity(acc.len().saturating_mul(vals.len()));
        for prefix in &acc {
            for val in vals {
                let mut row = prefix.clone();
                row.insert(sk.clone(), val.clone());
                next.push(row);
            }
        }
        acc = next;
    }
    QuantifierBuildOutcome::Ready(acc)
}

fn completion_snapshot_provenance(
    ir: &UnifiedIr,
    snap_id: &str,
) -> IrResult<archsig_ir::provenance::ProvenanceRef> {
    ir.object_model
        .snapshots
        .get(snap_id)
        .map(|s| s.provenance.clone())
        .ok_or_else(|| {
            IrError::usage(
                "unknown_snapshot",
                format!("unknown snapshot `{snap_id}` in quantifier completion"),
            )
        })
}

fn apply_completion_in_place(
    ir: &mut UnifiedIr,
    snap_id: &str,
    prov: &archsig_ir::provenance::ProvenanceRef,
    ty_map: &BTreeMap<&SlotKey, &archsig_lang::check::schema::ResolvedType>,
    assign: &BTreeMap<SlotKey, IrValue>,
) -> IrResult<()> {
    let snap = ir
        .object_model
        .snapshots
        .get_mut(snap_id)
        .ok_or_else(|| {
            IrError::usage(
                "unknown_snapshot",
                format!("unknown snapshot `{snap_id}` in quantifier completion"),
            )
        })?;

    for (sk, val) in assign {
        if let Some(subj) = snap.subjects.get_mut(&sk.1)
            && let Some(ty) = ty_map.get(sk)
        {
            subj.fields.insert(
                sk.2.clone(),
                FieldState::Known {
                    value: val.clone(),
                    ty: (*ty).clone(),
                    provenance: prov.clone(),
                },
            );
        }
    }
    Ok(())
}

fn format_solution_key(sol: &FiniteRepairSolution) -> String {
    if sol.assignments.is_empty() {
        return "noop".to_owned();
    }
    sol.assignments
        .iter()
        .map(|((subj, field), val)| format!("{subj}.{field}={}", format_ir_value(val)))
        .collect::<Vec<_>>()
        .join(";")
}

fn slot_label(k: &SlotKey) -> String {
    format!("{}.{}.{}", k.0, k.1, k.2)
}
