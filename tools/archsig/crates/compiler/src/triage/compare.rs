//! マルチ観測者スナップショット比較トリアージ（`archsig triage --compare <S1> <S2> [...]`, #8590）。

use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, finalize_compute_outcome, finalize_interrupted,
};
use crate::triage::{TriageRequest, collect_triage_invariants};
use archsig_common::control::Checkpoint;
use archsig_eval::format_ir_value;
use archsig_ir::model::{FieldState, IrInvariant, IrValue};
use archsig_ir::{
    BackendKind, CandidateEntry, EvidenceDoc, Finding, FindingCode, FindingKind, HumanGate,
    IrError, IrResult, NextAction, OriginKind, ProofScopeKind, ResponseEnvelope, Severity,
    SourceLocation, Verdict, WireJson, encode_ir_value, provenance_to_location,
};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug)]
enum ObsState {
    Known(IrValue),
    Missing,
    Absent,
}

fn obs_states_equal(a: &ObsState, b: &ObsState) -> bool {
    match (a, b) {
        (ObsState::Known(va), ObsState::Known(vb)) => archsig_eval::values_equal(va, vb),
        (ObsState::Missing, ObsState::Missing) | (ObsState::Absent, ObsState::Absent) => true,
        _ => false,
    }
}

fn assignment_maps_equal(a: &BTreeMap<String, IrValue>, b: &BTreeMap<String, IrValue>) -> bool {
    a.len() == b.len()
        && a.iter().all(|(k, va)| {
            b.get(k)
                .is_some_and(|vb| archsig_eval::values_equal(va, vb))
        })
}

#[derive(Clone, Debug)]
struct SnapSlotObs {
    snapshot: String,
    state: ObsState,
    formatted: String,
    origin_id: Option<String>,
    origin_kind: Option<OriginKind>,
    location: Option<SourceLocation>,
}

#[derive(Clone, Debug)]
struct DisputedSlot {
    subject: String,
    field: String,
    type_qname: String,
    flips_verdict: bool,
    has_static_anchor: bool,
    observations: Vec<SnapSlotObs>,
}

struct CompareEvalSummary {
    per_snap_verdicts: BTreeMap<String, (Verdict, BTreeSet<String>)>,
    verdict_flipped: bool,
    violation_set_diverged: bool,
    diverged_invs: BTreeSet<String>,
}

enum CompareEvalStep {
    Interrupted(archsig_common::control::Signal, String),
    Done(CompareEvalSummary),
}

struct SlotComparison {
    total_slots: usize,
    agreed_slots: usize,
    disputed: Vec<DisputedSlot>,
}

fn extract_verify_inv_summary(
    v_env: &ResponseEnvelope,
    v_ev: &EvidenceDoc,
    inv_names: &[String],
) -> (Verdict, BTreeSet<String>, BTreeMap<String, u8>) {
    let mut violated = BTreeSet::new();
    let mut per_inv_status: BTreeMap<String, u8> = BTreeMap::new();
    // `verify_outcomes` の実スキーマ（`invariants[*].qname` / `status`）から各不変条件の状態を読み取る（R4 Major-2）。
    if let Some(WireJson::Obj(vo)) = v_ev.certificates.get("verify_outcomes")
        && let Some(WireJson::Arr(items)) = vo.get("invariants")
    {
        for item in items {
            if let WireJson::Obj(m) = item
                && let Some(WireJson::Str(qname)) = m.get("qname")
                && let Some(WireJson::Str(st)) = m.get("status")
            {
                match st.as_str() {
                    "established" | "not_applicable" => {
                        per_inv_status.insert(qname.clone(), 0u8);
                    }
                    "refuted" => {
                        violated.insert(qname.clone());
                        per_inv_status.insert(qname.clone(), 1u8);
                    }
                    _ => {
                        per_inv_status.insert(qname.clone(), 2u8);
                    }
                }
            }
        }
    }
    // `open_domain` 証跡の `missing_completes[*].invariant` に記載された未網羅不変条件もすべて Undetermined (2) へ反映する。
    let mut marked_open_domain = false;
    if let Some(WireJson::Obj(od)) = v_ev.certificates.get("open_domain")
        && let Some(WireJson::Arr(missing_comps)) = od.get("missing_completes")
    {
        for item in missing_comps {
            if let WireJson::Obj(m) = item
                && let Some(WireJson::Str(qname)) = m.get("invariant")
            {
                per_inv_status.insert(qname.clone(), 2u8);
                marked_open_domain = true;
            }
        }
    }
    // `partial` で全補完成立 (Verdict::Established) となった場合は全不変条件を 0 へ同期し、
    // `Refuted` / `Undetermined` 時は `findings` 側の情報も補完する。
    if v_env.verdict == Verdict::Established {
        violated.clear();
        for q in inv_names {
            per_inv_status.insert(q.clone(), 0u8);
        }
    } else if v_env.verdict == Verdict::Refuted {
        for f in &v_env.findings {
            if f.severity == Severity::Blocking
                && let WireJson::Obj(d) = &f.detail
                && let Some(WireJson::Str(q)) = d.get("invariant")
            {
                violated.insert(q.clone());
                per_inv_status.insert(q.clone(), 1u8);
            }
        }
    } else if v_env.verdict == Verdict::Undetermined {
        let mut any_marked = marked_open_domain || per_inv_status.values().any(|&st| st == 2u8);
        for f in &v_env.findings {
            if f.severity == Severity::Blocking
                && let WireJson::Obj(d) = &f.detail
                && let Some(WireJson::Str(q)) = d.get("invariant")
            {
                per_inv_status.insert(q.clone(), 2u8);
                any_marked = true;
            }
        }
        if !any_marked {
            for q in inv_names {
                if per_inv_status.get(q).copied().unwrap_or(0u8) == 0u8 {
                    per_inv_status.insert(q.clone(), 2u8);
                }
            }
        }
    }
    (v_env.verdict, violated, per_inv_status)
}

fn validate_compare_snapshots(ctx: &CompileCtx<'_>, snapshots: &[String]) -> IrResult<()> {
    if snapshots.len() < 2 {
        return Err(IrError::usage(
            "invalid_flag_value",
            "`archsig triage --compare` requires at least 2 distinct snapshot IDs",
        ));
    }
    let mut seen_snaps = BTreeSet::new();
    for sid in snapshots {
        if !seen_snaps.insert(sid.as_str()) {
            return Err(IrError::usage(
                "duplicate_snapshot",
                format!("duplicate snapshot `{sid}` passed to `triage --compare`"),
            ));
        }
        if !ctx.ir.object_model.snapshots.contains_key(sid) {
            return Err(IrError::invalid(
                "unknown_snapshot",
                format!("unknown snapshot `{sid}` passed to `triage --compare`"),
            ));
        }
    }
    Ok(())
}

fn evaluate_snapshots_for_compare(
    ctx: &CompileCtx<'_>,
    req: &TriageRequest,
    selected_invs: &[&IrInvariant],
    jobs: usize,
) -> IrResult<CompareEvalStep> {
    let inv_names: Vec<String> = selected_invs.iter().map(|i| i.qname.clone()).collect();
    let mut per_snap_verdicts: BTreeMap<String, (Verdict, BTreeSet<String>)> = BTreeMap::new();
    let mut per_snap_inv_status: BTreeMap<String, BTreeMap<String, u8>> = BTreeMap::new();
    let mut all_verdicts: BTreeSet<Verdict> = BTreeSet::new();
    let mut all_violated_sets: BTreeSet<BTreeSet<String>> = BTreeSet::new();

    for sid in &req.compare_snapshots {
        if let Err(sig) = ctx.control.checkpoint(Checkpoint::Work) {
            return Ok(CompareEvalStep::Interrupted(
                sig,
                "interrupted during `triage --compare`".to_owned(),
            ));
        }
        // `verify` 本体（`partial` 超評価および `open_domain` `complete` 検査を含む）と完全に一致する判定を取得する（R3 Major-1）。
        let sub_ctx = CompileCtx {
            ir: ctx.ir,
            state_dir: None,
            control: ctx.control,
            no_cache: true,
            no_fsync: true,
            source_freshness: ctx.source_freshness,
        };
        let v_req = crate::verify::VerifyRequest {
            snapshot: Some(sid.clone()),
            law_module: req.law_module.clone(),
            targets: req.targets.clone(),
            mode: crate::verify::VerifyMode::Invariants {
                violation_limit: Some(archsig_eval::ViolationLimit::FirstOnly),
            },
            ..crate::verify::VerifyRequest::default()
        };
        let (v_env, v_ev) =
            crate::verify::compile_and_run_verify_with_jobs(&sub_ctx, &v_req, jobs.max(1))?;
        if v_env.verdict == Verdict::Interrupted {
            let sig = match v_env.interrupt_kind {
                Some(archsig_ir::InterruptKind::Sigint) => archsig_common::control::Signal::Int,
                Some(archsig_ir::InterruptKind::Sigterm) => archsig_common::control::Signal::Term,
                _ => archsig_common::control::Signal::Timeout,
            };
            return Ok(CompareEvalStep::Interrupted(
                sig,
                format!("interrupted during `triage --compare` verification of `{sid}`"),
            ));
        }
        let (v, viols, inv_status) = extract_verify_inv_summary(&v_env, &v_ev, &inv_names);
        all_verdicts.insert(v);
        all_violated_sets.insert(viols.clone());
        per_snap_verdicts.insert(sid.clone(), (v, viols));
        per_snap_inv_status.insert(sid.clone(), inv_status);
    }

    let mut diverged_invs: BTreeSet<String> = BTreeSet::new();
    for inv in selected_invs {
        let states: BTreeSet<u8> = req
            .compare_snapshots
            .iter()
            .map(|sid| {
                per_snap_inv_status
                    .get(sid)
                    .and_then(|m| m.get(&inv.qname))
                    .copied()
                    .unwrap_or(0u8)
            })
            .collect();
        if states.len() > 1 {
            diverged_invs.insert(inv.qname.clone());
        }
    }

    Ok(CompareEvalStep::Done(CompareEvalSummary {
        per_snap_verdicts,
        verdict_flipped: all_verdicts.len() > 1,
        violation_set_diverged: all_violated_sets.len() > 1,
        diverged_invs,
    }))
}

fn collect_disputed_slots(
    ctx: &CompileCtx<'_>,
    compare_snapshots: &[String],
    selected_invs: &[&IrInvariant],
    diverged_invs: &BTreeSet<String>,
) -> SlotComparison {
    let mut slot_meta: BTreeMap<(String, String), String> = BTreeMap::new();
    for sid in compare_snapshots {
        let snap = &ctx.ir.object_model.snapshots[sid];
        for (subj_id, subj) in &snap.subjects {
            for fname in subj.fields.keys() {
                slot_meta
                    .entry((subj_id.clone(), fname.clone()))
                    .or_insert_with(|| subj.type_qname.clone());
            }
        }
    }

    let total_slots = slot_meta.len();
    let mut agreed_slots = 0usize;
    let mut disputed: Vec<DisputedSlot> = Vec::new();

    for ((subj_id, fname), type_qname) in slot_meta {
        let mut obs_list = Vec::with_capacity(compare_snapshots.len());
        let mut has_static_anchor = false;
        for sid in compare_snapshots {
            let snap = &ctx.ir.object_model.snapshots[sid];
            let obs = match snap
                .subjects
                .get(&subj_id)
                .and_then(|s| s.fields.get(&fname))
            {
                Some(FieldState::Known {
                    value, provenance, ..
                }) => {
                    if matches!(
                        provenance.origin_kind,
                        OriginKind::StaticAnalysis | OriginKind::HumanAdopted
                    ) {
                        has_static_anchor = true;
                    }
                    // 自己スナップショット参照（`@sid/x` → `SelfSubjectRef(x)`）を正規化し、
                    // `Set`/`Map`/`Ctor` を含む意味同値で比較する（R8 Major-1）。
                    let norm = crate::diff::canonicalize_self_snap_refs(value, sid);
                    let formatted = format_ir_value(&norm);
                    SnapSlotObs {
                        snapshot: sid.clone(),
                        state: ObsState::Known(norm),
                        formatted,
                        origin_id: Some(provenance.origin_id.clone()),
                        origin_kind: Some(provenance.origin_kind),
                        location: provenance_to_location(provenance),
                    }
                }
                Some(FieldState::Missing { .. }) => SnapSlotObs {
                    snapshot: sid.clone(),
                    state: ObsState::Missing,
                    formatted: "<missing>".to_owned(),
                    origin_id: None,
                    origin_kind: None,
                    location: None,
                },
                None => SnapSlotObs {
                    snapshot: sid.clone(),
                    state: ObsState::Absent,
                    formatted: "<absent>".to_owned(),
                    origin_id: None,
                    origin_kind: None,
                    location: None,
                },
            };
            obs_list.push(obs);
        }
        let all_semantically_equal = obs_list.first().is_none_or(|first| {
            obs_list[1..]
                .iter()
                .all(|o| obs_states_equal(&first.state, &o.state))
        });
        if all_semantically_equal {
            agreed_slots += 1;
            continue;
        }
        let flips_verdict = selected_invs.iter().any(|inv| {
            diverged_invs.contains(&inv.qname)
                && inv.support_fields.iter().any(|(ent, f)| {
                    f == &fname && crate::inv_support::entity_matches_qname(&type_qname, ent)
                })
        });
        disputed.push(DisputedSlot {
            subject: subj_id,
            field: fname,
            type_qname,
            flips_verdict,
            has_static_anchor,
            observations: obs_list,
        });
    }

    // 判定反転に直結するスロット → static_analysis 対立 → その他の順に優先ソート
    disputed.sort_by(|a, b| {
        b.flips_verdict
            .cmp(&a.flips_verdict)
            .then_with(|| b.has_static_anchor.cmp(&a.has_static_anchor))
            .then_with(|| a.subject.cmp(&b.subject))
            .then_with(|| a.field.cmp(&b.field))
    });

    SlotComparison {
        total_slots,
        agreed_slots,
        disputed,
    }
}

fn collect_structural_and_completeness_findings(
    ctx: &CompileCtx<'_>,
    compare_snapshots: &[String],
    verdict_flipped: bool,
) -> Vec<Finding> {
    let mut findings = Vec::new();
    let mut all_subject_ids: BTreeSet<String> = BTreeSet::new();
    for sid in compare_snapshots {
        let snap = &ctx.ir.object_model.snapshots[sid];
        all_subject_ids.extend(snap.subjects.keys().cloned());
    }
    let mut structural_idx = 0usize;
    for subj_id in &all_subject_ids {
        let mut signatures: BTreeSet<String> = BTreeSet::new();
        let mut obs_docs: Vec<WireJson> = Vec::new();
        let mut sources: Vec<WireJson> = Vec::new();
        for sid in compare_snapshots {
            let snap = &ctx.ir.object_model.snapshots[sid];
            let sig = match snap.subjects.get(subj_id) {
                Some(subj) => format!(
                    "{} (owned_by={})",
                    subj.type_qname,
                    subj.owned_by.as_deref().unwrap_or("<none>")
                ),
                None => "<absent>".to_owned(),
            };
            signatures.insert(sig.clone());
            sources.push(WireJson::Str(sid.clone()));
            obs_docs.push(WireJson::obj([
                ("snapshot", WireJson::Str(sid.clone())),
                ("structure", WireJson::Str(sig)),
            ]));
        }
        if signatures.len() > 1 {
            findings.push(Finding {
                id: format!("triage.compare.structural.{structural_idx}"),
                kind: FindingKind::Conflict,
                severity: Severity::Blocking,
                code: FindingCode::Domain(archsig_ir::DomainFindingCode::MultisourceConflict),
                title: format!(
                    "observer structural disagreement on subject `{subj_id}` (type/ownership/presence differs)"
                ),
                detail: WireJson::obj([
                    (
                        "kind",
                        WireJson::Str("observer_structural_disagreement".to_owned()),
                    ),
                    ("subject", WireJson::Str(subj_id.clone())),
                    ("flips_verdict", WireJson::Bool(verdict_flipped)),
                    ("sources", WireJson::Arr(sources)),
                    ("observations", WireJson::Arr(obs_docs)),
                ]),
                locations: Vec::new(),
            });
            structural_idx += 1;
        }
    }

    let mut complete_sigs: BTreeSet<Vec<String>> = BTreeSet::new();
    let mut complete_obs: Vec<WireJson> = Vec::new();
    let mut complete_sources: Vec<WireJson> = Vec::new();
    for sid in compare_snapshots {
        let snap = &ctx.ir.object_model.snapshots[sid];
        let mut comps: Vec<String> = snap
            .completes
            .iter()
            .map(|c| match &c.filter {
                Some((f, s)) => format!("{} where {}=={}", c.type_qname, f, s),
                None => c.type_qname.clone(),
            })
            .collect();
        comps.sort();
        comps.dedup();
        complete_sigs.insert(comps.clone());
        complete_sources.push(WireJson::Str(sid.clone()));
        complete_obs.push(WireJson::obj([
            ("snapshot", WireJson::Str(sid.clone())),
            (
                "completes",
                WireJson::Arr(comps.into_iter().map(WireJson::Str).collect()),
            ),
        ]));
    }
    if complete_sigs.len() > 1 {
        findings.push(Finding {
            id: "triage.compare.completeness".to_owned(),
            kind: FindingKind::Conflict,
            severity: Severity::Blocking,
            code: FindingCode::Domain(archsig_ir::DomainFindingCode::MultisourceConflict),
            title:
                "observer completeness disagreement (`complete` declarations differ across snapshots)"
                    .to_owned(),
            detail: WireJson::obj([
                (
                    "kind",
                    WireJson::Str("observer_completeness_disagreement".to_owned()),
                ),
                ("flips_verdict", WireJson::Bool(verdict_flipped)),
                ("sources", WireJson::Arr(complete_sources)),
                ("observations", WireJson::Arr(complete_obs)),
            ]),
            locations: Vec::new(),
        });
    }
    findings
}

fn build_disputed_slot_findings(disputed: &[DisputedSlot]) -> Vec<Finding> {
    disputed
        .iter()
        .enumerate()
        .map(|(i, d)| {
            let obs_summary: Vec<String> = d
                .observations
                .iter()
                .map(|o| {
                    let via = o.origin_kind.map_or("unobserved", |k| k.as_str());
                    format!("{}={} ({})", o.snapshot, o.formatted, via)
                })
                .collect();
            let mut locs = Vec::new();
            let mut sources = Vec::new();
            let mut obs_docs = Vec::new();
            for o in &d.observations {
                if let Some(loc) = &o.location
                    && !locs.contains(loc)
                {
                    locs.push(loc.clone());
                }
                sources.push(WireJson::Str(match &o.origin_id {
                    Some(oid) => format!("{}:{}", o.snapshot, oid),
                    None => o.snapshot.clone(),
                }));
                obs_docs.push(WireJson::obj([
                    ("snapshot", WireJson::Str(o.snapshot.clone())),
                    ("value", WireJson::Str(o.formatted.clone())),
                    (
                        "origin_id",
                        o.origin_id
                            .as_ref()
                            .map_or(WireJson::Null, |x| WireJson::Str(x.clone())),
                    ),
                    (
                        "origin_kind",
                        o.origin_kind
                            .map_or(WireJson::Null, |k| WireJson::Str(k.as_str().to_owned())),
                    ),
                ]));
            }
            let flip_tag = if d.flips_verdict {
                " [VERDICT-IMPACTING]"
            } else {
                ""
            };
            Finding {
                id: format!("triage.compare.disputed.{i}"),
                kind: FindingKind::Conflict,
                severity: Severity::Blocking,
                code: FindingCode::Domain(archsig_ir::DomainFindingCode::MultisourceConflict),
                title: format!(
                    "observer disagreement on `{}.{}`{flip_tag}: {}",
                    d.subject,
                    d.field,
                    obs_summary.join(", ")
                ),
                detail: WireJson::obj([
                    ("kind", WireJson::Str("observer_disagreement".to_owned())),
                    ("subject", WireJson::Str(d.subject.clone())),
                    ("field", WireJson::Str(d.field.clone())),
                    ("type", WireJson::Str(d.type_qname.clone())),
                    ("flips_verdict", WireJson::Bool(d.flips_verdict)),
                    ("has_static_anchor", WireJson::Bool(d.has_static_anchor)),
                    ("sources", WireJson::Arr(sources)),
                    ("observations", WireJson::Arr(obs_docs)),
                ]),
                locations: locs,
            }
        })
        .collect()
}

fn build_compare_candidates(
    ctx: &CompileCtx<'_>,
    compare_snapshots: &[String],
    disputed: &[DisputedSlot],
    per_snap_verdicts: &BTreeMap<String, (Verdict, BTreeSet<String>)>,
) -> Vec<CandidateEntry> {
    let mut candidates = Vec::new();
    let mut seen_assign_maps: Vec<BTreeMap<String, IrValue>> = Vec::new();
    if disputed.is_empty() {
        return candidates;
    }

    for sid in compare_snapshots {
        let mut raw_assigns: BTreeMap<String, IrValue> = BTreeMap::new();
        let mut complete = true;
        for d in disputed {
            let Some(obs) = d.observations.iter().find(|o| &o.snapshot == sid) else {
                complete = false;
                break;
            };
            if let ObsState::Known(val) = &obs.state {
                raw_assigns.insert(format!("{}.{}", d.subject, d.field), val.clone());
            } else {
                complete = false;
                break;
            }
        }
        if !complete || raw_assigns.is_empty() {
            continue;
        }
        if seen_assign_maps
            .iter()
            .any(|prev| assignment_maps_equal(prev, &raw_assigns))
        {
            continue;
        }
        let assign_wire = WireJson::Obj(
            raw_assigns
                .iter()
                .map(|(k, v)| (k.clone(), encode_ir_value(v)))
                .collect::<BTreeMap<_, _>>()
                .into(),
        );
        seen_assign_maps.push(raw_assigns);
        let (sv, sviols) = &per_snap_verdicts[sid];
        candidates.push(CandidateEntry {
            index: candidates.len(),
            kind: "observer_consensus_choice".to_owned(),
            label: format!(
                "adopt `{sid}` ({}, {} violation(s)) for {} disputed slot(s)",
                sv.as_str(),
                sviols.len(),
                disputed.len()
            ),
            cost: None,
            payload: WireJson::obj([
                ("snapshot", WireJson::Str(sid.clone())),
                ("verdict", WireJson::Str(sv.as_str().to_owned())),
                ("assignments", assign_wire),
                (
                    "disputed_slots",
                    WireJson::Arr(
                        disputed
                            .iter()
                            .map(|d| WireJson::Str(format!("{}.{}", d.subject, d.field)))
                            .collect(),
                    ),
                ),
            ]),
        });
    }

    // 3 観測者以上で各分裂スロットに厳密な過半数合意がある場合は majority_vote 案も追加する。
    // グルーピングも `values_equal` による意味同値で行う（R8 Major-1）。
    if compare_snapshots.len() >= 3 {
        let mut maj_raw_assigns: BTreeMap<String, IrValue> = BTreeMap::new();
        let mut all_have_maj = true;
        for d in disputed {
            let mut groups: Vec<(usize, IrValue)> = Vec::new();
            for o in &d.observations {
                if let ObsState::Known(val) = &o.state {
                    if let Some((cnt, _)) = groups
                        .iter_mut()
                        .find(|(_, rep)| archsig_eval::values_equal(rep, val))
                    {
                        *cnt += 1;
                    } else {
                        groups.push((1, val.clone()));
                    }
                }
            }
            let best = groups.iter().max_by_key(|(c, _)| *c);
            let threshold = compare_snapshots.len() / 2 + 1;
            if let Some((cnt, val)) = best
                && *cnt >= threshold
            {
                maj_raw_assigns.insert(format!("{}.{}", d.subject, d.field), val.clone());
            } else {
                all_have_maj = false;
                break;
            }
        }
        if all_have_maj && !maj_raw_assigns.is_empty() {
            // `maj_assigns` 内の全 subject（型一致）を含む最初の比較スナップショットをベースに選ぶ（R5 Minor-1）。
            let maj_base_snap = compare_snapshots.iter().find(|sid| {
                let snap = &ctx.ir.object_model.snapshots[*sid];
                disputed.iter().all(|d| {
                    snap.subjects
                        .get(&d.subject)
                        .is_some_and(|s| s.type_qname == d.type_qname)
                })
            });
            if let Some(base_sid) = maj_base_snap
                && !seen_assign_maps
                    .iter()
                    .any(|prev| assignment_maps_equal(prev, &maj_raw_assigns))
            {
                let assign_wire = WireJson::Obj(
                    maj_raw_assigns
                        .iter()
                        .map(|(k, v)| (k.clone(), encode_ir_value(v)))
                        .collect::<BTreeMap<_, _>>()
                        .into(),
                );
                seen_assign_maps.push(maj_raw_assigns);
                candidates.push(CandidateEntry {
                    index: candidates.len(),
                    kind: "observer_consensus_choice".to_owned(),
                    label: format!(
                        "adopt majority-vote consensus for {} disputed slot(s)",
                        disputed.len()
                    ),
                    cost: None,
                    payload: WireJson::obj([
                        ("snapshot", WireJson::Str(base_sid.clone())),
                        ("consensus", WireJson::Str("majority_vote".to_owned())),
                        ("assignments", assign_wire),
                    ]),
                });
            }
        }
    }

    candidates
}

pub(crate) fn run_triage_compare(
    ctx: &CompileCtx<'_>,
    req: &TriageRequest,
    cache_key: &archsig_ir::store::CommandCacheKey,
    canonical_args: &str,
    jobs: usize,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    validate_compare_snapshots(ctx, &req.compare_snapshots)?;

    let inputs_doc = WireJson::obj([
        ("mode", WireJson::Str("compare".to_owned())),
        (
            "compare_snapshots",
            WireJson::Arr(
                req.compare_snapshots
                    .iter()
                    .cloned()
                    .map(WireJson::Str)
                    .collect(),
            ),
        ),
        (
            "targets",
            WireJson::Arr(req.targets.iter().cloned().map(WireJson::Str).collect()),
        ),
    ]);

    let selected_invs = collect_triage_invariants(ctx.ir, req)?;
    let eval_summary = match evaluate_snapshots_for_compare(ctx, req, &selected_invs, jobs)? {
        CompareEvalStep::Interrupted(sig, msg) => {
            return finalize_interrupted(
                ctx,
                "triage",
                canonical_args,
                sig,
                msg,
                vec![BackendKind::BasicEval, BackendKind::Multisource],
                inputs_doc,
            );
        }
        CompareEvalStep::Done(s) => s,
    };

    let slots = collect_disputed_slots(
        ctx,
        &req.compare_snapshots,
        &selected_invs,
        &eval_summary.diverged_invs,
    );

    let mut findings = collect_structural_and_completeness_findings(
        ctx,
        &req.compare_snapshots,
        eval_summary.verdict_flipped,
    );
    let structural_diff_count = findings.len();
    findings.extend(build_disputed_slot_findings(&slots.disputed));

    let candidates = build_compare_candidates(
        ctx,
        &req.compare_snapshots,
        &slots.disputed,
        &eval_summary.per_snap_verdicts,
    );

    let verdict = if slots.disputed.is_empty()
        && structural_diff_count == 0
        && !eval_summary.verdict_flipped
        && !eval_summary.violation_set_diverged
    {
        Verdict::Established
    } else {
        if findings.is_empty() {
            findings.push(Finding {
                id: "triage.compare.verdict_divergence".to_owned(),
                kind: FindingKind::Conflict,
                severity: Severity::Blocking,
                code: FindingCode::Domain(archsig_ir::DomainFindingCode::MultisourceConflict),
                title: "observer snapshots diverged in verification verdict".to_owned(),
                detail: WireJson::obj([
                    (
                        "kind",
                        WireJson::Str("observer_verdict_disagreement".to_owned()),
                    ),
                    (
                        "flips_verdict",
                        WireJson::Bool(eval_summary.verdict_flipped),
                    ),
                    (
                        "sources",
                        WireJson::Arr(
                            req.compare_snapshots
                                .iter()
                                .cloned()
                                .map(WireJson::Str)
                                .collect(),
                        ),
                    ),
                ]),
                locations: Vec::new(),
            });
        }
        Verdict::Refuted
    };

    let handle_preview =
        crate::shigure_bridge::compute_outcome_handle(ctx, "triage", canonical_args);
    let mut next_actions = Vec::new();
    if verdict == Verdict::Refuted {
        let opts_labels: Vec<String> = if candidates.is_empty() {
            vec!["clarify_observation_boundary".to_owned()]
        } else {
            candidates.iter().map(|c| format!("#{}", c.index)).collect()
        };
        next_actions.push(NextAction::AskHuman {
            gate: HumanGate::ConfirmObservation,
            options: opts_labels,
            reason: format!(
                "resolve {} disputed slot(s) and {} structural/completeness difference(s) across {} observer snapshots{}",
                slots.disputed.len(),
                structural_diff_count,
                req.compare_snapshots.len(),
                if eval_summary.verdict_flipped {
                    " (workspace verify verdict flips across observers)"
                } else {
                    ""
                }
            ),
        });
        if let Some(first_cand) = candidates.first() {
            let base_ext = match &first_cand.payload {
                WireJson::Obj(pmap) => match pmap.get("snapshot") {
                    Some(WireJson::Str(s)) => s.as_str(),
                    _ => req.compare_snapshots[0].as_str(),
                },
                _ => req.compare_snapshots[0].as_str(),
            };
            next_actions.push(NextAction::RunCommand {
                command: format!(
                    "archsig record --map <MAP> --adopt {handle_preview}#0 --snapshot <ADOPTED_SNAP> --extends {base_ext} --origin human_adjudicated",
                ),
                reason: "promote the human-confirmed observer choice into `observed via human_adopted`".to_owned(),
            });
        }
    }

    let per_snap_docs: Vec<WireJson> = req
        .compare_snapshots
        .iter()
        .map(|sid| {
            let (v, viols) = &eval_summary.per_snap_verdicts[sid];
            WireJson::obj([
                ("snapshot", WireJson::Str(sid.clone())),
                ("verdict", WireJson::Str(v.as_str().to_owned())),
                (
                    "violated_invariants",
                    WireJson::Arr(viols.iter().cloned().map(WireJson::Str).collect()),
                ),
            ])
        })
        .collect();

    let mut certificates = BTreeMap::new();
    certificates.insert(
        "observer_comparison".to_owned(),
        WireJson::obj([
            (
                "compared_snapshots",
                WireJson::Arr(
                    req.compare_snapshots
                        .iter()
                        .cloned()
                        .map(WireJson::Str)
                        .collect(),
                ),
            ),
            ("total_slots", WireJson::Nat(slots.total_slots as u64)),
            ("agreed_slots", WireJson::Nat(slots.agreed_slots as u64)),
            ("disputed_slots", WireJson::Nat(slots.disputed.len() as u64)),
            (
                "verdict_flipped",
                WireJson::Bool(eval_summary.verdict_flipped),
            ),
            (
                "violation_set_diverged",
                WireJson::Bool(eval_summary.violation_set_diverged),
            ),
            ("per_snapshot_verdicts", WireJson::Arr(per_snap_docs)),
        ]),
    );

    let summary = if verdict == Verdict::Established {
        format!(
            "triage --compare ({}): full agreement across {} slot(s) ({})",
            req.compare_snapshots.join(" vs "),
            slots.total_slots,
            eval_summary.per_snap_verdicts[&req.compare_snapshots[0]]
                .0
                .as_str()
        )
    } else {
        format!(
            "triage --compare ({}): {} disputed slot(s) out of {}{} ({} candidate choice(s))",
            req.compare_snapshots.join(" vs "),
            slots.disputed.len(),
            slots.total_slots,
            if eval_summary.verdict_flipped {
                " [verdict flipped]"
            } else {
                ""
            },
            candidates.len()
        )
    };

    finalize_compute_outcome(
        ctx,
        Some(cache_key),
        ComputeOutcomeArgs {
            command: "triage",
            canonical_args,
            verdict,
            interrupt_kind: None,
            summary,
            findings,
            candidates,
            missing_slots: Vec::new(),
            next_actions,
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used: vec![BackendKind::BasicEval, BackendKind::Multisource],
            applicability_satisfied: true,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: true,
            caveat: "exact multi-observer snapshot agreement and verdict-impact comparison"
                .to_owned(),
            applicability_checks: Vec::new(),
            certificates,
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
            inputs_doc,
        },
    )
}
