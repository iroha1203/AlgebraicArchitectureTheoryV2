//! `compose --migrate` の候補経路選定と元の全条件による独立再検算ヘルパ。

use crate::compose::migrate_protocol::MigrateProtocolOutcome;
use archsig_ir::{CandidateEntry, IrMigration, IrMigrationClause, WireJson};
use archsig_shigure::algebra::scalar::Rat;
use archsig_shigure::ir::result::SolverOutcome;
use num_bigint::BigInt;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug)]
struct RawStepInfo {
    from_phase: Option<String>,
    to_phase: Option<String>,
    cost: Rat,
    width: u64,
    after: Vec<String>,
    touched_fields: BTreeSet<String>,
}

/// 候補経路とその復元元メタデータ。
#[derive(Clone, Debug)]
pub(crate) struct CandidatePathInfo {
    pub(crate) steps: Vec<String>,
    pub(crate) stage_assignments: Option<Vec<(usize, String)>>,
    pub(crate) concurrent_directed_steps: bool,
}

/// 候補経路とその独立再検算結果。
pub(crate) struct MigrateReevalSummary {
    pub(crate) verified: bool,
    pub(crate) failure_detail: Option<String>,
    pub(crate) doc: WireJson,
}

fn collect_raw_step_map(mig: &IrMigration) -> BTreeMap<String, RawStepInfo> {
    let mut out = BTreeMap::new();
    for cl in &mig.clauses {
        if let IrMigrationClause::Step {
            id,
            from_phase,
            to_phase,
            cost,
            width,
            after,
            changes,
            ..
        } = cl
        {
            let c_rat = cost
                .as_ref()
                .and_then(crate::compose::rat_or_int_to_rat)
                .unwrap_or_else(|| Rat::from_int(BigInt::from(1)));
            let mut touched_fields = BTreeSet::new();
            for (target, _owner_type, field) in changes {
                touched_fields.insert(format!("{target}.{field}"));
            }
            out.insert(
                id.clone(),
                RawStepInfo {
                    from_phase: from_phase.clone(),
                    to_phase: to_phase.clone(),
                    cost: c_rat,
                    width: width.unwrap_or(1),
                    after: after.clone(),
                    touched_fields,
                },
            );
        }
    }
    out
}

fn strip_noop_steps(steps: &[String]) -> Vec<String> {
    steps
        .iter()
        .filter(|s| !s.starts_with("__noop_"))
        .cloned()
        .collect()
}

fn check_after_constraints(
    steps: &[String],
    raw_steps: &BTreeMap<String, RawStepInfo>,
) -> Option<(String, String)> {
    let mut seen: BTreeSet<&str> = BTreeSet::new();
    for sid in steps {
        if let Some(st) = raw_steps.get(sid) {
            for dep in &st.after {
                if !seen.contains(dep.as_str()) {
                    return Some((sid.clone(), dep.clone()));
                }
            }
        }
        seen.insert(sid.as_str());
    }
    None
}

fn extract_candidate_path(
    opt_obj: &BTreeMap<String, String>,
    raw_steps: &BTreeMap<String, RawStepInfo>,
) -> CandidatePathInfo {
    let mut step_pairs: Vec<(usize, &str)> = opt_obj
        .iter()
        .filter_map(|(k, v)| {
            k.strip_prefix("__grp_step_")
                .and_then(|s| s.parse::<usize>().ok())
                .map(|si| (si, v.as_str()))
        })
        .collect();
    if !step_pairs.is_empty() {
        step_pairs.sort_by_key(|(si, _)| *si);
        let raw_path: Vec<String> = step_pairs.into_iter().map(|(_, s)| s.to_owned()).collect();
        return CandidatePathInfo {
            steps: strip_noop_steps(&raw_path),
            stage_assignments: None,
            concurrent_directed_steps: false,
        };
    }

    // ステージ割当モード (`step_id -> "t0", "t1", ...`) から順序付きステップ列とステージ割当を復元する。
    let mut stage_pairs: Vec<(usize, &str)> = opt_obj
        .iter()
        .filter_map(|(k, v)| {
            if !raw_steps.contains_key(k) {
                return None;
            }
            v.strip_prefix('t')
                .and_then(|s| s.parse::<usize>().ok())
                .map(|ti| (ti, k.as_str()))
        })
        .collect();
    if stage_pairs.is_empty() {
        return CandidatePathInfo {
            steps: Vec::new(),
            stage_assignments: None,
            concurrent_directed_steps: false,
        };
    }
    stage_pairs.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(b.1)));
    let mut directed_stages: BTreeSet<usize> = BTreeSet::new();
    let mut concurrent_directed_steps = false;
    for (ti, sid) in &stage_pairs {
        if let Some(st) = raw_steps.get(*sid)
            && st.from_phase.is_some()
            && st.to_phase.is_some()
            && !directed_stages.insert(*ti)
        {
            concurrent_directed_steps = true;
        }
    }
    let stage_assignments: Vec<(usize, String)> = stage_pairs
        .iter()
        .map(|(ti, s)| (*ti, (*s).to_owned()))
        .collect();
    CandidatePathInfo {
        steps: stage_pairs.into_iter().map(|(_, s)| s.to_owned()).collect(),
        stage_assignments: Some(stage_assignments),
        concurrent_directed_steps,
    }
}

/// `tree_groupoid` 出力またはプロトコル受理経路から、全条件を満たす最小コスト候補一覧を構成する。
pub(crate) fn build_migration_candidates(
    mig: &IrMigration,
    eff_max_steps: usize,
    mp_out: Option<&SolverOutcome>,
    proto_res: Option<&MigrateProtocolOutcome>,
) -> (Vec<CandidateEntry>, Vec<CandidatePathInfo>) {
    let raw_steps = collect_raw_step_map(mig);
    let mut candidate_paths: Vec<CandidatePathInfo> = Vec::new();

    if let Some(mp) = mp_out
        && let Some(mp_detail) = mp.migration_plan()
        && let Some(tg) = &mp_detail.tree_groupoid
        && !tg.optimal_objects.is_empty()
    {
        let mut extracted_paths: Vec<(CandidatePathInfo, &BTreeMap<String, String>)> = Vec::new();
        for opt_obj in &tg.optimal_objects {
            let path_info = extract_candidate_path(opt_obj, &raw_steps);
            extracted_paths.push((path_info, opt_obj));
        }

        let all_match_proto = proto_res.is_none_or(|pr| {
            let valid_set: BTreeSet<&Vec<String>> = pr.valid_step_sequences.iter().collect();
            extracted_paths.iter().all(|(p, _)| {
                !p.concurrent_directed_steps
                    && valid_set.contains(&p.steps)
                    && !pr.rejected_step_sequences.contains(&p.steps)
            })
        });

        if all_match_proto {
            let mut entries = Vec::with_capacity(extracted_paths.len());
            for (idx, (path_info, opt_obj)) in extracted_paths.into_iter().enumerate() {
                let cost_str = tg.min_total_cost.clone();
                let path_steps = &path_info.steps;
                let payload = if idx == 0 {
                    mp.to_json()
                } else {
                    WireJson::obj([
                        (
                            "optimal_path",
                            WireJson::Arr(path_steps.iter().cloned().map(WireJson::Str).collect()),
                        ),
                        (
                            "assignment",
                            WireJson::Obj(
                                opt_obj
                                    .iter()
                                    .map(|(k, v)| (k.clone(), WireJson::Str(v.clone())))
                                    .collect(),
                            ),
                        ),
                        (
                            "min_total_cost",
                            cost_str.clone().map_or(WireJson::Null, WireJson::Str),
                        ),
                    ])
                };
                let label = if path_steps.is_empty() {
                    format!("migration `{}` optimal assignment #{}", mig.qname, idx)
                } else {
                    format!(
                        "migration `{}` path #{}: {} (cost={})",
                        mig.qname,
                        idx,
                        path_steps.join(" -> "),
                        cost_str.as_deref().unwrap_or("?")
                    )
                };
                candidate_paths.push(path_info);
                entries.push(CandidateEntry {
                    index: idx,
                    kind: "migration_plan".to_owned(),
                    label,
                    cost: cost_str,
                    payload,
                });
            }
            return (entries, candidate_paths);
        }
    }

    // 共通ステップの交差組合せ等で tree_groupoid がプロトコル外経路を出した場合、
    // プロトコル受理済み経路集合から直接厳密最小コスト経路群を選出する。
    if let Some(pr) = proto_res
        && !pr.valid_step_sequences.is_empty()
    {
        let mut scored: Vec<(Rat, Vec<String>)> = Vec::new();
        for seq in &pr.valid_step_sequences {
            if seq.len() > eff_max_steps || pr.rejected_step_sequences.contains(seq) {
                continue;
            }
            if check_after_constraints(seq, &raw_steps).is_some() {
                continue;
            }
            let mut total = Rat::zero();
            let mut ok = true;
            for sid in seq {
                if let Some(st) = raw_steps.get(sid) {
                    if let Some(mw) = mig.max_concurrent_changes
                        && st.width > mw
                    {
                        ok = false;
                        break;
                    }
                    total = total + st.cost.clone();
                } else {
                    ok = false;
                    break;
                }
            }
            if ok {
                scored.push((total, seq.clone()));
            }
        }
        if let Some(min_cost) = scored.iter().map(|(c, _)| c).min().cloned() {
            let mut best: Vec<Vec<String>> = scored
                .into_iter()
                .filter(|(c, _)| *c == min_cost)
                .map(|(_, seq)| seq)
                .collect();
            best.sort();
            best.dedup();
            let cost_str = min_cost.to_string();
            let mut entries = Vec::with_capacity(best.len());
            for (idx, path_steps) in best.into_iter().enumerate() {
                let label = format!(
                    "migration `{}` path #{}: {} (cost={})",
                    mig.qname,
                    idx,
                    path_steps.join(" -> "),
                    cost_str
                );
                let payload = WireJson::obj([
                    (
                        "optimal_path",
                        WireJson::Arr(path_steps.iter().cloned().map(WireJson::Str).collect()),
                    ),
                    ("min_total_cost", WireJson::Str(cost_str.clone())),
                ]);
                candidate_paths.push(CandidatePathInfo {
                    steps: path_steps,
                    stage_assignments: None,
                    concurrent_directed_steps: false,
                });
                entries.push(CandidateEntry {
                    index: idx,
                    kind: "migration_plan".to_owned(),
                    label,
                    cost: Some(cost_str.clone()),
                    payload,
                });
            }
            return (entries, candidate_paths);
        }
    }

    // プロトコル制約があるにもかかわらず受理済み経路を 1 本も構成できなかった場合は、
    // 空経路ダミー候補へフォールバックせず空集合を返して再検算で fail-closed にする。
    if proto_res.is_some() {
        return (Vec::new(), Vec::new());
    }

    if let Some(mp) = mp_out {
        return (
            vec![CandidateEntry {
                index: 0,
                kind: "migration_plan".to_owned(),
                label: format!(
                    "migration `{}` verified with max_steps={} (auto tree decomposition + state graph + transfer)",
                    mig.qname, eff_max_steps
                ),
                cost: None,
                payload: mp.to_json(),
            }],
            vec![CandidatePathInfo {
                steps: Vec::new(),
                stage_assignments: None,
                concurrent_directed_steps: false,
            }],
        );
    }

    (Vec::new(), Vec::new())
}

pub(crate) struct MigrateReevalArgs<'a> {
    pub(crate) mig: &'a IrMigration,
    pub(crate) start_phase: Option<&'a str>,
    pub(crate) end_phase: Option<&'a str>,
    pub(crate) eff_max_steps: usize,
    pub(crate) candidates: &'a [CandidateEntry],
    pub(crate) candidate_paths: &'a [CandidatePathInfo],
    pub(crate) mp_out: Option<&'a SolverOutcome>,
    pub(crate) proto_res: Option<&'a MigrateProtocolOutcome>,
    pub(crate) established: bool,
    pub(crate) requires_phase_path: bool,
}

/// 元の `IrMigration` の全制約（ステップ数・同時変更幅・順序・連結性・費用和・プロトコル受理/非重複・
/// 下位ソルバの再評価フラグ）で出力候補を独立に再検算する。
pub(crate) fn reevaluate_migration_outcome(args: &MigrateReevalArgs<'_>) -> MigrateReevalSummary {
    let MigrateReevalArgs {
        mig,
        start_phase,
        end_phase,
        eff_max_steps,
        candidates,
        candidate_paths,
        mp_out,
        proto_res,
        established,
        requires_phase_path,
    } = *args;
    let raw_steps = collect_raw_step_map(mig);
    let mut mp_blocks_ok = true;
    if let Some(mp) = mp_out
        && let Some(det) = mp.migration_plan()
    {
        if let Some(nb) = &det.named_bridges {
            mp_blocks_ok &= nb.reeval_verified;
        }
        if let Some(sg) = &det.state_graph {
            mp_blocks_ok &= sg.reeval_verified;
        }
        if let Some(tg) = &det.tree_groupoid {
            mp_blocks_ok &= tg.reeval_verified;
        }
    }

    if !established {
        let no_candidates = candidates.is_empty();
        let proto_refuted = proto_res.is_some_and(|pr| {
            matches!(
                pr.outcome.verdict,
                archsig_shigure::ir::result::Verdict::Refuted
            )
        });
        let mp_refuted = mp_out.is_some_and(|mp| {
            matches!(mp.verdict, archsig_shigure::ir::result::Verdict::Refuted)
                && mp.empty_witness.as_ref().is_none_or(|ew| ew.verified)
        });
        let refutation_verified =
            no_candidates && (proto_refuted || mp_refuted || mp_out.is_none());
        let doc = WireJson::obj([
            ("checked", WireJson::Bool(true)),
            ("mode", WireJson::Str("refutation_check".to_owned())),
            ("candidates_checked", WireJson::Nat(0)),
            ("refutation_verified", WireJson::Bool(refutation_verified)),
        ]);
        return MigrateReevalSummary {
            verified: refutation_verified,
            failure_detail: None,
            doc,
        };
    }

    if candidates.is_empty() || candidates.len() != candidate_paths.len() {
        let detail = "established migration produced no verifiable candidates".to_owned();
        return MigrateReevalSummary {
            verified: false,
            failure_detail: Some(detail.clone()),
            doc: WireJson::obj([
                ("checked", WireJson::Bool(true)),
                ("all_candidates_valid", WireJson::Bool(false)),
                ("failure", WireJson::Str(detail)),
            ]),
        };
    }

    let proto_valid_set: Option<BTreeSet<&Vec<String>>> =
        proto_res.map(|pr| pr.valid_step_sequences.iter().collect());
    let mut overlap_count = 0usize;
    let mut checked_path_candidates = 0usize;

    for (cand, path_info) in candidates.iter().zip(candidate_paths.iter()) {
        let path = &path_info.steps;
        if path_info.concurrent_directed_steps {
            return fail_reeval(
                format!(
                    "migration candidate `{}` schedules multiple directed phase steps at the same stage",
                    cand.label
                ),
                checked_path_candidates,
                overlap_count,
            );
        }
        if path.is_empty() {
            if let Some(pr) = proto_res
                && (pr.rejected_step_sequences.contains(path)
                    || proto_valid_set
                        .as_ref()
                        .is_some_and(|vset| !vset.contains(path)))
            {
                return fail_reeval(
                    format!(
                        "migration candidate `{}` has an empty step sequence not accepted by protocol constraints",
                        cand.label
                    ),
                    checked_path_candidates,
                    overlap_count,
                );
            }
            if raw_steps
                .iter()
                .any(|(_, st)| st.from_phase.is_none() && st.to_phase.is_none())
            {
                return fail_reeval(
                    format!(
                        "migration candidate `{}` omits declared undirected step(s)",
                        cand.label
                    ),
                    checked_path_candidates,
                    overlap_count,
                );
            }
            if requires_phase_path && start_phase != end_phase {
                return fail_reeval(
                    format!(
                        "migration candidate `{}` has no verifiable step sequence despite directed phase or protocol constraints",
                        cand.label
                    ),
                    checked_path_candidates,
                    overlap_count,
                );
            }
            // ブリッジ・スケジュール型（経路列なし）は下位ソルバの reeval_verified に従う。
            if !mp_blocks_ok {
                let detail = format!(
                    "migration candidate `{}` failed underlying migration_plan reevaluation",
                    cand.label
                );
                return MigrateReevalSummary {
                    verified: false,
                    failure_detail: Some(detail.clone()),
                    doc: WireJson::obj([
                        ("checked", WireJson::Bool(true)),
                        ("all_candidates_valid", WireJson::Bool(false)),
                        ("failure", WireJson::Str(detail)),
                    ]),
                };
            }
            continue;
        }
        checked_path_candidates += 1;

        let mut stage_cost_offset: Option<u64> = None;
        if let Some(stages) = &path_info.stage_assignments {
            let mut stage_of: BTreeMap<&str, usize> = BTreeMap::new();
            let mut per_stage_width: BTreeMap<usize, u64> = BTreeMap::new();
            let mut per_stage_fields: BTreeMap<usize, BTreeSet<String>> = BTreeMap::new();
            let mut offset_sum: u64 = 0;
            for (ti, sid) in stages {
                if *ti >= eff_max_steps {
                    return fail_reeval(
                        format!(
                            "candidate step `{sid}` assigned to stage t{ti} exceeds max_steps={eff_max_steps}"
                        ),
                        checked_path_candidates,
                        overlap_count,
                    );
                }
                let Some(st) = raw_steps.get(sid) else {
                    return fail_reeval(
                        format!(
                            "candidate step `{sid}` not declared in migration `{}`",
                            mig.qname
                        ),
                        checked_path_candidates,
                        overlap_count,
                    );
                };
                stage_of.insert(sid.as_str(), *ti);
                offset_sum = offset_sum.saturating_add(*ti as u64);
                let w_entry = per_stage_width.entry(*ti).or_insert(0);
                *w_entry = w_entry.saturating_add(st.width);
                if let Some(mw) = mig.max_concurrent_changes
                    && *w_entry > mw
                {
                    return fail_reeval(
                        format!(
                            "candidate stage t{ti} total width {} exceeds max_concurrent_changes={mw}",
                            *w_entry
                        ),
                        checked_path_candidates,
                        overlap_count,
                    );
                }
                let f_entry = per_stage_fields.entry(*ti).or_default();
                for tf in &st.touched_fields {
                    if !f_entry.insert(tf.clone()) {
                        return fail_reeval(
                            format!(
                                "candidate stage t{ti} concurrently modifies shared field `{tf}`"
                            ),
                            checked_path_candidates,
                            overlap_count,
                        );
                    }
                }
            }
            for (ti, sid) in stages {
                if let Some(st) = raw_steps.get(sid) {
                    for dep in &st.after {
                        if stage_of
                            .get(dep.as_str())
                            .is_none_or(|&dep_ti| dep_ti >= *ti)
                        {
                            return fail_reeval(
                                format!(
                                    "candidate step `{sid}` at stage t{ti} violates ordering constraint `after {dep}`"
                                ),
                                checked_path_candidates,
                                overlap_count,
                            );
                        }
                    }
                }
            }
            stage_cost_offset = Some(offset_sum);
        } else {
            if path.len() > eff_max_steps {
                let detail = format!(
                    "candidate `{}` length {} exceeds max_steps={eff_max_steps}",
                    path.join(" -> "),
                    path.len()
                );
                return fail_reeval(detail, checked_path_candidates, overlap_count);
            }
            if let Some((sid, dep)) = check_after_constraints(path, &raw_steps) {
                return fail_reeval(
                    format!(
                        "candidate step `{sid}` violates ordering constraint `after {dep}` in `{}`",
                        path.join(" -> ")
                    ),
                    checked_path_candidates,
                    overlap_count,
                );
            }
        }

        let mut cur_phase = start_phase.map(str::to_owned);
        let mut total_cost = Rat::zero();
        let mut covered_steps: BTreeSet<&str> = BTreeSet::new();
        for sid in path {
            covered_steps.insert(sid.as_str());
            let Some(st) = raw_steps.get(sid) else {
                return fail_reeval(
                    format!(
                        "candidate step `{sid}` not declared in migration `{}`",
                        mig.qname
                    ),
                    checked_path_candidates,
                    overlap_count,
                );
            };
            if let Some(mw) = mig.max_concurrent_changes
                && st.width > mw
            {
                return fail_reeval(
                    format!(
                        "candidate step `{sid}` width {} exceeds max_concurrent_changes={mw}",
                        st.width
                    ),
                    checked_path_candidates,
                    overlap_count,
                );
            }
            if let (Some(expected_from), Some(actual_from)) = (&cur_phase, &st.from_phase)
                && expected_from != actual_from
            {
                return fail_reeval(
                    format!(
                        "candidate step `{sid}` starts at phase `{actual_from}`, expected `{expected_from}`"
                    ),
                    checked_path_candidates,
                    overlap_count,
                );
            }
            if let Some(to) = &st.to_phase {
                cur_phase = Some(to.clone());
            }
            total_cost = total_cost + st.cost.clone();
        }
        for (req_sid, st) in &raw_steps {
            if st.from_phase.is_none()
                && st.to_phase.is_none()
                && !covered_steps.contains(req_sid.as_str())
            {
                return fail_reeval(
                    format!(
                        "candidate omits declared undirected step `{req_sid}` of migration `{}`",
                        mig.qname
                    ),
                    checked_path_candidates,
                    overlap_count,
                );
            }
        }
        if requires_phase_path
            && let (Some(expected_end), Some(actual_end)) = (end_phase, cur_phase.as_deref())
            && expected_end != actual_end
        {
            return fail_reeval(
                format!("candidate ends at phase `{actual_end}`, expected `{expected_end}`"),
                checked_path_candidates,
                overlap_count,
            );
        }
        let expected_cost = match stage_cost_offset {
            Some(off) => total_cost.clone() + Rat::from_int(BigInt::from(off)),
            None => total_cost.clone(),
        };
        if let Some(reported_cost) = &cand.cost
            && reported_cost != &expected_cost.to_string()
        {
            return fail_reeval(
                format!(
                    "candidate `{}` reported cost `{reported_cost}` != recomputed `{expected_cost}`",
                    path.join(" -> ")
                ),
                checked_path_candidates,
                overlap_count,
            );
        }
        if let Some(pr) = proto_res {
            if pr.rejected_step_sequences.contains(path) {
                overlap_count += 1;
                return fail_reeval(
                    format!(
                        "candidate `{}` overlaps protocol rejected_candidates",
                        path.join(" -> ")
                    ),
                    checked_path_candidates,
                    overlap_count,
                );
            }
            if let Some(ref vset) = proto_valid_set
                && !vset.contains(path)
            {
                return fail_reeval(
                    format!(
                        "candidate `{}` is not in protocol-verified valid_paths",
                        path.join(" -> ")
                    ),
                    checked_path_candidates,
                    overlap_count,
                );
            }
        }
    }

    let verified = mp_blocks_ok;
    let failure_detail = (!verified)
        .then(|| "underlying migration_plan block reevaluation flag was false".to_owned());
    let doc = WireJson::obj([
        ("checked", WireJson::Bool(true)),
        ("candidates_checked", WireJson::Nat(candidates.len() as u64)),
        (
            "path_candidates_checked",
            WireJson::Nat(checked_path_candidates as u64),
        ),
        (
            "protocol_overlap_count",
            WireJson::Nat(overlap_count as u64),
        ),
        ("mp_blocks_reeval_verified", WireJson::Bool(mp_blocks_ok)),
        ("all_candidates_valid", WireJson::Bool(verified)),
    ]);
    MigrateReevalSummary {
        verified,
        failure_detail,
        doc,
    }
}

fn fail_reeval(detail: String, checked: usize, overlap_count: usize) -> MigrateReevalSummary {
    MigrateReevalSummary {
        verified: false,
        failure_detail: Some(detail.clone()),
        doc: WireJson::obj([
            ("checked", WireJson::Bool(true)),
            ("candidates_checked", WireJson::Nat(checked as u64)),
            (
                "protocol_overlap_count",
                WireJson::Nat(overlap_count as u64),
            ),
            ("all_candidates_valid", WireJson::Bool(false)),
            ("failure", WireJson::Str(detail)),
        ]),
    }
}
