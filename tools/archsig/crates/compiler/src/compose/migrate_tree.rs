//! `compose --migrate` 用自動木分解＋最適経路 groupoid 生成（定理 E.6）。

use archsig_ir::{IrMigration, IrMigrationClause, IrResult, ResourceLimitInfo};
use archsig_shigure::algebra::scalar::Rat;
use archsig_shigure::ir::migration_plan::{
    GroupoidStateIsoSpec, GroupoidStepMorSpec, TreeBagSpec, TreeCostEntrySpec, TreeCostFnSpec,
    TreeEdgeSpec, TreeGroupoidAlgoSpec, TreeGroupoidSpec, TreeRelationSpec, TreeVarSpec,
};
use num_bigint::BigInt;
use std::collections::{BTreeMap, BTreeSet};

struct StepScheduleItem {
    id: String,
    after: Vec<String>,
    touched_fields: BTreeSet<String>,
    cost: Option<Rat>,
    width: u64,
}

pub(crate) type TreeGroupoidBuild =
    Result<Option<TreeGroupoidSpec>, (Option<ResourceLimitInfo>, String)>;

/// `migration` 宣言内の `phase` / `step` / `bridge` / `after` / `cost` の相互作用ハイパーグラフから
/// 最小次数（fill-in）木分解 `(bags, tree_edges)` と `TreeGroupoidSpec` を自動構築する。
pub(crate) fn build_auto_tree_groupoid(
    mig: &IrMigration,
    steps: usize,
    max_enum_points: usize,
    start_phase_opt: Option<&str>,
    end_phase_opt: Option<&str>,
    excluded_steps: &BTreeSet<String>,
) -> IrResult<TreeGroupoidBuild> {
    let mut phase_names: Vec<String> = Vec::new();
    let mut step_items: Vec<StepScheduleItem> = Vec::new();
    let mut directed_steps: Vec<(String, String, String, Rat)> = Vec::new();
    let mut bridge_pairs: Vec<(String, String, String)> = Vec::new();

    for cl in &mig.clauses {
        match cl {
            IrMigrationClause::Phase { id, .. } => {
                if !phase_names.contains(id) {
                    phase_names.push(id.clone());
                }
            }
            IrMigrationClause::Bridge {
                id, left, right, ..
            } => {
                bridge_pairs.push((id.clone(), left.clone(), right.clone()));
            }
            IrMigrationClause::Step {
                id,
                from_phase,
                to_phase,
                cost,
                width,
                after,
                changes,
                ..
            } => {
                if excluded_steps.contains(id) {
                    continue;
                }
                let c_rat = cost.as_ref().and_then(crate::compose::rat_or_int_to_rat);
                let mut touched_fields = BTreeSet::new();
                for (target, _owner_type, field) in changes {
                    touched_fields.insert(format!("{target}.{field}"));
                }
                step_items.push(StepScheduleItem {
                    id: id.clone(),
                    after: after.clone(),
                    touched_fields,
                    cost: c_rat.clone(),
                    width: width.unwrap_or(1),
                });
                if let (Some(fp), Some(tp)) = (from_phase, to_phase) {
                    directed_steps.push((
                        id.clone(),
                        fp.clone(),
                        tp.clone(),
                        c_rat.unwrap_or_else(|| Rat::from_int(BigInt::from(1))),
                    ));
                }
            }
            _ => {}
        }
    }

    let mut explicit_after_map: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for cl in &mig.clauses {
        if let IrMigrationClause::Step { id, after, .. } = cl
            && !excluded_steps.contains(id)
            && !after.is_empty()
        {
            explicit_after_map.insert(id.clone(), after.clone());
        }
    }
    let has_explicit_after = !explicit_after_map.is_empty();
    let has_branching_dag = {
        let mut out_targets: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
        for (_, fp, tp, _) in &directed_steps {
            out_targets
                .entry(fp.as_str())
                .or_default()
                .insert(tp.as_str());
        }
        out_targets.values().any(|s| s.len() > 1)
    };

    let after_topologically_implied = !has_explicit_after
        || (has_branching_dag
            && !phase_names.is_empty()
            && all_after_topologically_implied(
                &phase_names,
                &directed_steps,
                &explicit_after_map,
                start_phase_opt,
            ));

    if after_topologically_implied && !directed_steps.is_empty() && phase_names.len() >= 2 {
        let enum_cap = max_enum_points.max(1);
        return Ok(build_phase_path_groupoid(
            &phase_names,
            &directed_steps,
            &explicit_after_map,
            steps,
            max_enum_points,
            start_phase_opt,
            end_phase_opt,
        )
        .map(Some)
        .map_err(|detail| {
            (
                Some(ResourceLimitInfo::new(
                    "max_enum_points",
                    enum_cap as u64,
                    steps.max(1) as u64,
                )),
                detail,
            )
        }));
    }

    if step_items.is_empty() && bridge_pairs.is_empty() {
        return Ok(Ok(None));
    }

    // 変数集合を構築（ステップ変数またはフェーズ/ブリッジ単位）
    let mut var_names: Vec<String> = step_items.iter().map(|s| s.id.clone()).collect();
    for (_, l, r) in &bridge_pairs {
        if !var_names.contains(l) {
            var_names.push(l.clone());
        }
        if !var_names.contains(r) {
            var_names.push(r.clone());
        }
    }
    if var_names.is_empty() {
        var_names = phase_names;
    }
    if var_names.is_empty() {
        return Ok(Ok(None));
    }

    let eff_steps = steps.max(1);
    let enum_cap = max_enum_points.max(1);
    if eff_steps > enum_cap {
        return Ok(Err((
            Some(ResourceLimitInfo::new(
                "max_enum_points",
                enum_cap as u64,
                eff_steps as u64,
            )),
            format!(
                "tree_groupoid stage steps {eff_steps} exceeds max_enum_points={max_enum_points}"
            ),
        )));
    }
    let stage_dom: Vec<String> = (0..eff_steps).map(|s| format!("t{s}")).collect();
    let vars: Vec<TreeVarSpec> = var_names
        .iter()
        .map(|v| TreeVarSpec {
            id: v.clone(),
            domain: stage_dom.clone(),
        })
        .collect();
    let var_idx: BTreeMap<&str, usize> = var_names
        .iter()
        .enumerate()
        .map(|(i, v)| (v.as_str(), i))
        .collect();

    // 相互作用ハイパー辺: bridge / step.after
    let mut hyperedges: Vec<Vec<usize>> = Vec::new();
    let mut relations = Vec::new();
    for (bid, l, r) in &bridge_pairs {
        if let (Some(&il), Some(&ir_i)) = (var_idx.get(l.as_str()), var_idx.get(r.as_str()))
            && il != ir_i
        {
            hyperedges.push(vec![il, ir_i]);
            let mut tuples = Vec::new();
            for sl in &stage_dom {
                for sr in &stage_dom {
                    tuples.push(vec![sl.clone(), sr.clone()]);
                }
            }
            relations.push(TreeRelationSpec {
                id: format!("rel_{bid}"),
                vars: vec![l.clone(), r.clone()],
                tuples,
            });
        }
    }

    for st in &step_items {
        let si = var_idx[st.id.as_str()];
        for dep in &st.after {
            if let Some(&di) = var_idx.get(dep.as_str()) {
                if di != si {
                    hyperedges.push(vec![di, si]);
                    let mut tuples = Vec::new();
                    for ti in 0..eff_steps {
                        for tj in (ti + 1)..eff_steps {
                            tuples.push(vec![stage_dom[ti].clone(), stage_dom[tj].clone()]);
                        }
                    }
                    relations.push(TreeRelationSpec {
                        id: format!("ord_{dep}_{}", st.id),
                        vars: vec![dep.clone(), st.id.clone()],
                        tuples,
                    });
                }
            } else {
                // 依存先ステップが幅超過やプロトコル拒否等で除外された場合、本ステップも実行不能（Refuted）とする。
                relations.push(TreeRelationSpec {
                    id: format!("unsat_after_{dep}_{}", st.id),
                    vars: vec![st.id.clone()],
                    tuples: Vec::new(),
                });
            }
        }
    }

    // 同一 `{target}.{field}` を変更するステップ同士、または同時実行で `max_concurrent_changes` を超える
    // ステップ対は同一ステージ実行不可（`ti != tj`）。
    let max_width = mig.max_concurrent_changes;
    let mut pairwise_mutex: BTreeSet<(usize, usize)> = BTreeSet::new();
    for i in 0..step_items.len() {
        for j in (i + 1)..step_items.len() {
            let has_shared = step_items[i]
                .touched_fields
                .iter()
                .any(|tf| step_items[j].touched_fields.contains(tf));
            let exceeds_pair_width = max_width
                .is_some_and(|mw| step_items[i].width.saturating_add(step_items[j].width) > mw);
            if !has_shared && !exceeds_pair_width {
                continue;
            }
            pairwise_mutex.insert((i, j));
            let si = var_idx[step_items[i].id.as_str()];
            let sj = var_idx[step_items[j].id.as_str()];
            if si == sj {
                continue;
            }
            hyperedges.push(vec![si, sj]);
            let mut tuples = Vec::new();
            for ti in 0..eff_steps {
                for tj in 0..eff_steps {
                    if ti != tj {
                        tuples.push(vec![stage_dom[ti].clone(), stage_dom[tj].clone()]);
                    }
                }
            }
            let rel_prefix = if has_shared { "mutex" } else { "width_mutex" };
            relations.push(TreeRelationSpec {
                id: format!("{rel_prefix}_{}_{}", step_items[i].id, step_items[j].id),
                vars: vec![step_items[i].id.clone(), step_items[j].id.clone()],
                tuples,
            });
        }
    }

    // 3 ステップ以上の同時割当で `max_concurrent_changes` を超過する極小部分集合に対し、
    // 全要素が同一ステージへ集約される割当を禁止する関係制約を追加する。
    if let Some(mw) = max_width
        && step_items.len() >= 3
    {
        let widths: Vec<u64> = step_items.iter().map(|s| s.width).collect();
        let max_covers = max_enum_points.max(64);
        let covers = match collect_minimal_width_covers(&widths, &pairwise_mutex, mw, max_covers) {
            Ok(c) => c,
            Err(msg) => {
                return Ok(Err((
                    Some(ResourceLimitInfo::new(
                        "max_enum_points",
                        max_covers as u64,
                        (max_covers + 1) as u64,
                    )),
                    msg,
                )));
            }
        };
        let enum_cap = max_enum_points.max(1);
        for (c_idx, subset) in covers.into_iter().enumerate() {
            let k = subset.len();
            let total_tuples = eff_steps.checked_pow(k as u32);
            if total_tuples.is_none_or(|n| n > enum_cap) {
                return Ok(Err((
                    Some(ResourceLimitInfo::new(
                        "max_enum_points",
                        enum_cap as u64,
                        total_tuples.unwrap_or(usize::MAX) as u64,
                    )),
                    format!(
                        "tree_groupoid stage width cover relation ({eff_steps}^{k}) exceeds max_enum_points={max_enum_points}"
                    ),
                )));
            }
            let edge_vars: Vec<usize> = subset
                .iter()
                .map(|&si| var_idx[step_items[si].id.as_str()])
                .collect();
            let var_names_sub: Vec<String> =
                subset.iter().map(|&si| step_items[si].id.clone()).collect();
            let mut tuples = Vec::new();
            let mut cur_tuple = vec![0usize; k];
            enumerate_non_constant_stage_tuples(
                0,
                eff_steps,
                &stage_dom,
                &mut cur_tuple,
                &mut tuples,
            );
            hyperedges.push(edge_vars);
            relations.push(TreeRelationSpec {
                id: format!("width_cover_{c_idx}"),
                vars: var_names_sub,
                tuples,
            });
        }
    }

    let mut cost_fns = Vec::new();
    for st in &step_items {
        let sid = &st.id;
        let c_opt = &st.cost;
        let base_c = c_opt
            .clone()
            .unwrap_or_else(|| Rat::from_int(BigInt::from(1)));
        let entries: Vec<TreeCostEntrySpec> = stage_dom
            .iter()
            .enumerate()
            .map(|(ti, val)| TreeCostEntrySpec {
                tuple: vec![val.clone()],
                cost: base_c.clone() + Rat::from_int(BigInt::from(ti as i64)),
            })
            .collect();
        cost_fns.push(TreeCostFnSpec {
            id: format!("cost_{sid}"),
            vars: vec![sid.clone()],
            default_cost: Some(base_c),
            entries,
        });
    }

    // 最小次数貪欲消去法による木分解 (bags, tree_edges)
    let (bags, tree_edges) = compute_greedy_tree_decomposition(&var_names, &hyperedges);

    Ok(Ok(Some(TreeGroupoidSpec {
        steps: eff_steps,
        vars,
        relations,
        cost_fns,
        bags,
        tree_edges,
        groupoid: None,
    })))
}

fn compute_greedy_tree_decomposition(
    var_names: &[String],
    hyperedges: &[Vec<usize>],
) -> (Vec<TreeBagSpec>, Vec<TreeEdgeSpec>) {
    let n = var_names.len();
    let mut adj: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); n];
    for he in hyperedges {
        for &u in he {
            for &v in he {
                if u != v {
                    adj[u].insert(v);
                }
            }
        }
    }

    let mut active: BTreeSet<usize> = (0..n).collect();
    let mut raw_bags: Vec<BTreeSet<usize>> = Vec::with_capacity(n);
    let mut elim_parent_hint: Vec<Option<usize>> = Vec::with_capacity(n);
    let mut eliminated_at: Vec<Option<usize>> = vec![None; n];

    while !active.is_empty() {
        let chosen = active
            .iter()
            .copied()
            .min_by_key(|&v| {
                let deg = adj[v].iter().filter(|u| active.contains(u)).count();
                (deg, v)
            })
            .unwrap_or(0);
        let nbrs: Vec<usize> = adj[chosen]
            .iter()
            .copied()
            .filter(|u| active.contains(u))
            .collect();
        let mut bag: BTreeSet<usize> = BTreeSet::from([chosen]);
        for &u in &nbrs {
            bag.insert(u);
        }
        // フィルイン辺追加（近傍同士をクリーク化）
        for i in 0..nbrs.len() {
            for j in (i + 1)..nbrs.len() {
                let a = nbrs[i];
                let b = nbrs[j];
                adj[a].insert(b);
                adj[b].insert(a);
            }
        }
        let bag_idx = raw_bags.len();
        raw_bags.push(bag);
        elim_parent_hint.push(nbrs.first().copied());
        eliminated_at[chosen] = Some(bag_idx);
        active.remove(&chosen);
    }

    let bags: Vec<TreeBagSpec> = raw_bags
        .iter()
        .enumerate()
        .map(|(bi, set)| TreeBagSpec {
            id: format!("bag_{bi}"),
            vars: set.iter().map(|&vi| var_names[vi].clone()).collect(),
        })
        .collect();

    // 消去時に隣接した頂点が後続のどの bag で消去されたかへ木辺を張り、連結性を保証
    let mut tree_edges = Vec::new();
    for bi in 0..raw_bags.len().saturating_sub(1) {
        let target = elim_parent_hint[bi]
            .and_then(|u| eliminated_at[u])
            .filter(|&tb| tb != bi)
            .unwrap_or(bi + 1);
        tree_edges.push(TreeEdgeSpec {
            a: bags[bi].id.clone(),
            b: bags[target].id.clone(),
        });
    }

    (bags, tree_edges)
}

#[derive(Clone)]
struct DirectedEdge {
    id: String,
    from: String,
    to: String,
    cost: Rat,
}

fn has_after_cycle(after_map: &BTreeMap<String, Vec<String>>) -> bool {
    let mut state: BTreeMap<&str, u8> = BTreeMap::new();
    fn dfs<'a>(
        u: &'a str,
        after_map: &'a BTreeMap<String, Vec<String>>,
        state: &mut BTreeMap<&'a str, u8>,
    ) -> bool {
        state.insert(u, 1);
        if let Some(deps) = after_map.get(u) {
            for d in deps {
                match state.get(d.as_str()).copied().unwrap_or(0) {
                    1 => return true,
                    0 => {
                        if dfs(d.as_str(), after_map, state) {
                            return true;
                        }
                    }
                    _ => {}
                }
            }
        }
        state.insert(u, 2);
        false
    }
    for k in after_map.keys() {
        if state.get(k.as_str()).copied().unwrap_or(0) == 0
            && dfs(k.as_str(), after_map, &mut state)
        {
            return true;
        }
    }
    false
}

fn all_after_topologically_implied(
    phase_names: &[String],
    directed_steps: &[(String, String, String, Rat)],
    explicit_after_map: &BTreeMap<String, Vec<String>>,
    start_phase_opt: Option<&str>,
) -> bool {
    let start = start_phase_opt.unwrap_or(phase_names[0].as_str());
    let step_from: BTreeMap<&str, &str> = directed_steps
        .iter()
        .map(|(id, fp, _, _)| (id.as_str(), fp.as_str()))
        .collect();
    for (step_id, deps) in explicit_after_map {
        let Some(&target_phase) = step_from.get(step_id.as_str()) else {
            return false;
        };
        for dep_id in deps {
            // Check whether `target_phase` is reachable from `start` without traversing `dep_id`.
            let mut visited: BTreeSet<&str> = BTreeSet::new();
            let mut queue: std::collections::VecDeque<&str> = std::collections::VecDeque::new();
            visited.insert(start);
            queue.push_back(start);
            while let Some(cur) = queue.pop_front() {
                if cur == target_phase {
                    return false;
                }
                for (eid, fp, tp, _) in directed_steps {
                    if eid == dep_id {
                        continue;
                    }
                    if fp.as_str() == cur && visited.insert(tp.as_str()) {
                        queue.push_back(tp.as_str());
                    }
                }
            }
        }
    }
    true
}

fn build_phase_path_groupoid(
    phase_names: &[String],
    directed_steps: &[(String, String, String, Rat)],
    explicit_after_map: &BTreeMap<String, Vec<String>>,
    steps: usize,
    max_enum_points: usize,
    start_phase_opt: Option<&str>,
    end_phase_opt: Option<&str>,
) -> Result<TreeGroupoidSpec, String> {
    let eff_steps = steps.max(1);
    if eff_steps > max_enum_points.max(1) {
        return Err(format!(
            "tree_groupoid stage steps {eff_steps} exceeds max_enum_points={max_enum_points}"
        ));
    }
    let start = start_phase_opt
        .map(str::to_owned)
        .unwrap_or_else(|| phase_names[0].clone());
    let goal = end_phase_opt
        .map(str::to_owned)
        .unwrap_or_else(|| phase_names[phase_names.len() - 1].clone());

    let mut all_phases: BTreeSet<String> = phase_names.iter().cloned().collect();
    all_phases.insert(start.clone());
    all_phases.insert(goal.clone());
    for (_, f, t, _) in directed_steps {
        all_phases.insert(f.clone());
        all_phases.insert(t.clone());
    }

    let after_cyclic = has_after_cycle(explicit_after_map);
    let noop_id = format!("__noop_{goal}");
    let mut edges: Vec<DirectedEdge> = if after_cyclic {
        Vec::new()
    } else {
        directed_steps
            .iter()
            .map(|(id, f, t, c)| DirectedEdge {
                id: id.clone(),
                from: f.clone(),
                to: t.clone(),
                cost: c.clone(),
            })
            .collect()
    };
    if !after_cyclic && (eff_steps > 1 || start == goal) {
        edges.push(DirectedEdge {
            id: noop_id.clone(),
            from: goal.clone(),
            to: goal.clone(),
            cost: Rat::zero(),
        });
    }

    // 前向き到達可能集合 fwd[k] と後ろ向き到達可能集合 bwd[k] を計算し、ステージ別にドメインを枝刈りする。
    let mut fwd: Vec<BTreeSet<String>> = vec![BTreeSet::new(); eff_steps + 1];
    fwd[0].insert(start.clone());
    for k in 0..eff_steps {
        for e in &edges {
            if fwd[k].contains(&e.from) {
                fwd[k + 1].insert(e.to.clone());
            }
        }
    }
    let mut bwd: Vec<BTreeSet<String>> = vec![BTreeSet::new(); eff_steps + 1];
    bwd[eff_steps].insert(goal.clone());
    for k in (0..eff_steps).rev() {
        for e in &edges {
            if bwd[k + 1].contains(&e.to) {
                bwd[k].insert(e.from.clone());
            }
        }
    }

    let mut step_doms: Vec<Vec<String>> = Vec::with_capacity(eff_steps);
    for k in 0..eff_steps {
        let dom: Vec<String> = edges
            .iter()
            .filter(|e| fwd[k].contains(&e.from) && bwd[k + 1].contains(&e.to))
            .map(|e| e.id.clone())
            .collect();
        step_doms.push(dom);
    }

    if !explicit_after_map.is_empty() && !after_cyclic {
        let mut earliest_stage: BTreeMap<String, usize> = BTreeMap::new();
        for (k, dom) in step_doms.iter().enumerate() {
            for eid in dom {
                earliest_stage.entry(eid.clone()).or_insert(k);
            }
        }
        for (k, dom) in step_doms.iter_mut().enumerate() {
            dom.retain(|eid| {
                let Some(deps) = explicit_after_map.get(eid) else {
                    return true;
                };
                deps.iter()
                    .all(|d| earliest_stage.get(d).is_some_and(|&dk| dk < k))
            });
        }
    }

    let iso_id = |p: &str| format!("id_{p}");
    let fallback_edge_dom = vec![noop_id.clone()];
    let fallback_iso_dom = vec![iso_id(&goal)];

    let alpha_var = "__grp_alpha".to_owned();
    let beta_var = "__grp_beta".to_owned();
    let mut vars = vec![TreeVarSpec {
        id: alpha_var.clone(),
        domain: vec![iso_id(&start)],
    }];
    let mut step_vars = Vec::with_capacity(eff_steps);
    let mut conn_vars = Vec::with_capacity(eff_steps.saturating_sub(1));
    let mut step_dom_sets: Vec<BTreeSet<String>> = Vec::with_capacity(eff_steps);
    for k in 0..eff_steps {
        let sv = format!("__grp_step_{k}");
        let dom_set: BTreeSet<String> = step_doms[k].iter().cloned().collect();
        let var_dom = if step_doms[k].is_empty() {
            fallback_edge_dom.clone()
        } else {
            step_doms[k].clone()
        };
        vars.push(TreeVarSpec {
            id: sv.clone(),
            domain: var_dom,
        });
        step_dom_sets.push(dom_set);
        step_vars.push(sv);
        if k + 1 < eff_steps {
            let cv = format!("__grp_conn_{k}");
            let conn_dom: Vec<String> = fwd[k + 1]
                .intersection(&bwd[k + 1])
                .map(|p| iso_id(p))
                .collect();
            vars.push(TreeVarSpec {
                id: cv.clone(),
                domain: if conn_dom.is_empty() {
                    fallback_iso_dom.clone()
                } else {
                    conn_dom
                },
            });
            conn_vars.push(cv);
        }
    }
    vars.push(TreeVarSpec {
        id: beta_var.clone(),
        domain: vec![iso_id(&goal)],
    });

    let mut relations = Vec::new();
    let start_iso = iso_id(&start);
    let goal_iso = iso_id(&goal);
    let start_tuples: Vec<Vec<String>> = edges
        .iter()
        .filter(|e| e.from == start && step_dom_sets[0].contains(&e.id))
        .map(|e| vec![start_iso.clone(), e.id.clone()])
        .collect();
    relations.push(TreeRelationSpec {
        id: "rel_alpha".to_owned(),
        vars: vec![alpha_var.clone(), step_vars[0].clone()],
        tuples: start_tuples,
    });

    for k in 0..eff_steps.saturating_sub(1) {
        let mut tuples = Vec::new();
        for e1 in &edges {
            if !step_dom_sets[k].contains(&e1.id) {
                continue;
            }
            for e2 in &edges {
                if !step_dom_sets[k + 1].contains(&e2.id) {
                    continue;
                }
                if e1.to == e2.from && (e1.id != noop_id || e2.id == noop_id) {
                    tuples.push(vec![e1.id.clone(), iso_id(&e1.to), e2.id.clone()]);
                }
            }
        }
        relations.push(TreeRelationSpec {
            id: format!("rel_conn_{k}"),
            vars: vec![
                step_vars[k].clone(),
                conn_vars[k].clone(),
                step_vars[k + 1].clone(),
            ],
            tuples,
        });
    }

    let end_tuples: Vec<Vec<String>> = edges
        .iter()
        .filter(|e| e.to == goal && step_dom_sets[eff_steps - 1].contains(&e.id))
        .map(|e| vec![e.id.clone(), goal_iso.clone()])
        .collect();
    relations.push(TreeRelationSpec {
        id: "rel_beta".to_owned(),
        vars: vec![step_vars[eff_steps - 1].clone(), beta_var.clone()],
        tuples: end_tuples,
    });

    let cost_fns: Vec<TreeCostFnSpec> = step_vars
        .iter()
        .enumerate()
        .map(|(k, sv)| TreeCostFnSpec {
            id: format!("cost_step_{k}"),
            vars: vec![sv.clone()],
            default_cost: Some(Rat::zero()),
            entries: edges
                .iter()
                .filter(|e| step_dom_sets[k].contains(&e.id))
                .map(|e| TreeCostEntrySpec {
                    tuple: vec![e.id.clone()],
                    cost: e.cost.clone(),
                })
                .collect(),
        })
        .collect();

    let (bags, tree_edges) = if eff_steps == 1 {
        (
            vec![TreeBagSpec {
                id: "bag_0".to_owned(),
                vars: vec![alpha_var.clone(), step_vars[0].clone(), beta_var.clone()],
            }],
            Vec::new(),
        )
    } else {
        let mut b = Vec::with_capacity(eff_steps + 1);
        b.push(TreeBagSpec {
            id: "bag_0".to_owned(),
            vars: vec![alpha_var.clone(), step_vars[0].clone()],
        });
        for k in 0..eff_steps - 1 {
            b.push(TreeBagSpec {
                id: format!("bag_{}", k + 1),
                vars: vec![
                    step_vars[k].clone(),
                    conn_vars[k].clone(),
                    step_vars[k + 1].clone(),
                ],
            });
        }
        b.push(TreeBagSpec {
            id: format!("bag_{eff_steps}"),
            vars: vec![step_vars[eff_steps - 1].clone(), beta_var.clone()],
        });
        let te = (0..b.len() - 1)
            .map(|i| TreeEdgeSpec {
                a: format!("bag_{i}"),
                b: format!("bag_{}", i + 1),
            })
            .collect();
        (b, te)
    };

    let state_isos: Vec<GroupoidStateIsoSpec> = all_phases
        .iter()
        .map(|p| GroupoidStateIsoSpec {
            id: iso_id(p),
            from: p.clone(),
            to: p.clone(),
        })
        .collect();
    let state_identities: Vec<(String, String)> =
        all_phases.iter().map(|p| (p.clone(), iso_id(p))).collect();
    let state_compositions: Vec<(String, String, String)> = all_phases
        .iter()
        .map(|p| {
            let i = iso_id(p);
            (i.clone(), i.clone(), i)
        })
        .collect();

    // 等費用並列ステップ間の groupoid 射と合成表を構築
    let mut parallel_buckets: BTreeMap<(String, String, String), Vec<&DirectedEdge>> =
        BTreeMap::new();
    for e in &edges {
        parallel_buckets
            .entry((e.from.clone(), e.to.clone(), e.cost.to_string()))
            .or_default()
            .push(e);
    }

    let mut step_mors = Vec::new();
    let mut step_identities = Vec::new();
    let mut step_compositions = Vec::new();
    let step_mor_name = |a: &str, b: &str| -> String {
        if a == b {
            format!("id_{a}")
        } else {
            format!("mor_{a}_to_{b}")
        }
    };
    for e in &edges {
        step_identities.push((e.id.clone(), format!("id_{}", e.id)));
    }
    for bucket in parallel_buckets.values() {
        let effective_bucket: Vec<&DirectedEdge> = if bucket.len() <= 6 {
            bucket.clone()
        } else {
            // 巨大並列バケットは恒等射のみで閉性を保つ
            for e in bucket {
                let id_m = format!("id_{}", e.id);
                step_mors.push(GroupoidStepMorSpec {
                    id: id_m.clone(),
                    from: e.id.clone(),
                    to: e.id.clone(),
                    src_iso: iso_id(&e.from),
                    dst_iso: iso_id(&e.to),
                });
                step_compositions.push((id_m.clone(), id_m.clone(), id_m));
            }
            continue;
        };
        for ea in &effective_bucket {
            for eb in &effective_bucket {
                step_mors.push(GroupoidStepMorSpec {
                    id: step_mor_name(&ea.id, &eb.id),
                    from: ea.id.clone(),
                    to: eb.id.clone(),
                    src_iso: iso_id(&ea.from),
                    dst_iso: iso_id(&ea.to),
                });
            }
        }
        // `recover_and_verify_groupoid`: `a * b` where `b.to == a.from`
        for x in &effective_bucket {
            for y in &effective_bucket {
                for z in &effective_bucket {
                    let a_mor = step_mor_name(&y.id, &z.id);
                    let b_mor = step_mor_name(&x.id, &y.id);
                    let ab_mor = step_mor_name(&x.id, &z.id);
                    step_compositions.push((a_mor, b_mor, ab_mor));
                }
            }
        }
    }

    let groupoid = TreeGroupoidAlgoSpec {
        state_isos,
        state_identities,
        state_compositions,
        state_var: None,
        alpha_var: Some(alpha_var.clone()),
        beta_var: Some(beta_var.clone()),
        step_vars,
        conn_vars,
        fixed_vars: vec![alpha_var, beta_var],
        step_mors,
        step_identities,
        step_compositions,
    };

    Ok(TreeGroupoidSpec {
        steps: eff_steps,
        vars,
        relations,
        cost_fns,
        bags,
        tree_edges,
        groupoid: Some(groupoid),
    })
}

fn collect_minimal_width_covers(
    widths: &[u64],
    pairwise_mutex: &BTreeSet<(usize, usize)>,
    mw: u64,
    max_covers: usize,
) -> Result<Vec<Vec<usize>>, String> {
    struct CoverCtx<'a> {
        widths: &'a [u64],
        pairwise_mutex: &'a BTreeSet<(usize, usize)>,
        mw: u64,
        max_covers: usize,
    }
    fn dfs(
        ctx: &CoverCtx<'_>,
        start: usize,
        cur: &mut Vec<usize>,
        cur_sum: u64,
        out: &mut Vec<Vec<usize>>,
    ) -> Result<(), String> {
        if cur_sum > ctx.mw {
            if cur.len() >= 3
                && cur
                    .iter()
                    .all(|&idx| cur_sum.saturating_sub(ctx.widths[idx]) <= ctx.mw)
            {
                if out.len() >= ctx.max_covers {
                    return Err(format!(
                        "tree_groupoid minimal width cover count exceeds limit ({})",
                        ctx.max_covers
                    ));
                }
                out.push(cur.clone());
            }
            return Ok(());
        }
        for next in start..ctx.widths.len() {
            if ctx.widths[next] == 0 {
                continue;
            }
            if cur.iter().any(|&prev| {
                ctx.pairwise_mutex
                    .contains(&(prev.min(next), prev.max(next)))
            }) {
                continue;
            }
            cur.push(next);
            dfs(
                ctx,
                next + 1,
                cur,
                cur_sum.saturating_add(ctx.widths[next]),
                out,
            )?;
            cur.pop();
        }
        Ok(())
    }

    let ctx = CoverCtx {
        widths,
        pairwise_mutex,
        mw,
        max_covers,
    };
    let mut out = Vec::new();
    let mut cur = Vec::new();
    dfs(&ctx, 0, &mut cur, 0, &mut out)?;
    Ok(out)
}

fn enumerate_non_constant_stage_tuples(
    pos: usize,
    eff_steps: usize,
    stage_dom: &[String],
    cur: &mut [usize],
    out: &mut Vec<Vec<String>>,
) {
    if pos == cur.len() {
        let first = cur[0];
        if cur.iter().any(|&v| v != first) {
            out.push(cur.iter().map(|&v| stage_dom[v].clone()).collect());
        }
        return;
    }
    for s in 0..eff_steps {
        cur[pos] = s;
        enumerate_non_constant_stage_tuples(pos + 1, eff_steps, stage_dom, cur, out);
    }
}
