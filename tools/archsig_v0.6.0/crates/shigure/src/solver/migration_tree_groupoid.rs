//! AAT 付録 E §E.4: 時間付き局所費用の木分解 min-plus DP と全最適対象復元（定理 E.6）。

use crate::algebra::scalar::Rat;
use crate::ir::migration_plan::TreeGroupoidSpec;
use crate::ir::provenance::MathClause;
use crate::ir::result::migration::TreeGroupoidResult;
use crate::ir::result::{ApplicabilityCheck, SilenceReason};
use crate::limits::ShigureLimitsExt;
use crate::solver::migration_groupoid_recovery::recover_and_verify_groupoid;
use std::collections::{BTreeMap, HashMap, HashSet};

type CostFnEntry<'a> = (Vec<usize>, Option<&'a Rat>, HashMap<Vec<usize>, &'a Rat>);
type BagDpTable = BTreeMap<Vec<usize>, (Rat, Vec<(Vec<usize>, Vec<Vec<usize>>)>)>;

/// `(result, refuted, empty_witness_note)`
pub(super) fn solve_tree_groupoid(
    spec: &TreeGroupoidSpec,
    checks: &mut Vec<ApplicabilityCheck>,
) -> Result<(TreeGroupoidResult, bool, Option<String>), SilenceReason> {
    let limits = crate::limits::active_limits();
    let n_vars = spec.vars.len();
    let var_idx: HashMap<&str, usize> = spec
        .vars
        .iter()
        .enumerate()
        .map(|(i, v)| (v.id.as_str(), i))
        .collect();
    let val_idx: Vec<HashMap<&str, usize>> = spec
        .vars
        .iter()
        .map(|v| {
            v.domain
                .iter()
                .enumerate()
                .map(|(i, s)| (s.as_str(), i))
                .collect()
        })
        .collect();

    // 各関係・費用関数を支持変数集合を含む最小番号の袋へ割り当てる（定理 E.6: 各 1 回ずつ）
    let mut bag_rels: Vec<Vec<usize>> = vec![Vec::new(); spec.bags.len()];
    for (ri, rel) in spec.relations.iter().enumerate() {
        let bi = spec
            .bags
            .iter()
            .position(|b| rel.vars.iter().all(|rv| b.vars.contains(rv)))
            .ok_or_else(|| SilenceReason::ApplicabilityConditionNotMet {
                condition: "tree_decomposition_support".to_owned(),
                detail: format!("relation `{}` not contained in any bag", rel.id),
            })?;
        bag_rels[bi].push(ri);
    }
    let mut bag_cfs: Vec<Vec<usize>> = vec![Vec::new(); spec.bags.len()];
    for (ci, cf) in spec.cost_fns.iter().enumerate() {
        let bi = spec
            .bags
            .iter()
            .position(|b| cf.vars.iter().all(|cv| b.vars.contains(cv)))
            .ok_or_else(|| SilenceReason::ApplicabilityConditionNotMet {
                condition: "tree_decomposition_support".to_owned(),
                detail: format!("cost_fn `{}` not contained in any bag", cf.id),
            })?;
        bag_cfs[bi].push(ci);
    }

    // ルート済み木構成（根 = bag 0）
    let bag_idx: HashMap<&str, usize> = spec
        .bags
        .iter()
        .enumerate()
        .map(|(i, b)| (b.id.as_str(), i))
        .collect();
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); spec.bags.len()];
    for te in &spec.tree_edges {
        let ia = bag_idx[te.a.as_str()];
        let ib = bag_idx[te.b.as_str()];
        adj[ia].push(ib);
        adj[ib].push(ia);
    }
    let mut parent: Vec<Option<usize>> = vec![None; spec.bags.len()];
    let mut children: Vec<Vec<usize>> = vec![Vec::new(); spec.bags.len()];
    let mut postorder = Vec::with_capacity(spec.bags.len());
    build_rooted_tree(0, None, &adj, &mut parent, &mut children, &mut postorder);

    let bag_var_indices: Vec<Vec<usize>> = spec
        .bags
        .iter()
        .map(|b| b.vars.iter().map(|v| var_idx[v.as_str()]).collect())
        .collect();
    let sep_var_indices: Vec<Vec<usize>> = (0..spec.bags.len())
        .map(|b| match parent[b] {
            None => Vec::new(),
            Some(p) => {
                let p_set: HashSet<usize> = bag_var_indices[p].iter().copied().collect();
                bag_var_indices[b]
                    .iter()
                    .copied()
                    .filter(|v| p_set.contains(v))
                    .collect()
            }
        })
        .collect();

    let rel_sets: Vec<(Vec<usize>, HashSet<Vec<usize>>)> = spec
        .relations
        .iter()
        .map(|rel| {
            let rvars: Vec<usize> = rel.vars.iter().map(|v| var_idx[v.as_str()]).collect();
            let set: HashSet<Vec<usize>> = rel
                .tuples
                .iter()
                .map(|t| {
                    t.iter()
                        .zip(&rvars)
                        .map(|(s, &vi)| val_idx[vi][s.as_str()])
                        .collect()
                })
                .collect();
            (rvars, set)
        })
        .collect();

    let cf_maps: Vec<CostFnEntry<'_>> = spec
        .cost_fns
        .iter()
        .map(|cf| {
            let cvars: Vec<usize> = cf.vars.iter().map(|v| var_idx[v.as_str()]).collect();
            let map: HashMap<Vec<usize>, &Rat> = cf
                .entries
                .iter()
                .map(|e| {
                    let key: Vec<usize> = e
                        .tuple
                        .iter()
                        .zip(&cvars)
                        .map(|(s, &vi)| val_idx[vi][s.as_str()])
                        .collect();
                    (key, &e.cost)
                })
                .collect();
            (cvars, cf.default_cost.as_ref(), map)
        })
        .collect();

    // ボトムアップ min-plus DP: dp_table[bag][sep_vals] = (min_cost, Vec<(bag_vals, Vec<child_sep_vals>)>)
    let mut dp_tables: Vec<BagDpTable> = vec![BTreeMap::new(); spec.bags.len()];
    let zero_rat = Rat::from_int(0);

    for &b in &postorder {
        let bvars = &bag_var_indices[b];
        let prod_count = bvars.iter().try_fold(1usize, |acc, &vi| {
            acc.checked_mul(spec.vars[vi].domain.len())
        });
        let Some(tup_total) = prod_count else {
            return Err(SilenceReason::ResourceLimitExceeded {
                limit_name: "max_treewidth_bag_tuples".to_owned(),
                limit: limits.max_treewidth_bag_tuples as u64,
                observed: u64::MAX,
                detail: format!(
                    "bag `{}` Cartesian product overflows usize",
                    spec.bags[b].id
                ),
            });
        };
        if tup_total > limits.max_treewidth_bag_tuples {
            let reason = SilenceReason::ResourceLimitExceeded {
                limit_name: "max_treewidth_bag_tuples".to_owned(),
                limit: limits.max_treewidth_bag_tuples as u64,
                observed: tup_total as u64,
                detail: format!(
                    "bag `{}` tuple count {tup_total} exceeds limit ({})",
                    spec.bags[b].id, limits.max_treewidth_bag_tuples
                ),
            };
            checks.push(ApplicabilityCheck::failed(
                "treewidth_bag_tuples_within_limit",
                MathClause::AatAppEThmEDot6,
                reason.code(),
            ));
            return Err(reason);
        }

        let pos_in_bag: HashMap<usize, usize> =
            bvars.iter().enumerate().map(|(i, &vi)| (vi, i)).collect();
        let mut cur_tuple = vec![0usize; bvars.len()];
        let mut done = false;
        let mut step_ctr = 0usize;

        while !done {
            step_ctr += 1;
            if step_ctr & 255 == 0
                && let Some(sig) = crate::control::is_cancelled()
            {
                return Err(SilenceReason::ApplicabilityConditionNotMet {
                    condition: format!("cancelled:{}", sig.wire()),
                    detail: "tree_groupoid min-plus DP interrupted".to_owned(),
                });
            }

            let mut rel_ok = true;
            for &ri in &bag_rels[b] {
                let (ref rvars, ref set) = rel_sets[ri];
                let proj: Vec<usize> = rvars.iter().map(|vi| cur_tuple[pos_in_bag[vi]]).collect();
                if !set.contains(&proj) {
                    rel_ok = false;
                    break;
                }
            }

            if rel_ok {
                let mut total_cost = zero_rat.clone();
                let mut cost_defined = true;
                for &ci in &bag_cfs[b] {
                    let (ref cvars, def_cost, ref map) = cf_maps[ci];
                    let proj: Vec<usize> =
                        cvars.iter().map(|vi| cur_tuple[pos_in_bag[vi]]).collect();
                    if let Some(&c_val) = map.get(&proj) {
                        total_cost = &total_cost + c_val;
                    } else if let Some(d_val) = def_cost {
                        total_cost = &total_cost + d_val;
                    } else {
                        cost_defined = false;
                        break;
                    }
                }

                if cost_defined {
                    let mut child_seps = Vec::with_capacity(children[b].len());
                    for &ch in &children[b] {
                        let ch_sep: Vec<usize> = sep_var_indices[ch]
                            .iter()
                            .map(|vi| cur_tuple[pos_in_bag[vi]])
                            .collect();
                        if let Some((ch_min, _)) = dp_tables[ch].get(&ch_sep) {
                            total_cost = &total_cost + ch_min;
                            child_seps.push(ch_sep);
                        } else {
                            cost_defined = false;
                            break;
                        }
                    }

                    if cost_defined {
                        if let Err(err) =
                            limits.check_rat_bits(&total_cost, "tree_groupoid DP cost")
                        {
                            return Err(crate::solver::preservation::map_algebra_silence(err));
                        }
                        let my_sep: Vec<usize> = sep_var_indices[b]
                            .iter()
                            .map(|vi| cur_tuple[pos_in_bag[vi]])
                            .collect();
                        match dp_tables[b].get_mut(&my_sep) {
                            None => {
                                dp_tables[b].insert(
                                    my_sep,
                                    (total_cost, vec![(cur_tuple.clone(), child_seps)]),
                                );
                            }
                            Some((best_c, winners)) => {
                                if total_cost < *best_c {
                                    *best_c = total_cost;
                                    *winners = vec![(cur_tuple.clone(), child_seps)];
                                } else if total_cost == *best_c {
                                    winners.push((cur_tuple.clone(), child_seps));
                                }
                            }
                        }
                    }
                }
            }

            done = !advance_tuple(&mut cur_tuple, bvars, &spec.vars);
        }
    }
    checks.push(ApplicabilityCheck::passed(
        "treewidth_bag_tuples_within_limit",
        MathClause::AatAppEThmEDot6,
    ));

    let Some((min_cost, _)) = dp_tables[0].get(&Vec::new()) else {
        checks.push(ApplicabilityCheck::passed(
            "tree_groupoid_verified",
            MathClause::AatAppEThmEDot6,
        ));
        return Ok((
            TreeGroupoidResult {
                steps: spec.steps,
                bag_count: spec.bags.len(),
                empty_family: true,
                min_total_cost: None,
                optimal_objects: Vec::new(),
                groupoid: None,
                reeval_verified: true,
            },
            true,
            Some("tree_groupoid: no assignment satisfies all finite relations/costs (empty path groupoid)".to_owned()),
        ));
    };
    let min_cost = min_cost.clone();

    let global_assignments = reconstruct_all_optimal(
        0,
        &[],
        n_vars,
        &bag_var_indices,
        &children,
        &dp_tables,
        limits.max_completions,
    )?;

    let optimal_objects: Vec<BTreeMap<String, String>> = global_assignments
        .iter()
        .map(|asgn| {
            asgn.iter()
                .enumerate()
                .map(|(vi, &val_i)| {
                    (
                        spec.vars[vi].id.clone(),
                        spec.vars[vi].domain[val_i].clone(),
                    )
                })
                .collect()
        })
        .collect();

    let mut reeval_verified = global_assignments
        .iter()
        .all(|asgn| verify_global_assignment(spec, &var_idx, &val_idx, asgn, Some(&min_cost)));

    let groupoid_res = if let Some(g) = &spec.groupoid {
        let g_out = recover_and_verify_groupoid(
            spec,
            g,
            &var_idx,
            &val_idx,
            &optimal_objects,
            &min_cost,
            limits.max_completions,
        )?;
        if g_out.cost_invariance_verified == Some(false) || !g_out.groupoid_verified {
            reeval_verified = false;
        }
        Some(g_out)
    } else {
        None
    };

    checks.push(if reeval_verified {
        ApplicabilityCheck::passed("tree_groupoid_verified", MathClause::AatAppEThmEDot6)
    } else {
        ApplicabilityCheck::failed(
            "tree_groupoid_verified",
            MathClause::AatAppEThmEDot6,
            "tree_groupoid independent reevaluation failed",
        )
    });

    Ok((
        TreeGroupoidResult {
            steps: spec.steps,
            bag_count: spec.bags.len(),
            empty_family: false,
            min_total_cost: Some(min_cost.to_string()),
            optimal_objects,
            groupoid: groupoid_res,
            reeval_verified,
        },
        false,
        None,
    ))
}

fn build_rooted_tree(
    u: usize,
    p: Option<usize>,
    adj: &[Vec<usize>],
    parent: &mut [Option<usize>],
    children: &mut [Vec<usize>],
    postorder: &mut Vec<usize>,
) {
    parent[u] = p;
    for &v in &adj[u] {
        if Some(v) != p {
            children[u].push(v);
            build_rooted_tree(v, Some(u), adj, parent, children, postorder);
        }
    }
    postorder.push(u);
}

pub(super) fn advance_tuple(
    cur: &mut [usize],
    vars: &[usize],
    decls: &[crate::ir::migration_plan::TreeVarSpec],
) -> bool {
    for i in (0..cur.len()).rev() {
        let dom_len = decls[vars[i]].domain.len();
        if cur[i] + 1 < dom_len {
            cur[i] += 1;
            return true;
        }
        cur[i] = 0;
    }
    false
}

fn reconstruct_all_optimal(
    bag: usize,
    sep_key: &[usize],
    n_vars: usize,
    bag_var_indices: &[Vec<usize>],
    children: &[Vec<usize>],
    dp_tables: &[BagDpTable],
    max_completions: usize,
) -> Result<Vec<Vec<usize>>, SilenceReason> {
    let Some((_, winners)) = dp_tables[bag].get(sep_key) else {
        return Ok(Vec::new());
    };
    let mut results = Vec::new();
    for (bag_vals, child_seps) in winners {
        let mut base = vec![usize::MAX; n_vars];
        for (&vi, &val) in bag_var_indices[bag].iter().zip(bag_vals) {
            base[vi] = val;
        }
        let mut partials = vec![base];
        for (&ch, ch_sep) in children[bag].iter().zip(child_seps) {
            let ch_sols = reconstruct_all_optimal(
                ch,
                ch_sep,
                n_vars,
                bag_var_indices,
                children,
                dp_tables,
                max_completions,
            )?;
            let mut merged = Vec::new();
            for p in &partials {
                for cs in &ch_sols {
                    let mut next = p.clone();
                    for (vi, &cv) in cs.iter().enumerate() {
                        if cv != usize::MAX {
                            next[vi] = cv;
                        }
                    }
                    if merged.len() >= max_completions {
                        return Err(SilenceReason::ResourceLimitExceeded {
                            limit_name: "max_completions".to_owned(),
                            limit: max_completions as u64,
                            observed: (merged.len() + 1) as u64,
                            detail: format!(
                                "tree_groupoid optimal object count exceeds max_completions ({max_completions})"
                            ),
                        });
                    }
                    merged.push(next);
                }
            }
            partials = merged;
        }
        for p in partials {
            if results.len() >= max_completions {
                return Err(SilenceReason::ResourceLimitExceeded {
                    limit_name: "max_completions".to_owned(),
                    limit: max_completions as u64,
                    observed: (results.len() + 1) as u64,
                    detail: format!(
                        "tree_groupoid optimal object count exceeds max_completions ({max_completions})"
                    ),
                });
            }
            results.push(p);
        }
    }
    Ok(results)
}

pub(super) fn verify_global_assignment(
    spec: &TreeGroupoidSpec,
    var_idx: &HashMap<&str, usize>,
    _val_idx: &[HashMap<&str, usize>],
    asgn: &[usize],
    expected_cost: Option<&Rat>,
) -> bool {
    if asgn.contains(&usize::MAX) {
        return false;
    }
    let val_of = |vn: &str| spec.vars[var_idx[vn]].domain[asgn[var_idx[vn]]].as_str();
    for rel in &spec.relations {
        let tup: Vec<&str> = rel.vars.iter().map(|vn| val_of(vn)).collect();
        if !rel
            .tuples
            .iter()
            .any(|t| t.iter().map(String::as_str).eq(tup.iter().copied()))
        {
            return false;
        }
    }
    let mut sum = Rat::from_int(0);
    for cf in &spec.cost_fns {
        let tup: Vec<&str> = cf.vars.iter().map(|vn| val_of(vn)).collect();
        if let Some(ent) = cf
            .entries
            .iter()
            .find(|e| e.tuple.iter().map(String::as_str).eq(tup.iter().copied()))
        {
            sum = &sum + &ent.cost;
        } else if let Some(d) = &cf.default_cost {
            sum = &sum + d;
        } else {
            return false;
        }
    }
    expected_cost.is_none_or(|c| &sum == c)
}
