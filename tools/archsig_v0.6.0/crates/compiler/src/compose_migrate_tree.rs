//! `compose --migrate` 用自動木分解＋最適経路 groupoid 生成（定理 E.6）。

use archsig_ir::{IrMigration, IrResult};
use archsig_lang::ast::law::MigrationClause;
use archsig_shigure::algebra::scalar::Rat;
use archsig_shigure::ir::migration_plan::{
    TreeBagSpec, TreeCostEntrySpec, TreeCostFnSpec, TreeEdgeSpec, TreeGroupoidSpec,
    TreeRelationSpec, TreeVarSpec,
};
use num_bigint::BigInt;
use std::collections::{BTreeMap, BTreeSet};

/// `migration` 宣言内の `phase` / `step` / `bridge` / `after` / `cost` の相互作用ハイパーグラフから
/// 最小次数（fill-in）木分解 `(bags, tree_edges)` と `TreeGroupoidSpec` を自動構築する。
pub(crate) fn build_auto_tree_groupoid(
    mig: &IrMigration,
    steps: usize,
    max_enum_points: usize,
) -> IrResult<Result<Option<TreeGroupoidSpec>, String>> {
    let mut phase_names: Vec<String> = Vec::new();
    let mut step_items: Vec<(String, Vec<String>, Option<Rat>)> = Vec::new();
    let mut bridge_pairs: Vec<(String, String, String)> = Vec::new();

    for cl in &mig.raw_ast.clauses {
        match cl {
            MigrationClause::Phase { id, .. } => {
                if !phase_names.contains(id) {
                    phase_names.push(id.clone());
                }
            }
            MigrationClause::Bridge {
                id, left, right, ..
            } => {
                bridge_pairs.push((id.clone(), left.clone(), right.clone()));
            }
            MigrationClause::Step {
                id,
                cost,
                after,
                changes,
                ..
            } => {
                let c_rat = cost.as_ref().and_then(crate::compose::rat_or_int_to_rat);
                let mut touched = after.clone();
                for ch in changes {
                    let key = format!("{}.{}", ch.target, ch.field);
                    if !touched.contains(&key) {
                        touched.push(key);
                    }
                }
                step_items.push((id.clone(), touched, c_rat));
            }
            _ => {}
        }
    }

    if step_items.is_empty() && bridge_pairs.is_empty() {
        return Ok(Ok(None));
    }

    // 変数集合を構築（ステップ変数またはフェーズ/ブリッジ単位）
    let mut var_names: Vec<String> = step_items.iter().map(|(id, _, _)| id.clone()).collect();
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
    if eff_steps > max_enum_points.max(1) {
        return Ok(Err(format!(
            "tree_groupoid stage steps {eff_steps} exceeds max_enum_points={max_enum_points}"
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

    for (sid, touched, _) in &step_items {
        let si = var_idx[sid.as_str()];
        for dep in touched {
            if let Some(&di) = var_idx.get(dep.as_str())
                && di != si
            {
                hyperedges.push(vec![di, si]);
                let mut tuples = Vec::new();
                for ti in 0..eff_steps {
                    for tj in (ti + 1)..eff_steps {
                        tuples.push(vec![stage_dom[ti].clone(), stage_dom[tj].clone()]);
                    }
                }
                relations.push(TreeRelationSpec {
                    id: format!("ord_{dep}_{sid}"),
                    vars: vec![dep.clone(), sid.clone()],
                    tuples,
                });
            }
        }
    }

    let mut cost_fns = Vec::new();
    for (sid, _, c_opt) in &step_items {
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
