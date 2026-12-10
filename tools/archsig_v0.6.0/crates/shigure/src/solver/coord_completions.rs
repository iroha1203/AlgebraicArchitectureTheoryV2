//! 有限座標空間上の補完列挙および整合性（1 解存在）早期判定。
//!
//! `shigure_revision`（全補完列挙）と `shigure_multisource`（部分集合整合性判定・支持目標評価）が
//! 共通のコンパイル済み制約表現を共有し、探索中の文字列探索・リテラル再正規化・既検査制約の重複評価を避ける。

use crate::ir::result::SilenceReason;
use crate::ir::revision::{RevisionConstraintSpec, RevisionCoordSpec, RevisionPredicate};
use crate::ir::term::CoeffDomain;
use crate::solver::revision::NormScalar;
use std::collections::BTreeMap;

/// 正規化済み座標ドメインと座標名→添字マップ。
pub(super) struct CompiledCoordSpace {
    names: Vec<String>,
    domains: Vec<Vec<NormScalar>>,
    index_by_name: BTreeMap<String, usize>,
}

impl CompiledCoordSpace {
    pub(super) fn compile(
        coords: &[RevisionCoordSpec],
        domain: &CoeffDomain,
    ) -> Result<Self, SilenceReason> {
        let mut names = Vec::with_capacity(coords.len());
        let mut domains = Vec::with_capacity(coords.len());
        let mut index_by_name = BTreeMap::new();
        for (idx, c) in coords.iter().enumerate() {
            let mut vals = Vec::with_capacity(c.domain_values.len());
            for v in &c.domain_values {
                vals.push(NormScalar::from_lit(v, domain)?);
            }
            index_by_name.insert(c.id.clone(), idx);
            names.push(c.id.clone());
            domains.push(vals);
        }
        Ok(Self {
            names,
            domains,
            index_by_name,
        })
    }

    fn filter_allowed(
        &self,
        fixed_assignments: &[(String, NormScalar)],
        forbidden_values: &[(String, NormScalar)],
    ) -> Option<Vec<Vec<NormScalar>>> {
        let n = self.names.len();
        let mut allowed_by_coord: Vec<Vec<NormScalar>> = Vec::with_capacity(n);
        for (idx, name) in self.names.iter().enumerate() {
            let domain_vals = &self.domains[idx];
            let mut fixed_val: Option<&NormScalar> = None;
            for (k, v) in fixed_assignments {
                if k == name {
                    if let Some(prev) = fixed_val {
                        if prev != v {
                            return None;
                        }
                    } else {
                        fixed_val = Some(v);
                    }
                }
            }
            if let Some(first) = fixed_val {
                if !domain_vals.contains(first) {
                    return None;
                }
                if forbidden_values
                    .iter()
                    .any(|(k, fv)| k == name && fv == first)
                {
                    return None;
                }
                allowed_by_coord.push(vec![first.clone()]);
            } else {
                let filtered: Vec<NormScalar> = domain_vals
                    .iter()
                    .filter(|v| !forbidden_values.iter().any(|(k, fv)| k == name && fv == *v))
                    .cloned()
                    .collect();
                if filtered.is_empty() {
                    return None;
                }
                allowed_by_coord.push(filtered);
            }
        }
        Some(allowed_by_coord)
    }
}

enum CompiledPredicate {
    Equality(Option<usize>, Option<usize>),
    LinearZero(Vec<(NormScalar, usize)>),
    AllowedTuples {
        coords: Vec<Option<usize>>,
        tuples: Vec<Vec<NormScalar>>,
    },
}

impl CompiledPredicate {
    fn holds(&self, env: &[Option<NormScalar>], domain: &CoeffDomain) -> bool {
        match self {
            CompiledPredicate::Equality(a, b) => {
                let va = a.and_then(|i| env[i].as_ref());
                let vb = b.and_then(|i| env[i].as_ref());
                va == vb
            }
            CompiledPredicate::LinearZero(terms) => {
                let mut sum = NormScalar::zero(domain);
                for (coeff, var_idx) in terms {
                    let nv = env[*var_idx]
                        .as_ref()
                        .expect("validated coord present in completion env");
                    sum = sum.add_ref(&coeff.mul_ref(nv));
                }
                sum.is_zero()
            }
            CompiledPredicate::AllowedTuples { coords, tuples } => {
                for tup in tuples {
                    let mut all_eq = true;
                    for (c_opt, nv) in coords.iter().zip(tup) {
                        let actual = c_opt.and_then(|i| env[i].as_ref());
                        if actual != Some(nv) {
                            all_eq = false;
                            break;
                        }
                    }
                    if all_eq {
                        return true;
                    }
                }
                false
            }
        }
    }
}

/// 制約集合を深さ（支持集合の最大座標添字 + 1）ごとにバケット化する。
fn compile_constraints_by_depth(
    space: &CompiledCoordSpace,
    constraints: &[&RevisionConstraintSpec],
    domain: &CoeffDomain,
) -> Result<Vec<Vec<CompiledPredicate>>, SilenceReason> {
    let n = space.names.len();
    let mut by_depth: Vec<Vec<CompiledPredicate>> = (0..=n).map(|_| Vec::new()).collect();
    for con in constraints {
        // 支持に未登録の座標が含まれる制約は既存実装どおり発火しない。
        let mut max_depth = 0usize;
        let mut all_known = true;
        for s in &con.support {
            if let Some(&idx) = space.index_by_name.get(s) {
                max_depth = max_depth.max(idx + 1);
            } else {
                all_known = false;
                break;
            }
        }
        if !all_known {
            continue;
        }
        let pred = match &con.predicate {
            RevisionPredicate::Equality(a, b) => CompiledPredicate::Equality(
                space.index_by_name.get(a).copied(),
                space.index_by_name.get(b).copied(),
            ),
            RevisionPredicate::LinearZero { terms } => {
                let mut compiled = Vec::with_capacity(terms.len());
                for (coeff, var) in terms {
                    let nc = NormScalar::from_lit(coeff, domain)?;
                    let Some(&var_idx) = space.index_by_name.get(var) else {
                        return Err(SilenceReason::FiniteEnumerationOutOfScope {
                            detail: format!("undeclared coord `{var}` in linear_zero constraint"),
                        });
                    };
                    max_depth = max_depth.max(var_idx + 1);
                    compiled.push((nc, var_idx));
                }
                CompiledPredicate::LinearZero(compiled)
            }
            RevisionPredicate::AllowedTuples { coords, tuples } => {
                let coord_idxs: Vec<Option<usize>> = coords
                    .iter()
                    .map(|c| space.index_by_name.get(c).copied())
                    .collect();
                let mut compiled_tuples = Vec::with_capacity(tuples.len());
                for tup in tuples {
                    let mut row = Vec::with_capacity(tup.len());
                    for v in tup {
                        row.push(NormScalar::from_lit(v, domain)?);
                    }
                    compiled_tuples.push(row);
                }
                CompiledPredicate::AllowedTuples {
                    coords: coord_idxs,
                    tuples: compiled_tuples,
                }
            }
        };
        by_depth[max_depth].push(pred);
    }
    Ok(by_depth)
}

/// 少なくとも 1 件の整合な補完が存在するかを、最初の 1 解で即打ち切り判定する。
///
/// 制約に関与しない座標は `filter_allowed` で非空を確認済みのため分岐から除外し、
/// 探索ノード数が `max_backtrack_steps` を超えた場合は `ResourceLimitExceeded`（指定 `limit_name`）で停止する。
pub(super) fn has_coord_completion(
    space: &CompiledCoordSpace,
    fixed_assignments: &[(String, NormScalar)],
    forbidden_values: &[(String, NormScalar)],
    constraints: &[&RevisionConstraintSpec],
    domain: &CoeffDomain,
    max_backtrack_steps: usize,
    limit_name: &'static str,
) -> Result<bool, SilenceReason> {
    let Some(allowed_by_coord) = space.filter_allowed(fixed_assignments, forbidden_values) else {
        return Ok(false);
    };
    let mut active_flags = vec![false; space.names.len()];
    for con in constraints {
        if !con
            .support
            .iter()
            .all(|s| space.index_by_name.contains_key(s))
        {
            continue;
        }
        for s in &con.support {
            if let Some(&idx) = space.index_by_name.get(s) {
                active_flags[idx] = true;
            }
        }
        match &con.predicate {
            RevisionPredicate::Equality(a, b) => {
                if let Some(&idx) = space.index_by_name.get(a) {
                    active_flags[idx] = true;
                }
                if let Some(&idx) = space.index_by_name.get(b) {
                    active_flags[idx] = true;
                }
            }
            RevisionPredicate::LinearZero { terms } => {
                for (_, var) in terms {
                    if let Some(&idx) = space.index_by_name.get(var) {
                        active_flags[idx] = true;
                    }
                }
            }
            RevisionPredicate::AllowedTuples { coords, .. } => {
                for c in coords {
                    if let Some(&idx) = space.index_by_name.get(c) {
                        active_flags[idx] = true;
                    }
                }
            }
        }
    }

    let mut active_names = Vec::new();
    let mut active_domains = Vec::new();
    let mut active_allowed = Vec::new();
    let mut active_index = BTreeMap::new();
    for (old_idx, allowed) in allowed_by_coord.into_iter().enumerate() {
        if active_flags[old_idx] {
            let new_idx = active_names.len();
            active_index.insert(space.names[old_idx].clone(), new_idx);
            active_names.push(space.names[old_idx].clone());
            active_domains.push(space.domains[old_idx].clone());
            active_allowed.push(allowed);
        }
    }
    let reduced_space = CompiledCoordSpace {
        names: active_names,
        domains: active_domains,
        index_by_name: active_index,
    };
    let by_depth = compile_constraints_by_depth(&reduced_space, constraints, domain)?;
    let mut env: Vec<Option<NormScalar>> = vec![None; reduced_space.names.len()];
    let mut steps = 0usize;
    backtrack_exists(
        &BacktrackExistsCtx {
            allowed_by_coord: &active_allowed,
            by_depth: &by_depth,
            domain,
            max_backtrack_steps,
            limit_name,
        },
        0,
        &mut steps,
        &mut env,
    )
}

struct BacktrackExistsCtx<'a> {
    allowed_by_coord: &'a [Vec<NormScalar>],
    by_depth: &'a [Vec<CompiledPredicate>],
    domain: &'a CoeffDomain,
    max_backtrack_steps: usize,
    limit_name: &'static str,
}

fn backtrack_exists(
    ctx: &BacktrackExistsCtx<'_>,
    idx: usize,
    steps: &mut usize,
    env: &mut [Option<NormScalar>],
) -> Result<bool, SilenceReason> {
    crate::control::check_cancelled_silence("revision completion backtrack")?;
    for pred in &ctx.by_depth[idx] {
        if !pred.holds(env, ctx.domain) {
            *steps += 1;
            if *steps > ctx.max_backtrack_steps {
                return Err(SilenceReason::ResourceLimitExceeded {
                    limit_name: ctx.limit_name.to_owned(),
                    limit: ctx.max_backtrack_steps as u64,
                    observed: *steps as u64,
                    detail: format!(
                        "consistency backtrack exceeded step limit ({})",
                        ctx.max_backtrack_steps
                    ),
                });
            }
            return Ok(false);
        }
    }
    if idx == ctx.allowed_by_coord.len() {
        *steps += 1;
        if *steps > ctx.max_backtrack_steps {
            return Err(SilenceReason::ResourceLimitExceeded {
                limit_name: ctx.limit_name.to_owned(),
                limit: ctx.max_backtrack_steps as u64,
                observed: *steps as u64,
                detail: format!(
                    "consistency backtrack exceeded step limit ({})",
                    ctx.max_backtrack_steps
                ),
            });
        }
        return Ok(true);
    }
    for val in &ctx.allowed_by_coord[idx] {
        env[idx] = Some(val.clone());
        if backtrack_exists(ctx, idx + 1, steps, env)? {
            env[idx] = None;
            return Ok(true);
        }
    }
    env[idx] = None;
    Ok(false)
}

/// 共通座標と制約集合上の有限補完を早期枝刈り付きで全列挙する（上限超過時は `ResourceLimitExceeded`）。
pub(super) fn enumerate_coord_completions_with_limit(
    coords: &[RevisionCoordSpec],
    fixed_assignments: &[(String, NormScalar)],
    forbidden_values: &[(String, NormScalar)],
    constraints: &[&RevisionConstraintSpec],
    domain: &CoeffDomain,
    max_completions: usize,
    limit_name: &'static str,
) -> Result<Vec<BTreeMap<String, NormScalar>>, SilenceReason> {
    let space = CompiledCoordSpace::compile(coords, domain)?;
    let Some(allowed_by_coord) = space.filter_allowed(fixed_assignments, forbidden_values) else {
        return Ok(vec![]);
    };
    let by_depth = compile_constraints_by_depth(&space, constraints, domain)?;
    let mut env: Vec<Option<NormScalar>> = vec![None; space.names.len()];
    let mut out = Vec::new();
    let max_steps = crate::control::limit_get(|l| l.max_subset_steps);
    let mut steps = 0usize;
    backtrack_all(
        &BacktrackAllCtx {
            names: &space.names,
            allowed_by_coord: &allowed_by_coord,
            by_depth: &by_depth,
            domain,
            max_completions,
            max_steps,
            limit_name,
        },
        0,
        &mut steps,
        &mut env,
        &mut out,
    )?;
    Ok(out)
}

struct BacktrackAllCtx<'a> {
    names: &'a [String],
    allowed_by_coord: &'a [Vec<NormScalar>],
    by_depth: &'a [Vec<CompiledPredicate>],
    domain: &'a CoeffDomain,
    max_completions: usize,
    max_steps: usize,
    limit_name: &'static str,
}

fn backtrack_all(
    ctx: &BacktrackAllCtx<'_>,
    idx: usize,
    steps: &mut usize,
    env: &mut [Option<NormScalar>],
    out: &mut Vec<BTreeMap<String, NormScalar>>,
) -> Result<(), SilenceReason> {
    *steps += 1;
    if *steps & 63 == 1 {
        crate::control::check_cancelled_silence("revision completion backtrack")?;
    }
    if *steps > ctx.max_steps {
        return Err(SilenceReason::ResourceLimitExceeded {
            limit_name: "max_subset_steps".to_owned(),
            limit: ctx.max_steps as u64,
            observed: *steps as u64,
            detail: format!(
                "completion backtrack exceeded step limit ({})",
                ctx.max_steps
            ),
        });
    }
    for pred in &ctx.by_depth[idx] {
        if !pred.holds(env, ctx.domain) {
            return Ok(());
        }
    }
    if idx == ctx.allowed_by_coord.len() {
        if out.len() >= ctx.max_completions {
            return Err(SilenceReason::ResourceLimitExceeded {
                limit_name: ctx.limit_name.to_owned(),
                limit: ctx.max_completions as u64,
                observed: (out.len() + 1) as u64,
                detail: format!(
                    "completion count exceeds max_completions ({})",
                    ctx.max_completions
                ),
            });
        }
        let mut map = BTreeMap::new();
        for (i, name) in ctx.names.iter().enumerate() {
            if let Some(v) = &env[i] {
                map.insert(name.clone(), v.clone());
            }
        }
        out.push(map);
        return Ok(());
    }
    for val in &ctx.allowed_by_coord[idx] {
        env[idx] = Some(val.clone());
        backtrack_all(ctx, idx + 1, steps, env, out)?;
    }
    env[idx] = None;
    Ok(())
}
