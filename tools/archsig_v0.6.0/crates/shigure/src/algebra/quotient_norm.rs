//! AAT 第9章 §9.1–9.3, §9.6・第15章 §15.2–15.6・第20章 §20.7:
//! ガード付き部分操作の全域化商区間・保存切断（冪等正規化）・情報損失（端点観測核）・自然性検査。

use crate::algebra::poly::AlgebraError;
use crate::control::check_cancelled;
use crate::ir::provenance::MathClause;
use crate::limits::ShigureLimits;
use std::collections::{BTreeMap, VecDeque};

/// 単項部分操作 $T_e : D_e \to S$（`None` はガード不成立による未定義 $\bot$）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PartialUnaryOp {
    pub name: String,
    pub transitions: Vec<Option<usize>>,
}

/// 有限部分操作・観測系 $(S, T, o, \mathscr R)$。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PartialOpSystem {
    pub states: Vec<String>,
    pub obs: Vec<String>,
    pub ops: Vec<PartialUnaryOp>,
    pub requests: Vec<(usize, usize)>,
}

/// 商不成立の主因（観測不一致 vs `when` ガード定義域不一致）。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PartialConflictReason {
    ObservationMismatch,
    GuardDomainMismatch,
}

impl PartialConflictReason {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ObservationMismatch => "observation_mismatch",
            Self::GuardDomainMismatch => "guard_domain_mismatch",
        }
    }
}

/// 最短分離操作語に基づく商修復不可反例。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PartialOpCounterexample {
    pub lhs_state: String,
    pub rhs_state: String,
    pub reason: PartialConflictReason,
    pub word: Vec<String>,
    pub lhs_defined: bool,
    pub rhs_defined: bool,
    pub lhs_obs: Option<String>,
    pub rhs_obs: Option<String>,
}

/// 構成 9.19 全域化・定理 9.5 / 定理 9.20 商区間解析の結果。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TotalizedQuotientReport {
    pub state_count: usize,
    pub has_partial_ops: bool,
    pub req_congruence_classes: Vec<Vec<usize>>,
    pub obs_equiv_classes: Vec<Vec<usize>>,
    pub interval_nonempty: bool,
    pub domain_preserved_and_reflected: bool,
    pub conflict: Option<PartialOpCounterexample>,
    pub quotient_verified: bool,
    pub math_clauses: Vec<MathClause>,
}

/// 例 9.9 型: 商は存在するが操作可換な保存切断（正規化代表選択）が存在しない障害証人。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SectionObstruction {
    pub class_index: usize,
    pub candidate_states: Vec<String>,
    pub op_name: String,
    pub detail: String,
}

/// 定理 15.12 / 例 15.9 型: 端点観測核 $K_Y$ による観測不可視の情報損失証人。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InfoLossWitness {
    pub fiber_class_index: usize,
    pub fixed_rep: String,
    pub swapped_pair: (String, String),
    pub detail: String,
}

/// 例 15.13 型: 可逆射 $h$ と正規化冪等射 $N$ の非自然性反例（$h(N(a)) \ne N(h(a))$）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NaturalityWitness {
    pub witness_state: String,
    pub h_of_n: String,
    pub n_of_h: String,
}

/// 定理 9.8・定理 9.21・定理 15.4・定理 15.12 に基づく正規化切断・情報損失解析結果。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NormalizationSectionReport {
    pub quotient_classes: Vec<Vec<String>>,
    pub section_exists: bool,
    pub representatives: Vec<String>,
    pub idempotent_map: Vec<usize>,
    pub section_obstruction: Option<SectionObstruction>,
    pub endpoint_obs_kernel_size: usize,
    pub info_loss_witness: Option<InfoLossWitness>,
    pub naturality_holds: Option<bool>,
    pub naturality_witness: Option<NaturalityWitness>,
    pub verified: bool,
    pub math_clauses: Vec<MathClause>,
}

pub(super) fn validate_system(sys: &PartialOpSystem) -> Result<(), AlgebraError> {
    let n = sys.states.len();
    if sys.obs.len() != n {
        return Err(AlgebraError::ArityMismatch {
            expected: n,
            actual: sys.obs.len(),
        });
    }
    for op in &sys.ops {
        if op.transitions.len() != n {
            return Err(AlgebraError::ArityMismatch {
                expected: n,
                actual: op.transitions.len(),
            });
        }
        if op.transitions.iter().flatten().any(|&dst| dst >= n) {
            return Err(AlgebraError::OutOfScope {
                detail: format!("op `{}` transition target out of bounds", op.name),
            });
        }
    }
    for &(l, r) in &sys.requests {
        if l >= n || r >= n {
            return Err(AlgebraError::OutOfScope {
                detail: "identity request index out of bounds".to_owned(),
            });
        }
    }
    Ok(())
}

/// 構成 9.19 により単項部分操作系を全域化し、$\widehat{\equiv}_{\mathscr R} \subseteq \widehat{\approx}_o$（定理 9.5・9.20）を判定する。
pub fn analyze_totalized_quotient(
    sys: &PartialOpSystem,
    limits: &ShigureLimits,
) -> Result<TotalizedQuotientReport, AlgebraError> {
    validate_system(sys)?;
    let n = sys.states.len();
    let bot = n;
    let total_n = n + 1;
    let has_partial = sys
        .ops
        .iter()
        .any(|op| op.transitions.iter().any(Option::is_none));

    // Totalized transitions: missing -> bot, bot -> bot
    let total_ops: Vec<Vec<usize>> = sys
        .ops
        .iter()
        .map(|op| {
            let mut t: Vec<usize> = op.transitions.iter().map(|v| v.unwrap_or(bot)).collect();
            t.push(bot);
            t
        })
        .collect();

    // 1. 生成操作合同関係 \widehat{\equiv}_{\mathscr R}（Union-Find + congruence closure）
    let mut parent: Vec<usize> = (0..total_n).collect();
    let mut rank = vec![0u8; total_n];
    for &(l, r) in &sys.requests {
        uf_union(&mut parent, &mut rank, l, r);
    }
    let mut cc_steps = 0usize;
    let mut changed = !sys.requests.is_empty();
    while changed {
        changed = false;
        cc_steps += 1;
        if cc_steps.is_multiple_of(64) {
            check_cancelled("quotient_congruence_closure")?;
        }
        if cc_steps > limits.max_congruence_steps {
            return Err(AlgebraError::ResourceLimitExceeded {
                limit_name: "max_congruence_steps".to_owned(),
                limit: limits.max_congruence_steps as u64,
                observed: cc_steps as u64,
                detail: "totalized congruence closure exceeded max_congruence_steps".to_owned(),
            });
        }
        let mut groups: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        for x in 0..total_n {
            groups.entry(uf_find(&mut parent, x)).or_default().push(x);
        }
        for members in groups.values() {
            if members.len() < 2 {
                continue;
            }
            let x0 = members[0];
            for &xk in &members[1..] {
                for t in &total_ops {
                    if uf_union(&mut parent, &mut rank, t[x0], t[xk]) {
                        changed = true;
                    }
                }
            }
        }
    }

    // 2. 全語観測同値 \widehat{\approx}_o（BFS / Moore refinement, 0..n と bot=*）
    let mut obs_class = vec![0usize; total_n];
    let mut obs_key_map: BTreeMap<Option<&str>, usize> = BTreeMap::new();
    for (x, slot) in obs_class.iter_mut().enumerate() {
        let key = if x == bot {
            None
        } else {
            Some(sys.obs[x].as_str())
        };
        let next_id = obs_key_map.len();
        let cid = *obs_key_map.entry(key).or_insert(next_id);
        *slot = cid;
    }
    let mut prev_num_classes = obs_key_map.len();
    let mut refine_steps = 0usize;
    loop {
        refine_steps += 1;
        if refine_steps.is_multiple_of(32) {
            check_cancelled("quotient_obs_refinement")?;
        }
        if refine_steps > limits.max_set_partitions {
            return Err(AlgebraError::ResourceLimitExceeded {
                limit_name: "max_set_partitions".to_owned(),
                limit: limits.max_set_partitions as u64,
                observed: refine_steps as u64,
                detail: "observation equivalence refinement exceeded max_set_partitions".to_owned(),
            });
        }
        let mut sigs: BTreeMap<Vec<usize>, usize> = BTreeMap::new();
        let mut next_cls = vec![0usize; total_n];
        for x in 0..total_n {
            let mut sig = Vec::with_capacity(1 + total_ops.len());
            sig.push(obs_class[x]);
            for t in &total_ops {
                sig.push(obs_class[t[x]]);
            }
            let next_id = sigs.len();
            let cid = *sigs.entry(sig).or_insert(next_id);
            next_cls[x] = cid;
        }
        obs_class = next_cls;
        if sigs.len() == prev_num_classes {
            break;
        }
        prev_num_classes = sigs.len();
    }

    let req_classes = partition_classes(&mut parent, n);
    let obs_classes = group_by_label(&obs_class[..n]);

    // 3. 包含判定 \widehat{\equiv}_{\mathscr R} \subseteq \widehat{\approx}_o
    let bot_rep = uf_find(&mut parent, bot);
    let mut conflict_pair: Option<(usize, usize)> = None;
    for &(l, r) in &sys.requests {
        if obs_class[l] != obs_class[r] {
            conflict_pair = Some((l, r));
            break;
        }
    }
    if conflict_pair.is_none() {
        for x in 0..n {
            let rx = uf_find(&mut parent, x);
            if rx == bot_rep || obs_class[x] != obs_class[rx] {
                let partner = if rx < n && obs_class[x] != obs_class[rx] {
                    rx
                } else {
                    bot
                };
                conflict_pair = Some((x, partner));
                break;
            }
        }
    }

    let mut clauses = vec![MathClause::AatCh9Thm9Dot5];
    if has_partial {
        clauses.push(MathClause::AatCh9Const9Dot19);
        clauses.push(MathClause::AatCh9Thm9Dot20);
    }

    if let Some((lhs, rhs)) = conflict_pair {
        let word = find_shortest_distinguishing_word(sys, &total_ops, bot, lhs, rhs, limits)?;
        let (reason, l_def, r_def, l_obs, r_obs) = eval_word_conflict(sys, lhs, rhs, &word);
        let reeval_ok = (l_def != r_def) || (l_obs != r_obs);
        let lhs_name = state_label(sys, bot, lhs);
        let rhs_name = state_label(sys, bot, rhs);
        return Ok(TotalizedQuotientReport {
            state_count: n,
            has_partial_ops: has_partial,
            req_congruence_classes: req_classes,
            obs_equiv_classes: obs_classes,
            interval_nonempty: false,
            domain_preserved_and_reflected: false,
            conflict: Some(PartialOpCounterexample {
                lhs_state: lhs_name,
                rhs_state: rhs_name,
                reason,
                word,
                lhs_defined: l_def,
                rhs_defined: r_def,
                lhs_obs: l_obs,
                rhs_obs: r_obs,
            }),
            quotient_verified: reeval_ok,
            math_clauses: clauses,
        });
    }

    // 4. 独立検算: 商射が全要求を同一視し、各操作・定義域・観測を保存・反射することを確認
    let mut cls_id = vec![0usize; n];
    for (ci, g) in req_classes.iter().enumerate() {
        for &s in g {
            cls_id[s] = ci;
        }
    }
    let req_ok = sys.requests.iter().all(|&(l, r)| cls_id[l] == cls_id[r]);
    let obs_ok = req_classes
        .iter()
        .all(|g| g.iter().all(|&s| sys.obs[s] == sys.obs[g[0]]));
    let op_dom_ok = sys.ops.iter().all(|op| {
        req_classes.iter().all(|g| {
            let def0 = op.transitions[g[0]].is_some();
            if g.iter().any(|&s| op.transitions[s].is_some() != def0) {
                return false;
            }
            if let Some(d0) = op.transitions[g[0]] {
                g.iter()
                    .all(|&s| op.transitions[s].is_some_and(|ds| cls_id[ds] == cls_id[d0]))
            } else {
                true
            }
        })
    });

    Ok(TotalizedQuotientReport {
        state_count: n,
        has_partial_ops: has_partial,
        req_congruence_classes: req_classes,
        obs_equiv_classes: obs_classes,
        interval_nonempty: true,
        domain_preserved_and_reflected: op_dom_ok,
        conflict: None,
        quotient_verified: req_ok && obs_ok && op_dom_ok,
        math_clauses: clauses,
    })
}

fn find_shortest_distinguishing_word(
    sys: &PartialOpSystem,
    total_ops: &[Vec<usize>],
    bot: usize,
    lhs: usize,
    rhs: usize,
    limits: &ShigureLimits,
) -> Result<Vec<String>, AlgebraError> {
    let total_obs = |s: usize| -> Option<&str> { (s < bot).then(|| sys.obs[s].as_str()) };
    if total_obs(lhs) != total_obs(rhs) {
        return Ok(Vec::new());
    }
    type BfsParentMap = BTreeMap<(usize, usize), Option<(usize, usize, usize)>>;
    let mut queue = VecDeque::new();
    let mut visited: BfsParentMap = BTreeMap::new();
    visited.insert((lhs, rhs), None);
    queue.push_back((lhs, rhs));

    let mut steps = 0usize;
    while let Some((a, b)) = queue.pop_front() {
        for (oi, t) in total_ops.iter().enumerate() {
            steps += 1;
            if steps.is_multiple_of(64) {
                check_cancelled("quotient_bfs_word")?;
            }
            if steps > limits.max_congruence_steps {
                return Err(AlgebraError::ResourceLimitExceeded {
                    limit_name: "max_congruence_steps".to_owned(),
                    limit: limits.max_congruence_steps as u64,
                    observed: steps as u64,
                    detail: "BFS distinguishing word search exceeded max_congruence_steps"
                        .to_owned(),
                });
            }
            let na = t[a];
            let nb = t[b];
            if let std::collections::btree_map::Entry::Vacant(e) = visited.entry((na, nb)) {
                e.insert(Some((a, b, oi)));
                if total_obs(na) != total_obs(nb) {
                    let mut word = Vec::new();
                    let mut cur = (na, nb);
                    while let Some(Some((pa, pb, p_oi))) = visited.get(&cur).copied() {
                        word.push(sys.ops[p_oi].name.clone());
                        cur = (pa, pb);
                    }
                    word.reverse();
                    return Ok(word);
                }
                queue.push_back((na, nb));
            }
        }
    }
    Err(AlgebraError::OutOfScope {
        detail: "could not reconstruct distinguishing word".to_owned(),
    })
}

fn eval_word_conflict(
    sys: &PartialOpSystem,
    lhs: usize,
    rhs: usize,
    word: &[String],
) -> (
    PartialConflictReason,
    bool,
    bool,
    Option<String>,
    Option<String>,
) {
    let run_one = |mut cur: Option<usize>| -> Option<usize> {
        for w in word {
            let s = cur?;
            let op = sys.ops.iter().find(|o| &o.name == w)?;
            cur = op.transitions[s];
        }
        cur
    };
    let l_end = if lhs >= sys.states.len() {
        None
    } else {
        run_one(Some(lhs))
    };
    let r_end = if rhs >= sys.states.len() {
        None
    } else {
        run_one(Some(rhs))
    };
    let l_def = l_end.is_some();
    let r_def = r_end.is_some();
    let reason = if l_def != r_def {
        PartialConflictReason::GuardDomainMismatch
    } else {
        PartialConflictReason::ObservationMismatch
    };
    (
        reason,
        l_def,
        r_def,
        l_end.map(|s| sys.obs[s].clone()),
        r_end.map(|s| sys.obs[s].clone()),
    )
}

fn state_label(sys: &PartialOpSystem, bot: usize, s: usize) -> String {
    if s >= bot {
        "<undefined>".to_owned()
    } else {
        sys.states[s].clone()
    }
}

fn uf_find(parent: &mut [usize], mut x: usize) -> usize {
    while parent[x] != x {
        parent[x] = parent[parent[x]];
        x = parent[x];
    }
    x
}

fn uf_union(parent: &mut [usize], rank: &mut [u8], a: usize, b: usize) -> bool {
    let ra = uf_find(parent, a);
    let rb = uf_find(parent, b);
    if ra == rb {
        return false;
    }
    if rank[ra] < rank[rb] {
        parent[ra] = rb;
    } else if rank[ra] > rank[rb] {
        parent[rb] = ra;
    } else {
        parent[rb] = ra;
        rank[ra] += 1;
    }
    true
}

fn partition_classes(parent: &mut [usize], n: usize) -> Vec<Vec<usize>> {
    let mut map: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for s in 0..n {
        map.entry(uf_find(parent, s)).or_default().push(s);
    }
    let mut cls: Vec<Vec<usize>> = map.into_values().collect();
    cls.sort();
    cls
}

fn group_by_label(labels: &[usize]) -> Vec<Vec<usize>> {
    let mut map: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for (s, &lbl) in labels.iter().enumerate() {
        map.entry(lbl).or_default().push(s);
    }
    let mut cls: Vec<Vec<usize>> = map.into_values().collect();
    cls.sort();
    cls
}

// =========================================================================
// 保存切断 s / 冪等射 N、端点観測核 K_Y、および冪等自然性判定
// =========================================================================

/// 定理 9.8・9.21・15.4・15.12 に従い保存切断 $s$ / 冪等射 $N$、端点観測核 $K_Y$、および自然性を判定する。
pub fn analyze_normalization_section(
    sys: &PartialOpSystem,
    classes: &[Vec<usize>],
    morphism_h: Option<&[usize]>,
    limits: &ShigureLimits,
) -> Result<NormalizationSectionReport, AlgebraError> {
    validate_system(sys)?;
    let n = sys.states.len();
    let k = classes.len();
    let mut cls_id = vec![usize::MAX; n];
    for (ci, g) in classes.iter().enumerate() {
        if g.is_empty() {
            return Err(AlgebraError::OutOfScope {
                detail: "quotient class cannot be empty".to_owned(),
            });
        }
        for &s in g {
            if s >= n || cls_id[s] != usize::MAX {
                return Err(AlgebraError::OutOfScope {
                    detail: "classes must partition states cleanly".to_owned(),
                });
            }
            cls_id[s] = ci;
        }
    }
    if cls_id.contains(&usize::MAX) {
        return Err(AlgebraError::OutOfScope {
            detail: "classes do not cover all states".to_owned(),
        });
    }
    // Upfront check: classes must be observation-constant and a congruence under all ops.
    for g in classes {
        let rep0 = g[0];
        for &s in &g[1..] {
            if sys.obs[s] != sys.obs[rep0] {
                return Err(AlgebraError::OutOfScope {
                    detail: "classes are not observation-constant".to_owned(),
                });
            }
            for op in &sys.ops {
                if op.transitions[s].map(|d| cls_id[d]) != op.transitions[rep0].map(|d| cls_id[d]) {
                    return Err(AlgebraError::OutOfScope {
                        detail: format!(
                            "classes are not a congruence under operation `{}`",
                            op.name
                        ),
                    });
                }
            }
        }
    }

    let q_classes_str: Vec<Vec<String>> = classes
        .iter()
        .map(|g| g.iter().map(|&s| sys.states[s].clone()).collect())
        .collect();

    let op_cls_targets: Vec<Vec<Option<usize>>> = sys
        .ops
        .iter()
        .map(|op| {
            classes
                .iter()
                .map(|g| op.transitions[g[0]].map(|dst| cls_id[dst]))
                .collect()
        })
        .collect();

    // Unary domain constraint: any self-loop class under op requires T_e(rep) == rep
    let mut allowed: Vec<Vec<usize>> = classes.to_vec();
    for ci in 0..k {
        allowed[ci].retain(|&s| {
            sys.ops.iter().enumerate().all(|(oi, op)| {
                match (op_cls_targets[oi][ci], op.transitions[s]) {
                    (Some(tc), Some(dst)) if tc == ci => dst == s,
                    (Some(_), Some(_)) => true,
                    (None, None) => true,
                    _ => false,
                }
            })
        });
    }

    let mut chosen = vec![usize::MAX; k];
    let mut search_steps = 0usize;
    let found = search_preserving_section(
        &SectionSearchCtx {
            sys,
            classes,
            cls_id: &cls_id,
            op_targets: &op_cls_targets,
            allowed: &allowed,
            limits,
        },
        0,
        &mut chosen,
        &mut search_steps,
    )?;

    let mut clauses = vec![MathClause::AatCh9Thm9Dot8, MathClause::AatCh15Thm15Dot4];
    if sys
        .ops
        .iter()
        .any(|op| op.transitions.iter().any(Option::is_none))
    {
        clauses.push(MathClause::AatCh9Thm9Dot21);
    }

    if !found {
        let obs_witness = diagnose_section_obstruction(sys, classes, &op_cls_targets);
        return Ok(NormalizationSectionReport {
            quotient_classes: q_classes_str,
            section_exists: false,
            representatives: Vec::new(),
            idempotent_map: Vec::new(),
            section_obstruction: Some(obs_witness),
            endpoint_obs_kernel_size: 0,
            info_loss_witness: None,
            naturality_holds: None,
            naturality_witness: None,
            verified: true,
            math_clauses: clauses,
        });
    }

    let mut idem = vec![0usize; n];
    for x in 0..n {
        idem[x] = chosen[cls_id[x]];
    }
    let idemp_ok = verify_preserving_idempotent(sys, &cls_id, &idem);

    // 定理 15.12 / 第20章 系20.16: 端点自己同型核 K_Y（im(N) と観測を固定し全 T_e と可換な置換群）
    clauses.push(MathClause::AatCh15Thm15Dot8);
    clauses.push(MathClause::AatCh15Thm15Dot12);
    clauses.push(MathClause::AatCh20Cor20Dot16);

    let (ky_size, info_witness) = compute_endpoint_obs_kernel(sys, classes, &chosen, limits)?;

    // 例 15.13: 指定射 h の冪等自然性 h(N(a)) == N(h(a)) 検査
    let (nat_holds, nat_witness) = if let Some(h) = morphism_h {
        check_idempotent_naturality(sys, &idem, h)?
    } else {
        (None, None)
    };

    Ok(NormalizationSectionReport {
        quotient_classes: q_classes_str,
        section_exists: true,
        representatives: chosen.iter().map(|&s| sys.states[s].clone()).collect(),
        idempotent_map: idem,
        section_obstruction: None,
        endpoint_obs_kernel_size: ky_size,
        info_loss_witness: info_witness,
        naturality_holds: nat_holds,
        naturality_witness: nat_witness,
        verified: idemp_ok,
        math_clauses: clauses,
    })
}

struct SectionSearchCtx<'a> {
    sys: &'a PartialOpSystem,
    classes: &'a [Vec<usize>],
    cls_id: &'a [usize],
    op_targets: &'a [Vec<Option<usize>>],
    allowed: &'a [Vec<usize>],
    limits: &'a ShigureLimits,
}

fn search_preserving_section(
    ctx: &SectionSearchCtx<'_>,
    idx: usize,
    chosen: &mut [usize],
    steps: &mut usize,
) -> Result<bool, AlgebraError> {
    if idx == ctx.classes.len() {
        return Ok(verify_section_reps(
            ctx.sys,
            ctx.classes,
            ctx.cls_id,
            chosen,
        ));
    }
    for &cand in &ctx.allowed[idx] {
        *steps += 1;
        if (*steps).is_multiple_of(128) {
            check_cancelled("normalization_section_search")?;
        }
        if *steps > ctx.limits.max_enum_points.saturating_mul(64) {
            return Err(AlgebraError::ResourceLimitExceeded {
                limit_name: "max_enum_points".to_owned(),
                limit: ctx.limits.max_enum_points as u64,
                observed: *steps as u64,
                detail: "preserving section search exceeded limit".to_owned(),
            });
        }
        let mut consistent = true;
        for (oi, op) in ctx.sys.ops.iter().enumerate() {
            if let Some(tc) = ctx.op_targets[oi][idx]
                && tc < idx
                && op.transitions[cand] != Some(chosen[tc])
            {
                consistent = false;
                break;
            }
        }
        if !consistent {
            continue;
        }
        chosen[idx] = cand;
        if search_preserving_section(ctx, idx + 1, chosen, steps)? {
            return Ok(true);
        }
    }
    Ok(false)
}

fn verify_section_reps(
    sys: &PartialOpSystem,
    classes: &[Vec<usize>],
    cls_id: &[usize],
    chosen: &[usize],
) -> bool {
    for (ci, g) in classes.iter().enumerate() {
        let rep = chosen[ci];
        if !g.contains(&rep) {
            return false;
        }
        for op in &sys.ops {
            match (op.transitions[g[0]], op.transitions[rep]) {
                (None, None) => {}
                (Some(_), Some(dst)) => {
                    if dst != chosen[cls_id[dst]] {
                        return false;
                    }
                }
                _ => return false,
            }
        }
    }
    true
}

fn verify_preserving_idempotent(sys: &PartialOpSystem, cls_id: &[usize], idem: &[usize]) -> bool {
    let n = sys.states.len();
    for x in 0..n {
        if idem[idem[x]] != idem[x]
            || cls_id[idem[x]] != cls_id[x]
            || sys.obs[idem[x]] != sys.obs[x]
        {
            return false;
        }
        for op in &sys.ops {
            match (op.transitions[x], op.transitions[idem[x]]) {
                (None, None) => {}
                (Some(dx), Some(dnx)) => {
                    if idem[dx] != dnx {
                        return false;
                    }
                }
                _ => return false,
            }
        }
    }
    true
}

fn diagnose_section_obstruction(
    sys: &PartialOpSystem,
    classes: &[Vec<usize>],
    op_targets: &[Vec<Option<usize>>],
) -> SectionObstruction {
    for (ci, g) in classes.iter().enumerate() {
        for (oi, op) in sys.ops.iter().enumerate() {
            if op_targets[oi][ci] == Some(ci) && g.iter().all(|&s| op.transitions[s] != Some(s)) {
                return SectionObstruction {
                    class_index: ci,
                    candidate_states: g.iter().map(|&s| sys.states[s].clone()).collect(),
                    op_name: op.name.clone(),
                    detail: format!(
                        "equivalence class `{}` has no fixed point under `{}` (no commuting representative)",
                        g.iter()
                            .map(|&s| sys.states[s].as_str())
                            .collect::<Vec<_>>()
                            .join(", "),
                        op.name
                    ),
                };
            }
        }
    }
    let ci = classes.iter().position(|g| g.len() > 1).unwrap_or(0);
    let op_name = sys
        .ops
        .iter()
        .enumerate()
        .find(|(oi, _)| op_targets[*oi][ci].is_some())
        .map_or_else(|| "op".to_owned(), |(_, o)| o.name.clone());
    SectionObstruction {
        class_index: ci,
        candidate_states: classes[ci].iter().map(|&s| sys.states[s].clone()).collect(),
        op_name: op_name.clone(),
        detail: format!(
            "no section over quotient classes commutes globally with operations (blocked at `{op_name}`)"
        ),
    }
}

fn compute_endpoint_obs_kernel(
    sys: &PartialOpSystem,
    classes: &[Vec<usize>],
    chosen: &[usize],
    limits: &ShigureLimits,
) -> Result<(usize, Option<InfoLossWitness>), AlgebraError> {
    let n = sys.states.len();
    let mut perm = vec![usize::MAX; n];
    let mut used = vec![false; n];
    for (ci, &rep) in chosen.iter().enumerate() {
        perm[rep] = rep;
        used[rep] = true;
        if sys.obs[rep] != sys.obs[classes[ci][0]] {
            return Err(AlgebraError::OutOfScope {
                detail: "representative observation mismatch".to_owned(),
            });
        }
    }
    let non_reps: Vec<(usize, usize)> = classes
        .iter()
        .enumerate()
        .flat_map(|(ci, g)| {
            g.iter()
                .copied()
                .filter(move |&s| s != chosen[ci])
                .map(move |s| (ci, s))
        })
        .collect();

    let mut count = 0usize;
    let mut steps = 0usize;
    let mut first_non_id: Option<Vec<usize>> = None;
    let mut state = KySearchState {
        perm: &mut perm,
        used: &mut used,
        count: &mut count,
        steps: &mut steps,
        first_non_id: &mut first_non_id,
    };
    search_ky_automorphisms(
        &KySearchCtx {
            sys,
            classes,
            non_reps: &non_reps,
            limits,
        },
        0,
        &mut state,
    )?;

    let witness = first_non_id.and_then(|p| {
        non_reps.iter().find_map(|&(ci, s)| {
            (p[s] != s).then(|| InfoLossWitness {
                fiber_class_index: ci,
                fixed_rep: sys.states[chosen[ci]].clone(),
                swapped_pair: (sys.states[s].clone(), sys.states[p[s]].clone()),
                detail: format!(
                    "hidden automorphism exchanges `{}` and `{}` while preserving representative `{}` and all observations",
                    sys.states[s], sys.states[p[s]], sys.states[chosen[ci]]
                ),
            })
        })
    });
    Ok((count, witness))
}

struct KySearchCtx<'a> {
    sys: &'a PartialOpSystem,
    classes: &'a [Vec<usize>],
    non_reps: &'a [(usize, usize)],
    limits: &'a ShigureLimits,
}

struct KySearchState<'a> {
    perm: &'a mut [usize],
    used: &'a mut [bool],
    count: &'a mut usize,
    steps: &'a mut usize,
    first_non_id: &'a mut Option<Vec<usize>>,
}

fn search_ky_automorphisms(
    ctx: &KySearchCtx<'_>,
    pos: usize,
    state: &mut KySearchState<'_>,
) -> Result<(), AlgebraError> {
    if pos == ctx.non_reps.len() {
        if verify_automorphism(ctx.sys, state.perm) {
            *state.count += 1;
            if *state.count > ctx.limits.max_enum_points {
                return Err(AlgebraError::ResourceLimitExceeded {
                    limit_name: "max_enum_points".to_owned(),
                    limit: ctx.limits.max_enum_points as u64,
                    observed: *state.count as u64,
                    detail: "endpoint observation kernel K_Y exceeded max_enum_points".to_owned(),
                });
            }
            if state.first_non_id.is_none() && state.perm.iter().enumerate().any(|(i, &p)| p != i) {
                *state.first_non_id = Some(state.perm.to_vec());
            }
        }
        return Ok(());
    }
    let step_budget = ctx.limits.max_enum_points.saturating_mul(64);
    let (ci, s) = ctx.non_reps[pos];
    for &cand in &ctx.classes[ci] {
        *state.steps += 1;
        if *state.steps > step_budget {
            return Err(AlgebraError::ResourceLimitExceeded {
                limit_name: "max_enum_points".to_owned(),
                limit: ctx.limits.max_enum_points as u64,
                observed: *state.steps as u64,
                detail: "endpoint observation kernel K_Y search exceeded step budget".to_owned(),
            });
        }
        if state.used[cand] || ctx.sys.obs[cand] != ctx.sys.obs[s] {
            continue;
        }
        if !op_dom_matches(ctx.sys, s, cand) {
            continue;
        }
        if (*state.steps).is_multiple_of(64) {
            check_cancelled("endpoint_obs_kernel_search")?;
        }
        state.perm[s] = cand;
        if !perm_consistent_partial(ctx.sys, state.perm) {
            state.perm[s] = usize::MAX;
            continue;
        }
        state.used[cand] = true;
        search_ky_automorphisms(ctx, pos + 1, state)?;
        state.used[cand] = false;
        state.perm[s] = usize::MAX;
    }
    Ok(())
}

fn perm_consistent_partial(sys: &PartialOpSystem, perm: &[usize]) -> bool {
    for (x, &px) in perm.iter().enumerate() {
        if px == usize::MAX {
            continue;
        }
        for op in &sys.ops {
            if let (Some(dx), Some(dpx)) = (op.transitions[x], op.transitions[px])
                && perm[dx] != usize::MAX
                && perm[dx] != dpx
            {
                return false;
            }
        }
    }
    true
}

fn op_dom_matches(sys: &PartialOpSystem, a: usize, b: usize) -> bool {
    sys.ops
        .iter()
        .all(|op| op.transitions[a].is_some() == op.transitions[b].is_some())
}

fn verify_automorphism(sys: &PartialOpSystem, perm: &[usize]) -> bool {
    for (x, &px) in perm.iter().enumerate() {
        if sys.obs[px] != sys.obs[x] {
            return false;
        }
        for op in &sys.ops {
            match (op.transitions[x], op.transitions[px]) {
                (None, None) => {}
                (Some(dx), Some(dpx)) => {
                    if perm[dx] != dpx {
                        return false;
                    }
                }
                _ => return false,
            }
        }
    }
    true
}

fn check_idempotent_naturality(
    sys: &PartialOpSystem,
    idem: &[usize],
    h: &[usize],
) -> Result<(Option<bool>, Option<NaturalityWitness>), AlgebraError> {
    let n = sys.states.len();
    if h.len() != n {
        return Err(AlgebraError::ArityMismatch {
            expected: n,
            actual: h.len(),
        });
    }
    let mut seen = vec![false; n];
    for &v in h {
        if v >= n || seen[v] {
            return Err(AlgebraError::OutOfScope {
                detail: "morphism h is not a bijection".to_owned(),
            });
        }
        seen[v] = true;
    }
    if !verify_automorphism(sys, h) {
        return Err(AlgebraError::OutOfScope {
            detail: "morphism h does not preserve operations and observations".to_owned(),
        });
    }
    for x in 0..n {
        let hn = h[idem[x]];
        let nh = idem[h[x]];
        if hn != nh {
            return Ok((
                Some(false),
                Some(NaturalityWitness {
                    witness_state: sys.states[x].clone(),
                    h_of_n: sys.states[hn].clone(),
                    n_of_h: sys.states[nh].clone(),
                }),
            ));
        }
    }
    Ok((Some(true), None))
}
