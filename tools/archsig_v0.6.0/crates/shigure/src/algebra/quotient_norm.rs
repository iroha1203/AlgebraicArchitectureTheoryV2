//! AAT 第9章 §9.1–9.3, §9.6・第15章 §15.2–15.6・第20章 §20.7:
//! ガード付き部分操作の全域化商区間・保存切断（冪等正規化）・情報損失（端点観測核）・自然性検査。

use crate::algebra::poly::AlgebraError;
use crate::control::check_cancelled;
use crate::ir::provenance::MathClause;
use crate::limits::ShigureLimits;
use archsig_common::canonical::{Json, JsonObject};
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

impl TotalizedQuotientReport {
    pub fn to_json(&self, states: &[String]) -> Json {
        let fmt_cls = |cls: &[Vec<usize>]| -> Json {
            Json::Arr(
                cls.iter()
                    .map(|g| Json::Arr(g.iter().map(|&i| Json::str(&states[i])).collect()))
                    .collect(),
            )
        };
        let mut obj = JsonObject::from([
            ("state_count".into(), Json::Nat(self.state_count as u64)),
            ("has_partial_ops".into(), Json::Bool(self.has_partial_ops)),
            (
                "req_congruence_classes".into(),
                fmt_cls(&self.req_congruence_classes),
            ),
            ("obs_equiv_classes".into(), fmt_cls(&self.obs_equiv_classes)),
            ("interval_nonempty".into(), Json::Bool(self.interval_nonempty)),
            (
                "domain_preserved_and_reflected".into(),
                Json::Bool(self.domain_preserved_and_reflected),
            ),
            ("quotient_verified".into(), Json::Bool(self.quotient_verified)),
            (
                "clauses".into(),
                Json::Arr(
                    self.math_clauses
                        .iter()
                        .map(|c| Json::str(c.stable_id()))
                        .collect(),
                ),
            ),
        ]);
        if let Some(cx) = &self.conflict {
            obj.insert(
                "conflict".into(),
                Json::obj([
                    ("lhs_state", Json::str(&cx.lhs_state)),
                    ("rhs_state", Json::str(&cx.rhs_state)),
                    ("reason", Json::str(cx.reason.as_str())),
                    (
                        "word",
                        Json::Arr(cx.word.iter().map(Json::str).collect()),
                    ),
                    ("lhs_defined", Json::Bool(cx.lhs_defined)),
                    ("rhs_defined", Json::Bool(cx.rhs_defined)),
                    (
                        "lhs_obs",
                        cx.lhs_obs.as_ref().map_or(Json::Null, Json::str),
                    ),
                    (
                        "rhs_obs",
                        cx.rhs_obs.as_ref().map_or(Json::Null, Json::str),
                    ),
                ]),
            );
        }
        Json::Obj(obj)
    }
}

impl NormalizationSectionReport {
    pub fn to_json(&self) -> Json {
        let mut obj = JsonObject::from([
            (
                "quotient_classes".into(),
                Json::Arr(
                    self.quotient_classes
                        .iter()
                        .map(|g| Json::Arr(g.iter().map(Json::str).collect()))
                        .collect(),
                ),
            ),
            ("section_exists".into(), Json::Bool(self.section_exists)),
            (
                "representatives".into(),
                Json::Arr(self.representatives.iter().map(Json::str).collect()),
            ),
            (
                "idempotent_map".into(),
                Json::Arr(
                    self.idempotent_map
                        .iter()
                        .map(|&i| Json::Nat(i as u64))
                        .collect(),
                ),
            ),
            (
                "endpoint_obs_kernel_size".into(),
                Json::Nat(self.endpoint_obs_kernel_size as u64),
            ),
            ("verified".into(), Json::Bool(self.verified)),
            (
                "clauses".into(),
                Json::Arr(
                    self.math_clauses
                        .iter()
                        .map(|c| Json::str(c.stable_id()))
                        .collect(),
                ),
            ),
        ]);
        if let Some(ob) = &self.section_obstruction {
            obj.insert(
                "section_obstruction".into(),
                Json::obj([
                    ("class_index", Json::Nat(ob.class_index as u64)),
                    (
                        "candidate_states",
                        Json::Arr(ob.candidate_states.iter().map(Json::str).collect()),
                    ),
                    ("op_name", Json::str(&ob.op_name)),
                    ("detail", Json::str(&ob.detail)),
                ]),
            );
        }
        if let Some(il) = &self.info_loss_witness {
            obj.insert(
                "info_loss_witness".into(),
                Json::obj([
                    ("fiber_class_index", Json::Nat(il.fiber_class_index as u64)),
                    ("fixed_rep", Json::str(&il.fixed_rep)),
                    (
                        "swapped_pair",
                        Json::Arr(vec![
                            Json::str(&il.swapped_pair.0),
                            Json::str(&il.swapped_pair.1),
                        ]),
                    ),
                    ("detail", Json::str(&il.detail)),
                ]),
            );
        }
        if let Some(nh) = self.naturality_holds {
            obj.insert("naturality_holds".into(), Json::Bool(nh));
        }
        if let Some(nw) = &self.naturality_witness {
            obj.insert(
                "naturality_witness".into(),
                Json::obj([
                    ("witness_state", Json::str(&nw.witness_state)),
                    ("h_of_n", Json::str(&nw.h_of_n)),
                    ("n_of_h", Json::str(&nw.n_of_h)),
                ]),
            );
        }
        Json::Obj(obj)
    }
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
    let mut worklist: Vec<(usize, usize)> = Vec::new();
    for x in 0..total_n {
        let rx = uf_find(&mut parent, x);
        if rx != x {
            worklist.push((x, rx));
        }
    }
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
        let key = if x == bot { None } else { Some(sys.obs[x].as_str()) };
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
                detail: "observation equivalence refinement exceeded max_set_partitions"
                    .to_owned(),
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

pub use super::normalization_section::analyze_normalization_section;

fn find_shortest_distinguishing_word(
    sys: &PartialOpSystem,
    total_ops: &[Vec<usize>],
    bot: usize,
    lhs: usize,
    rhs: usize,
    limits: &ShigureLimits,
) -> Result<Vec<String>, AlgebraError> {
    let total_n = bot + 1;
    let total_obs = |s: usize| -> Option<&str> { (s < bot).then(|| sys.obs[s].as_str()) };
    if total_obs(lhs) != total_obs(rhs) {
        return Ok(Vec::new());
    }
    let mut queue = VecDeque::new();
    let mut visited = vec![false; total_n * total_n];
    let mut parent: Vec<Option<(usize, usize, usize)>> = vec![None; total_n * total_n];
    let start = lhs * total_n + rhs;
    visited[start] = true;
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
            let idx = na * total_n + nb;
            if !visited[idx] {
                visited[idx] = true;
                parent[idx] = Some((a, b, oi));
                if total_obs(na) != total_obs(nb) {
                    let mut word = Vec::new();
                    let mut cur = (na, nb);
                    while let Some((pa, pb, p_oi)) = parent[cur.0 * total_n + cur.1] {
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
) -> (PartialConflictReason, bool, bool, Option<String>, Option<String>) {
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
