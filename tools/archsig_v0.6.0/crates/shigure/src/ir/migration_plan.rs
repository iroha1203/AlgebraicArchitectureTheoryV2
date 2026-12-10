//! AAT 付録 E（§E.1–E.5）段階移行最適経路計画（`shigure_migration_plan`）IR と独立検証。

use crate::algebra::scalar::Rat;
use crate::ir::provenance::Provenance;
use crate::ir::term::CoeffDomain;
use crate::ir::validate::{
    ProvenancePolicy, TaskHeader, ValidationCtx, ValidationError,
};
use std::collections::{BTreeMap, BTreeSet, HashSet, VecDeque};

// ---- 1. 名前付き接続の移行幅・一時資源最適化（設定 E.3 / 定理 E.4 / 命題 E.7）----

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NamedBridgeEdgeSpec {
    pub id: String,
    pub u: String,
    pub v: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NamedBridgesSpec {
    pub vertices: Vec<String>,
    pub edges: Vec<NamedBridgeEdgeSpec>,
    pub max_width: Option<u64>,
    pub bridge_budget: Option<u64>,
    pub fixed_stages: Option<Vec<Vec<String>>>,
}

// ---- 2. 有限状態有向多重グラフの資源・費用・最適語グラフ（定理 E.5）----

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StateGraphStateSpec {
    pub id: String,
    pub resource: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StateGraphEdgeSpec {
    pub id: String,
    pub from: String,
    pub to: String,
    pub cost: Rat,
    pub width: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StateGraphSpec {
    pub states: Vec<StateGraphStateSpec>,
    pub edges: Vec<StateGraphEdgeSpec>,
    pub start: String,
    pub goal: String,
    pub max_width: u64,
}

// ---- 3. 時間付き局所費用の木分解合成と最適経路 groupoid（定理 E.6）----

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TreeVarSpec {
    pub id: String,
    pub domain: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TreeRelationSpec {
    pub id: String,
    pub vars: Vec<String>,
    pub tuples: Vec<Vec<String>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TreeCostEntrySpec {
    pub tuple: Vec<String>,
    pub cost: Rat,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TreeCostFnSpec {
    pub id: String,
    pub vars: Vec<String>,
    pub default_cost: Option<Rat>,
    pub entries: Vec<TreeCostEntrySpec>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TreeBagSpec {
    pub id: String,
    pub vars: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TreeEdgeSpec {
    pub a: String,
    pub b: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GroupoidStateIsoSpec {
    pub id: String,
    pub from: String,
    pub to: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GroupoidStepMorSpec {
    pub id: String,
    pub from: String,
    pub to: String,
    pub src_iso: String,
    pub dst_iso: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TreeGroupoidAlgoSpec {
    pub state_isos: Vec<GroupoidStateIsoSpec>,
    pub state_identities: Vec<(String, String)>,
    pub state_compositions: Vec<(String, String, String)>,
    pub state_var: Option<String>,
    pub alpha_var: Option<String>,
    pub beta_var: Option<String>,
    pub step_vars: Vec<String>,
    pub conn_vars: Vec<String>,
    pub fixed_vars: Vec<String>,
    pub step_mors: Vec<GroupoidStepMorSpec>,
    pub step_identities: Vec<(String, String)>,
    pub step_compositions: Vec<(String, String, String)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TreeGroupoidSpec {
    pub steps: usize,
    pub vars: Vec<TreeVarSpec>,
    pub relations: Vec<TreeRelationSpec>,
    pub cost_fns: Vec<TreeCostFnSpec>,
    pub bags: Vec<TreeBagSpec>,
    pub tree_edges: Vec<TreeEdgeSpec>,
    pub groupoid: Option<TreeGroupoidAlgoSpec>,
}

// ---- 統合タスクモデル ----

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MigrationPlanTaskSpec {
    pub name: String,
    pub coeff_domain: CoeffDomain,
    pub named_bridges: Option<NamedBridgesSpec>,
    pub state_graph: Option<StateGraphSpec>,
    pub tree_groupoid: Option<TreeGroupoidSpec>,
    pub unbounded_paths: bool,
    pub infinite_candidates: bool,
    pub provenance: Provenance,
    pub undeclared_unobserved_slots: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedMigrationPlanTask {
    spec: MigrationPlanTaskSpec,
}

impl CheckedMigrationPlanTask {
    pub fn validate(spec: MigrationPlanTaskSpec) -> Result<Self, ValidationError> {
        validate_migration_plan_task(spec)
    }

    pub fn header(&self) -> TaskHeader {
        TaskHeader {
            name: self.spec.name.clone(),
            coeff_domain: Some(self.spec.coeff_domain.clone()),
            provenance: self.spec.provenance.clone(),
        }
    }

    pub fn spec(&self) -> &MigrationPlanTaskSpec {
        &self.spec
    }

    pub fn name(&self) -> &str {
        &self.spec.name
    }

    pub fn coeff_domain(&self) -> &CoeffDomain {
        &self.spec.coeff_domain
    }

    pub fn named_bridges(&self) -> Option<&NamedBridgesSpec> {
        self.spec.named_bridges.as_ref()
    }

    pub fn state_graph(&self) -> Option<&StateGraphSpec> {
        self.spec.state_graph.as_ref()
    }

    pub fn tree_groupoid(&self) -> Option<&TreeGroupoidSpec> {
        self.spec.tree_groupoid.as_ref()
    }

    pub fn provenance(&self) -> &Provenance {
        &self.spec.provenance
    }

    pub fn all_unobserved_slots(&self) -> Vec<String> {
        self.spec.undeclared_unobserved_slots.clone()
    }
}

fn conv_err(detail: impl Into<String>) -> ValidationError {
    ValidationError::ConversionError {
        detail: detail.into(),
    }
}

pub fn validate_migration_plan_task(
    spec: MigrationPlanTaskSpec,
) -> Result<CheckedMigrationPlanTask, ValidationError> {
    let _vctx = ValidationCtx::begin(
        "migration_plan",
        &spec.name,
        Some(&spec.coeff_domain),
        &spec.provenance,
        ProvenancePolicy::RequireNonEmpty,
    )?;
    if !spec.unbounded_paths
        && !spec.infinite_candidates
        && spec.named_bridges.is_none()
        && spec.state_graph.is_none()
        && spec.tree_groupoid.is_none()
    {
        return Err(conv_err(format!(
            "migration_plan `{}` requires at least one analysis block or scope flag",
            spec.name
        )));
    }
    if let Some(nb) = &spec.named_bridges {
        validate_named_bridges(&spec.name, nb)?;
    }
    if let Some(sg) = &spec.state_graph {
        validate_state_graph(&spec.name, sg)?;
    }
    if let Some(tg) = &spec.tree_groupoid {
        validate_tree_groupoid(&spec.name, tg)?;
    }
    Ok(CheckedMigrationPlanTask { spec })
}

fn validate_named_bridges(task_name: &str, nb: &NamedBridgesSpec) -> Result<(), ValidationError> {
    let mut vset = HashSet::new();
    for v in &nb.vertices {
        if !vset.insert(v.as_str()) {
            return Err(conv_err(format!(
                "duplicate vertex `{v}` in `{task_name}.named_bridges`"
            )));
        }
    }
    let mut eids = HashSet::new();
    let mut pairs = HashSet::new();
    for e in &nb.edges {
        if !eids.insert(e.id.as_str()) {
            return Err(conv_err(format!(
                "duplicate edge `{}` in `{task_name}.named_bridges`",
                e.id
            )));
        }
        if !vset.contains(e.u.as_str()) || !vset.contains(e.v.as_str()) {
            return Err(conv_err(format!(
                "unknown vertex endpoint in edge `{}` of `{task_name}.named_bridges`",
                e.id
            )));
        }
        if e.u == e.v {
            return Err(conv_err(format!(
                "self-loop edge `{}` in `{task_name}.named_bridges`",
                e.id
            )));
        }
        let pair = if e.u <= e.v {
            (e.u.as_str(), e.v.as_str())
        } else {
            (e.v.as_str(), e.u.as_str())
        };
        if !pairs.insert(pair) {
            return Err(conv_err(format!(
                "duplicate undirected edge between `{}` and `{}` in `{task_name}.named_bridges`",
                e.u, e.v
            )));
        }
    }
    if let Some(w) = nb.max_width
        && w == 0
    {
        return Err(conv_err(format!(
            "`named_bridges.max_width` must be >= 1 in `{task_name}`"
        )));
    }
    if let Some(stages) = &nb.fixed_stages {
        let mut covered = HashSet::new();
        for (i, st) in stages.iter().enumerate() {
            if st.is_empty() {
                return Err(conv_err(format!(
                    "`named_bridges.fixed_stages[{i}]` must be non-empty in `{task_name}`"
                )));
            }
            for v in st {
                if !vset.contains(v.as_str()) {
                    return Err(conv_err(format!(
                        "unknown vertex `{v}` in `fixed_stages` of `{task_name}`"
                    )));
                }
                if !covered.insert(v.as_str()) {
                    return Err(conv_err(format!(
                        "duplicate vertex `{v}` in `fixed_stages` of `{task_name}`"
                    )));
                }
            }
        }
        if covered.len() != vset.len() {
            return Err(conv_err(format!(
                "`fixed_stages` must cover all vertices in `{task_name}`"
            )));
        }
    }
    if nb.max_width.is_none() && nb.bridge_budget.is_none() && nb.fixed_stages.is_none() {
        return Err(conv_err(format!(
            "`named_bridges` in `{task_name}` requires `max_width`, `bridge_budget`, or `fixed_stages`"
        )));
    }
    Ok(())
}

fn validate_state_graph(task_name: &str, sg: &StateGraphSpec) -> Result<(), ValidationError> {
    let mut sset = HashSet::new();
    for s in &sg.states {
        if !sset.insert(s.id.as_str()) {
            return Err(conv_err(format!(
                "duplicate state `{}` in `{task_name}.state_graph`",
                s.id
            )));
        }
    }
    if !sset.contains(sg.start.as_str()) || !sset.contains(sg.goal.as_str()) {
        return Err(conv_err(format!(
            "`state_graph` start/goal references unknown state in `{task_name}`"
        )));
    }
    let zero = Rat::from_int(0);
    let mut eids = HashSet::new();
    for e in &sg.edges {
        if !eids.insert(e.id.as_str()) {
            return Err(conv_err(format!(
                "duplicate edge `{}` in `{task_name}.state_graph`",
                e.id
            )));
        }
        if !sset.contains(e.from.as_str()) || !sset.contains(e.to.as_str()) {
            return Err(conv_err(format!(
                "edge `{}` endpoints reference unknown state in `{task_name}`",
                e.id
            )));
        }
        if e.cost < zero {
            return Err(conv_err(format!(
                "edge `{}` cost must be nonnegative in `{task_name}`",
                e.id
            )));
        }
    }
    Ok(())
}

fn validate_tree_groupoid(task_name: &str, tg: &TreeGroupoidSpec) -> Result<(), ValidationError> {
    let mut vdoms: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    for v in &tg.vars {
        if vdoms.contains_key(v.id.as_str()) {
            return Err(conv_err(format!(
                "duplicate var `{}` in `{task_name}.tree_groupoid`",
                v.id
            )));
        }
        if v.domain.is_empty() {
            return Err(conv_err(format!(
                "var `{}` domain must be non-empty in `{task_name}`",
                v.id
            )));
        }
        let mut dset = BTreeSet::new();
        for val in &v.domain {
            if !dset.insert(val.as_str()) {
                return Err(conv_err(format!(
                    "duplicate domain value `{val}` in var `{}` of `{task_name}`",
                    v.id
                )));
            }
        }
        vdoms.insert(v.id.as_str(), dset);
    }

    let check_tuple =
        |tup: &[String], vars: &[String], owner: &str| -> Result<(), ValidationError> {
            if tup.len() != vars.len() {
                return Err(conv_err(format!(
                    "tuple arity mismatch in `{owner}` of `{task_name}`"
                )));
            }
            for (val, vn) in tup.iter().zip(vars) {
                let dom = vdoms
                    .get(vn.as_str())
                    .ok_or_else(|| conv_err(format!("unknown var `{vn}` in `{owner}`")))?;
                if !dom.contains(val.as_str()) {
                    return Err(conv_err(format!(
                        "value `{val}` outside domain of var `{vn}` in `{owner}`"
                    )));
                }
            }
            Ok(())
        };

    let check_distinct_vars = |vars: &[String], owner: &str| -> Result<(), ValidationError> {
        let mut seen = HashSet::new();
        for v in vars {
            if !vdoms.contains_key(v.as_str()) {
                return Err(conv_err(format!(
                    "unknown var `{v}` in `{owner}` of `{task_name}`"
                )));
            }
            if !seen.insert(v.as_str()) {
                return Err(conv_err(format!(
                    "duplicate var `{v}` in `{owner}` of `{task_name}`"
                )));
            }
        }
        Ok(())
    };

    let mut rel_ids = HashSet::new();
    for rel in &tg.relations {
        if !rel_ids.insert(rel.id.as_str()) {
            return Err(conv_err(format!("duplicate relation `{}`", rel.id)));
        }
        check_distinct_vars(&rel.vars, &rel.id)?;
        for tup in &rel.tuples {
            check_tuple(tup, &rel.vars, &rel.id)?;
        }
    }

    let zero = Rat::from_int(0);
    let mut cf_ids = HashSet::new();
    for cf in &tg.cost_fns {
        if !cf_ids.insert(cf.id.as_str()) {
            return Err(conv_err(format!("duplicate cost_fn `{}`", cf.id)));
        }
        check_distinct_vars(&cf.vars, &cf.id)?;
        if let Some(d) = &cf.default_cost
            && *d < zero
        {
            return Err(conv_err(format!(
                "default cost must be nonnegative in cost_fn `{}`",
                cf.id
            )));
        }
        let mut seen_ent = HashSet::new();
        for ent in &cf.entries {
            check_tuple(&ent.tuple, &cf.vars, &cf.id)?;
            if ent.cost < zero {
                return Err(conv_err(format!(
                    "entry cost must be nonnegative in cost_fn `{}`",
                    cf.id
                )));
            }
            if !seen_ent.insert(ent.tuple.as_slice()) {
                return Err(conv_err(format!(
                    "duplicate entry tuple in cost_fn `{}`",
                    cf.id
                )));
            }
        }
    }

    if tg.bags.is_empty() {
        return Err(conv_err(format!(
            "`tree_groupoid` requires at least one bag in `{task_name}`"
        )));
    }
    let mut bag_idx: BTreeMap<&str, usize> = BTreeMap::new();
    let mut var_bags: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    for (idx, b) in tg.bags.iter().enumerate() {
        if bag_idx.insert(b.id.as_str(), idx).is_some() {
            return Err(conv_err(format!("duplicate bag `{}`", b.id)));
        }
        check_distinct_vars(&b.vars, &b.id)?;
        for v in &b.vars {
            var_bags.entry(v.as_str()).or_default().push(idx);
        }
    }
    for v in &tg.vars {
        if !var_bags.contains_key(v.id.as_str()) {
            return Err(conv_err(format!("var `{}` appears in no bag", v.id)));
        }
    }
    for rel in &tg.relations {
        if !tg
            .bags
            .iter()
            .any(|b| rel.vars.iter().all(|rv| b.vars.contains(rv)))
        {
            return Err(conv_err(format!(
                "relation `{}` support not contained in any bag",
                rel.id
            )));
        }
    }
    for cf in &tg.cost_fns {
        if !tg
            .bags
            .iter()
            .any(|b| cf.vars.iter().all(|cv| b.vars.contains(cv)))
        {
            return Err(conv_err(format!(
                "cost_fn `{}` support not contained in any bag",
                cf.id
            )));
        }
    }

    let mut adj = vec![Vec::new(); tg.bags.len()];
    let mut epairs = HashSet::new();
    for te in &tg.tree_edges {
        let ia = *bag_idx
            .get(te.a.as_str())
            .ok_or_else(|| conv_err(format!("unknown bag `{}`", te.a)))?;
        let ib = *bag_idx
            .get(te.b.as_str())
            .ok_or_else(|| conv_err(format!("unknown bag `{}`", te.b)))?;
        if ia == ib {
            return Err(conv_err("self-loop tree edge"));
        }
        let pair = if ia < ib { (ia, ib) } else { (ib, ia) };
        if !epairs.insert(pair) {
            return Err(conv_err("duplicate tree edge"));
        }
        adj[ia].push(ib);
        adj[ib].push(ia);
    }
    if tg.tree_edges.len() + 1 != tg.bags.len() {
        return Err(conv_err("bag tree edge count does not form a tree"));
    }
    if bfs_bags(&adj, 0, None).len() != tg.bags.len() {
        return Err(conv_err("bag tree is disconnected"));
    }
    for (vname, blist) in &var_bags {
        let allowed: HashSet<usize> = blist.iter().copied().collect();
        if bfs_bags(&adj, blist[0], Some(&allowed)).len() != allowed.len() {
            return Err(conv_err(format!(
                "running-intersection violated for var `{vname}`"
            )));
        }
    }

    if let Some(g) = &tg.groupoid {
        validate_groupoid_spec(tg.steps, &vdoms, g)?;
    }
    Ok(())
}

fn bfs_bags(adj: &[Vec<usize>], start: usize, allowed: Option<&HashSet<usize>>) -> HashSet<usize> {
    let mut vis = HashSet::new();
    let mut q = VecDeque::new();
    vis.insert(start);
    q.push_back(start);
    while let Some(u) = q.pop_front() {
        for &w in &adj[u] {
            if allowed.is_none_or(|s| s.contains(&w)) && vis.insert(w) {
                q.push_back(w);
            }
        }
    }
    vis
}

fn validate_groupoid_spec(
    steps: usize,
    vdoms: &BTreeMap<&str, BTreeSet<&str>>,
    g: &TreeGroupoidAlgoSpec,
) -> Result<(), ValidationError> {
    let mut iso_ids = HashSet::new();
    for iso in &g.state_isos {
        if !iso_ids.insert(iso.id.as_str()) {
            return Err(conv_err(format!("duplicate state_iso `{}`", iso.id)));
        }
    }
    for (_, iso) in &g.state_identities {
        if !iso_ids.contains(iso.as_str()) {
            return Err(conv_err(format!("unknown state_iso `{iso}`")));
        }
    }
    for (l, r, out) in &g.state_compositions {
        for x in [l, r, out] {
            if !iso_ids.contains(x.as_str()) {
                return Err(conv_err(format!("unknown state_iso `{x}`")));
            }
        }
    }
    let check_v = |vn: &str, must_be_iso: bool| -> Result<(), ValidationError> {
        let dom = vdoms
            .get(vn)
            .ok_or_else(|| conv_err(format!("unknown groupoid var `{vn}`")))?;
        if must_be_iso {
            for val in dom {
                if !iso_ids.contains(val) {
                    return Err(conv_err(format!(
                        "var `{vn}` value `{val}` is not a state_iso"
                    )));
                }
            }
        }
        Ok(())
    };
    if let Some(sv) = &g.state_var {
        check_v(sv, false)?;
    }
    let Some(av) = &g.alpha_var else {
        return Err(conv_err("groupoid requires alpha_var"));
    };
    let Some(bv) = &g.beta_var else {
        return Err(conv_err("groupoid requires beta_var"));
    };
    check_v(av, true)?;
    check_v(bv, true)?;
    for v in &g.step_vars {
        check_v(v, false)?;
    }
    for v in &g.conn_vars {
        check_v(v, true)?;
    }
    for v in &g.fixed_vars {
        check_v(v, false)?;
    }
    if steps == 0 {
        if g.state_var.is_none() || !g.step_vars.is_empty() || !g.conn_vars.is_empty() {
            return Err(conv_err(
                "groupoid with steps=0 requires state_var and empty step/conn vars",
            ));
        }
    } else if g.step_vars.len() != steps || g.conn_vars.len() + 1 != steps {
        return Err(conv_err("groupoid step_vars/conn_vars length mismatch"));
    }

    let mut mor_ids = HashSet::new();
    for m in &g.step_mors {
        if !mor_ids.insert(m.id.as_str()) {
            return Err(conv_err(format!("duplicate step_mor `{}`", m.id)));
        }
        if !iso_ids.contains(m.src_iso.as_str()) || !iso_ids.contains(m.dst_iso.as_str()) {
            return Err(conv_err(format!(
                "step_mor `{}` references unknown state_iso",
                m.id
            )));
        }
    }
    for (_, m) in &g.step_identities {
        if !mor_ids.contains(m.as_str()) {
            return Err(conv_err(format!("unknown step_mor `{m}`")));
        }
    }
    for (l, r, out) in &g.step_compositions {
        for x in [l, r, out] {
            if !mor_ids.contains(x.as_str()) {
                return Err(conv_err(format!("unknown step_mor `{x}`")));
            }
        }
    }
    Ok(())
}
