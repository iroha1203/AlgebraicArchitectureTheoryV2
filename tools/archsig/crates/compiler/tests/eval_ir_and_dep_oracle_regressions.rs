//! triage 射影・依存オラクル差分・式低下・キャッシュ/ハンドル整合の回帰テスト。

use crate::common;
use crate::common::TempDir;
use crate::common::compile_inline;
use archsig_common::control::Control;
use archsig_common::control::Signal;
use archsig_compiler::CompileCtx;
use archsig_compiler::ComposeRequest;
use archsig_compiler::DepAnalysisMode;
use archsig_compiler::DiffMode;
use archsig_compiler::DiffRequest;
use archsig_compiler::PlanObsMode;
use archsig_compiler::PlanObsRequest;
use archsig_compiler::SolveMode;
use archsig_compiler::SolveRequest;
use archsig_compiler::TriageRequest;
use archsig_compiler::VerifyMode;
use archsig_compiler::VerifyRequest;
use archsig_compiler::compile_and_run_compose;
use archsig_compiler::compile_and_run_diff;
use archsig_compiler::compile_and_run_diff_with_dep_mode;
use archsig_compiler::compile_and_run_plan_obs;
use archsig_compiler::compile_and_run_solve;
use archsig_compiler::compile_and_run_triage_with_dep_mode;
use archsig_compiler::compile_and_run_triage_with_jobs;
use archsig_compiler::compile_and_run_verify;
use archsig_compiler::run_ariadne_optimize_scope_with_stats;
use archsig_eval::InvariantStatus;
use archsig_eval::SlotKey;
use archsig_eval::VerifyEvalOptions;
use archsig_eval::evaluate_invariants;
use archsig_eval::plan_needed_observations;
use archsig_eval::values_equal;
use archsig_ir::EvidenceDoc;
use archsig_ir::FieldState;
use archsig_ir::IrDeclKind;
use archsig_ir::IrRat;
use archsig_ir::IrValue;
use archsig_ir::NextAction;
use archsig_ir::ResponseEnvelope;
use archsig_ir::SnapshotOverlay;
use archsig_ir::SourceFreshness;
use archsig_ir::StoredHandle;
use archsig_ir::UndeterminedCode;
use archsig_ir::UnifiedIr;
use archsig_ir::Verdict;
use archsig_ir::WireJson;
use archsig_ir::WireJsonExt;
use archsig_ir::load_evidence;
use archsig_ir::load_handle;
use archsig_ir::save_handle;
use num_bigint::BigInt;
use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::collections::VecDeque;
use std::fs;

// --- merged from issue6914_triage_regressions ---

#[test]
fn issue6914_triage_singleton_projection_preserves_verdict_conflicts_and_support_goal() {
    let schema = r#"
schema S version 1 {
  entity Service "svc" {
    cap: Z "cap";
  }
  entity Node "nd" {
    load: Z "load";
    owner: Ref<Service> "owner";
  }
}
"#;
    let law = r#"
law L using S {
  invariant required svc_ok(s: Service) {
    (s.cap >= 10) and (forall m: Node . m.load <= s.cap)
  }
}
"#;

    // Case 1: s_1..s_3 are singleton-satisfied; candidate s_0.cap = 5 violates svc_ok.
    let map_conflict = r#"
archmap M1 using S {
  origin o_sa observed via static_analysis @ "m.rs:1";
  origin o_llm proposed via llm_candidate @ "m.rs:2";
  snapshot v1 by o_sa {
    subject s_0: Service by o_sa { cap = 20; }
    subject n_0: Node by o_sa { load = 10; owner = @v1/s_0; }
    subject s_1: Service by o_sa { cap = 20; }
    subject n_1: Node by o_sa { load = 10; owner = @v1/s_1; }
    subject s_2: Service by o_sa { cap = 20; }
    subject n_2: Node by o_sa { load = 10; owner = @v1/s_2; }
    candidate s_0.cap = 5 by o_llm;
  }
}
"#;
    let ir1 = compile_inline(schema, law, map_conflict);
    let ctrl = Control::unlimited();
    let ctx1 = common::test_ctx(&ir1, &ctrl);
    let (env1, ev1) = compile_and_run_triage_with_jobs(
        &ctx1,
        &TriageRequest {
            snapshot: Some("v1".to_owned()),
            ..TriageRequest::default()
        },
        1,
    )
    .unwrap();
    let (env1_j4, ev1_j4) = compile_and_run_triage_with_jobs(
        &ctx1,
        &TriageRequest {
            snapshot: Some("v1".to_owned()),
            ..TriageRequest::default()
        },
        4,
    )
    .unwrap();
    assert_eq!(env1.verdict, Verdict::Refuted);
    assert_eq!(env1_j4.verdict, Verdict::Refuted);
    let codes1: Vec<&str> = env1.findings.iter().map(|f| f.code.as_str()).collect();
    let codes1_j4: Vec<&str> = env1_j4.findings.iter().map(|f| f.code.as_str()).collect();
    assert_eq!(codes1, codes1_j4);
    assert!(codes1.contains(&"multisource_conflict") && codes1.contains(&"conflict_set"));
    let ms1 = ev1.certificates["multisource"]
        .as_obj("multisource")
        .unwrap();
    assert!(ms1.contains_key("support_goal"));
    assert_eq!(
        ev1.certificates["multisource"],
        ev1_j4.certificates["multisource"]
    );

    // Case 2: All singleton invariants satisfied + singleton_tautology fallback keeps support_goal.
    let map_ok = r#"
archmap M2 using S {
  origin o_sa observed via static_analysis @ "m.rs:1";
  origin o_llm proposed via llm_candidate @ "m.rs:2";
  snapshot v1 by o_sa {
    subject s_0: Service by o_sa { cap = 20; }
    subject n_0: Node by o_sa { load = 10; owner = @v1/s_0; }
    subject s_1: Service by o_sa { cap = 20; }
    subject n_1: Node by o_sa { load = 10; owner = @v1/s_1; }
    candidate s_0.cap = 20 by o_llm;
  }
}
"#;
    let ir2 = compile_inline(schema, law, map_ok);
    let ctx2 = common::test_ctx(&ir2, &ctrl);
    let (env2, ev2) = compile_and_run_triage_with_jobs(
        &ctx2,
        &TriageRequest {
            snapshot: Some("v1".to_owned()),
            ..TriageRequest::default()
        },
        1,
    )
    .unwrap();
    assert_eq!(env2.verdict, Verdict::Established, "{env2:?}");
    let ms2 = ev2.certificates["multisource"]
        .as_obj("multisource")
        .unwrap();
    assert!(ms2.contains_key("support_goal"));

    // Case 3: Singleton observed violation on s_1 produces Refuted even with consistent s_0.
    let map_violated = r#"
archmap M3 using S {
  origin o_sa observed via static_analysis @ "m.rs:1";
  origin o_llm proposed via llm_candidate @ "m.rs:2";
  snapshot v1 by o_sa {
    subject s_0: Service by o_sa { cap = 20; }
    subject n_0: Node by o_sa { load = 10; owner = @v1/s_0; }
    subject s_1: Service by o_sa { cap = 5; }
    subject n_1: Node by o_sa { load = 10; owner = @v1/s_1; }
    candidate s_0.cap = 25 by o_llm;
  }
}
"#;
    let ir3 = compile_inline(schema, law, map_violated);
    let ctx3 = common::test_ctx(&ir3, &ctrl);
    let (env3, _) = compile_and_run_triage_with_jobs(
        &ctx3,
        &TriageRequest {
            snapshot: Some("v1".to_owned()),
            ..TriageRequest::default()
        },
        1,
    )
    .unwrap();
    assert_eq!(env3.verdict, Verdict::Refuted, "{env3:?}");
}

// --- merged from issue6916_dep_oracle_diff ---

struct SplitMix64(u64);

impl SplitMix64 {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn pick(&mut self, bound: usize) -> usize {
        (self.next_u64() as usize) % bound
    }

    fn chance(&mut self, num: usize, den: usize) -> bool {
        self.pick(den) < num
    }
}

#[derive(Clone, Copy, Debug)]
enum InvShape {
    SinglePosSubtree,
    DoubleQuant,
    NegatedForall,
    OuterEqQuant,
    ExistsChild,
    OptionRefMatch,
    CollectionOwned,
    WhenGuardedMode,
    MultiHopViews,
    LetAndIfControl,
    SharedLeaf2Hop,
    CyclicViewFallback,
    ExistsOverForall,
}

const SHAPES: [InvShape; 13] = [
    InvShape::SinglePosSubtree,
    InvShape::DoubleQuant,
    InvShape::NegatedForall,
    InvShape::OuterEqQuant,
    InvShape::ExistsChild,
    InvShape::OptionRefMatch,
    InvShape::CollectionOwned,
    InvShape::WhenGuardedMode,
    InvShape::MultiHopViews,
    InvShape::LetAndIfControl,
    InvShape::SharedLeaf2Hop,
    InvShape::CyclicViewFallback,
    InvShape::ExistsOverForall,
];

fn oracle_schema() -> &'static str {
    r#"
schema OracleSch version 1 {
  data Depth "depth" {
    Zero "z";
    Succ(Depth) "s";
  }
  entity Config "cfg" {
    thr: Z "thr";
  }
  entity Parent "pa" {
    twin: Ref<Parent> "twin";
    tag: Z "tag";
    mode: Z "mode";
    cap: Z "cap";
  }
  entity Child owned by owner: Parent "ch" {
    parent: Ref<Parent> "parent";
    cfg: Ref<Config> "cfg";
    tag: Z "tag";
    flag: Bool "flag";
    k: Z "k";
  }
  entity GrandChild "gc" {
    child: Ref<Child> "child";
    w: Z "w";
  }
}
"#
}

fn oracle_law() -> &'static str {
    r#"
law OracleLaw using OracleSch {
  view leaf_lim(c: Child, p: Parent): Z = c.cfg.thr + p.cap;
  view outer_check(c: Child, p: Parent): Bool = c.k <= leaf_lim(c, p);
  view choose_mode(m: Z, ok_all: Bool): Bool = match m {
    0 => true;
    _ => ok_all;
  };
  view cyc_ok(d: Depth, c: Child): Bool = match d {
    Zero => true;
    Succ(sub) => cyc_ok(sub, c);
  };

  invariant required single_pos(p: Parent) {
    forall c: Child . (c.parent.tag == p.tag) implies outer_check(c, p)
  }
  invariant required double_quant(p: Parent) {
    forall c: Child . forall d: Child .
      ((c.tag == p.tag) and (d.tag == p.tag)) implies ((c.k + d.k) <= (p.cap + 20))
  }
  invariant required neg_forall(p: Parent) {
    not (forall c: Child . (c.tag == p.tag) implies (c.k <= p.cap))
  }
  invariant required outer_eq_quant(p: Parent) {
    (p.mode == 1) == (forall c: Child . (c.tag == p.tag) implies (c.k <= p.cap))
  }
  invariant required exists_child(p: Parent) {
    exists c: Child . (c.tag == p.tag) and (c.k <= p.cap)
  }
  invariant required opt_ref_match(p: Parent) {
    forall mc: Option<Ref<Child>> . match mc {
      none => true;
      some(c) => (c.tag == p.tag) implies (c.k <= p.cap);
    }
  }
  invariant required coll_owned(p: Parent) {
    forall c: Child .
      forall ch in owned<Child>(c.parent) .
        (c.tag == p.tag) implies (ch.k <= p.cap)
  }
  invariant required when_mode(p: Parent)
    when p.mode == 1
  {
    forall c: Child . (c.tag == p.tag) implies (c.k <= p.cap)
  }
  invariant required view_chain(p: Parent) {
    choose_mode(p.mode, forall c: Child . (c.parent.tag == p.tag) implies outer_check(c, p))
  }
  invariant required let_if_ctrl(p: Parent) {
    let ok_all = forall c: Child . (c.tag == p.tag) implies (if c.flag then (c.k <= p.cap) else true) in
    if p.mode == 0 then true else ok_all
  }
  invariant required hop2_shared_leaf(p: Parent) {
    forall gc: GrandChild .
      (gc.child.parent.tag == p.tag) implies ((gc.w + gc.child.k) <= (p.cap + gc.child.cfg.thr))
  }
  invariant required cyclic_view_fallback(p: Parent) {
    forall c: Child . cyc_ok(Succ(Zero), c) and ((c.tag == p.tag) implies (c.k <= p.cap))
  }
  invariant required exists_over_forall(p: Parent) {
    exists flag_v in [true] . forall c: Child . (c.tag == p.tag and flag_v) implies (c.k <= p.cap)
  }
}
"#
}

fn shape_target(shape: InvShape) -> &'static str {
    match shape {
        InvShape::SinglePosSubtree => "OracleLaw.single_pos",
        InvShape::DoubleQuant => "OracleLaw.double_quant",
        InvShape::NegatedForall => "OracleLaw.neg_forall",
        InvShape::OuterEqQuant => "OracleLaw.outer_eq_quant",
        InvShape::ExistsChild => "OracleLaw.exists_child",
        InvShape::OptionRefMatch => "OracleLaw.opt_ref_match",
        InvShape::CollectionOwned => "OracleLaw.coll_owned",
        InvShape::WhenGuardedMode => "OracleLaw.when_mode",
        InvShape::MultiHopViews => "OracleLaw.view_chain",
        InvShape::LetAndIfControl => "OracleLaw.let_if_ctrl",
        InvShape::SharedLeaf2Hop => "OracleLaw.hop2_shared_leaf",
        InvShape::CyclicViewFallback => "OracleLaw.cyclic_view_fallback",
        InvShape::ExistsOverForall => "OracleLaw.exists_over_forall",
    }
}

fn build_snapshot_body(
    rng: &mut SplitMix64,
    snap_name: &str,
    pairs: usize,
    with_missing: bool,
) -> String {
    let mut lines = Vec::new();
    let thr = [0, 5][rng.pick(2)];
    lines.push(format!("    subject cfg0: Config {{ thr = {thr}; }}"));
    for i in 1..=pairs {
        let tag = if rng.chance(1, 5) { 1 } else { i };
        let mode = rng.pick(2);
        let cap = [5, 10, 20][rng.pick(3)];
        let twin = if pairs >= 2 && rng.chance(1, 4) {
            1 + ((i) % pairs)
        } else {
            i
        };
        lines.push(format!(
            "    subject p{i}: Parent {{ twin = @{snap_name}/p{twin}; tag = {tag}; mode = {mode}; cap = {cap}; }}"
        ));
    }
    for i in 1..=pairs {
        let parent_idx = if pairs >= 2 && rng.chance(1, 5) {
            1 + ((i) % pairs)
        } else {
            i
        };
        let ctag = if rng.chance(1, 4) { 1 } else { i };
        let flag = if rng.chance(4, 5) { "true" } else { "false" };
        let omit_k = with_missing && i == 1 && rng.chance(1, 2);
        let k = [2, 6, 15, 25][rng.pick(4)];
        if omit_k {
            lines.push(format!(
                "    subject ch{i}: Child owned by p{i} {{ parent = @{snap_name}/p{parent_idx}; cfg = @{snap_name}/cfg0; tag = {ctag}; flag = {flag}; }}"
            ));
        } else {
            lines.push(format!(
                "    subject ch{i}: Child owned by p{i} {{ parent = @{snap_name}/p{parent_idx}; cfg = @{snap_name}/cfg0; tag = {ctag}; flag = {flag}; k = {k}; }}"
            ));
        }
        let w = [1, 4, 12][rng.pick(3)];
        lines.push(format!(
            "    subject gc{i}: GrandChild {{ child = @{snap_name}/ch{i}; w = {w}; }}"
        ));
    }
    lines.join("\n")
}

fn normalized_findings(env: &ResponseEnvelope) -> BTreeSet<(String, String)> {
    env.findings
        .iter()
        .map(|f| (format!("{:?}", f.kind), f.code.as_str().to_owned()))
        .collect()
}

fn normalized_mus_sets(ev: &EvidenceDoc) -> BTreeSet<Vec<String>> {
    let Some(ms) = ev
        .certificates
        .get("multisource")
        .and_then(|v| v.as_obj("multisource").ok())
    else {
        return BTreeSet::new();
    };
    let Some(arr) = ms
        .get("minimal_conflict_sets")
        .and_then(|v| v.as_arr("minimal_conflict_sets").ok())
    else {
        return BTreeSet::new();
    };
    arr.iter()
        .map(|s| {
            let mut items: Vec<String> = s
                .as_arr("set")
                .unwrap()
                .iter()
                .filter_map(|x| x.as_str("sid").ok().map(str::to_owned))
                .collect();
            items.sort();
            items
        })
        .collect()
}

fn rev_obj(ev: &EvidenceDoc) -> Option<&archsig_ir::WireJsonObject> {
    ev.certificates
        .get("revision")
        .and_then(|v| v.as_obj("revision").ok())
}

fn rev_cone_set(ev: &EvidenceDoc) -> BTreeSet<String> {
    let Some(rev) = rev_obj(ev) else {
        return BTreeSet::new();
    };
    rev.get("invalidation_cone")
        .and_then(|v| v.as_arr("invalidation_cone").ok())
        .map(|arr| {
            arr.iter()
                .filter_map(|v| v.as_str("cone_item").ok().map(str::to_owned))
                .collect()
        })
        .unwrap_or_default()
}

/// P-11 独立評価器: `triage/lower` やフィールド/対象枝刈りを一切使わず、全候補スロットと全スナップショット
/// 対象上で `evaluate_invariants` を直接実行して全ソース同時整合（`Established` 可否）の真値を計算する。
fn independent_triage_all_sources_consistent(ir: &UnifiedIr, snap_id: &str, target: &str) -> bool {
    let snap = &ir.object_model.snapshots[snap_id];
    let cands = ir
        .candidate_family
        .candidates_by_snapshot
        .get(snap_id)
        .map(Vec::as_slice)
        .unwrap_or(&[]);

    let mut ov = SnapshotOverlay::for_snapshot(snap_id);
    let mut claimed: BTreeMap<(String, String), IrValue> = BTreeMap::new();
    for (sid, subj) in &snap.subjects {
        for (fname, fstate) in &subj.fields {
            if let FieldState::Known { value, .. } = fstate {
                claimed.insert((sid.clone(), fname.clone()), value.clone());
            }
        }
    }
    for c in cands {
        let key = (c.subject.clone(), c.field.clone());
        let Some(cval) = &c.value else {
            continue;
        };
        if let Some(prev) = claimed.get(&key) {
            if !values_equal(prev, cval) {
                return false;
            }
        } else {
            claimed.insert(key.clone(), cval.clone());
            ov.insert_known(key, cval.clone());
        }
    }
    let opts = VerifyEvalOptions {
        snapshot: Some(snap_id.to_owned()),
        targets: vec![target.to_owned()],
        bindings: BTreeMap::new(),
        overlay: Some(ov),
        excluded_subjects: None,
    };
    let outcomes = evaluate_invariants(ir, &opts, Some(&Control::unlimited())).unwrap();
    outcomes
        .iter()
        .all(|o| matches!(o.status, InvariantStatus::Established { .. }))
}

/// P-11 独立評価器: スナップショット単体の不変条件成立を `evaluate_invariants` で直接評価する。
fn independent_eval_snap_consistent(ir: &UnifiedIr, snap_id: &str, target: &str) -> bool {
    let opts = VerifyEvalOptions {
        snapshot: Some(snap_id.to_owned()),
        targets: vec![target.to_owned()],
        bindings: BTreeMap::new(),
        overlay: None,
        excluded_subjects: None,
    };
    let outcomes = evaluate_invariants(ir, &opts, Some(&Control::unlimited())).unwrap();
    outcomes
        .iter()
        .all(|o| matches!(o.status, InvariantStatus::Established { .. }))
}

/// P-11 独立意味錐オラクル: `v1` と `v2` の差分スカラー座標集合 `delta` と、各 subject の不変条件が
/// 実際に意味依存する全スカラー座標（未変更座標を含む単一座標摂動で真偽が変わる座標）から
/// BFS で意味無効化錐を構成する。戻り値は `(delta, semantic_cone)`。
fn independent_semantic_cone(ir: &UnifiedIr, target: &str) -> (BTreeSet<String>, BTreeSet<String>) {
    let v1 = &ir.object_model.snapshots["v1"];
    let v2 = &ir.object_model.snapshots["v2"];
    let mut delta: BTreeSet<String> = BTreeSet::new();
    let mut scalar_coords: BTreeMap<(String, String), (IrValue, IrValue)> = BTreeMap::new();

    for (sid, s1) in &v1.subjects {
        for (fname, f1) in &s1.fields {
            if let FieldState::Known {
                value: val1, ty, ..
            } = f1
            {
                let is_scalar = matches!(
                    ty,
                    archsig_lang::check::schema::ResolvedType::Z
                        | archsig_lang::check::schema::ResolvedType::Q
                        | archsig_lang::check::schema::ResolvedType::Bool
                        | archsig_lang::check::schema::ResolvedType::Fp(_)
                );
                if !is_scalar {
                    continue;
                }
                if let Some(FieldState::Known { value: val2, .. }) =
                    v2.subjects.get(sid).and_then(|s| s.fields.get(fname))
                {
                    scalar_coords
                        .insert((sid.clone(), fname.clone()), (val1.clone(), val2.clone()));
                    if !values_equal(val1, val2) {
                        delta.insert(format!("{sid}.{fname}"));
                    }
                }
            }
        }
    }

    let inv = &ir.constraint_system.invariants[target];
    let param_name = &inv.entity_params[0].0;
    let mut supports: Vec<BTreeSet<String>> = Vec::new();
    for (sid, subj) in &v1.subjects {
        if !subj.type_qname.ends_with(".Parent") {
            continue;
        }
        let bindings = BTreeMap::from([(param_name.clone(), ("v1".to_owned(), sid.clone()))]);
        let eval_with = |ov: SnapshotOverlay| -> bool {
            let opts = VerifyEvalOptions {
                snapshot: Some("v1".to_owned()),
                targets: vec![target.to_owned()],
                bindings: bindings.clone(),
                overlay: Some(ov),
                excluded_subjects: None,
            };
            let out = evaluate_invariants(ir, &opts, Some(&Control::unlimited())).unwrap();
            out.iter()
                .all(|o| matches!(o.status, InvariantStatus::Established { .. }))
        };
        let base_ok = eval_with(SnapshotOverlay::for_snapshot("v1"));
        let mut supp = BTreeSet::new();
        for ((csid, cfname), (val1, val2)) in &scalar_coords {
            let coord = format!("{csid}.{cfname}");
            let mut probes: Vec<IrValue> = Vec::new();
            if !values_equal(val1, val2) {
                probes.push(val2.clone());
            }
            match val1 {
                // `±1000` 摂動は小領域タグ/モード値（0..3）との偶発一致（死んだガード枝の偽活性化）を避けつつ、
                // 活性な等式ガードの破壊と活性な不等式の反転を独立に検出する。
                IrValue::Int(n) => {
                    probes.push(IrValue::Int(n + 1000));
                    probes.push(IrValue::Int(n - 1000));
                }
                IrValue::Bool(b) => probes.push(IrValue::Bool(!b)),
                _ => {}
            }
            for probe in probes {
                let mut ov = SnapshotOverlay::for_snapshot("v1");
                ov.insert_known((csid.clone(), cfname.clone()), probe);
                if eval_with(ov) != base_ok {
                    supp.insert(coord);
                    break;
                }
            }
        }
        if !supp.is_empty() {
            supports.push(supp);
        }
    }

    let mut cone = delta.clone();
    let mut q: VecDeque<String> = delta.iter().cloned().collect();
    while let Some(cur) = q.pop_front() {
        for supp in &supports {
            if supp.contains(&cur) {
                for s in supp {
                    if cone.insert(s.clone()) {
                        q.push_back(s.clone());
                    }
                }
            }
        }
    }
    (delta, cone)
}

struct DiffSnapState {
    thr: i64,
    p_tag: Vec<usize>,
    p_mode: Vec<usize>,
    p_cap: Vec<i64>,
    p_twin: Vec<usize>,
    c_parent: Vec<usize>,
    c_tag: Vec<usize>,
    c_flag: Vec<bool>,
    c_k: Vec<i64>,
    gc_w: Vec<i64>,
}

impl DiffSnapState {
    fn render(&self, snap: &str) -> String {
        let pairs = self.p_tag.len();
        let mut lines = vec![format!(
            "    subject cfg0: Config {{ thr = {}; }}",
            self.thr
        )];
        for i in 0..pairs {
            let idx = i + 1;
            lines.push(format!(
                "    subject p{idx}: Parent {{ twin = @{snap}/p{}; tag = {}; mode = {}; cap = {}; }}",
                self.p_twin[i], self.p_tag[i], self.p_mode[i], self.p_cap[i]
            ));
        }
        for i in 0..pairs {
            let idx = i + 1;
            lines.push(format!(
                "    subject ch{idx}: Child owned by p{idx} {{ parent = @{snap}/p{}; cfg = @{snap}/cfg0; tag = {}; flag = {}; k = {}; }}",
                self.c_parent[i], self.c_tag[i], self.c_flag[i], self.c_k[i]
            ));
            lines.push(format!(
                "    subject gc{idx}: GrandChild {{ child = @{snap}/ch{idx}; w = {}; }}",
                self.gc_w[i]
            ));
        }
        lines.join("\n")
    }
}

/// Diff 用スナップショット対: `v1` からランダムに 2〜4 箇所（関連・無関係両方を含む）のみを変更して `v2` を
/// 生成することで、フィールド・対象無枝刈りの `NaiveOracle` が上限内で厳密完走できるようにする。
fn build_diff_pair_bodies(rng: &mut SplitMix64, pairs: usize) -> (String, String) {
    let mut st = DiffSnapState {
        thr: [0, 5][rng.pick(2)],
        p_tag: (1..=pairs)
            .map(|i| if rng.chance(1, 5) { 1 } else { i })
            .collect(),
        p_mode: (0..pairs).map(|_| rng.pick(2)).collect(),
        p_cap: (0..pairs).map(|_| [5, 10, 20][rng.pick(3)]).collect(),
        p_twin: (1..=pairs)
            .map(|i| {
                if pairs >= 2 && rng.chance(1, 4) {
                    1 + (i % pairs)
                } else {
                    i
                }
            })
            .collect(),
        c_parent: (1..=pairs)
            .map(|i| {
                if pairs >= 2 && rng.chance(1, 5) {
                    1 + (i % pairs)
                } else {
                    i
                }
            })
            .collect(),
        c_tag: (1..=pairs)
            .map(|i| if rng.chance(1, 4) { 1 } else { i })
            .collect(),
        c_flag: (0..pairs).map(|_| rng.chance(4, 5)).collect(),
        c_k: (0..pairs).map(|_| [2, 6, 15, 25][rng.pick(4)]).collect(),
        gc_w: (0..pairs).map(|_| [1, 4, 12][rng.pick(3)]).collect(),
    };
    let v1_body = st.render("v1");
    let mut_count = 2 + rng.pick(3);
    for _ in 0..mut_count {
        let idx = rng.pick(pairs);
        match rng.pick(8) {
            0 => st.thr = if st.thr == 0 { 5 } else { 0 },
            1 => st.p_cap[idx] = [5, 10, 20][rng.pick(3)],
            2 => st.p_mode[idx] = 1 - st.p_mode[idx],
            3 => st.c_k[idx] = [2, 6, 15, 25][rng.pick(4)],
            4 => st.c_flag[idx] = !st.c_flag[idx],
            5 => st.gc_w[idx] = [1, 4, 12][rng.pick(3)],
            6 => st.c_tag[idx] = 1 + rng.pick(pairs),
            _ => {
                if pairs >= 2 {
                    st.c_parent[idx] = 1 + (st.c_parent[idx] % pairs);
                    st.p_twin[idx] = 1 + (st.p_twin[idx] % pairs);
                    st.p_tag[idx] = 1 + rng.pick(pairs);
                }
            }
        }
    }
    let v2_body = st.render("v2");
    (v1_body, v2_body)
}

#[test]
fn issue6916_parametric_pruned_vs_naive_oracle_320_cases() {
    let mut rng = SplitMix64(0x6916_DEAD_BEEF_CAFE);
    let schema = oracle_schema();
    let law = oracle_law();

    // 160 triage cases + 160 diff cases = 320 deterministic scenarios across all 12 invariant shapes.
    let mut triage_checked = 0usize;
    let mut diff_checked = 0usize;
    let mut nontrivial_sem_cone_cases = 0usize;

    for case_idx in 0..325usize {
        let shape = SHAPES[case_idx % SHAPES.len()];
        let target = shape_target(shape);
        let pairs = 2 + (case_idx % 2); // 2 or 3 subtrees keeps NaiveOracle fast and within budget

        if case_idx % 2 == 0 {
            let body = build_snapshot_body(&mut rng, "s1", pairs, true);
            let mut cands = Vec::new();
            let k1 = [2, 12, 30][rng.pick(3)];
            let k2 = [3, 28][rng.pick(2)];
            cands.push(format!("    candidate ch1.k = {k1} by o2;"));
            if rng.chance(1, 2) {
                cands.push(format!("    candidate ch1.k = {k2} by o3;"));
            }
            if rng.chance(1, 2) {
                let pcap = [4, 25][rng.pick(2)];
                cands.push(format!("    candidate p1.cap = {pcap} by o2;"));
            }
            if rng.chance(1, 3) {
                let pmode = rng.pick(2);
                cands.push(format!("    candidate p1.mode = {pmode} by o3;"));
            }
            if rng.chance(1, 3) {
                let ck2 = [2, 18, 30][rng.pick(3)];
                cands.push(format!("    candidate ch2.k = {ck2} by o3;"));
            }
            if rng.chance(1, 3) {
                let thr_c = [0, 5][rng.pick(2)];
                cands.push(format!("    candidate cfg0.thr = {thr_c} by o2;"));
            }
            if rng.chance(1, 4) {
                let gcw = [1, 12][rng.pick(2)];
                cands.push(format!("    candidate gc1.w = {gcw} by o3;"));
            }
            let map = format!(
                "archmap M using OracleSch {{\n  origin o1 observed via runtime_observation @ \"o.rs:1\";\n  origin o2 proposed via llm_candidate @ \"o.rs:2\";\n  origin o3 proposed via static_analysis @ \"o.rs:3\";\n  snapshot s1 by o1 {{\n{body}\n{}\n  }}\n}}\n",
                cands.join("\n")
            );
            let mut ir = compile_inline(schema, law, &map);
            ir.limits.max_enum_points = 4096;
            let _ctx_ctl = Control::unlimited();
            let ctx = common::test_ctx(&ir, &_ctx_ctl);
            let req = TriageRequest {
                snapshot: Some("s1".to_owned()),
                targets: vec![target.to_owned()],
                ..TriageRequest::default()
            };
            let (env_p, ev_p) =
                compile_and_run_triage_with_dep_mode(&ctx, &req, 1, DepAnalysisMode::Pruned)
                    .unwrap_or_else(|e| {
                        panic!("case {case_idx} ({target}) Pruned triage err: {e}")
                    });
            let (env_o, ev_o) =
                compile_and_run_triage_with_dep_mode(&ctx, &req, 1, DepAnalysisMode::NaiveOracle)
                    .unwrap_or_else(|e| {
                        panic!("case {case_idx} ({target}) Oracle triage err: {e}")
                    });

            assert_ne!(
                env_o.verdict,
                Verdict::Undetermined,
                "case {case_idx} ({target}) triage Oracle hit Undetermined: {env_o:?}"
            );
            assert_ne!(
                env_p.verdict,
                Verdict::Undetermined,
                "case {case_idx} ({target}) triage Pruned hit Undetermined: {env_p:?}"
            );
            assert_eq!(
                env_p.verdict, env_o.verdict,
                "case {case_idx} ({target}) triage verdict mismatch\nPruned: {env_p:?}\nOracle: {env_o:?}"
            );
            assert_eq!(
                env_p.exit_code, env_o.exit_code,
                "case {case_idx} ({target}) triage exit_code mismatch"
            );
            assert_eq!(
                normalized_findings(&env_p),
                normalized_findings(&env_o),
                "case {case_idx} ({target}) triage findings mismatch"
            );
            assert_eq!(
                normalized_mus_sets(&ev_p),
                normalized_mus_sets(&ev_o),
                "case {case_idx} ({target}) triage MUS mismatch"
            );
            let indep_ok = independent_triage_all_sources_consistent(&ir, "s1", target);
            assert_eq!(
                env_p.verdict == Verdict::Established,
                indep_ok,
                "case {case_idx} ({target}) triage verdict disagreed with independent evaluator (Pruned={:?}, indep_ok={indep_ok})",
                env_p.verdict
            );
            triage_checked += 1;
        } else {
            let (v1_body, v2_body) = build_diff_pair_bodies(&mut rng, pairs);
            let map = format!(
                "archmap M using OracleSch {{\n  origin o1 observed via runtime_observation @ \"o.rs:1\";\n  snapshot v1 by o1 {{\n{v1_body}\n  }}\n  snapshot v2 by o1 {{\n{v2_body}\n  }}\n}}\n"
            );
            let mut ir = compile_inline(schema, law, &map);
            ir.limits.max_enum_points = 4096;
            let _ctx_ctl = Control::unlimited();
            let ctx = common::test_ctx(&ir, &_ctx_ctl);
            let req = DiffRequest {
                mode: DiffMode::Snapshots,
                base_snapshot: Some("v1".to_owned()),
                target_snapshot: Some("v2".to_owned()),
                targets: vec![target.to_owned()],
                ..DiffRequest::default()
            };
            let (env_p, ev_p) =
                compile_and_run_diff_with_dep_mode(&ctx, &req, DepAnalysisMode::Pruned)
                    .unwrap_or_else(|e| panic!("case {case_idx} ({target}) Pruned diff err: {e}"));
            let (env_o, ev_o) =
                compile_and_run_diff_with_dep_mode(&ctx, &req, DepAnalysisMode::NaiveOracle)
                    .unwrap_or_else(|e| panic!("case {case_idx} ({target}) Oracle diff err: {e}"));

            assert_ne!(
                env_o.verdict,
                Verdict::Undetermined,
                "case {case_idx} ({target}) Oracle hit Undetermined: {env_o:?}"
            );
            assert_ne!(
                env_p.verdict,
                Verdict::Undetermined,
                "case {case_idx} ({target}) Pruned hit Undetermined: {env_p:?}"
            );
            assert_eq!(
                env_p.verdict, env_o.verdict,
                "case {case_idx} ({target}) diff verdict mismatch\nPruned: {env_p:?}\nOracle: {env_o:?}"
            );
            assert_eq!(
                env_p.exit_code, env_o.exit_code,
                "case {case_idx} ({target}) diff exit_code mismatch"
            );
            assert_eq!(
                normalized_findings(&env_p),
                normalized_findings(&env_o),
                "case {case_idx} ({target}) diff findings mismatch"
            );

            let indep_before = independent_eval_snap_consistent(&ir, "v1", target);
            let indep_after = independent_eval_snap_consistent(&ir, "v2", target);
            let (sem_delta, sem_cone) = independent_semantic_cone(&ir, target);
            if sem_cone.len() > sem_delta.len() {
                nontrivial_sem_cone_cases += 1;
            }

            if let (Some(rp), Some(ro)) = (rev_obj(&ev_p), rev_obj(&ev_o)) {
                assert_eq!(
                    rp.get("before_consistent"),
                    Some(&archsig_ir::WireJson::Bool(indep_before)),
                    "case {case_idx} ({target}) before_consistent disagreed with independent evaluator"
                );
                assert_eq!(
                    rp.get("after_consistent"),
                    Some(&archsig_ir::WireJson::Bool(indep_after)),
                    "case {case_idx} ({target}) after_consistent disagreed with independent evaluator"
                );
                assert_eq!(
                    rp.get("before_consistent"),
                    ro.get("before_consistent"),
                    "case {case_idx} ({target}) before_consistent mismatch"
                );
                assert_eq!(
                    rp.get("after_consistent"),
                    ro.get("after_consistent"),
                    "case {case_idx} ({target}) after_consistent mismatch"
                );
                assert_eq!(
                    rp.get("outside_projection_equal"),
                    ro.get("outside_projection_equal"),
                    "case {case_idx} ({target}) outside_projection_equal mismatch\nPruned rev: {rp:?}\nOracle rev: {ro:?}"
                );
                let cone_p = rev_cone_set(&ev_p);
                let cone_o = rev_cone_set(&ev_o);
                assert!(
                    sem_cone.is_subset(&cone_p),
                    "case {case_idx} ({target}) Pruned cone {cone_p:?} missed semantic cone {sem_cone:?}"
                );
                assert!(
                    cone_p.is_subset(&cone_o),
                    "case {case_idx} ({target}) Pruned cone {cone_p:?} not subset of Oracle cone {cone_o:?}"
                );
            }
            diff_checked += 1;
        }
    }

    assert_eq!(triage_checked + diff_checked, 325);
    assert!(
        nontrivial_sem_cone_cases > 0,
        "independent_semantic_cone must exercise non-trivial BFS propagation beyond delta"
    );
}

#[test]
fn p11_exact_invalidation_cone_equality_and_disjoint_subtree_isolation() {
    let schema = r#"
schema IsoSch version 1 {
  entity Node "n" {
    x: Z "x";
    y: Z "y";
    noise: Z "noise";
  }
}
"#;
    let law = r#"
law IsoLaw using IsoSch {
  invariant required eq_xy(n: Node) { n.x == n.y }
}
"#;
    let map_single = r#"
archmap M using IsoSch {
  origin o1 observed via static_analysis @ "a.rs:1";
  snapshot v1 by o1 { subject n1: Node { x = 1; y = 1; noise = 10; } }
  snapshot v2 by o1 { subject n1: Node { x = 2; y = 2; noise = 10; } }
}
"#;
    let ir_single = compile_inline(schema, law, map_single);
    let _ctx_s_ctl = Control::unlimited();
    let ctx_s = common::test_ctx(&ir_single, &_ctx_s_ctl);
    let req = DiffRequest {
        mode: DiffMode::Snapshots,
        base_snapshot: Some("v1".to_owned()),
        target_snapshot: Some("v2".to_owned()),
        targets: vec!["IsoLaw.eq_xy".to_owned()],
        ..DiffRequest::default()
    };
    let (_, ev_p) =
        compile_and_run_diff_with_dep_mode(&ctx_s, &req, DepAnalysisMode::Pruned).unwrap();
    let (_, ev_o) =
        compile_and_run_diff_with_dep_mode(&ctx_s, &req, DepAnalysisMode::NaiveOracle).unwrap();
    let cone_p = rev_cone_set(&ev_p);
    let cone_o = rev_cone_set(&ev_o);
    let expected_single: BTreeSet<String> =
        ["n1.x".to_owned(), "n1.y".to_owned()].into_iter().collect();
    assert_eq!(cone_p, expected_single);
    assert!(cone_o.contains("n1.noise"));
    assert_eq!(
        cone_p,
        cone_o
            .iter()
            .filter(|c| !c.ends_with(".noise"))
            .cloned()
            .collect::<BTreeSet<_>>()
    );

    let map_disjoint = r#"
archmap M using IsoSch {
  origin o1 observed via static_analysis @ "a.rs:1";
  snapshot v1 by o1 {
    subject n1: Node { x = 1; y = 1; noise = 10; }
    subject n2: Node { x = 5; y = 5; noise = 20; }
  }
  snapshot v2 by o1 {
    subject n1: Node { x = 2; y = 1; noise = 10; }
    subject n2: Node { x = 5; y = 5; noise = 20; }
  }
}
"#;
    let ir_disj = compile_inline(schema, law, map_disjoint);
    let _ctx_d_ctl = Control::unlimited();
    let ctx_d = common::test_ctx(&ir_disj, &_ctx_d_ctl);
    let (env_dp, ev_dp) =
        compile_and_run_diff_with_dep_mode(&ctx_d, &req, DepAnalysisMode::Pruned).unwrap();
    let (env_do, _) =
        compile_and_run_diff_with_dep_mode(&ctx_d, &req, DepAnalysisMode::NaiveOracle).unwrap();
    assert_eq!(env_dp.verdict, Verdict::Refuted);
    assert_eq!(env_do.verdict, Verdict::Refuted);
    assert_eq!(rev_cone_set(&ev_dp), expected_single);
}

// --- merged from issue7040_eval_ir_poly_regressions ---

fn mk_ctx<'a>(ir: &'a archsig_ir::UnifiedIr, ctrl: &'a Control) -> CompileCtx<'a> {
    CompileCtx {
        ir,
        state_dir: None,
        control: ctrl,
        no_cache: true,
        no_fsync: true,
        source_freshness: SourceFreshness::Unchecked,
    }
}

#[test]
fn issue7040_1_ir_rat_math_ordering_and_plan_obs_min_cost() {
    let r_half = IrRat::try_new(BigInt::from(1), BigInt::from(2)).unwrap();
    let r_two_fifths = IrRat::try_new(BigInt::from(2), BigInt::from(5)).unwrap();
    assert!(r_two_fifths < r_half, "2/5 must be mathematically < 1/2");

    let schema = r#"
schema S version 1 {
  entity E "e" {
    a: Q "a";
    b: Q "b";
    s: Set<Q> "s";
  }
}
"#;
    let law = r#"
law L using S {
  expose ex(e: E) {
    reads e.s;
    observe_cost e.a = 1/2;
    observe_cost e.b = 2/5;
  }
  invariant required check(e: E) {
    e.a + e.b >= 0
  }
}
"#;
    let map = r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e1: E {
      s = {1/2, 2/5, 1/3};
    }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let e1 = &ir.object_model.snapshots["v1"].subjects["e1"];
    let FieldState::Known {
        value: IrValue::Set(set_vals),
        ..
    } = &e1.fields["s"]
    else {
        panic!("expected Set<Q>");
    };
    assert_eq!(
        set_vals,
        &vec![
            IrValue::Rat(IrRat::try_new(1.into(), 3.into()).unwrap()),
            IrValue::Rat(IrRat::try_new(2.into(), 5.into()).unwrap()),
            IrValue::Rat(IrRat::try_new(1.into(), 2.into()).unwrap()),
        ]
    );

    let missing = BTreeSet::from([SlotKey::new("v1", "e1", "a"), SlotKey::new("v1", "e1", "b")]);
    let plan = plan_needed_observations(&ir, Some("v1"), &missing, &[], None).unwrap();
    assert_eq!(plan.missing_slots.len(), 2);
    assert_eq!(plan.missing_slots[0].field, "b");
    assert_eq!(
        plan.minimal_for_feasibility,
        vec![SlotKey::new("v1", "e1", "b")]
    );
}

#[test]
fn issue7040_2_fp_negative_literal_and_ctor_qname_digest_invariance() {
    let schema = r#"
schema S version 1 {
  data Mode "mode" { A "a"; B "b"; }
  entity E "e" {
    fp_set: Set<Fp(7)> "fp_set";
    fp_val: Fp(7) "fp_val";
    q_val: Q "q_val";
    x: Q "x";
    mode: Mode "mode";
  }
}
"#;
    let law_unformatted = r#"
law L using S {
  invariant required ok(e: E) {
    (8 mod 7) in e.fp_set
    and e.mode == Mode.B
    and (match e.fp_val { -1 mod 7 => (8 mod 7) == (1 mod 7); _ => false; })
    and (match e.q_val { 2/4 => true; _ => false; })
  }
  change touch_mode(e: E, m: Mode, dx: Q) {
    allow e.mode = m;
    allow e.x = e.x + dx;
    goal e.x' == 1/2 and m == Mode.B and (match e.fp_val { -1 mod 7 => true; _ => false; })
      and (match e.q_val { 2/4 => true; _ => false; });
  }
}
"#;
    let law_formatted = r#"
law L using S {
  invariant required ok(e: E) {
    (1 mod 7) in e.fp_set
    and e.mode == S.Mode.B
    and (match e.fp_val { 6 mod 7 => (1 mod 7) == (1 mod 7); _ => false; })
    and (match e.q_val { 1/2 => true; _ => false; })
  }
  change touch_mode(e: E, m: Mode, dx: Q) {
    allow e.mode = m;
    allow e.x = e.x + dx;
    goal e.x' == 1/2 and m == S.Mode.B and (match e.fp_val { 6 mod 7 => true; _ => false; })
      and (match e.q_val { 1/2 => true; _ => false; });
  }
}
"#;
    let map_unformatted = r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e1: E {
      fp_set = {-1 mod 7, 6 mod 7, 8 mod 7};
      fp_val = 6 mod 7;
      q_val = 1/2;
      x = 0;
      mode = Mode.A;
    }
  }
}
"#;
    let map_formatted = r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e1: E {
      fp_set = {6 mod 7, 1 mod 7};
      fp_val = 6 mod 7;
      q_val = 2/4;
      x = 0;
      mode = S.Mode.A;
    }
  }
}
"#;
    let ir1 = compile_inline(schema, law_unformatted, map_unformatted);
    let ir2 = compile_inline(schema, law_formatted, map_formatted);

    let e1_a = &ir1.object_model.snapshots["v1"].subjects["e1"];
    let e1_b = &ir2.object_model.snapshots["v1"].subjects["e1"];
    assert_eq!(
        e1_a.fields["fp_set"], e1_b.fields["fp_set"],
        "Set<Fp(7)> with -1 mod 7 and 6 mod 7 must collapse to single canonical 6 mod 7"
    );
    assert_eq!(
        e1_a.fields["mode"], e1_b.fields["mode"],
        "short and qualified Ctor names must lower to identical FQCN"
    );
    assert_eq!(ir1.ir_digest, ir2.ir_digest);

    // Mixed coalgebra_specialize match on -1 mod 7 and 2/4 against canonical snapshot values (separate rings)
    let ctrl = Control::unlimited();
    let ir_fp = compile_inline(
        r#"schema S version 1 { data Mode "m" { A "a"; B "b"; } entity E "e" { fp_val: Fp(7) "fp"; y: Fp(7) "y"; mode: Mode "m"; } }"#,
        r#"law L using S {
          invariant required ok(e: E) { e.mode == Mode.B and (match e.fp_val { -1 mod 7 => e.y == 1 mod 7; _ => false; }) }
          change ch(e: E, m: Mode, dy: Fp(7)) {
            allow e.mode = m;
            allow e.y = e.y + dy;
            goal e.y' == 1 mod 7 and m == Mode.B and (match e.fp_val { -1 mod 7 => true; _ => false; });
          }
        }"#,
        r#"archmap M using S { origin o0 observed via static_analysis @ "src/a.rs:1"; snapshot v1 by o0 { subject e1: E { fp_val = 6 mod 7; y = 0 mod 7; mode = Mode.A; } } }"#,
    );
    let (env_fp, _) = compile_and_run_solve(
        &mk_ctx(&ir_fp, &ctrl),
        &SolveRequest {
            change: "L.ch".to_owned(),
            snapshot: Some("v1".to_owned()),
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(env_fp.verdict, Verdict::Established, "env_fp={env_fp:?}");

    let ir_q = compile_inline(
        r#"schema S version 1 { data Mode "m" { A "a"; B "b"; } entity E "e" { q_val: Q "q"; x: Q "x"; mode: Mode "m"; } }"#,
        r#"law L using S {
          invariant required ok(e: E) { e.mode == Mode.B and (match e.q_val { 2/4 => e.x == 1/2; _ => false; }) }
          change ch(e: E, m: Mode, dx: Q) {
            allow e.mode = m;
            allow e.x = e.x + dx;
            goal e.x' == 1/2 and m == Mode.B and (match e.q_val { 2/4 => true; _ => false; });
          }
        }"#,
        r#"archmap M using S { origin o0 observed via static_analysis @ "src/a.rs:1"; snapshot v1 by o0 { subject e1: E { q_val = 1/2; x = 0; mode = Mode.A; } } }"#,
    );
    let (env_q, _) = compile_and_run_solve(
        &mk_ctx(&ir_q, &ctrl),
        &SolveRequest {
            change: "L.ch".to_owned(),
            snapshot: Some("v1".to_owned()),
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(env_q.verdict, Verdict::Established, "env_q={env_q:?}");
}

#[test]
fn issue7040_3_expose_reads_separation_and_when_guard_and_multi_entity_fibers() {
    let schema = r#"
schema S version 1 {
  entity E "e" {
    pub_x: Q "pub_x";
    secret: Q "secret";
    active: Bool "active";
  }
  entity Other "other" {
    tag: Z "tag";
  }
}
"#;
    let law = r#"
law L using S {
  expose ex(e: E) when e.active {
    reads e.pub_x;
    observe_cost e.secret = 50;
  }
  invariant required sec_ok(e: E) {
    e.secret == 0
  }
  invariant required pub_ok(e: E) {
    e.pub_x == 1
  }
  change ch(e: E, d: Q) {
    allow e.secret = e.secret + d;
  }
}
"#;
    let map = r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e_on: E { pub_x = 1; secret = 0; active = true; }
    subject e_off_ok: E { pub_x = 1; secret = 0; active = false; }
    subject o_1: Other { tag = 42; }
  }
  snapshot v2 extends v1 by o0 {
    subject e_off_bad: E { pub_x = 0; secret = 0; active = false; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ex = &ir.visibility_cover.exposes["L.ex"];
    assert!(
        ex.reads_fields
            .contains(&("S.E".to_owned(), "pub_x".to_owned()))
    );
    assert!(
        !ex.reads_fields
            .contains(&("S.E".to_owned(), "secret".to_owned()))
    );
    assert!(
        !ex.reads_fields
            .contains(&("S.E".to_owned(), "active".to_owned()))
    );
    assert!(
        ex.cost_fields
            .contains(&("S.E".to_owned(), "secret".to_owned()))
    );
    assert!(
        ex.when_fields
            .contains(&("S.E".to_owned(), "active".to_owned()))
    );

    // Closed-scope verification must reject `sec_ok` because `secret` is NOT in `reads`
    let ctrl = Control::unlimited();
    let (env, _) = compile_and_run_verify(
        &mk_ctx(&ir, &ctrl),
        &VerifyRequest {
            snapshot: Some("v1".to_owned()),
            targets: vec!["L.sec_ok".to_owned()],
            mode: VerifyMode::ClosedScope {
                exposes: vec!["L.ex".to_owned()],
                change: Some("L.ch".to_owned()),
            },
            ..VerifyRequest::default()
        },
    )
    .unwrap();
    assert_eq!(env.verdict, Verdict::Undetermined);

    // Guarded expose in `plan-obs --check-fibers` returns Undetermined per fibers.rs spec.
    let (env_guarded, _) = compile_and_run_plan_obs(
        &mk_ctx(&ir, &ctrl),
        &PlanObsRequest {
            mode: PlanObsMode::CheckFibers,
            snapshot: Some("v1".to_owned()),
            targets: vec!["L.pub_ok".to_owned()],
            exposes: vec!["L.ex".to_owned()],
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(env_guarded.verdict, Verdict::Undetermined);

    // Multi-entity snapshot with unguarded expose in `plan-obs --check-fibers`:
    // must ignore `Other` subject o_1 and separate `v1` (Established) vs collide `v2` (Refuted).
    let law_unguarded = r#"
law L using S {
  expose ex(e: E) {
    reads e.active;
  }
  invariant required pub_ok(e: E) {
    e.pub_x == 1
  }
}
"#;
    let ir_u = compile_inline(schema, law_unguarded, map);
    let (fiber_v1, _) = compile_and_run_plan_obs(
        &mk_ctx(&ir_u, &ctrl),
        &PlanObsRequest {
            mode: PlanObsMode::CheckFibers,
            snapshot: Some("v1".to_owned()),
            targets: vec!["L.pub_ok".to_owned()],
            exposes: vec!["L.ex".to_owned()],
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(fiber_v1.verdict, Verdict::Established, "v1={fiber_v1:?}");

    let (fiber_v2, _) = compile_and_run_plan_obs(
        &mk_ctx(&ir_u, &ctrl),
        &PlanObsRequest {
            mode: PlanObsMode::CheckFibers,
            snapshot: Some("v2".to_owned()),
            targets: vec!["L.pub_ok".to_owned()],
            exposes: vec!["L.ex".to_owned()],
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(fiber_v2.verdict, Verdict::Refuted, "v2={fiber_v2:?}");
}

#[test]
fn issue7040_4_three_valued_index_if_enum_and_typed_empty_sum() {
    let schema = r#"
schema S version 1 {
  data Pay "pay" {
    Off "off";
    On(Bool) "on";
  }
  data Big "big" {
    Pair(Fp(5), Fp(5)) "pair";
  }
  entity Other "o" {}
  entity E "e" {
    xs: List<Z> "xs";
    opt: Option<Z> "opt";
    m: Map<Ref<Other>, Z> "m";
    m2: Map<Bool, Z> "m2";
    p: Pay "p";
    t: (Bool, Bool) "t";
    flag: Bool "flag";
  }
}
"#;
    let law = r#"
law L using S {
  invariant required oob_list(e: E) {
    e.xs[0] == 1
  }
  invariant required guarded_unknown_if(e: E) {
    if e.flag then e.xs[0] == 1 else true
  }
  invariant required map_miss(e: E) {
    forall o: Ref<Other>. e.m[o] == 1
  }
  invariant required map_absent(e: E) {
    e.m2[false] == 1
  }
  invariant required payload_data_quant(e: E) {
    exists x: Pay. x == Pay.On(true)
  }
  invariant required tuple_quant(e: E) {
    exists t: (Bool, Bool). t.0 and t.1
  }
  invariant required big_data_quant(e: E) {
    exists b: Big. b == Big.Pair(0 mod 5, 0 mod 5)
  }
  invariant required if_limit(e: E) {
    if e.flag then (exists b: Big. b == Big.Pair(0 mod 5, 0 mod 5)) else true
  }
  invariant required option_quant(e: E) {
    exists o: Option<Bool>. o == some(true)
  }
  invariant required empty_sum_fp(e: E) {
    some(sum(([] : List<Fp(7)>))) == some(0 mod 7)
  }
  invariant required empty_sum_q(e: E) {
    match sum(([] : List<Q>)) {
      0/1 => true;
      _ => false;
    }
  }
}
"#;
    let map = r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e1: E {
      xs = [];
      opt = none;
      m = map {};
      m2 = map {true => 1};
      p = Pay.On(true);
      t = (true, true);
      flag = missing;
    }
  }
  snapshot v2 extends v1 by o0 {
    subject o1: Other {}
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctrl = Control::unlimited();
    let ctx = mk_ctx(&ir, &ctrl);

    // 1. Out-of-bounds List index -> exit 2 (Undetermined)
    let (env_oob, _) = compile_and_run_verify(
        &ctx,
        &VerifyRequest {
            snapshot: Some("v1".to_owned()),
            targets: vec!["L.oob_list".to_owned()],
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(env_oob.verdict, Verdict::Undetermined);
    assert_eq!(env_oob.exit_code, 2);

    // 2. `if <missing> then xs[0] == 1 else true` -> 3-valued Unknown (not EvalError / exit 65)
    let eval_if = archsig_eval::evaluate_invariants(
        &ir,
        &archsig_eval::VerifyEvalOptions {
            snapshot: Some("v1".to_owned()),
            targets: vec!["L.guarded_unknown_if".to_owned()],
            ..Default::default()
        },
        Some(&ctrl),
    )
    .unwrap();
    assert_eq!(eval_if.len(), 1);
    match &eval_if[0].status {
        archsig_eval::InvariantStatus::Undetermined {
            code,
            missing_slots,
            ..
        } => {
            assert_eq!(*code, UndeterminedCode::UnobservedDependency);
            assert!(
                missing_slots.iter().any(|s| s.field == "flag"),
                "expected missing flag slot, got {missing_slots:?}"
            );
        }
        other => panic!("expected Undetermined from eval_if, got {other:?}"),
    }
    let (env_if, _) = compile_and_run_verify(
        &ctx,
        &VerifyRequest {
            snapshot: Some("v1".to_owned()),
            targets: vec!["L.guarded_unknown_if".to_owned()],
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(env_if.verdict, Verdict::Undetermined);
    assert_eq!(env_if.exit_code, 2);

    // 3. Missing Map slot type resolves to Z instead of "Unknown", and absent Map key -> ApplicabilityConditionNotMet
    let eval_map = archsig_eval::evaluate_invariants(
        &ir,
        &archsig_eval::VerifyEvalOptions {
            snapshot: Some("v2".to_owned()),
            targets: vec!["L.map_miss".to_owned()],
            ..Default::default()
        },
        Some(&ctrl),
    )
    .unwrap();
    assert_eq!(eval_map.len(), 1);
    match &eval_map[0].status {
        archsig_eval::InvariantStatus::Undetermined {
            code,
            missing_slots,
            ..
        } => {
            assert_eq!(*code, UndeterminedCode::UnobservedDependency);
            let k = missing_slots
                .iter()
                .find(|s| s.display_field().starts_with("m["))
                .expect("expected missing m[...] key slot");
            assert_eq!(archsig_eval::slot_key_to_ir_type(&ir, k), "Z");
        }
        other => panic!("expected Undetermined from L.map_miss, got {other:?}"),
    }

    let (env_map_absent, _) = compile_and_run_verify(
        &ctx,
        &VerifyRequest {
            snapshot: Some("v1".to_owned()),
            targets: vec!["L.map_absent".to_owned()],
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(env_map_absent.verdict, Verdict::Undetermined);
    assert_eq!(env_map_absent.exit_code, 2);
    assert_eq!(
        env_map_absent.findings[0].code,
        UndeterminedCode::ApplicabilityConditionNotMet.as_str()
    );

    // 4. Payload finite data, finite Tuple, empty sum Fp(7) & Q -> Established
    let (env_ok, _) = compile_and_run_verify(
        &ctx,
        &VerifyRequest {
            snapshot: Some("v1".to_owned()),
            targets: vec![
                "L.payload_data_quant".to_owned(),
                "L.tuple_quant".to_owned(),
                "L.option_quant".to_owned(),
                "L.empty_sum_fp".to_owned(),
                "L.empty_sum_q".to_owned(),
            ],
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(env_ok.verdict, Verdict::Established, "env_ok={env_ok:?}");

    // 5. Payload finite data exceeding max_enum_points -> ResourceLimitExceeded (exit 2)
    let mut ir_small_limit = ir.clone();
    ir_small_limit.limits.max_enum_points = 10;
    let ctrl2 = Control::unlimited();
    let (env_lim, _) = compile_and_run_verify(
        &mk_ctx(&ir_small_limit, &ctrl2),
        &VerifyRequest {
            snapshot: Some("v1".to_owned()),
            targets: vec!["L.big_data_quant".to_owned()],
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(env_lim.verdict, Verdict::Undetermined);
    assert_eq!(env_lim.exit_code, 2);
    assert_eq!(
        env_lim.findings[0].code,
        UndeterminedCode::ResourceLimitExceeded.as_str()
    );

    // eval_if with Unknown cond must preserve ResourceLimitExceeded from branch (not swallow as UnobservedDependency)
    let eval_if_lim = archsig_eval::evaluate_invariants(
        &ir_small_limit,
        &archsig_eval::VerifyEvalOptions {
            snapshot: Some("v1".to_owned()),
            targets: vec!["L.if_limit".to_owned()],
            ..Default::default()
        },
        Some(&ctrl2),
    );
    match eval_if_lim {
        Err(archsig_eval::EvalError::Undetermined { code, .. }) => {
            assert_eq!(code, UndeterminedCode::ResourceLimitExceeded);
        }
        other => panic!("expected Err(ResourceLimitExceeded) from eval_if branch, got {other:?}"),
    }
    let (env_if_lim, _) = compile_and_run_verify(
        &mk_ctx(&ir_small_limit, &ctrl2),
        &VerifyRequest {
            snapshot: Some("v1".to_owned()),
            targets: vec!["L.if_limit".to_owned()],
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(env_if_lim.verdict, Verdict::Undetermined);
    assert_eq!(env_if_lim.exit_code, 2);
    assert_eq!(
        env_if_lim.findings[0].code,
        UndeterminedCode::ResourceLimitExceeded.as_str()
    );

    // 6. Fp(p) limit check distinguishes max_fp_points vs max_enum_points
    let mut ir_fp_enum = ir.clone();
    ir_fp_enum.limits.max_fp_points = 100;
    ir_fp_enum.limits.max_enum_points = 3;
    let err = archsig_eval::enumerate_domain_values(
        &ir_fp_enum,
        "v1",
        &archsig_lang::check::schema::ResolvedType::Fp(5u32.into()),
        None,
    )
    .unwrap_err();
    let msg = err.to_string();
    assert!(msg.contains("max_enum_points=3"), "got {msg}");
    assert!(!msg.contains("max_fp_points"), "got {msg}");
}

#[test]
fn issue7040_5_poly_lower_views_let_bool_and_discrete_change_goal() {
    let schema_poly = r#"
schema S version 1 {
  entity E "e" {
    x: Q "x";
    y: Q "y";
  }
}
"#;
    let law_poly = r#"
law L using S {
  view outer(e: E): Q = e.x;
  view inner(e: E): Q = outer(e) + 1;
  view same_param(x: Q): Q = x * 2;
  view pred_ok(e: E): Bool = e.x + e.y == 10;

  invariant required poly_let_bool_view(e: E) {
    let t = inner(e) in
    true and pred_ok(e) and t == outer(e) + 1 and same_param(3) == 6
  }

  invariant required fixed_subj_view(e: E) {
    outer(e) + 0 == e.x
  }

  change fix_e(e: E, dx: Q) {
    allow e.x = e.x + dx;
    goal e.x' + e.y == 10 and same_param(e.x') == 4;
  }
}
"#;
    let map_poly = r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e1: E { x = 2; y = 8; }
  }
}
"#;
    let ir_poly = compile_inline(schema_poly, law_poly, map_poly);
    let ctrl = Control::unlimited();
    let ctx_poly = mk_ctx(&ir_poly, &ctrl);

    // 1. Verify let / Bool(true) / Bool view in polynomial invariant
    let (env_ver, _) = compile_and_run_verify(
        &ctx_poly,
        &VerifyRequest {
            snapshot: Some("v1".to_owned()),
            targets: vec!["L.poly_let_bool_view".to_owned()],
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(env_ver.verdict, Verdict::Established);

    // 2. Algebraic solve with Bool/let/view in constraints and ViewCall on post-state (`same_param(e.x') == 4`)
    let (env_sol_e, _) = compile_and_run_solve(
        &ctx_poly,
        &SolveRequest {
            change: "L.fix_e".to_owned(),
            snapshot: Some("v1".to_owned()),
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(
        env_sol_e.verdict,
        Verdict::Established,
        "env_sol_e={env_sol_e:?}"
    );

    let schema_disc = r#"
schema SD version 1 {
  entity D "d" {
    a: Bool "a";
    b: Bool "b";
  }
}
"#;
    let law_disc = r#"
law LD using SD {
  invariant required d_ok(d: D) {
    d.a or d.b
  }

  change fix_d(d: D, m: Bool) {
    allow d.a = m;
    allow d.b = not m;
    goal m and d.a';
  }
}
"#;
    let map_disc = r#"
archmap MD using SD {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject d1: D { a = false; b = false; }
  }
}
"#;
    let ir_disc = compile_inline(schema_disc, law_disc, map_disc);
    let ctx_disc = mk_ctx(&ir_disc, &ctrl);

    // 3. Discrete scalar-param `change` with coupled `allow` and scalar `m` in `goal`
    let (env_sol_d, _) = compile_and_run_solve(
        &ctx_disc,
        &SolveRequest {
            change: "LD.fix_d".to_owned(),
            snapshot: Some("v1".to_owned()),
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(
        env_sol_d.verdict,
        Verdict::Established,
        "env_sol_d={env_sol_d:?}"
    );
    assert_eq!(env_sol_d.candidates.len(), 1);
    let _ = compile_and_run_plan_obs(
        &ctx_disc,
        &PlanObsRequest {
            mode: PlanObsMode::Needed,
            snapshot: Some("v1".to_owned()),
            ..Default::default()
        },
    )
    .unwrap();
}

#[test]
fn issue7060_visibility_affine_unobserved_slot_fails_closed_not_zero() {
    let schema = r#"
schema SV version 1 {
  entity E "e" {
    x: Q "x";
    y: Q "y";
  }
}
"#;
    let law = r#"
law LV using SV {
  expose ex(e: E) {
    reads e.x;
  }
  invariant required sum_ok(e: E) {
    e.x + e.y == 10/1
  }
  change adj(e: E, k: Q) {
    allow e.x = k;
    allow e.y = 10/1 - k;
  }
}
"#;
    let map = r#"
archmap MV using SV {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e1: E {
      x = 3/1;
    }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctrl = Control::new(|_| None);
    let ctx = mk_ctx(&ir, &ctrl);
    let (env, _) = compile_and_run_compose(
        &ctx,
        &ComposeRequest::Visibility {
            exposes: vec!["LV.ex".to_owned()],
            snapshots: vec!["v1".to_owned()],
            change: Some("LV.adj".to_owned()),
        },
    )
    .unwrap();
    assert_eq!(env.verdict, Verdict::Undetermined);
    assert_eq!(env.exit_code, 2);
    assert!(
        env.findings
            .iter()
            .any(|f| f.code == UndeterminedCode::UnobservedDependency.as_str()),
        "expected UnobservedDependency finding, got {:?}",
        env.findings
    );
    assert!(
        env.missing_slots
            .iter()
            .any(|m| m.subject == "e1" && m.field == "y"),
        "expected missing_slots to include e1.y, got {:?}",
        env.missing_slots
    );
}

#[test]
fn issue7060_visibility_non_poly_expose_not_misclassified_as_nonlinear() {
    let schema = r#"
schema SNP version 1 {
  entity E "e" {
    x: Q "x";
    y: Q "y";
  }
}
"#;
    let law = r#"
law LNP using SNP {
  expose ex(e: E) {
    reads (if e.x == 1/1 then e.x else e.y);
  }
  invariant required sum_ok(e: E) {
    e.x + e.y == 10/1
  }
  change adj(e: E, k: Q) {
    allow e.x = k;
    allow e.y = 10/1 - k;
  }
}
"#;
    let map = r#"
archmap MNP using SNP {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e1: E {
      x = 3/1;
      y = 7/1;
    }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctrl = Control::new(|_| None);
    let ctx = mk_ctx(&ir, &ctrl);
    let (env, _) = compile_and_run_compose(
        &ctx,
        &ComposeRequest::Visibility {
            exposes: vec!["LNP.ex".to_owned()],
            snapshots: vec!["v1".to_owned()],
            change: Some("LNP.adj".to_owned()),
        },
    )
    .unwrap();
    assert_eq!(env.verdict, Verdict::Undetermined);
    assert_eq!(env.exit_code, 2);
    assert!(
        env.findings
            .iter()
            .any(|f| f.code == UndeterminedCode::ApplicabilityConditionNotMet.as_str()),
        "expected ApplicabilityConditionNotMet, got {:?}",
        env.findings
    );
    assert!(
        env.findings
            .iter()
            .all(|f| f.code != UndeterminedCode::NonlinearPointExistenceOutOfScope.as_str()),
        "non-polynomial `if` must not be misclassified as nonlinear_point_existence_out_of_scope: {:?}",
        env.findings
    );
}

#[test]
fn issue7060_visibility_finite_resource_limit_preserves_limit_info_and_adjust_limit() {
    let schema = r#"
schema SVLim version 1 {
  entity E "e" {
    flag: Bool "flag";
  }
}
"#;
    let law = r#"
law LVLim using SVLim {
  expose ex(e: E) {
    reads e.flag;
  }
  invariant required flag_ok(e: E) {
    e.flag == true
  }
  change set_flag(e: E, f: Bool) {
    allow e.flag = f;
  }
}
"#;
    let map = r#"
archmap MVLim using SVLim {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e1: E {
      flag = true;
    }
  }
}
"#;
    let mut ir = compile_inline(schema, law, map);
    ir.limits.max_enum_points = 1;
    let ctrl = Control::new(|_| None);
    let ctx = mk_ctx(&ir, &ctrl);
    let (env, _) = compile_and_run_compose(
        &ctx,
        &ComposeRequest::Visibility {
            exposes: vec!["LVLim.ex".to_owned()],
            snapshots: vec!["v1".to_owned()],
            change: Some("LVLim.set_flag".to_owned()),
        },
    )
    .unwrap();
    assert_eq!(env.verdict, Verdict::Undetermined);
    assert_eq!(env.exit_code, 2);
    let finding = env
        .findings
        .iter()
        .find(|f| f.code == UndeterminedCode::ResourceLimitExceeded.as_str())
        .expect("expected ResourceLimitExceeded finding");
    let detail_json = finding.detail.to_canonical_json_line();
    assert!(
        detail_json.contains("\"limit_name\":\"max_enum_points\"")
            && detail_json.contains("\"limit\":1")
            && detail_json.contains("\"observed\":2"),
        "expected structured limit fields in Finding.detail, got {detail_json}"
    );
    assert!(
        env.next_actions.iter().any(|a| matches!(
            a,
            NextAction::AdjustLimit {
                limit_name,
                current: 1,
                observed: 2,
                ..
            } if limit_name == "max_enum_points"
        )),
        "expected NextAction::AdjustLimit, got {:?}",
        env.next_actions
    );
}

#[test]
fn issue7060_verify_partial_binding_limit_preserves_limit_info_in_finding() {
    let schema = r#"
schema SPLim version 1 {
  entity E "e" {
    x: Z "x";
    y: Z "y";
  }
}
"#;
    let law = r#"
law LPLim using SPLim {
  invariant required pair_ok(a: E, b: E) {
    a.x + b.y == 10
  }
}
"#;
    let map = r#"
archmap MPLim using SPLim {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e1: E {
      x = 5;
    }
    subject e2: E {
      x = 5;
      y = 5;
    }
  }
}
"#;
    let mut ir = compile_inline(schema, law, map);
    ir.limits.max_enum_points = 1;
    let ctrl = Control::new(|_| None);
    let ctx = mk_ctx(&ir, &ctrl);
    let (env, _) = compile_and_run_verify(
        &ctx,
        &VerifyRequest {
            snapshot: Some("v1".to_owned()),
            targets: vec!["LPLim.pair_ok".to_owned()],
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(env.verdict, Verdict::Undetermined);
    assert_eq!(env.exit_code, 2);
    let finding = env
        .findings
        .iter()
        .find(|f| f.code == UndeterminedCode::ResourceLimitExceeded.as_str())
        .expect("expected ResourceLimitExceeded finding in partial verify");
    let detail_json = finding.detail.to_canonical_json_line();
    assert!(
        detail_json.contains("\"limit_name\":\"max_enum_points\"")
            && detail_json.contains("\"limit\":1")
            && detail_json.contains("\"observed\":2"),
        "expected structured limit fields in Finding.detail, got {detail_json}"
    );
    assert!(
        env.next_actions.iter().any(|a| matches!(
            a,
            NextAction::AdjustLimit {
                limit_name,
                current: 1,
                observed: 2,
                ..
            } if limit_name == "max_enum_points"
        )),
        "expected NextAction::AdjustLimit, got {:?}",
        env.next_actions
    );
}

#[test]
fn issue7060_internal_replace_non_poly_invariant_not_misclassified_as_nonlinear() {
    let schema = r#"
schema SIR version 1 {
  entity E "e" {
    x: Q "x";
    y: Q "y";
  }
}
"#;
    let law_before = r#"
law LIRBefore using SIR {
  expose boundary(e: E) {
    reads e.x;
  }
  invariant required branch_ok(e: E) {
    if e.x == 1/1 then e.y == 2/1 else e.y == 3/1
  }
}
"#;
    let law_after = r#"
law LIRAfter using SIR {
  expose boundary(e: E) {
    reads e.x;
  }
  invariant required simple_ok(e: E) {
    e.x + e.y == 3/1
  }
}
"#;
    let map = r#"
archmap MIR using SIR {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e1: E {
      x = 1/1;
      y = 2/1;
    }
  }
}
"#;
    let ir = compile_inline(schema, &format!("{law_before}\n{law_after}"), map);
    let ctrl = Control::new(|_| None);
    let ctx = mk_ctx(&ir, &ctrl);
    let (env, _) = compile_and_run_compose(
        &ctx,
        &ComposeRequest::InternalReplace {
            exposes: vec!["LIRBefore.boundary".to_owned()],
            correspondences: Vec::new(),
            snapshots: Vec::new(),
            change: None,
            before_law: Some("LIRBefore".to_owned()),
            after_law: Some("LIRAfter".to_owned()),
        },
    )
    .unwrap();
    assert_eq!(env.verdict, Verdict::Undetermined);
    assert_eq!(env.exit_code, 2);
    assert!(
        env.summary
            .contains("internal-replace requires polynomial equality constraints"),
        "expected non-polynomial ApplicabilityConditionNotMet reason, got summary={:?}",
        env.summary
    );
    assert!(
        !env.summary.contains("nonlinear_out_of_scope"),
        "must not misclassify non-polynomial `if` as nonlinear_out_of_scope: {:?}",
        env.summary
    );
}

#[test]
fn issue7060_solve_when_guard_resource_limit_preserves_limit_info_and_adjust_limit() {
    let schema = r#"
schema SWLim version 1 {
  entity E "e" {
    x: Z "x";
    y: Z "y";
  }
}
"#;
    let law = r#"
law LWLim using SWLim {
  invariant required ok(e: E) when (e.x ^ 100 == 0) {
    e.y == 1
  }
  change chg(e: E, dy: Z) {
    allow e.y = e.y + dy;
  }
}
"#;
    let map = r#"
archmap MWLim using SWLim {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e1: E {
      x = 2;
      y = 0;
    }
  }
}
"#;
    let mut ir = compile_inline(schema, law, map);
    ir.limits.max_bigint_bits = 16;
    let ctrl = Control::new(|_| None);
    let ctx = mk_ctx(&ir, &ctrl);
    let (env, _) = compile_and_run_solve(
        &ctx,
        &SolveRequest {
            change: "LWLim.chg".to_owned(),
            targets: vec!["LWLim.ok".to_owned()],
            snapshot: Some("v1".to_owned()),
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(env.verdict, Verdict::Undetermined);
    assert_eq!(env.exit_code, 2);
    let finding = env
        .findings
        .iter()
        .find(|f| f.code == UndeterminedCode::ResourceLimitExceeded.as_str())
        .expect("expected ResourceLimitExceeded finding when `when` guard hits max_bigint_bits");
    let detail_json = finding.detail.to_canonical_json_line();
    assert!(
        detail_json.contains("\"limit_name\":\"max_bigint_bits\"")
            && detail_json.contains("\"limit\":16"),
        "expected structured limit_name/limit in Finding.detail, got {detail_json}"
    );
    assert!(
        env.next_actions.iter().any(|a| matches!(
            a,
            NextAction::AdjustLimit {
                limit_name,
                current: 16,
                ..
            } if limit_name == "max_bigint_bits"
        )),
        "expected NextAction::AdjustLimit from `when` limit, got {:?}",
        env.next_actions
    );
}

#[test]
fn issue7060_coalgebra_specialize_guard_resource_limit_preserves_limit_info_and_adjust_limit() {
    let schema = r#"
schema SCSpecLim version 1 {
  entity E "e" {
    x: Z "x";
    y: Z "y";
    b: Bool "b";
  }
}
"#;
    let law = r#"
law LCSpecLim using SCSpecLim {
  invariant required ok_if(e: E) {
    if (e.x ^ 100 == 0) then e.b else e.b
  }
  invariant required ok_imp(e: E) {
    (e.x ^ 100 == 0) implies e.b
  }
  invariant required ok_or(e: E) {
    (e.x ^ 100 == 0) or e.b
  }
  change chg(e: E, flag: Bool) {
    allow e.b = flag;
  }
}
"#;
    let map = r#"
archmap MCSpecLim using SCSpecLim {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e1: E {
      x = 2;
      y = 0;
      b = false;
    }
  }
}
"#;
    let mut ir = compile_inline(schema, law, map);
    ir.limits.max_bigint_bits = 16;
    let ctrl = Control::new(|_| None);
    let ctx = mk_ctx(&ir, &ctrl);
    for target in ["LCSpecLim.ok_if", "LCSpecLim.ok_imp", "LCSpecLim.ok_or"] {
        let (env, _) = compile_and_run_solve(
            &ctx,
            &SolveRequest {
                change: "LCSpecLim.chg".to_owned(),
                targets: vec![target.to_owned()],
                snapshot: Some("v1".to_owned()),
                ..Default::default()
            },
        )
        .unwrap();
        assert_eq!(env.verdict, Verdict::Undetermined, "target={target}");
        assert_eq!(env.exit_code, 2, "target={target}");
        let finding = env
            .findings
            .iter()
            .find(|f| f.code == UndeterminedCode::ResourceLimitExceeded.as_str())
            .unwrap_or_else(|| {
                panic!(
                    "expected ResourceLimitExceeded for {target}, got {:?}",
                    env.findings
                )
            });
        let detail_json = finding.detail.to_canonical_json_line();
        assert!(
            detail_json.contains("\"limit_name\":\"max_bigint_bits\"")
                && detail_json.contains("\"limit\":16")
                && !detail_json.contains("\"missing_slots\""),
            "target={target}: expected structured limit_name/limit without missing_slots, got {detail_json}"
        );
        assert!(
            env.next_actions.iter().any(|a| matches!(
                a,
                NextAction::AdjustLimit {
                    limit_name,
                    current: 16,
                    ..
                } if limit_name == "max_bigint_bits"
            )),
            "target={target}: expected NextAction::AdjustLimit, got {:?}",
            env.next_actions
        );
    }
}

#[test]
fn issue7060_coalgebra_specialize_strong_kleene_and_unobserved_missing_slots() {
    let schema = r#"
schema SKleene version 1 {
  entity E "e" {
    x: Z "x";
    u1: Z "u1";
    u2: Z "u2";
    y: Z "y";
    b: Bool "b";
  }
}
"#;
    let law = r#"
law LKleene using SKleene {
  invariant required imp_unknown_true(e: E) {
    ((e.u1 == 0) implies (e.x == 2)) and (e.b or not e.b)
  }
  invariant required false_and_sym(e: E) {
    ((e.x == 99) and (e.b and (e.u1 == 0))) or (e.b or not e.b)
  }
  invariant required sym_true_implies(e: E) {
    (e.b or not e.b) implies (e.y == 0)
  }
  invariant required sym_false_implies_unobserved(e: E) {
    (e.b and not e.b) implies (e.u1 == 0)
  }
  invariant required sym_implies_false(e: E) {
    (not (e.y == 0)) implies false
  }
  invariant required not_and_implies_unobserved(e: E) {
    (e.u1 == 0) implies (not ((e.x == 99) and (e.y == 0)))
  }
  invariant required not_implies_false(e: E) {
    not ((e.y == 0) implies false)
  }
  invariant required or_both_unobserved(e: E) {
    ((e.u1 == 0) or (e.u2 == 0)) and (e.b or not e.b)
  }
  change chg(e: E, flag: Bool, dy: Z) {
    allow e.b = flag;
    allow e.y = e.y + dy;
    goal e.y' == 0;
  }
}
"#;
    let map = r#"
archmap MKleene using SKleene {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e1: E {
      x = 2;
      y = 0;
      b = false;
    }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctrl = Control::new(|_| None);
    let ctx = mk_ctx(&ir, &ctrl);

    for ok_target in [
        "LKleene.imp_unknown_true",
        "LKleene.false_and_sym",
        "LKleene.sym_true_implies",
        "LKleene.sym_false_implies_unobserved",
        "LKleene.sym_implies_false",
        "LKleene.not_and_implies_unobserved",
        "LKleene.not_implies_false",
    ] {
        let (env, _) = compile_and_run_solve(
            &ctx,
            &SolveRequest {
                change: "LKleene.chg".to_owned(),
                targets: vec![ok_target.to_owned()],
                snapshot: Some("v1".to_owned()),
                ..Default::default()
            },
        )
        .unwrap();
        env.validate(true).expect("env valid");
        assert_eq!(
            env.verdict,
            Verdict::Established,
            "target={ok_target}: env={env:?}"
        );
    }

    let (env_or, _) = compile_and_run_solve(
        &ctx,
        &SolveRequest {
            change: "LKleene.chg".to_owned(),
            targets: vec!["LKleene.or_both_unobserved".to_owned()],
            snapshot: Some("v1".to_owned()),
            ..Default::default()
        },
    )
    .unwrap();
    env_or
        .validate(true)
        .expect("unobserved Or envelope must validate cleanly");
    assert_eq!(env_or.verdict, Verdict::Undetermined);
    assert_eq!(env_or.exit_code, 2);
    assert!(
        env_or
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::UnobservedDependency.as_str()),
        "expected UnobservedDependency finding, got {:?}",
        env_or.findings
    );
    let fields: Vec<&str> = env_or
        .missing_slots
        .iter()
        .map(|s| s.field.as_str())
        .collect();
    assert!(
        fields.contains(&"u1") && fields.contains(&"u2"),
        "expected both u1 and u2 in missing_slots, got {:?}",
        env_or.missing_slots
    );
    let or_detail_json = env_or.findings[0].detail.to_canonical_json_line();
    assert!(
        or_detail_json.contains("\"missing_slots\""),
        "expected UnobservedDependency Finding.detail to contain missing_slots, got {or_detail_json}"
    );
}

#[test]
fn issue7060_map_key_missing_slot_verify_to_plan_obs_roundtrip() {
    let schema = r#"
schema SMapObs version 1 {
  entity E "e" {
    weights: Map<Ref<E>, Z> "weights";
    flag: Bool "flag";
  }
}
"#;
    let law = r#"
law LMapObs using SMapObs {
  expose ex(e: E) {
    reads e.weights;
    observe_cost e.weights = 7;
  }
  invariant required check_w(e: E) {
    forall o: Ref<E>. e.weights[o] == 0
  }
  invariant required ok_flag(e: E) {
    e.flag
  }
}
"#;
    let map = r#"
archmap MMapObs using SMapObs {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e1: E {
      weights = map { @v1/e1 => 0 };
      flag = true;
    }
  }
  snapshot v2 extends v1 by o0 {
    subject e2: E {
      weights = map { @v2/e1 => 0, @v2/e2 => 0 };
      flag = true;
    }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctrl = Control::unlimited();
    let tmp = common::TempDir::new("issue7060_map_key_roundtrip");
    let ctx = common::test_ctx_with_state(&ir, Some(&tmp.path), &ctrl);

    let (env_verify, _) = compile_and_run_verify(
        &ctx,
        &VerifyRequest {
            snapshot: Some("v2".to_owned()),
            targets: vec!["LMapObs.check_w".to_owned()],
            ..Default::default()
        },
    )
    .unwrap();
    env_verify
        .validate(true)
        .expect("verify envelope with missing map key must validate");
    assert_eq!(env_verify.verdict, Verdict::Undetermined);
    assert!(
        env_verify.missing_slots.iter().any(|ms| ms.snapshot == "v2"
            && ms.subject == "e1"
            && ms.field == "weights[e2]"
            && ms.field_type == "Z"),
        "expected verify missing_slots to preserve weights[e2] and field_type Z, got {:?}",
        env_verify.missing_slots
    );

    let handle = env_verify
        .handle
        .as_deref()
        .expect("verify undetermined envelope must emit handle")
        .to_owned();
    let (env_obs, _) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::FromHandle,
            from_handle: Some(handle),
            targets: vec!["LMapObs.check_w".to_owned()],
            ..Default::default()
        },
    )
    .unwrap();
    env_obs
        .validate(true)
        .expect("plan-obs envelope from map-key handle must validate");
    assert!(
        env_obs.missing_slots.iter().any(|ms| ms.snapshot == "v2"
            && ms.subject == "e1"
            && ms.field == "weights[e2]"
            && ms.field_type == "Z"),
        "expected plan-obs missing_slots to retain weights[e2] with field_type Z after --target filter, got {:?}",
        env_obs.missing_slots
    );
    assert!(
        env_obs
            .candidates
            .iter()
            .any(|c| c.label == "v2.e1.weights[e2]" && c.cost.as_deref() == Some("7")),
        "expected custom observe_cost 7 for v2.e1.weights[e2], got {:?}",
        env_obs.candidates
    );

    let (env_direct, _) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::Needed,
            from_handle: None,
            snapshot: Some("v2".to_owned()),
            targets: vec!["LMapObs.check_w".to_owned()],
            ..Default::default()
        },
    )
    .unwrap();
    env_direct
        .validate(true)
        .expect("direct plan-obs envelope with missing_map_keys must validate");
    assert!(
        env_direct.missing_slots.iter().any(|ms| ms.snapshot == "v2"
            && ms.subject == "e1"
            && ms.field == "weights[e2]"
            && ms.field_type == "Z"),
        "expected direct plan-obs missing_slots to include weights[e2] with field_type Z, got {:?}",
        env_direct.missing_slots
    );
    assert!(
        env_direct
            .candidates
            .iter()
            .any(|c| c.label == "v2.e1.weights[e2]" && c.cost.as_deref() == Some("7")),
        "expected custom observe_cost 7 for direct plan-obs v2.e1.weights[e2], got {:?}",
        env_direct.candidates
    );
}

#[test]
fn issue7060_open_repair_complex_enum_limit_and_partial_lower_preserve_codes() {
    let schema = r#"
schema SComplexLim version 1 {
  entity E "e" {
    x: Q "x";
  }
}
"#;
    let law = r#"
law LComplexLim using SComplexLim {
  expose ex(e: E) {
    reads e.x;
  }
  invariant required pair_inv(a: E, b: E) {
    a.x == b.x
  }
  change chg(e: E, dx: Q) {
    allow e.x = e.x + dx;
  }
}
"#;
    let map = r#"
archmap MComplexLim using SComplexLim {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e1: E { x = 1; }
    subject e2: E { x = 1; }
    subject e3: E { x = 1; }
    subject e4: E { x = 1; }
  }
}
"#;
    let mut ir = compile_inline(schema, law, map);
    ir.limits.max_enum_points = 4;
    let ctrl = Control::unlimited();
    let ctx = mk_ctx(&ir, &ctrl);

    let (env, _) = compile_and_run_verify(
        &ctx,
        &VerifyRequest {
            snapshot: Some("v1".to_owned()),
            mode: VerifyMode::ClosedScope {
                exposes: vec!["LComplexLim.ex".to_owned()],
                change: Some("LComplexLim.chg".to_owned()),
            },
            ..VerifyRequest::default()
        },
    )
    .unwrap();
    env.validate(true)
        .expect("closed-scope enum limit envelope must validate");
    assert_eq!(env.verdict, Verdict::Undetermined);
    assert_eq!(env.exit_code, 2);
    assert!(
        env.findings
            .iter()
            .any(|f| f.code == UndeterminedCode::ResourceLimitExceeded.as_str()),
        "expected ResourceLimitExceeded finding on open_repair_complex max_enum_points, got {:?}",
        env.findings
    );
    assert!(
        env.next_actions.iter().any(|a| matches!(
            a,
            NextAction::AdjustLimit { limit_name, current: 4, observed: 16, .. }
                if limit_name == "max_enum_points"
        )),
        "expected NextAction::AdjustLimit for max_enum_points, got {:?}",
        env.next_actions
    );
}

#[test]
fn issue7060_round11_ambient_partial_finite_repair_and_empty_origins_preserve_limits() {
    // 1. open_repair_complex ambient_mode hitting max_enum_points must NOT unsoundly return Established
    {
        let schema = r#"
schema SAmbLim version 1 {
  entity E "e" {
    x: Q "x";
    a: Q "a";
  }
}
"#;
        let law = r#"
law LAmbLim using SAmbLim {
  expose ex(e: E) {
    reads e.x;
  }
  invariant required local_ok(e: E) {
    e.x == 1
  }
  invariant required amb_pair(p: E, q: E) {
    p.a == q.a
  }
  change chg(e: E, dx: Q) {
    allow e.x = e.x + dx;
  }
}
"#;
        let map = r#"
archmap MAmbLim using SAmbLim {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e1: E { x = 1; a = 1; }
    subject e2: E { x = 1; a = 1; }
    subject e3: E { x = 1; a = 1; }
    subject e4: E { x = 1; a = 1; }
  }
}
"#;
        let mut ir = compile_inline(schema, law, map);
        ir.limits.max_enum_points = 4;
        let ctrl = Control::unlimited();
        let ctx = mk_ctx(&ir, &ctrl);
        let (env, _) = compile_and_run_verify(
            &ctx,
            &VerifyRequest {
                snapshot: Some("v1".to_owned()),
                targets: vec!["LAmbLim.local_ok".to_owned()],
                mode: VerifyMode::ClosedScope {
                    exposes: vec!["LAmbLim.ex".to_owned()],
                    change: Some("LAmbLim.chg".to_owned()),
                },
                ..VerifyRequest::default()
            },
        )
        .unwrap();
        env.validate(true)
            .expect("ambient limit envelope must validate");
        assert_eq!(env.verdict, Verdict::Undetermined);
        assert!(
            env.findings
                .iter()
                .any(|f| f.code == UndeterminedCode::ResourceLimitExceeded.as_str()),
            "expected ResourceLimitExceeded from ambient_mode, got {:?}",
            env.findings
        );
        assert!(
            env.next_actions.iter().any(|a| matches!(
                a,
                NextAction::AdjustLimit { limit_name, .. } if limit_name == "max_enum_points"
            )),
            "expected AdjustLimit for ambient_mode max_enum_points, got {:?}",
            env.next_actions
        );
    }

    // 2. partial_lower eval_expr hitting max_bigint_bits must emit ResourceLimitExceeded (not UnsupportedCompletionClass)
    {
        let schema = r#"
schema SPowLim version 1 {
  entity E "e" {
    x: Z "x";
    b: Bool "b";
  }
}
"#;
        let law = r#"
law LPowLim using SPowLim {
  invariant required big_pow(e: E) {
    (e.x ^ 100 == 0) implies e.b
  }
}
"#;
        let map = r#"
archmap MPowLim using SPowLim {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e1: E {
      x = 2;
      b = missing;
    }
  }
}
"#;
        let mut ir = compile_inline(schema, law, map);
        ir.limits.max_bigint_bits = 16;
        let ctrl = Control::unlimited();
        let ctx = mk_ctx(&ir, &ctrl);
        let (env, _) = compile_and_run_verify(
            &ctx,
            &VerifyRequest {
                snapshot: Some("v1".to_owned()),
                targets: vec!["LPowLim.big_pow".to_owned()],
                ..Default::default()
            },
        )
        .unwrap();
        env.validate(true)
            .expect("partial_lower resource limit envelope must validate");
        assert_eq!(env.verdict, Verdict::Undetermined);
        assert_eq!(env.exit_code, 2);
        assert!(
            env.findings
                .iter()
                .any(|f| f.code == UndeterminedCode::ResourceLimitExceeded.as_str()),
            "expected ResourceLimitExceeded in partial_lower, got {:?}",
            env.findings
        );
        assert!(
            env.next_actions.iter().any(|a| matches!(
                a,
                NextAction::AdjustLimit { limit_name, current: 16, .. }
                    if limit_name == "max_bigint_bits"
            )),
            "expected AdjustLimit for max_bigint_bits in partial_lower, got {:?}",
            env.next_actions
        );
    }

    // 3. Finite repair InvariantStatus::Undetermined preserves limit_info & AdjustLimit in solve
    {
        let schema = r#"
schema SFinLim version 1 {
  entity Item "i" {
    x: Z "x";
    b: Bool "b";
  }
}
"#;
        let law = r#"
law LFinLim using SFinLim {
  invariant required quant_lim(i: Item) {
    i.b and ((i.x ^ 100) == 0)
  }
  change chg(i: Item, flag: Bool) {
    allow i.b = flag;
  }
}
"#;
        let map = r#"
archmap MFinLim using SFinLim {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject i1: Item { x = 2; b = false; }
  }
}
"#;
        let mut ir = compile_inline(schema, law, map);
        ir.limits.max_bigint_bits = 16;
        let ctrl = Control::unlimited();
        let ctx = mk_ctx(&ir, &ctrl);
        let mut bindings = std::collections::BTreeMap::new();
        bindings.insert("i".to_owned(), ("v1".to_owned(), "i1".to_owned()));
        let (env, _) = compile_and_run_solve(
            &ctx,
            &SolveRequest {
                change: "LFinLim.chg".to_owned(),
                targets: vec!["LFinLim.quant_lim".to_owned()],
                snapshot: Some("v1".to_owned()),
                bindings,
                ..Default::default()
            },
        )
        .unwrap();
        env.validate(true)
            .expect("finite repair limit envelope must validate");
        assert_eq!(env.verdict, Verdict::Undetermined);
        assert_eq!(env.exit_code, 2);
        assert!(
            env.findings
                .iter()
                .any(|f| f.code == UndeterminedCode::ResourceLimitExceeded.as_str()),
            "expected ResourceLimitExceeded in finite repair solve, got {:?}",
            env.findings
        );
        assert!(
            env.next_actions.iter().any(|a| matches!(
                a,
                NextAction::AdjustLimit { limit_name, current: 16, .. }
                    if limit_name == "max_bigint_bits"
            )),
            "expected AdjustLimit for max_bigint_bits in finite repair solve, got {:?}",
            env.next_actions
        );
    }

    // 4. compose --visibility with empty origins must not fail with exit 65
    {
        let schema = r#"
schema SEmptyOrig version 1 {
  entity E "e" {
    x: Z "x";
  }
}
"#;
        let law = r#"
law LEmptyOrig using SEmptyOrig {
  expose ex(e: E) {
    reads e.x;
  }
  invariant required pos(e: E) {
    e.x >= 0
  }
  change chg(e: E, dx: Z) {
    allow e.x = e.x + dx;
  }
}
"#;
        let map = r#"
archmap MEmptyOrig using SEmptyOrig {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e1: E {
      x = 1;
    }
  }
}
"#;
        let mut ir = compile_inline(schema, law, map);
        ir.object_model.origins.clear();
        let ctrl = Control::unlimited();
        let ctx = mk_ctx(&ir, &ctrl);
        let (env, _) = compile_and_run_compose(
            &ctx,
            &ComposeRequest::Visibility {
                exposes: vec!["LEmptyOrig.ex".to_owned()],
                snapshots: vec!["v1".to_owned()],
                change: Some("LEmptyOrig.chg".to_owned()),
            },
        )
        .expect("empty origins in compose visibility must not error with exit 65");
        env.validate(true)
            .expect("empty origins visibility envelope must validate");
    }
}

// --- merged from issue7044_cache_and_handle_regressions ---

#[test]
fn interrupted_run_preserves_existing_confirmed_handle_and_evidence() {
    let tmp = TempDir::new("cmp_7044_keep_confirmed");
    let schema = r#"schema S version 1 { entity E "e" { x: Z "x"; } }"#;
    let law = r#"law L using S { invariant required ok(e: E) { e.x >= 0 } }"#;
    let map = r#"archmap M using S {
  origin o specification via human_adopted note "s";
  snapshot s0 by o { subject e1: E { x = 1; } }
}"#;
    let ir = compile_inline(schema, law, map);
    let unlimited = Control::unlimited();
    let req = VerifyRequest {
        snapshot: Some("s0".to_owned()),
        ..VerifyRequest::default()
    };

    // 1. 確定済み結果を保存
    let ctx_ok = CompileCtx {
        ir: &ir,
        state_dir: Some(&tmp.path),
        control: &unlimited,
        no_cache: false,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let (env_ok, _) = compile_and_run_verify(&ctx_ok, &req).unwrap();
    assert_eq!(env_ok.verdict, Verdict::Established);
    let handle = env_ok.handle.clone().unwrap();
    let store_path = tmp.path.join("store").join(format!("{handle}.json"));
    let ev_path = tmp.path.join("evidence").join(format!("{handle}.json"));
    let before_store = fs::read_to_string(&store_path).unwrap();
    let before_ev = fs::read_to_string(&ev_path).unwrap();

    // 2. 同一入力を `--no-cache` 相当 + 協調中断で再実行 -> store / evidence が破壊されない
    let int_ctrl = Control::new(|_| Some(Signal::Timeout));
    let ctx_int = CompileCtx {
        ir: &ir,
        state_dir: Some(&tmp.path),
        control: &int_ctrl,
        no_cache: true,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let (env_int, _) = compile_and_run_verify(&ctx_int, &req).unwrap();
    assert_eq!(env_int.verdict, Verdict::Interrupted);
    assert_eq!(fs::read_to_string(&store_path).unwrap(), before_store);
    assert_eq!(fs::read_to_string(&ev_path).unwrap(), before_ev);

    // 3. store 側へ Verdict::Interrupted が書かれた不整合状態でも cache を誤ヒットさせず再計算する
    save_handle(
        &tmp.path,
        &StoredHandle {
            handle,
            command: "verify".to_owned(),
            ir_digest: ir.ir_digest.clone(),
            envelope: env_int,
        },
    )
    .unwrap();
    let (env_recomputed, _) = compile_and_run_verify(&ctx_ok, &req).unwrap();
    assert_eq!(env_recomputed.verdict, Verdict::Established);
}

#[test]
fn handle_input_commands_do_not_bypass_load_handle_checked_on_cache_hit() {
    let tmp = TempDir::new("cmp_7044_handle_cache");
    let schema = r#"schema S version 1 { entity E "e" { a: Q "a"; b: Q "b"; } }"#;
    let law = r#"law L using S {
  invariant required ok_a(e: E) { e.a == 1 }
  invariant required ok_b(e: E) { e.b == 1 }
  change fix_a(e: E) { allow e.a = 1; goal e.a' == 1; }
  change fix_b(e: E) { allow e.b = 1; goal e.b' == 1; }
}"#;
    let map = r#"archmap M using S {
  origin o specification via human_adopted note "s";
  snapshot s0 by o { subject e1: E { a = 0; b = 0; } }
  snapshot s_miss by o { subject e1: E {} }
}"#;
    let ir = compile_inline(schema, law, map);
    let unlimited = Control::unlimited();
    let ctx = CompileCtx {
        ir: &ir,
        state_dir: Some(&tmp.path),
        control: &unlimited,
        no_cache: false,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };

    // 前提ハンドル作成: verify(s_miss), solve(fix_a), solve(fix_b)
    let (v_env, _) = compile_and_run_verify(
        &ctx,
        &VerifyRequest {
            snapshot: Some("s_miss".to_owned()),
            ..VerifyRequest::default()
        },
    )
    .unwrap();
    let h_miss = v_env.handle.unwrap();

    let (sa_env, _) = compile_and_run_solve(
        &ctx,
        &SolveRequest {
            snapshot: Some("s0".to_owned()),
            change: "L.fix_a".to_owned(),
            targets: vec!["L.ok_a".to_owned()],
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(sa_env.candidates.len(), 1);
    let h_sa = sa_env.handle.unwrap();

    let (sb_env, _) = compile_and_run_solve(
        &ctx,
        &SolveRequest {
            snapshot: Some("s0".to_owned()),
            change: "L.fix_b".to_owned(),
            targets: vec!["L.ok_b".to_owned()],
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(sb_env.candidates.len(), 1);
    let h_sb = sb_env.handle.unwrap();

    // キャッシュを温める: plan-obs --from, diff --on, compose --merge
    let po_req = PlanObsRequest {
        mode: PlanObsMode::FromHandle,
        from_handle: Some(h_miss.clone()),
        ..PlanObsRequest::default()
    };
    assert!(compile_and_run_plan_obs(&ctx, &po_req).is_ok());

    let diff_req = DiffRequest {
        mode: DiffMode::Snapshots,
        base_snapshot: Some("s0".to_owned()),
        on_handle: Some(h_sa.clone()),
        ..DiffRequest::default()
    };
    assert!(compile_and_run_diff(&ctx, &diff_req).is_ok());

    let merge_req = ComposeRequest::Merge {
        handles: vec![h_sa.clone(), h_sb.clone()],
        exposes: Vec::new(),
        correspondences: Vec::new(),
        snapshots: Vec::new(),
        change: None,
        law_module: None,
    };
    assert!(compile_and_run_compose(&ctx, &merge_req).is_ok());

    // 入力ハンドルを削除・破損するとキャッシュ有効時でもエラーになる
    fs::remove_file(tmp.path.join("store").join(format!("{h_miss}.json"))).unwrap();
    assert_eq!(
        compile_and_run_plan_obs(&ctx, &po_req).unwrap_err().code,
        "unknown_handle"
    );

    fs::write(
        tmp.path.join("store").join(format!("{h_sa}.json")),
        "{corrupt",
    )
    .unwrap();
    assert!(compile_and_run_diff(&ctx, &diff_req).is_err());
    assert!(compile_and_run_compose(&ctx, &merge_req).is_err());
    let _ = load_handle(&tmp.path, &h_sb).unwrap();
    let _ = load_evidence(&tmp.path, &h_sb).unwrap();
}

#[cfg(unix)]
#[test]
fn ariadne_cache_propagates_symlink_rejected_and_normalizes_merge_patch_id() {
    use std::os::unix::fs::symlink;

    let tmp = TempDir::new("cmp_7044_ariadne_sym");
    let schema = r#"schema A version 1 {
  entity P0 "p0" { x0: Q "x0"; bnd: Q "b"; edge: Q "e"; }
  entity P1 "p1" { x0: Q "x0"; bnd: Q "b"; edge: Q "e"; }
}"#;
    let law = r#"law L using A {
  expose exp0(p: P0) { reads p.x0, p.bnd, p.edge; }
  expose exp1(p: P1) { reads p.x0, p.bnd, p.edge; }
  invariant required loc0(p: P0) { p.x0 == 0 and p.bnd + p.edge == 0 }
  invariant required loc1(p: P1) { p.x0 == 0 and p.bnd + p.edge == 1 }
  invariant required couple(a: P0, b: P1) { a.bnd == b.bnd }
  change fix_both(p0: P0, p1: P1, b0: Q, b1: Q, e0: Q, e1: Q) {
    allow p0.x0 = 0 cost 0;
    allow p1.x0 = 0 cost 0;
    allow p0.bnd = b0 cost 0;
    allow p1.bnd = b1 cost 0;
    allow p0.edge = e0 cost 1;
    allow p1.edge = e1 cost 2;
  }
}"#;
    let map = r#"archmap M using A {
  origin o specification via human_adopted note "s";
  snapshot s1 by o {
    subject n0: P0 { x0 = 0; bnd = 0; edge = 0; }
    subject n1: P1 { x0 = 0; bnd = 0; edge = 0; }
  }
}"#;
    let ir = compile_inline(schema, law, map);
    let ch = ir.change_model.changes["L.fix_both"].clone();
    let req = SolveRequest {
        change: "L.fix_both".to_owned(),
        snapshot: Some("s1".to_owned()),
        mode: SolveMode::Optimize {
            axes: vec!["scope".to_owned()],
            max_candidates: None,
        },
        ..SolveRequest::default()
    };
    let canon = req.canonical_args("s1", &ch.qname);
    let ctrl = Control::unlimited();

    // 1. まずキャッシュを作成して merge_summaries の patch_id が一致することを確認
    let ctx = CompileCtx {
        ir: &ir,
        state_dir: Some(&tmp.path),
        control: &ctrl,
        no_cache: false,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let run1 = run_ariadne_optimize_scope_with_stats(&ctx, "s1", &ch, &canon, None, &req)
        .unwrap()
        .expect("ariadne path triggered");
    let WireJson::Obj(ref ac1) = run1.evidence.certificates["ariadne"] else {
        panic!("expected ariadne obj");
    };
    assert_eq!(ac1.get("patch_count"), Some(&WireJson::Nat(3)));
    assert!(run1.cache_stats.leaf_misses >= 2);
    assert!(run1.cache_stats.merge_misses >= 1);

    // 2. cache/subgraph を削除して symlink に差し替えると symlink_rejected でエラー終了する
    let sub_dir = tmp.path.join("cache").join("subgraph");
    fs::remove_dir_all(&sub_dir).unwrap();
    let target = tmp.path.join("real_target");
    fs::create_dir_all(&target).unwrap();
    symlink(&target, &sub_dir).unwrap();

    let err = match run_ariadne_optimize_scope_with_stats(&ctx, "s1", &ch, &canon, None, &req) {
        Ok(_) => panic!("symlinked subgraph cache dir must fail"),
        Err(e) => e,
    };
    assert_eq!(err.code, "symlink_rejected");
}

#[test]
fn diff_impact_normalizes_dot_slash_changed_path_and_propagates_view_and_complete() {
    let tmp = TempDir::new("cmp_7044_diff_norm");
    let schema = r#"schema D version 1 { entity E "e" { a: Q "a"; b: Q "b"; } }"#;
    let law = r#"law DL using D {
  view v_a(e: E): Q = e.a;
  expose ex_a(e: E) { reads v_a(e); }
  invariant required ok_b(e: E) { v_a(e) + e.b >= 0 }
}"#;
    let map = r#"archmap DM using D {
  origin o_a observed via static_analysis @ "src/mod_a.rs:1-1";
  origin o_c observed via static_analysis @ "src/comp.rs:1-1";
  snapshot s0 by o_a {
    subject e1: E by o_a { a = 1 by o_a; b = 2 by o_a; }
    complete E by o_c;
  }
}"#;
    let ir = compile_inline(schema, law, map);
    let ctrl = Control::unlimited();
    let ctx = CompileCtx {
        ir: &ir,
        state_dir: Some(&tmp.path),
        control: &ctrl,
        no_cache: true,
        no_fsync: true,
        source_freshness: SourceFreshness::Unchecked,
    };
    let req = DiffRequest {
        mode: DiffMode::Impact,
        changed_anchors: vec!["./src/./mod_a.rs".to_owned(), "./src/comp.rs:1".to_owned()],
        ..DiffRequest::default()
    };
    let (env, ev) = compile_and_run_diff(&ctx, &req).unwrap();
    assert_eq!(env.verdict, Verdict::Established);
    let WireJson::Obj(ref cone) = ev.certificates["invalidation_cone"] else {
        panic!("expected invalidation_cone Obj");
    };
    let WireJson::Arr(ref decls) = cone["affected_law_decls"] else {
        panic!("expected affected_law_decls Arr");
    };
    let names: BTreeSet<String> = decls
        .iter()
        .filter_map(|v| match v {
            WireJson::Str(s) => Some(s.clone()),
            _ => None,
        })
        .collect();
    assert!(names.contains("DL.v_a"), "names={names:?}");
    assert!(names.contains("DL.ex_a"), "names={names:?}");
    assert!(names.contains("DL.ok_b"), "names={names:?}");
    let WireJson::Arr(ref derived) = cone["impacted_derived"] else {
        panic!("expected impacted_derived Arr");
    };
    let dset: BTreeSet<String> = derived
        .iter()
        .filter_map(|v| match v {
            WireJson::Str(s) => Some(s.clone()),
            _ => None,
        })
        .collect();
    assert!(dset.contains("complete:s0:D.E"), "dset={dset:?}");
    assert_eq!(IrDeclKind::View.as_str(), "view");
}
