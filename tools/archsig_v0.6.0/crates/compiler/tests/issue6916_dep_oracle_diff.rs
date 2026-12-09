//! Issue #6916: 決定論的シード付きパラメトリック差分テスト（`Pruned` vs `NaiveOracle`、300+ ケース）。

use crate::common;

use archsig_common::control::Control;
use archsig_compiler::CompileCtx;
use archsig_compiler::{
    DepAnalysisMode, DiffMode, DiffRequest, TriageRequest, compile_and_run_diff_with_dep_mode,
    compile_and_run_triage_with_dep_mode,
};
use archsig_eval::{
    InvariantStatus, SnapshotOverlay, VerifyEvalOptions, evaluate_invariants, values_equal,
};
use archsig_ir::{
    EvidenceDoc, FieldState, IrValue, ResponseEnvelope, SourceFreshness, UnifiedIr, Verdict,
    WireJsonExt,
};
use common::compile_inline;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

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
        .map(|f| (format!("{:?}", f.kind), f.code.clone()))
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
            let ctx = CompileCtx {
                ir: &ir,
                state_dir: None,
                control: &Control::unlimited(),
                no_cache: true,
                no_fsync: false,
                source_freshness: SourceFreshness::Fresh,
            };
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
            let ctx = CompileCtx {
                ir: &ir,
                state_dir: None,
                control: &Control::unlimited(),
                no_cache: true,
                no_fsync: false,
                source_freshness: SourceFreshness::Fresh,
            };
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
    let ctx_s = CompileCtx {
        ir: &ir_single,
        state_dir: None,
        control: &Control::unlimited(),
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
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
    let ctx_d = CompileCtx {
        ir: &ir_disj,
        state_dir: None,
        control: &Control::unlimited(),
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
    let (env_dp, ev_dp) =
        compile_and_run_diff_with_dep_mode(&ctx_d, &req, DepAnalysisMode::Pruned).unwrap();
    let (env_do, _) =
        compile_and_run_diff_with_dep_mode(&ctx_d, &req, DepAnalysisMode::NaiveOracle).unwrap();
    assert_eq!(env_dp.verdict, Verdict::Refuted);
    assert_eq!(env_do.verdict, Verdict::Refuted);
    assert_eq!(rev_cone_set(&ev_dp), expected_single);
}
