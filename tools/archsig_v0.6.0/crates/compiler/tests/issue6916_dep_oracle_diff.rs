//! Issue #6916: 決定論的シード付きパラメトリック差分テスト（`Pruned` vs `NaiveOracle`、300+ ケース）。

mod common;

use archsig_common::control::Control;
use archsig_compiler::CompileCtx;
use archsig_compiler::{
    DepAnalysisMode, DiffMode, DiffRequest, TriageRequest, compile_and_run_diff_with_dep_mode,
    compile_and_run_triage_with_dep_mode,
};
use archsig_ir::{EvidenceDoc, ResponseEnvelope, SourceFreshness, Verdict, WireJsonExt};
use common::compile_inline;
use std::collections::BTreeSet;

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

#[test]
fn issue6916_parametric_pruned_vs_naive_oracle_320_cases() {
    let mut rng = SplitMix64(0x6916_DEAD_BEEF_CAFE);
    let schema = oracle_schema();
    let law = oracle_law();

    // 160 triage cases + 160 diff cases = 320 deterministic scenarios across all 12 invariant shapes.
    let mut triage_checked = 0usize;
    let mut diff_checked = 0usize;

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
            if rng.chance(1, 4) {
                let target_ch = if rng.chance(1, 2) { "ch1" } else { "ch2" };
                let ref_target = if target_ch == "ch1" && pairs >= 2 {
                    "@s1/p2"
                } else {
                    "@s1/p1"
                };
                cands.push(format!(
                    "    candidate {target_ch}.parent = {ref_target} by o3;"
                ));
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
            triage_checked += 1;
        } else {
            let v1_body = build_snapshot_body(&mut rng, "v1", pairs, false);
            let v2_body = build_snapshot_body(&mut rng, "v2", pairs, false);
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
            assert_ne!(
                env_o.verdict,
                Verdict::Undetermined,
                "case {case_idx} ({target}) Oracle hit Undetermined: {env_o:?}"
            );

            if let (Some(rp), Some(ro)) = (rev_obj(&ev_p), rev_obj(&ev_o)) {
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
                    cone_p.is_subset(&cone_o),
                    "case {case_idx} ({target}) Pruned cone {cone_p:?} not subset of Oracle cone {cone_o:?}"
                );
            }
            diff_checked += 1;
        }
    }

    assert_eq!(triage_checked + diff_checked, 325);
}
