//! Stage B-4 PR #6892 Rerun 3 指摘回帰テスト（F-1, F-2, F-3, F-4a, F-4b）。

use archsig_common::control::Control;
use archsig_compiler::shigure_bridge::CompileCtx;
use archsig_compiler::{
    DiffMode, DiffRequest, TriageRequest, compile_and_run_diff, compile_and_run_triage,
};
use archsig_eval::overlay::encode_ir_value;
use archsig_ir::store::{StoredHandle, save_handle};
use archsig_ir::{CandidateEntry, IrValue, SourceFreshness, UnifiedIr, Verdict, WireJson};
use archsig_lang::check::check_bundle;
use archsig_lang::parser::{
    archmap::parse_archmap_file, law::parse_law_file, schema::parse_schema_file,
    workspace::parse_workspace_file,
};
use archsig_lang::span::SourceFile;
use num_bigint::BigInt;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(prefix: &str) -> Self {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let path =
            std::env::temp_dir().join(format!("archsig_r3_{prefix}_{}_{id}", std::process::id()));
        std::fs::create_dir_all(&path).unwrap();
        Self { path }
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.path);
    }
}

fn compile_inline(schema: &str, law: &str, map: &str) -> UnifiedIr {
    let ws = "workspace R3 {\n  root \".\";\n  schemas [\"a.atoms\"];\n  laws [\"a.law\"];\n  maps [\"a.archmap\"];\n}\n"
        .to_owned();
    let f0 = SourceFile::new(0, "archsig.workspace".to_owned(), ws);
    let f1 = SourceFile::new(1, "a.atoms".to_owned(), schema.to_owned());
    let f2 = SourceFile::new(2, "a.law".to_owned(), law.to_owned());
    let f3 = SourceFile::new(3, "a.archmap".to_owned(), map.to_owned());
    let parsed_ws = parse_workspace_file(&f0).unwrap();
    let parsed_s = parse_schema_file(&f1).unwrap();
    let parsed_l = parse_law_file(&f2).unwrap();
    let parsed_m = parse_archmap_file(&f3).unwrap();
    let checked = check_bundle(
        vec![f0, f1, f2, f3],
        &parsed_ws,
        &[parsed_s],
        &[parsed_l],
        &[parsed_m],
        None,
    )
    .unwrap();
    archsig_ir::lower_bundle(&checked, None).unwrap()
}

fn cone_strs(ev: &archsig_ir::EvidenceDoc) -> Vec<String> {
    let rev = ev.certificates["revision"].as_obj("revision").unwrap();
    rev.get("invalidation_cone")
        .and_then(|v| v.as_arr("invalidation_cone").ok())
        .unwrap()
        .iter()
        .filter_map(|v| v.as_str("cone_item").ok().map(str::to_owned))
        .collect()
}

fn mus_sets(ev: &archsig_ir::EvidenceDoc) -> Vec<Vec<String>> {
    let ms = ev.certificates["multisource"]
        .as_obj("multisource")
        .unwrap();
    ms.get("minimal_conflict_sets")
        .and_then(|v| v.as_arr("minimal_conflict_sets").ok())
        .unwrap()
        .iter()
        .map(|s| {
            s.as_arr("set")
                .unwrap()
                .iter()
                .filter_map(|x| x.as_str("sid").ok().map(str::to_owned))
                .collect()
        })
        .collect()
}

#[test]
fn r3_f1_explicit_delta_coords_ignores_out_of_support_other_ring_field() {
    let schema = r#"
schema R3F1Sch version 1 {
  entity Item "it" {
    z_val: Z "z_val";
    q_val: Q "q_val";
  }
}
"#;
    let law = r#"
law R3F1Law using R3F1Sch {
  invariant required z_only(x: Item) {
    x.z_val <= 10
  }
}
"#;
    let map = r#"
archmap R3F1Map using R3F1Sch {
  origin o1 observed via runtime_observation @ "r3_f1.rs:1";

  snapshot v1 by o1 {
    subject x1: Item { z_val = 5; q_val = 1/2; }
  }
  snapshot v2 by o1 {
    subject x1: Item { z_val = 5; q_val = 3/2; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctx = CompileCtx {
        ir: &ir,
        state_dir: None,
        control: &Control::unlimited(),
        no_cache: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let (env, _ev) = compile_and_run_diff(
        &ctx,
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("v1".to_owned()),
            target_snapshot: Some("v2".to_owned()),
            targets: vec!["R3F1Law.z_only".to_owned()],
            ..DiffRequest::default()
        },
    )
    .unwrap();
    assert_eq!(env.verdict, Verdict::Established, "{env:?}");
}

#[test]
fn r3_f2_diff_sibling_root_ref_and_owned_propagates_invalidation_cone() {
    // (a) Ref chain through sibling root: c -> c.parent (p2) -> cfg2.thr
    let schema_ref = r#"
schema R3F2RefSch version 1 {
  entity Config "cfg" {
    thr: Z "thr";
  }
  entity Parent "pa" {
    cfg: Ref<Config> "cfg";
    cap: Z "cap";
  }
  entity Child "ch" {
    parent: Ref<Parent> "parent";
  }
}
"#;
    let law_ref = r#"
law R3F2RefLaw using R3F2RefSch {
  invariant required ok(p: Parent) {
    forall c: Child . c.parent.cfg.thr <= p.cap
  }
}
"#;
    let map_ref = r#"
archmap R3F2RefMap using R3F2RefSch {
  origin o1 observed via runtime_observation @ "r3_f2a.rs:1";

  snapshot v1 by o1 {
    subject cfg1: Config { thr = 1; }
    subject cfg2: Config { thr = 5; }
    subject p1: Parent { cfg = @v1/cfg1; cap = 10; }
    subject p2: Parent { cfg = @v1/cfg2; cap = 1000; }
    subject ch2: Child { parent = @v1/p2; }
  }
  snapshot v2 by o1 {
    subject cfg1: Config { thr = 1; }
    subject cfg2: Config { thr = 6; }
    subject p1: Parent { cfg = @v2/cfg1; cap = 10; }
    subject p2: Parent { cfg = @v2/cfg2; cap = 1000; }
    subject ch2: Child { parent = @v2/p2; }
  }
}
"#;
    let ir_ref = compile_inline(schema_ref, law_ref, map_ref);
    let ctx_ref = CompileCtx {
        ir: &ir_ref,
        state_dir: None,
        control: &Control::unlimited(),
        no_cache: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let (env_ref, ev_ref) = compile_and_run_diff(
        &ctx_ref,
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("v1".to_owned()),
            target_snapshot: Some("v2".to_owned()),
            targets: vec!["R3F2RefLaw.ok".to_owned()],
            ..DiffRequest::default()
        },
    )
    .unwrap();
    assert_eq!(env_ref.verdict, Verdict::Established, "{env_ref:?}");
    let cone_ref = cone_strs(&ev_ref);
    assert!(
        cone_ref.iter().any(|s| s == "p1.cap") && cone_ref.iter().any(|s| s == "cfg2.thr"),
        "expected p1.cap and cfg2.thr in cone: {cone_ref:?}"
    );

    // (b) owned<Sub>(c.parent) traversal through sibling root p2
    let schema_owned = r#"
schema R3F2OwnedSch version 1 {
  entity Parent "pa" {
    cap: Z "cap";
  }
  arrow Sub owned by owner: Parent "sub" {
    from: Parent;
    to: Parent;
    w: Z "w";
  }
  entity Child "ch" {
    parent: Ref<Parent> "parent";
  }
}
"#;
    let law_owned = r#"
law R3F2OwnedLaw using R3F2OwnedSch {
  invariant required ok_owned(p: Parent) {
    forall c: Child . forall s in owned<Sub>(c.parent) . s.w <= p.cap
  }
}
"#;
    let map_owned = r#"
archmap R3F2OwnedMap using R3F2OwnedSch {
  origin o1 observed via runtime_observation @ "r3_f2b.rs:1";

  snapshot v1 by o1 {
    subject p1: Parent { cap = 10; }
    subject p2: Parent { cap = 1000; }
    subject s2: Sub owned by p2 { from = @v1/p2; to = @v1/p2; w = 4; }
    subject ch2: Child { parent = @v1/p2; }
  }
  snapshot v2 by o1 {
    subject p1: Parent { cap = 10; }
    subject p2: Parent { cap = 1000; }
    subject s2: Sub owned by p2 { from = @v2/p2; to = @v2/p2; w = 6; }
    subject ch2: Child { parent = @v2/p2; }
  }
}
"#;
    let ir_owned = compile_inline(schema_owned, law_owned, map_owned);
    let ctx_owned = CompileCtx {
        ir: &ir_owned,
        state_dir: None,
        control: &Control::unlimited(),
        no_cache: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let (env_owned, ev_owned) = compile_and_run_diff(
        &ctx_owned,
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("v1".to_owned()),
            target_snapshot: Some("v2".to_owned()),
            targets: vec!["R3F2OwnedLaw.ok_owned".to_owned()],
            ..DiffRequest::default()
        },
    )
    .unwrap();
    assert_eq!(env_owned.verdict, Verdict::Established, "{env_owned:?}");
    let cone_owned = cone_strs(&ev_owned);
    assert!(
        cone_owned.iter().any(|s| s == "p1.cap") && cone_owned.iter().any(|s| s == "s2.w"),
        "expected p1.cap and s2.w in owned cone: {cone_owned:?}"
    );
}

#[test]
fn r3_f2_triage_sibling_root_ref_and_field_no_false_single_source_mus() {
    let schema = r#"
schema R3F2TriSch version 1 {
  entity Config "cfg" {
    thr: Z "thr";
  }
  entity Parent "pa" {
    cfg: Ref<Config> "cfg";
    cap: Z "cap";
    bound: Z "bound";
  }
  entity Child "ch" {
    parent: Ref<Parent> "parent";
  }
}
"#;
    let law = r#"
law R3F2TriLaw using R3F2TriSch {
  invariant required ok_cfg(p: Parent) {
    forall c: Child . c.parent.cfg.thr <= p.cap
  }
  invariant required ok_limit(p: Parent) {
    forall c: Child . c.parent.bound <= p.cap
  }
}
"#;

    // (a) Rerun 3 Counterexample B: cfg2.thr = 10 by o_cfg + candidate cfg2.thr = 1 by o_cfg_alt
    let map_a = r#"
archmap R3F2TriMapA using R3F2TriSch {
  origin o_base observed via static_analysis @ "r3_t.rs:1";
  origin o_cfg observed via runtime_observation @ "r3_t.rs:2";
  origin o_cfg_alt proposed via llm_candidate @ "r3_t.rs:3";
  origin o_bad proposed via llm_candidate @ "r3_t.rs:4";
  origin o_good proposed via human_adopted @ "r3_t.rs:5";

  snapshot s1 by o_base {
    subject cfg1: Config { thr = 1; }
    subject cfg2: Config by o_cfg { thr = 10; }
    subject p1: Parent { cfg = @s1/cfg1; bound = 1; }
    subject p2: Parent { cfg = @s1/cfg2; cap = 1000; bound = 1; }
    subject ch2: Child { parent = @s1/p2; }
    candidate cfg2.thr = 1 by o_cfg_alt;
    candidate p1.cap = 5 by o_bad;
    candidate p1.cap = 20 by o_good;
  }
}
"#;
    let ir_a = compile_inline(schema, law, map_a);
    let ctx_a = CompileCtx {
        ir: &ir_a,
        state_dir: None,
        control: &Control::unlimited(),
        no_cache: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let (env_a, ev_a) = compile_and_run_triage(
        &ctx_a,
        &TriageRequest {
            snapshot: Some("s1".to_owned()),
            targets: vec!["R3F2TriLaw.ok_cfg".to_owned()],
            ..TriageRequest::default()
        },
    )
    .unwrap();
    assert_eq!(env_a.verdict, Verdict::Refuted, "{env_a:?}");
    let sets_a = mus_sets(&ev_a);
    assert!(
        !sets_a
            .iter()
            .any(|s| s.len() == 1 && s.iter().any(|x| x.contains("o_bad"))),
        "false single-source [o_bad] MUS reported: {sets_a:?}"
    );
    assert!(
        sets_a
            .iter()
            .any(|s| s.iter().any(|x| x.contains("o_bad")) && s.iter().any(|x| x.contains("o_cfg"))),
        "expected [o_bad, o_cfg] MUS, got: {sets_a:?}"
    );
    let has_consistent_alt = env_a.candidates.iter().any(|c| {
        let txt = format!("{:?}", c.payload);
        txt.contains("o_bad") || (txt.contains("5") && txt.contains("cfg2"))
    });
    let ms_a = ev_a.certificates["multisource"]
        .as_obj("multisource")
        .unwrap();
    let max_cons_str = format!("{ms_a:?}");
    assert!(
        has_consistent_alt || max_cons_str.contains("o_cfg_alt"),
        "expected o_bad + o_cfg_alt consistent assignment: ms={ms_a:?}, cands={:?}",
        env_a.candidates
    );

    // (b) Sibling root field directly (c.parent.bound <= p.cap): p2.bound = 10 by o_p2 + candidate 1 by o_p2_alt
    let map_b = r#"
archmap R3F2TriMapB using R3F2TriSch {
  origin o_base observed via static_analysis @ "r3_tb.rs:1";
  origin o_p2 observed via runtime_observation @ "r3_tb.rs:2";
  origin o_p2_alt proposed via llm_candidate @ "r3_tb.rs:3";
  origin o_bad proposed via llm_candidate @ "r3_tb.rs:4";
  origin o_good proposed via human_adopted @ "r3_tb.rs:5";

  snapshot s1 by o_base {
    subject cfg1: Config { thr = 1; }
    subject p1: Parent { cfg = @s1/cfg1; bound = 1; }
    subject p2: Parent by o_p2 { cfg = @s1/cfg1; cap = 1000; bound = 10; }
    subject ch2: Child { parent = @s1/p2; }
    candidate p2.bound = 1 by o_p2_alt;
    candidate p1.cap = 5 by o_bad;
    candidate p1.cap = 20 by o_good;
  }
}
"#;
    let ir_b = compile_inline(schema, law, map_b);
    let ctx_b = CompileCtx {
        ir: &ir_b,
        state_dir: None,
        control: &Control::unlimited(),
        no_cache: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let (env_b, ev_b) = compile_and_run_triage(
        &ctx_b,
        &TriageRequest {
            snapshot: Some("s1".to_owned()),
            targets: vec!["R3F2TriLaw.ok_limit".to_owned()],
            ..TriageRequest::default()
        },
    )
    .unwrap();
    assert_eq!(env_b.verdict, Verdict::Refuted, "{env_b:?}");
    let sets_b = mus_sets(&ev_b);
    assert!(
        !sets_b
            .iter()
            .any(|s| s.len() == 1 && s.iter().any(|x| x.contains("o_bad"))),
        "ok_limit reported false single-source [o_bad]: {sets_b:?}"
    );
    assert!(
        sets_b
            .iter()
            .any(|s| s.iter().any(|x| x.contains("o_bad")) && s.iter().any(|x| x.contains("o_p2"))),
        "ok_limit expected [o_bad, o_p2], got: {sets_b:?}"
    );
}

#[test]
fn r3_f3_diff_on_handle_missing_override_marks_varying_and_probes_quant() {
    let tmp = TempDir::new("r3f3");
    let schema = r#"
schema R3F3Sch version 1 {
  data Gate "g" {
    On "on";
    Off "off";
  }
  entity Parent "pa" {
    gate: Gate "gate";
    cap: Z "cap";
  }
  entity Child "ch" {
    parent: Ref<Parent> "parent";
    k: Z "k";
  }
}
"#;
    let law = r#"
law R3F3Law using R3F3Sch {
  invariant required guarded_cap(p: Parent) when p.gate == Gate.On {
    forall c: Child . c.k <= p.cap
  }
}
"#;
    let map = r#"
archmap R3F3Map using R3F3Sch {
  origin o1 observed via runtime_observation @ "r3_f3.rs:1";

  snapshot v1 by o1 {
    subject p1: Parent { gate = Gate.Off; cap = 10; }
    subject p2: Parent { gate = Gate.Off; cap = 100; }
    subject ch2: Child { parent = @v1/p2; k = 5; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctx = CompileCtx {
        ir: &ir,
        state_dir: Some(&tmp.path),
        control: &Control::unlimited(),
        no_cache: true,
        source_freshness: SourceFreshness::Fresh,
    };

    let (base_env, _) = compile_and_run_diff(
        &ctx,
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("v1".to_owned()),
            target_snapshot: Some("v1".to_owned()),
            targets: vec!["R3F3Law.guarded_cap".to_owned()],
            ..DiffRequest::default()
        },
    )
    .unwrap();
    assert_eq!(base_env.verdict, Verdict::Established, "{base_env:?}");

    let payload = WireJson::obj([
        ("snapshot", WireJson::Str("v1".to_owned())),
        (
            "assignments",
            WireJson::Arr(vec![
                WireJson::obj([
                    ("subject", WireJson::Str("p1".to_owned())),
                    ("field", WireJson::Str("gate".to_owned())),
                    ("value", encode_ir_value(&IrValue::Missing)),
                ]),
                WireJson::obj([
                    ("subject", WireJson::Str("p1".to_owned())),
                    ("field", WireJson::Str("cap".to_owned())),
                    ("value", encode_ir_value(&IrValue::Int(BigInt::from(20)))),
                ]),
                WireJson::obj([
                    ("subject", WireJson::Str("ch2".to_owned())),
                    ("field", WireJson::Str("k".to_owned())),
                    ("value", encode_ir_value(&IrValue::Int(BigInt::from(8)))),
                ]),
            ]),
        ),
    ]);
    let handle_id = "h_r3f3_000000000001";
    let mut handle_env = base_env;
    handle_env.handle = Some(handle_id.to_owned());
    handle_env.candidates = vec![CandidateEntry {
        index: 0,
        kind: "repair".to_owned(),
        label: "mask_gate_to_missing".to_owned(),
        cost: Some("1".to_owned()),
        payload,
    }];
    save_handle(
        &tmp.path,
        &StoredHandle {
            handle: handle_id.to_owned(),
            command: "solve".to_owned(),
            ir_digest: ir.ir_digest.clone(),
            envelope: handle_env,
        },
    )
    .unwrap();

    let (env_on, ev_on) = compile_and_run_diff(
        &ctx,
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("v1".to_owned()),
            on_handle: Some(format!("{handle_id}#0")),
            targets: vec!["R3F3Law.guarded_cap".to_owned()],
            ..DiffRequest::default()
        },
    )
    .unwrap();
    assert_eq!(env_on.verdict, Verdict::Established, "{env_on:?}");
    let cone_has_ch2 = cone_strs(&ev_on).iter().any(|s| s == "ch2.k");
    let gate_changed_to_null = env_on.findings.iter().any(|f| {
        f.code == "slot_changed"
            && f.detail.as_obj("d").is_ok_and(|d| {
                d.get("subject").and_then(|v| v.as_str("s").ok()) == Some("p1")
                    && d.get("field").and_then(|v| v.as_str("f").ok()) == Some("gate")
                    && matches!(d.get("after"), Some(WireJson::Null))
            })
    });
    assert!(
        cone_has_ch2 && gate_changed_to_null,
        "expected ch2.k in cone and p1.gate->Null slot_changed; env={env_on:?}, ev={ev_on:?}"
    );
}

#[test]
fn r3_f4a_view_call_preserves_type_quant_vars_inner_implies() {
    let schema = r#"
schema R3F4aSch version 1 {
  entity Parent "pa" {
    mode: Z "mode";
    cap: Z "cap";
  }
  entity Child "ch" {
    parent: Ref<Parent> "parent";
    k: Z "k";
  }
}
"#;
    let law = r#"
law R3F4aLaw using R3F4aSch {
  view check(p: Parent, c: Child): Bool = (p.mode == 1) implies (c.k <= p.cap);
  invariant required ok(p: Parent) {
    forall c: Child . check(p, c)
  }
}
"#;
    let map = r#"
archmap R3F4aMap using R3F4aSch {
  origin o1 observed via runtime_observation @ "r3_f4a.rs:1";

  snapshot v1 by o1 {
    subject p1: Parent { mode = 0; cap = 10; }
    subject p2: Parent { mode = 0; cap = 1000; }
    subject ch2: Child { parent = @v1/p2; k = 5; }
  }
  snapshot v2 by o1 {
    subject p1: Parent { mode = 1; cap = 10; }
    subject p2: Parent { mode = 0; cap = 1000; }
    subject ch2: Child { parent = @v2/p2; k = 5; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctx = CompileCtx {
        ir: &ir,
        state_dir: None,
        control: &Control::unlimited(),
        no_cache: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let (env, ev) = compile_and_run_diff(
        &ctx,
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("v1".to_owned()),
            target_snapshot: Some("v2".to_owned()),
            targets: vec!["R3F4aLaw.ok".to_owned()],
            ..DiffRequest::default()
        },
    )
    .unwrap();
    assert_eq!(env.verdict, Verdict::Established, "{env:?}");
    let cone = cone_strs(&ev);
    assert!(
        cone.iter().any(|s| s == "ch2.k") && cone.iter().any(|s| s == "p1.mode"),
        "expected ch2.k and p1.mode in cone: {cone:?}"
    );
}

#[test]
fn r3_f4b_when_fixed_guard_preserves_subtree_isolation_no_blowup() {
    let schema = r#"
schema R3F4bSch version 1 {
  entity Parent "pa" {
    mode: Z "mode";
    tag: Z "tag";
    cap: Z "cap";
  }
  entity Child "ch" {
    parent: Ref<Parent> "parent";
    k: Z "k";
  }
}
"#;
    let law = r#"
law R3F4bLaw using R3F4bSch {
  invariant required ok(p: Parent) when p.mode == 1 {
    forall c: Child . (c.parent.tag == p.tag) implies (c.k <= p.cap)
  }
}
"#;
    let mut v1_lines = Vec::new();
    let mut v2_lines = Vec::new();
    for i in 1..=12 {
        let cap_after = if i == 1 { 12 } else { 10 };
        let k_after = if i >= 3 { 4 } else { 3 };
        v1_lines.push(format!(
            "    subject p{i}: Parent {{ mode = 1; tag = {i}; cap = 10; }}"
        ));
        v1_lines.push(format!(
            "    subject ch{i}: Child {{ parent = @v1/p{i}; k = 3; }}"
        ));
        v2_lines.push(format!(
            "    subject p{i}: Parent {{ mode = 1; tag = {i}; cap = {cap_after}; }}"
        ));
        v2_lines.push(format!(
            "    subject ch{i}: Child {{ parent = @v2/p{i}; k = {k_after}; }}"
        ));
    }
    let map = format!(
        "archmap R3F4bMap using R3F4bSch {{\n  origin o1 observed via runtime_observation @ \"r3_f4b.rs:1\";\n  snapshot v1 by o1 {{\n{}\n  }}\n  snapshot v2 by o1 {{\n{}\n  }}\n}}\n",
        v1_lines.join("\n"),
        v2_lines.join("\n")
    );
    let mut ir = compile_inline(schema, law, &map);
    ir.limits.max_enum_points = 64;
    let ctx = CompileCtx {
        ir: &ir,
        state_dir: None,
        control: &Control::unlimited(),
        no_cache: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let (env, ev) = compile_and_run_diff(
        &ctx,
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("v1".to_owned()),
            target_snapshot: Some("v2".to_owned()),
            targets: vec!["R3F4bLaw.ok".to_owned()],
            ..DiffRequest::default()
        },
    )
    .unwrap();
    assert_eq!(env.verdict, Verdict::Established, "{env:?}");
    let cone = cone_strs(&ev);
    assert!(
        cone.iter().any(|s| s == "p1.cap") && cone.iter().any(|s| s == "ch1.k"),
        "expected p1.cap and ch1.k in cone: {cone:?}"
    );
    for unrelated in ["p2.cap", "ch2.k"] {
        assert!(
            !cone.iter().any(|s| s == unrelated),
            "when fixed guard leaked `{unrelated}` across subtrees: {cone:?}"
        );
    }
}
