//! Stage B-4 統合テスト: `diff`（`--impact` / スナップショット比較 / `--on <handle>` / SNF 再利用）
//! ＋ N-10 `resource_limit_exceeded` ＋ 全 26 種 `UndeterminedCode` ＋ `Control` 協調中断 ＋ 決定性。

use archsig_common::control::Control;
use archsig_compiler::shigure_bridge::{
    CompileCtx, UndeterminedOutcomeArgs, default_next_actions_for_undetermined,
    finalize_undetermined_outcome,
};
use archsig_compiler::{
    DiffMode, DiffRequest, SolveRequest, TriageRequest, compile_and_run_diff,
    compile_and_run_solve, compile_and_run_triage, stale_anchors_from_lock_report,
};
use archsig_ir::store::load_cached_response;
use archsig_ir::{
    BackendKind, FindingKind, InterruptKind, ProofScopeKind, SourceFreshness, UndeterminedCode,
    UnifiedIr, Verdict, WireJson, resolve_exit_code,
};
use archsig_lang::check::check_bundle;
use archsig_lang::lock::{AnchorCheckEntry, AnchorStatus, LockCheckReport};
use archsig_lang::parser::{
    archmap::parse_archmap_file, law::parse_law_file, schema::parse_schema_file,
    workspace::parse_workspace_file,
};
use archsig_lang::span::SourceFile;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::AtomicI32;
use std::time::Duration;

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(name: &str) -> Self {
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        let dir = std::env::temp_dir().join(format!(
            "archsig_diff_spec_{name}_{}_{}",
            std::process::id(),
            nanos
        ));
        fs::create_dir_all(&dir).unwrap();
        Self { path: dir }
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn compile_inline(schema: &str, law: &str, map: &str) -> UnifiedIr {
    let ws = "workspace T {\n  root \".\";\n  schemas [\"a.atoms\"];\n  laws [\"a.law\"];\n  maps [\"a.archmap\"];\n}\n".to_owned();
    let f0 = SourceFile::new(0, "archsig.workspace".to_owned(), ws);
    let f1 = SourceFile::new(1, "a.atoms".to_owned(), schema.to_owned());
    let f2 = SourceFile::new(2, "a.law".to_owned(), law.to_owned());
    let f3 = SourceFile::new(3, "a.archmap".to_owned(), map.to_owned());
    let w = parse_workspace_file(&f0).unwrap();
    let s = parse_schema_file(&f1).unwrap();
    let l = parse_law_file(&f2).unwrap();
    let m = parse_archmap_file(&f3).unwrap();
    let bundle = check_bundle(vec![f0, f1, f2, f3], &w, &[s], &[l], &[m], None).unwrap();
    archsig_ir::lower_bundle(&bundle, None).unwrap()
}

fn run_diff(
    ir: &UnifiedIr,
    state_dir: Option<&Path>,
    req: &DiffRequest,
) -> (archsig_ir::ResponseEnvelope, archsig_ir::EvidenceDoc) {
    let ctx = CompileCtx {
        ir,
        state_dir,
        control: &Control::unlimited(),
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
    compile_and_run_diff(&ctx, req).unwrap()
}

#[test]
fn diff_impact_snapshots_on_handle_and_snf_reuse() {
    let tmp = TempDir::new("diff");
    let schema = r#"
schema DiffSch version 1 {
  entity Ledger "led" {
    lhs: Z "lhs";
    rhs: Z "rhs";
    net: Z "net";
  }
  entity Unrelated "unr" {
    flag: Z "flag";
  }
}
"#;
    let law = r#"
law DiffLaw using DiffSch {
  invariant required balanced(l: Ledger) {
    l.lhs - l.rhs - l.net == 0
  }
  invariant required unr_ok(u: Unrelated) {
    u.flag >= 0
  }
  operation fix_net(l: Ledger, d: Z) {
    l.rhs' = l.rhs + d;
    l.net' = l.net - d;
  }
  change adjust_rhs(l: Ledger, dr: Z, dn: Z) {
    allow l.rhs = l.rhs + dr cost 1;
    allow l.net = l.net + dn cost 1;
  }
}
"#;
    let map = r#"
archmap DiffMap using DiffSch {
  origin o_led observed via static_analysis @ "ledger.rs:10";
  origin o_unr observed via static_analysis @ "other.rs:1";

  snapshot v_unr by o_unr {
    subject u1: Unrelated { flag = 1; }
  }
  snapshot v1 by o_led {
    subject l1: Ledger { lhs = 100; rhs = 30; net = 70; }
  }
  snapshot v2_ok by o_led {
    subject l1: Ledger { lhs = 100; rhs = 40; net = 60; }
  }
  snapshot v2_reg by o_led {
    subject l1: Ledger { lhs = 100; rhs = 40; net = 70; }
  }
  snapshot v1_missing by o_led {
    subject l1: Ledger { lhs = 100; }
  }
  snapshot v1_bad by o_led {
    subject l1: Ledger { lhs = 100; rhs = 20; net = 70; }
  }
  snapshot v1_extra_subj by o_led {
    subject l1: Ledger { lhs = 100; rhs = 30; net = 70; }
    subject l2: Ledger { lhs = 50; rhs = 20; net = 30; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);

    // 1. stale_anchors_from_lock_report ＋ diff --impact: Unrelated を偽陽性巻き込みしない
    let report = LockCheckReport {
        lock_present: true,
        schema_mismatches: Vec::new(),
        anchors: vec![
            AnchorCheckEntry {
                origin_id: "o_led".to_owned(),
                path: "ledger.rs".to_owned(),
                range_label: "ledger.rs:10".to_owned(),
                line_start: Some(10),
                line_end: Some(10),
                status: AnchorStatus::StaleContent {
                    ambiguous_matches: 0,
                },
            },
            AnchorCheckEntry {
                origin_id: "o_unr".to_owned(),
                path: "other.rs".to_owned(),
                range_label: "other.rs:1".to_owned(),
                line_start: Some(1),
                line_end: Some(1),
                status: AnchorStatus::Fresh,
            },
        ],
        stale_lock_only_anchors: Vec::new(),
    };
    let stale = stale_anchors_from_lock_report(&report);
    assert_eq!(stale, vec!["ledger.rs".to_owned()]);
    let (env_imp, ev_imp) = run_diff(
        &ir,
        Some(&tmp.path),
        &DiffRequest {
            mode: DiffMode::Impact,
            changed_anchors: stale,
            ..DiffRequest::default()
        },
    );
    assert_eq!(env_imp.verdict, Verdict::Established);
    let imp_json = ev_imp.certificates["invalidation_cone"].to_canonical_json_line();
    assert!(!imp_json.contains("unr_ok"));

    // 2. diff v1 v2_ok -> Established ＋ SNF 再利用 (reused_snf = true)
    let (env_ok, ev_ok) = run_diff(
        &ir,
        Some(&tmp.path),
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("v1".to_owned()),
            target_snapshot: Some("v2_ok".to_owned()),
            targets: vec!["DiffLaw.balanced".to_owned()],
            ..DiffRequest::default()
        },
    );
    assert_eq!(env_ok.verdict, Verdict::Established);
    assert_eq!(
        env_ok.proof_scope.as_ref().unwrap().backends_used,
        vec![BackendKind::Revision]
    );
    let rev_str = ev_ok.certificates["revision"].to_canonical_json_line();
    assert!(rev_str.contains("\"reused_snf\":true"));

    // 3. diff v1 v2_reg -> Refuted ＋ FindingKind::Regression
    let (env_reg, _) = run_diff(
        &ir,
        Some(&tmp.path),
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("v1".to_owned()),
            target_snapshot: Some("v2_reg".to_owned()),
            targets: vec!["DiffLaw.balanced".to_owned()],
            ..DiffRequest::default()
        },
    );
    assert_eq!(env_reg.verdict, Verdict::Refuted);
    assert_eq!(env_reg.exit_code, 1);
    assert!(
        env_reg
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::Regression && f.code == "invariant_regression")
    );

    // 4. diff v1_missing v1 + force_snf_reuse -> Established (同一作用素 SNF 再利用),
    //    subject 追加の v1 -> v1_extra_subj + force_snf_reuse -> operator_revision_reuse_rejected (exit 2)
    let (env_same_op, ev_same_op) = run_diff(
        &ir,
        Some(&tmp.path),
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("v1_missing".to_owned()),
            target_snapshot: Some("v1".to_owned()),
            targets: vec!["DiffLaw.balanced".to_owned()],
            force_snf_reuse: true,
            ..DiffRequest::default()
        },
    );
    assert_eq!(env_same_op.verdict, Verdict::Established);
    assert!(
        ev_same_op.certificates["revision"]
            .to_canonical_json_line()
            .contains("\"reused_snf\":true")
    );

    let (env_rej, _) = run_diff(
        &ir,
        Some(&tmp.path),
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("v1".to_owned()),
            target_snapshot: Some("v1_extra_subj".to_owned()),
            targets: vec!["DiffLaw.balanced".to_owned()],
            force_snf_reuse: true,
            ..DiffRequest::default()
        },
    );
    assert_eq!(env_rej.verdict, Verdict::Undetermined);
    assert_eq!(env_rej.exit_code, 2);
    assert!(
        env_rej
            .findings
            .iter()
            .any(|f| f.code == "operator_revision_reuse_rejected"),
        "expected operator_revision_reuse_rejected, got findings: {:?}, summary: {}",
        env_rej.findings,
        env_rej.summary
    );
    assert!(!env_rej.next_actions.is_empty());

    // 5. diff v1_bad --on <solve_handle>#0 -> 修復適用により Established ＋ invariant_fixed
    let sctx = CompileCtx {
        ir: &ir,
        state_dir: Some(&tmp.path),
        control: &Control::unlimited(),
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
    let (senv, _) = compile_and_run_solve(
        &sctx,
        &SolveRequest {
            change: "DiffLaw.adjust_rhs".to_owned(),
            snapshot: Some("v1_bad".to_owned()),
            targets: vec!["DiffLaw.balanced".to_owned()],
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(senv.verdict, Verdict::Established);
    let on_ref = format!("{}#0", senv.handle.unwrap());
    let (env_on, _) = run_diff(
        &ir,
        Some(&tmp.path),
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("v1_bad".to_owned()),
            on_handle: Some(on_ref),
            targets: vec!["DiffLaw.balanced".to_owned()],
            ..DiffRequest::default()
        },
    );
    assert_eq!(env_on.verdict, Verdict::Established);
    assert!(env_on.findings.iter().any(|f| f.code == "invariant_fixed"));
}

#[test]
fn negative_n10_resource_limit_all_26_codes_interrupts_and_determinism() {
    let tmp = TempDir::new("codes_ctrl");
    let schema = r#"
schema LimSch version 1 {
  entity Pair "p" {
    a: Z "a";
    b: Z "b";
  }
}
"#;
    let law = r#"
law LimLaw using LimSch {
  invariant required bound_ok(p: Pair) {
    p.a + p.b <= 10
  }
}
"#;
    let map = r#"
archmap LimMap using LimSch {
  origin o1 observed via static_analysis @ "lim.rs:1";
  origin o2 proposed via llm_candidate @ "lim.rs:2";
  origin o3 proposed via runtime_observation @ "lim.rs:3";
  origin o4 proposed via human_adopted @ "lim.rs:4";
  snapshot s1 by o1 {
    subject p1: Pair { a = 1; }
    candidate p1.b = 2 by o2;
    candidate p1.b = 3 by o3;
    candidate p1.b = 4 by o4;
  }
}
"#;
    let mut ir_tight = compile_inline(schema, law, map);
    ir_tight.limits.max_enum_points = 1;
    let tctx = CompileCtx {
        ir: &ir_tight,
        state_dir: Some(&tmp.path),
        control: &Control::unlimited(),
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
    let (n10_env, _) = compile_and_run_triage(
        &tctx,
        &TriageRequest {
            snapshot: Some("s1".to_owned()),
            targets: vec!["LimLaw.bound_ok".to_owned()],
            ..TriageRequest::default()
        },
    )
    .unwrap();
    assert_eq!(n10_env.verdict, Verdict::Undetermined);
    assert_eq!(n10_env.exit_code, 2);
    assert!(
        n10_env
            .findings
            .iter()
            .any(|f| f.code == "resource_limit_exceeded")
    );
    assert!(!n10_env.next_actions.is_empty());

    // 全 26 種 UndeterminedCode が exit_code=2 かつ非空 NextAction を持つことを検証
    let base_ir = compile_inline(schema, law, map);
    let base_ctx = CompileCtx {
        ir: &base_ir,
        state_dir: Some(&tmp.path),
        control: &Control::unlimited(),
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
    assert_eq!(UndeterminedCode::ALL.len(), 26);
    assert_eq!(resolve_exit_code(Verdict::Undetermined, None).unwrap(), 2);
    for code in UndeterminedCode::ALL {
        let acts = default_next_actions_for_undetermined(code, "test_detail");
        assert!(
            !acts.is_empty(),
            "missing NextAction for UndeterminedCode `{}`",
            code.as_str()
        );
        let (env, _) = finalize_undetermined_outcome(
            &base_ctx,
            None,
            UndeterminedOutcomeArgs {
                command: "triage",
                canonical_args: &format!("{{\"code\":\"{}\"}}", code.as_str()),
                code,
                detail: "synthetic check".to_owned(),
                backends_used: vec![BackendKind::Multisource],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                vacuously_true_empty_fiber: code == UndeterminedCode::EmptyInterpretationFiber,
                missing_slots: Vec::new(),
                next_actions: Vec::new(),
                inputs_doc: WireJson::obj([("code", WireJson::Str(code.as_str().to_owned()))]),
            },
        )
        .unwrap();
        assert_eq!(env.exit_code, 2);
        assert!(env.findings.iter().any(|f| f.code == code.as_str()));
        assert!(!env.next_actions.is_empty());
    }

    // 協調中断（Timeout=124, Sigint=130, Sigterm=143）および非キャッシュ検証
    let timeout_ctl = Control::unlimited().with_timeout(Duration::from_nanos(1));
    std::thread::sleep(Duration::from_millis(2));
    let timeout_ctx = CompileCtx {
        ir: &base_ir,
        state_dir: Some(&tmp.path),
        control: &timeout_ctl,
        no_cache: false,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
    let req_det = TriageRequest {
        snapshot: Some("s1".to_owned()),
        ..TriageRequest::default()
    };
    let (e_to, _) = compile_and_run_triage(&timeout_ctx, &req_det).unwrap();
    assert_eq!(e_to.verdict, Verdict::Interrupted);
    assert_eq!(e_to.interrupt_kind, Some(InterruptKind::Timeout));
    assert_eq!(e_to.exit_code, 124);
    let ck = archsig_compiler::shigure_bridge::make_cache_key(
        &timeout_ctx,
        "triage",
        &req_det.canonical_args("s1"),
    );
    assert!(load_cached_response(&tmp.path, &ck).unwrap().is_none());

    for (sig_code, expected_exit, expected_kind) in [
        (2, 130, InterruptKind::Sigint),
        (15, 143, InterruptKind::Sigterm),
    ] {
        let flag = Arc::new(AtomicI32::new(sig_code));
        let sig_ctl = Control::from_signal_flag(flag, 2, 15);
        let sig_ctx = CompileCtx {
            ir: &base_ir,
            state_dir: Some(&tmp.path),
            control: &sig_ctl,
            no_cache: false,
            no_fsync: false,
            source_freshness: SourceFreshness::Fresh,
        };
        let (e_sig, _) = compile_and_run_triage(&sig_ctx, &req_det).unwrap();
        assert_eq!(e_sig.verdict, Verdict::Interrupted);
        assert_eq!(e_sig.interrupt_kind, Some(expected_kind));
        assert_eq!(e_sig.exit_code, expected_exit);
    }

    // 並列決定性: 4 スレッド同時実行でも 1 スレッド実行とバイト単位で同一
    let expected = compile_and_run_triage(&base_ctx, &req_det)
        .unwrap()
        .0
        .to_wire_json()
        .to_canonical_json_line();
    let ir_arc = Arc::new(base_ir);
    let mut handles = Vec::new();
    for _ in 0..4 {
        let ir_c = Arc::clone(&ir_arc);
        let req_c = req_det.clone();
        handles.push(std::thread::spawn(move || {
            let ctx = CompileCtx {
                ir: &ir_c,
                state_dir: None,
                control: &Control::unlimited(),
                no_cache: true,
                no_fsync: false,
                source_freshness: SourceFreshness::Fresh,
            };
            compile_and_run_triage(&ctx, &req_c)
                .unwrap()
                .0
                .to_wire_json()
                .to_canonical_json_line()
        }));
    }
    for h in handles {
        assert_eq!(h.join().unwrap(), expected);
    }
}

#[test]
fn rerun11_m1_quantified_unused_homonym_field_does_not_pollute_cone() {
    let schema = r#"
schema R11M1Sch version 1 {
  entity Parent "pa" {
    cap: Z "cap";
  }
  entity Child "ch" {
    k: Z "k";
    cap: Z "cap";
  }
}
"#;
    let law = r#"
law R11M1Law using R11M1Sch {
  invariant required ok(p: Parent) {
    forall c: Child . c.k <= p.cap
  }
}
"#;
    let map = r#"
archmap R11M1Map using R11M1Sch {
  origin o1 observed via runtime_observation @ "r11m1.rs:10";

  snapshot v1 by o1 {
    subject p1: Parent { cap = 10; }
    subject ch1: Child { k = 3; cap = 1; }
  }
  snapshot v2 by o1 {
    subject p1: Parent { cap = 10; }
    subject ch1: Child { k = 3; cap = 2; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctx = CompileCtx {
        ir: &ir,
        state_dir: None,
        control: &Control::unlimited(),
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
    let (env, ev) = compile_and_run_diff(
        &ctx,
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("v1".to_owned()),
            target_snapshot: Some("v2".to_owned()),
            targets: vec!["R11M1Law.ok".to_owned()],
            ..DiffRequest::default()
        },
    )
    .unwrap();
    assert_eq!(env.verdict, Verdict::Established, "{env:?}");
    let rev = ev.certificates["revision"].as_obj("revision").unwrap();
    let cone = rev
        .get("invalidation_cone")
        .and_then(|v| v.as_arr("invalidation_cone").ok())
        .expect("invalidation_cone");
    assert_eq!(
        cone,
        &vec![WireJson::Str("ch1.cap".to_owned())],
        "unused Child.cap must not pull Parent.cap or Child.k into cone: {rev:?}"
    );
}

#[test]
fn rerun11_m2_multi_pair_quantified_subtree_isolation_and_no_blowup() {
    let schema = r#"
schema R11M2Sch version 1 {
  entity Parent "pa" {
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
law R11M2Law using R11M2Sch {
  invariant required ok(p: Parent) {
    forall c: Child . (c.parent.tag == p.tag) implies (c.k <= p.cap)
  }
}
"#;
    let mut v1_lines = Vec::new();
    let mut v2_lines = Vec::new();
    for i in 1..=8 {
        v1_lines.push(format!(
            "    subject p{i}: Parent {{ tag = {i}; cap = 10; }}"
        ));
        v1_lines.push(format!(
            "    subject ch{i}: Child {{ parent = @v1/p{i}; k = 3; }}"
        ));
        let k_after = if i == 2 { 4 } else { 3 };
        v2_lines.push(format!(
            "    subject p{i}: Parent {{ tag = {i}; cap = 10; }}"
        ));
        v2_lines.push(format!(
            "    subject ch{i}: Child {{ parent = @v2/p{i}; k = {k_after}; }}"
        ));
    }
    let map = format!(
        "archmap R11M2Map using R11M2Sch {{\n  origin o1 observed via runtime_observation @ \"r11m2.rs:10\";\n  snapshot v1 by o1 {{\n{}\n  }}\n  snapshot v2 by o1 {{\n{}\n  }}\n}}\n",
        v1_lines.join("\n"),
        v2_lines.join("\n")
    );
    let ir = compile_inline(schema, law, &map);
    let ctx = CompileCtx {
        ir: &ir,
        state_dir: None,
        control: &Control::unlimited(),
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
    let (env, ev) = compile_and_run_diff(
        &ctx,
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("v1".to_owned()),
            target_snapshot: Some("v2".to_owned()),
            targets: vec!["R11M2Law.ok".to_owned()],
            ..DiffRequest::default()
        },
    )
    .unwrap();
    assert_eq!(env.verdict, Verdict::Established, "{env:?}");
    let rev = ev.certificates["revision"].as_obj("revision").unwrap();
    let cone = rev
        .get("invalidation_cone")
        .and_then(|v| v.as_arr("invalidation_cone").ok())
        .expect("invalidation_cone");
    assert!(
        cone.contains(&WireJson::Str("ch2.k".to_owned()))
            && cone.contains(&WireJson::Str("p2.cap".to_owned())),
        "expected ch2.k and p2.cap in cone: {rev:?}"
    );
    for unrelated in ["p1.cap", "ch1.k", "p8.cap", "ch8.k"] {
        assert!(
            !cone.contains(&WireJson::Str(unrelated.to_owned())),
            "unrelated subtree coord `{unrelated}` leaked into cone: {rev:?}"
        );
    }
}

#[test]
fn rerun12_f1_2hop_grandchild_and_shared_leaf_isolation() {
    // 1. 2-hop Parent <- Child <- GrandChild (8 independent subtrees)
    let schema_2hop = r#"
schema R12HopSch version 1 {
  entity Parent "pa" {
    tag: Z "tag";
    cap: Z "cap";
  }
  entity Child "ch" {
    parent: Ref<Parent> "parent";
  }
  entity GrandChild "gc" {
    child: Ref<Child> "child";
    k: Z "k";
  }
}
"#;
    let law_2hop = r#"
law R12HopLaw using R12HopSch {
  invariant required ok(p: Parent) {
    forall gc: GrandChild . (gc.child.parent.tag == p.tag) implies (gc.k <= p.cap)
  }
}
"#;
    let mut v1_lines = Vec::new();
    let mut v2_lines = Vec::new();
    for i in 1..=8 {
        v1_lines.push(format!(
            "    subject p{i}: Parent {{ tag = {i}; cap = 10; }}"
        ));
        v1_lines.push(format!("    subject ch{i}: Child {{ parent = @v1/p{i}; }}"));
        v1_lines.push(format!(
            "    subject gc{i}: GrandChild {{ child = @v1/ch{i}; k = 3; }}"
        ));
        let k_after = if i == 2 { 4 } else { 3 };
        v2_lines.push(format!(
            "    subject p{i}: Parent {{ tag = {i}; cap = 10; }}"
        ));
        v2_lines.push(format!("    subject ch{i}: Child {{ parent = @v2/p{i}; }}"));
        v2_lines.push(format!(
            "    subject gc{i}: GrandChild {{ child = @v2/ch{i}; k = {k_after}; }}"
        ));
    }
    let map_2hop = format!(
        "archmap R12HopMap using R12HopSch {{\n  origin o1 observed via runtime_observation @ \"r12h.rs:10\";\n  snapshot v1 by o1 {{\n{}\n  }}\n  snapshot v2 by o1 {{\n{}\n  }}\n}}\n",
        v1_lines.join("\n"),
        v2_lines.join("\n")
    );
    let ir_2hop = compile_inline(schema_2hop, law_2hop, &map_2hop);
    let ctx_2hop = CompileCtx {
        ir: &ir_2hop,
        state_dir: None,
        control: &Control::unlimited(),
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
    let (e_2hop, ev_2hop) = compile_and_run_diff(
        &ctx_2hop,
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("v1".to_owned()),
            target_snapshot: Some("v2".to_owned()),
            targets: vec!["R12HopLaw.ok".to_owned()],
            ..DiffRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_2hop.verdict, Verdict::Established, "{e_2hop:?}");
    let rev_2hop = ev_2hop.certificates["revision"].as_obj("revision").unwrap();
    let cone_2hop = rev_2hop
        .get("invalidation_cone")
        .and_then(|v| v.as_arr("invalidation_cone").ok())
        .expect("invalidation_cone");
    assert!(
        cone_2hop.contains(&WireJson::Str("gc2.k".to_owned()))
            && cone_2hop.contains(&WireJson::Str("p2.cap".to_owned())),
        "expected gc2.k and p2.cap in cone: {rev_2hop:?}"
    );
    for unrelated in ["p1.cap", "gc1.k", "p8.cap", "gc8.k"] {
        assert!(
            !cone_2hop.contains(&WireJson::Str(unrelated.to_owned())),
            "2-hop unrelated `{unrelated}` leaked into cone: {rev_2hop:?}"
        );
    }

    // 2. Shared Config leaf referenced by ch1..ch8 must NOT bridge p1..p8
    let schema_leaf = r#"
schema R12LeafSch version 1 {
  entity Config "cfg" {
    thr: Z "thr";
  }
  entity Parent "pa" {
    tag: Z "tag";
    cap: Z "cap";
  }
  entity Child "ch" {
    parent: Ref<Parent> "parent";
    cfg: Ref<Config> "cfg";
    k: Z "k";
  }
}
"#;
    let law_leaf = r#"
law R12LeafLaw using R12LeafSch {
  invariant required ok_isolated(p: Parent) {
    forall c: Child . (c.parent.tag == p.tag) implies (c.k <= p.cap)
  }
  invariant required ok_with_cfg(p: Parent) {
    forall c: Child . (c.parent.tag == p.tag) implies (c.k <= p.cap + c.cfg.thr)
  }
}
"#;
    let map_leaf = r#"
archmap R12LeafMap using R12LeafSch {
  origin o1 observed via runtime_observation @ "r12l.rs:10";

  snapshot v1 by o1 {
    subject cfg0: Config { thr = 5; }
    subject p1: Parent { tag = 1; cap = 10; }
    subject ch1: Child { parent = @v1/p1; cfg = @v1/cfg0; k = 3; }
    subject p2: Parent { tag = 2; cap = 10; }
    subject ch2: Child { parent = @v1/p2; cfg = @v1/cfg0; k = 3; }
    subject p3: Parent { tag = 3; cap = 10; }
    subject ch3: Child { parent = @v1/p3; cfg = @v1/cfg0; k = 3; }
    subject p4: Parent { tag = 4; cap = 10; }
    subject ch4: Child { parent = @v1/p4; cfg = @v1/cfg0; k = 3; }
    subject p5: Parent { tag = 5; cap = 10; }
    subject ch5: Child { parent = @v1/p5; cfg = @v1/cfg0; k = 3; }
    subject p6: Parent { tag = 6; cap = 10; }
    subject ch6: Child { parent = @v1/p6; cfg = @v1/cfg0; k = 3; }
    subject p7: Parent { tag = 7; cap = 10; }
    subject ch7: Child { parent = @v1/p7; cfg = @v1/cfg0; k = 3; }
    subject p8: Parent { tag = 8; cap = 10; }
    subject ch8: Child { parent = @v1/p8; cfg = @v1/cfg0; k = 3; }
  }
  snapshot v2 by o1 {
    subject cfg0: Config { thr = 5; }
    subject p1: Parent { tag = 1; cap = 10; }
    subject ch1: Child { parent = @v2/p1; cfg = @v2/cfg0; k = 3; }
    subject p2: Parent { tag = 2; cap = 10; }
    subject ch2: Child { parent = @v2/p2; cfg = @v2/cfg0; k = 4; }
    subject p3: Parent { tag = 3; cap = 10; }
    subject ch3: Child { parent = @v2/p3; cfg = @v2/cfg0; k = 3; }
    subject p4: Parent { tag = 4; cap = 10; }
    subject ch4: Child { parent = @v2/p4; cfg = @v2/cfg0; k = 3; }
    subject p5: Parent { tag = 5; cap = 10; }
    subject ch5: Child { parent = @v2/p5; cfg = @v2/cfg0; k = 3; }
    subject p6: Parent { tag = 6; cap = 10; }
    subject ch6: Child { parent = @v2/p6; cfg = @v2/cfg0; k = 3; }
    subject p7: Parent { tag = 7; cap = 10; }
    subject ch7: Child { parent = @v2/p7; cfg = @v2/cfg0; k = 3; }
    subject p8: Parent { tag = 8; cap = 10; }
    subject ch8: Child { parent = @v2/p8; cfg = @v2/cfg0; k = 3; }
  }
}
"#;
    let ir_leaf = compile_inline(schema_leaf, law_leaf, map_leaf);
    let ctx_leaf = CompileCtx {
        ir: &ir_leaf,
        state_dir: None,
        control: &Control::unlimited(),
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
    let (e_iso, ev_iso) = compile_and_run_diff(
        &ctx_leaf,
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("v1".to_owned()),
            target_snapshot: Some("v2".to_owned()),
            targets: vec!["R12LeafLaw.ok_isolated".to_owned()],
            ..DiffRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_iso.verdict, Verdict::Established, "{e_iso:?}");
    let rev_iso = ev_iso.certificates["revision"].as_obj("revision").unwrap();
    let cone_iso = rev_iso
        .get("invalidation_cone")
        .and_then(|v| v.as_arr("invalidation_cone").ok())
        .expect("invalidation_cone");
    assert!(
        cone_iso.contains(&WireJson::Str("ch2.k".to_owned()))
            && cone_iso.contains(&WireJson::Str("p2.cap".to_owned())),
        "expected ch2.k and p2.cap in cone: {rev_iso:?}"
    );
    for unrelated in ["p1.cap", "ch1.k", "p8.cap", "ch8.k", "cfg0.thr"] {
        assert!(
            !cone_iso.contains(&WireJson::Str(unrelated.to_owned())),
            "shared Config leaf bridged unrelated `{unrelated}` into cone: {rev_iso:?}"
        );
    }

    let (e_cfg, ev_cfg) = compile_and_run_diff(
        &ctx_leaf,
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("v1".to_owned()),
            target_snapshot: Some("v2".to_owned()),
            targets: vec!["R12LeafLaw.ok_with_cfg".to_owned()],
            ..DiffRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_cfg.verdict, Verdict::Established, "{e_cfg:?}");
    let rev_cfg = ev_cfg.certificates["revision"].as_obj("revision").unwrap();
    let cone_cfg = rev_cfg
        .get("invalidation_cone")
        .and_then(|v| v.as_arr("invalidation_cone").ok())
        .expect("invalidation_cone");
    for expected in ["ch2.k", "p2.cap", "cfg0.thr"] {
        assert!(
            cone_cfg.contains(&WireJson::Str(expected.to_owned())),
            "expected `{expected}` in ok_with_cfg cone: {rev_cfg:?}"
        );
    }
}

#[test]
fn lock_report_impact_includes_line_shifted_and_isolates_line_ranges() {
    use archsig_compiler::stale_anchor_keys_from_lock_report;

    let report = LockCheckReport {
        lock_present: true,
        schema_mismatches: Vec::new(),
        anchors: vec![
            AnchorCheckEntry {
                origin_id: "o1".to_owned(),
                path: "src/shared.rs".to_owned(),
                range_label: "1-1".to_owned(),
                line_start: Some(1),
                line_end: Some(1),
                status: AnchorStatus::LineShifted {
                    new_start_line: 3,
                    new_end_line: 3,
                    new_byte_start: 12,
                    new_byte_end: 22,
                },
            },
            AnchorCheckEntry {
                origin_id: "o2".to_owned(),
                path: "src/shared.rs".to_owned(),
                range_label: "2-2".to_owned(),
                line_start: Some(2),
                line_end: Some(2),
                status: AnchorStatus::Fresh,
            },
        ],
        stale_lock_only_anchors: Vec::new(),
    };
    let stale_paths = stale_anchors_from_lock_report(&report);
    assert_eq!(stale_paths, vec!["src/shared.rs".to_owned()]);
    let keys = stale_anchor_keys_from_lock_report(&report);
    assert_eq!(keys, vec!["src/shared.rs:1-1".to_owned()]);

    let tmp = TempDir::new("diff_span_iso");
    let schema = r#"schema S version 1 { entity E "e" { a: Z "a"; b: Z "b"; } }"#;
    let law = r#"law L using S {
  invariant required ok_a(e: E) { e.a >= 0 }
  invariant required ok_b(e: E) { e.b >= 0 }
}"#;
    let map = r#"archmap M using S {
  origin o1 observed via static_analysis @ "src/shared.rs:1-1";
  origin o2 observed via static_analysis @ "src/shared.rs:2-2";
  snapshot v1 by o1 {
    subject s1: E { a = 1; b = 2 by o2; }
  }
}"#;
    let ir = compile_inline(schema, law, map);
    let (env, ev) = run_diff(
        &ir,
        Some(&tmp.path),
        &DiffRequest {
            mode: DiffMode::Impact,
            changed_anchors: keys,
            ..DiffRequest::default()
        },
    );
    assert_eq!(env.verdict, Verdict::Established);
    let cone_str = ev.certificates["invalidation_cone"].to_canonical_json_line();
    assert!(cone_str.contains("v1.s1.a"), "cone={cone_str}");
    assert!(!cone_str.contains("v1.s1.b"), "cone={cone_str}");
    let decl_titles: Vec<&str> = env.findings.iter().map(|f| f.title.as_str()).collect();
    assert!(
        decl_titles.iter().any(|t| t.contains("L.ok_a")),
        "{decl_titles:?}"
    );
    assert!(
        !decl_titles.iter().any(|t| t.contains("L.ok_b")),
        "{decl_titles:?}"
    );
}
