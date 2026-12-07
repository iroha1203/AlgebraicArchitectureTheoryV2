//! Stage B-4 `$tool-review` Rerun 1 指摘 7 件の回帰テスト（R1-F1..R1-F7）。

use archsig_common::control::Control;
use archsig_compiler::shigure_bridge::CompileCtx;
use archsig_compiler::{
    DiffMode, DiffRequest, PlanObsMode, PlanObsRequest, TriageRequest, compile_and_run_diff,
    compile_and_run_plan_obs, compile_and_run_triage,
};
use archsig_ir::{InterruptKind, SourceFreshness, UnifiedIr, Verdict, WireJson};
use archsig_lang::check::check_bundle;
use archsig_lang::parser::{
    archmap::parse_archmap_file, law::parse_law_file, schema::parse_schema_file,
    workspace::parse_workspace_file,
};
use archsig_lang::span::SourceFile;
use std::collections::BTreeMap;
use std::time::Duration;

fn compile_inline(schema: &str, law: &str, map: &str) -> UnifiedIr {
    let ws = "workspace R1 {\n  root \".\";\n  schemas [\"a.atoms\"];\n  laws [\"a.law\"];\n  maps [\"a.archmap\"];\n}\n".to_owned();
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

fn wire_get<'a>(doc: &'a WireJson, key: &str) -> Option<&'a WireJson> {
    match doc {
        WireJson::Obj(fields) => fields.iter().find(|(k, _)| *k == key).map(|(_, v)| v),
        _ => None,
    }
}

#[test]
fn r1_f1_triage_aliases_ref_field_operator_congruence() {
    let schema = r#"
schema R1F1Sch version 1 {
  entity Leaf "lf" {
    tag: Z "tag";
  }
  entity Node "nd" {
    tag: Z "tag";
    next: Ref<Leaf> "next";
  }
}
"#;
    let law = r#"
law R1F1Law using R1F1Sch {
  invariant required pos_tag(n: Node) {
    n.tag >= 0
  }
}
"#;
    let map = r#"
archmap R1F1Map using R1F1Sch {
  origin o observed via static_analysis @ "f1.rs:10";
  origin p proposed via llm_candidate @ "f1.rs:20";

  snapshot s_sep by o {
    subject a: Leaf { tag = 10; }
    subject b: Leaf { tag = 20; }
    subject n1: Node { tag = 1; next = @s_sep/a; }
    subject n2: Node { tag = 1; next = @s_sep/b; }
    candidate alias n1 == n2 by p;
  }

  snapshot s_cong by o {
    subject a: Leaf { tag = 10; }
    subject b: Leaf { tag = 10; }
    subject n1: Node { tag = 1; next = @s_cong/a; }
    subject n2: Node { tag = 1; next = @s_cong/b; }
    candidate alias a == b by p;
    candidate alias n1 == n2 by p;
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

    // Ref<Leaf> が OccurrenceOpSpec として低下され、n1.next = a (tag=10) != n2.next = b (tag=20) で分離される
    let (sep_env, sep_ev) = compile_and_run_triage(
        &ctx,
        &TriageRequest {
            snapshot: Some("s_sep".to_owned()),
            aliases: true,
            ..TriageRequest::default()
        },
    )
    .unwrap();
    assert_eq!(sep_env.verdict, Verdict::Refuted, "{sep_env:?}");
    assert_eq!(sep_env.exit_code, 1);
    let mf_leaf = wire_get(
        wire_get(
            &sep_ev.certificates["occurrence"],
            "minimal_functional_classes",
        )
        .unwrap(),
        "R1F1Sch.Leaf",
    )
    .unwrap();
    assert_eq!(
        format!("{mf_leaf:?}"),
        "Arr([Arr([Str(\"a\"), Str(\"b\")])])",
        "next operator congruence must collapse a and b in minimal_functional_classes: {sep_ev:?}"
    );

    // a == b が別名候補にある場合は next 演算子の合同閉包により両立し Established、かつ証拠に演算子情報が含まれる
    let (cong_env, cong_ev) = compile_and_run_triage(
        &ctx,
        &TriageRequest {
            snapshot: Some("s_cong".to_owned()),
            aliases: true,
            ..TriageRequest::default()
        },
    )
    .unwrap();
    assert_eq!(cong_env.verdict, Verdict::Established);
    assert_eq!(cong_env.exit_code, 0);
    let occ_cert = wire_get(
        &cong_ev.certificates["occurrence"],
        "context_equivalence_classes",
    );
    assert!(occ_cert.is_some(), "{cong_ev:?}");
}

#[test]
fn r1_f2_interp_change_on_known_field_single_clause_and_multisubject() {
    let schema = r#"
schema R1F2Sch version 1 {
  entity Cfg "cfg" {
    a: Z "a";
    b: Z "b";
  }
}
"#;
    let law = r#"
law R1F2Law using R1F2Sch {
  invariant required sum_eq(c: Cfg) {
    c.a + c.b == 15
  }
  invariant required sum_ge(c: Cfg) {
    c.a + c.b >= 20
  }
  change fix_known_two(c: Cfg) {
    allow c.b = 10 cost 1;
    allow c.b = 0 cost 2;
  }
  change fix_known_one(c: Cfg) {
    allow c.b = 10 cost 1;
  }
}
"#;
    let map = r#"
archmap R1F2Map using R1F2Sch {
  origin o observed via static_analysis @ "f2.rs:10";

  // b=1 が既に Known のスナップショット
  snapshot s_known by o {
    subject c1: Cfg { b = 1; }
  }
  snapshot s_two by o {
    subject c1: Cfg { b = 1; }
    subject c2: Cfg { b = 1; }
  }

  interpretation ip_known on s_known {
    branch lo by o { c1.a = 5; }
    branch hi by o { c1.a = 15; }
  }
  interpretation ip_two on s_two {
    branch b1 by o { c1.a = 5; c2.a = 15; }
    branch b2 by o { c1.a = 15; c2.a = 5; }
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

    // 1. Known フィールド c1.b を --change で書き換えても空ファイバー (Undetermined) へ潰れず、曖昧ペア＋最小観測 c1.a を抽出できる
    let (e_known, _) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::Interpretation,
            interpretation: Some("ip_known".to_owned()),
            targets: vec!["R1F2Law.sum_eq".to_owned()],
            change: Some("R1F2Law.fix_known_two".to_owned()),
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_known.verdict, Verdict::Refuted, "{e_known:?}");
    assert_eq!(e_known.exit_code, 1);
    assert!(
        e_known.candidates.iter().any(|c| c.label.contains("c1.a")),
        "{:?}",
        e_known.candidates
    );

    // 2. 単一節 --change (cand_members.len() == 1) + 不等式ターゲット (sum_ge) でも変更 c.b=10 を適用して分岐判定する
    let (e_single, _) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::Interpretation,
            interpretation: Some("ip_known".to_owned()),
            targets: vec!["R1F2Law.sum_ge".to_owned()],
            change: Some("R1F2Law.fix_known_one".to_owned()),
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_single.verdict, Verdict::Refuted, "{e_single:?}");
    assert!(
        e_single.candidates.iter().any(|c| c.label.contains("c1.a")),
        "{:?}",
        e_single.candidates
    );

    // 3. 複数 --target (等式 + 不等式) + 複数択 --change: 不等式を捨てずフェイルクローズ (Undetermined exit 2)
    let (e_multi_t, _) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::Interpretation,
            interpretation: Some("ip_two".to_owned()),
            targets: vec!["R1F2Law.sum_eq".to_owned(), "R1F2Law.sum_ge".to_owned()],
            change: Some("R1F2Law.fix_known_two".to_owned()),
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_multi_t.verdict, Verdict::Undetermined);
    assert_eq!(e_multi_t.exit_code, 2);
}

#[test]
fn r1_f3_r1_f4_hankel_refuted_preserved_compare_interrupt_multisort_and_law_expose() {
    let schema = r#"
schema R1F34Sch version 1 {
  entity Pair "pr" {
    x: Z "x";
    y: Z "y";
  }
  entity Aux "ax" {
    z: Z "z";
  }
}
"#;
    let law = r#"
law PairLaw using R1F34Sch {
  expose only_x(p: Pair) {
    reads p.x;
  }
  operation step_x(p: Pair) {
    p.x' = p.x + p.y;
    p.y' = p.x;
  }
}
"#;
    let map = r#"
archmap R1F34Map using R1F34Sch {
  origin o observed via runtime_observation @ "f34.rs:10";

  snapshot s_init1 by o {
    subject p1: Pair { x = 1; y = 2; }
  }
  snapshot s_init2 by o {
    subject p1: Pair { x = 0; y = 1; }
  }

  // Condition 1 失敗 (rank=1 < state_dim=2) のトレース：2N-1=3 以内で Refuted
  trace tr_cond1_fail on Pair observing Z by o {
    [ ] => 1;
    [ step_x(1) ] => 1;
    [ step_x(1), step_x(1) ] => 1;
    [ step_x(1), step_x(1), step_x(1) ] => 1;
  }

  // s_init2 (x=0, y=1) + step_x (x'=x+y, y'=x) + expose only_x と完全一致する単模 Z 2 次元最小実現 (det([[0,1],[1,1]]) = -1)
  trace tr_x5 on Pair observing Z by o {
    [ ] => 0;
    [ step_x(1) ] => 1;
    [ step_x(1), step_x(1) ] => 1;
    [ step_x(1), step_x(1), step_x(1) ] => 2;
  }
  trace tr_x5_cmp on Pair observing Z by o {
    [ ] => 0;
    [ step_x(1) ] => 1;
    [ step_x(1), step_x(1) ] => 1;
    [ step_x(1), step_x(1), step_x(1) ] => 2;
  }

  // 2-sort (Pair, Aux) なのに Aux のトレース項が存在しない非連結トレース
  trace tr_multi_disc on Pair, Aux observing Z by o {
    [ step_x(1) ] => 5;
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

    // 1. 合成が Refuted のとき --check-minimality で Established に上書きされない
    let (e_ref, _) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::FromTrace,
            trace: Some("tr_cond1_fail".to_owned()),
            max_state_dims: BTreeMap::from([("Pair".to_owned(), 2)]),
            check_minimality: true,
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_ref.verdict, Verdict::Refuted, "{e_ref:?}");
    assert_eq!(e_ref.exit_code, 1);

    // 2. --from-trace + --compare で Interrupt が起きた場合 exit 124 を保持する (exit 2 に握り潰さない)
    let cmp_int_ctl = Control::unlimited().with_timeout(Duration::from_nanos(1));
    std::thread::sleep(Duration::from_millis(2));
    let cmp_int_ctx = CompileCtx {
        ir: &ir,
        state_dir: None,
        control: &cmp_int_ctl,
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
    let (e_cmp_int, _) = compile_and_run_plan_obs(
        &cmp_int_ctx,
        &PlanObsRequest {
            mode: PlanObsMode::FromTrace,
            trace: Some("tr_x5".to_owned()),
            compare: Some("tr_x5_cmp".to_owned()),
            max_state_dims: BTreeMap::from([("Pair".to_owned(), 1)]),
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_cmp_int.verdict, Verdict::Interrupted);
    assert_eq!(e_cmp_int.interrupt_kind, Some(InterruptKind::Timeout));
    assert_eq!(e_cmp_int.exit_code, 124);

    // 3. --compare <LawModule> が --snapshot と --expose を尊重し、省略時は曖昧フェイルクローズ
    let (e_law_ok, _) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::FromTrace,
            trace: Some("tr_x5".to_owned()),
            compare: Some("PairLaw".to_owned()),
            snapshot: Some("s_init2".to_owned()),
            exposes: vec!["PairLaw.only_x".to_owned()],
            max_state_dims: BTreeMap::from([("Pair".to_owned(), 2)]),
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_law_ok.verdict, Verdict::Established, "{e_law_ok:?}");

    let (e_law_no_snap, _) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::FromTrace,
            trace: Some("tr_x5".to_owned()),
            compare: Some("PairLaw".to_owned()),
            exposes: vec!["PairLaw.only_x".to_owned()],
            max_state_dims: BTreeMap::from([("Pair".to_owned(), 2)]),
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_law_no_snap.verdict, Verdict::Undetermined);
    assert_eq!(e_law_no_snap.exit_code, 2);

    // 4. 非連結マルチソートトレースは暗黙の primary_sort 集約を行わずフェイルクローズ
    let (e_multi_disc, _) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::FromTrace,
            trace: Some("tr_multi_disc".to_owned()),
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_multi_disc.verdict, Verdict::Undetermined);
    assert_eq!(e_multi_disc.exit_code, 2);
}

#[test]
fn r1_f5_diff_non_scalar_transition_mixed_clause_and_no_fabricated_domain() {
    let schema = r#"
schema R1F5Sch version 1 {
  entity Rec "rec" {
    name: Text "name";
    x: Z "x";
    y: Z "y";
    c: Z "c";
  }
}
"#;
    let law = r#"
law R1F5Law using R1F5Sch {
  invariant required name_and_x(r: Rec) {
    r.name == "ok" and r.x >= 0
  }
  invariant required mixed_eq_ineq(r: Rec) {
    r.x - r.y == 0 and r.c >= 10
  }
}
"#;
    let map = r#"
archmap R1F5Map using R1F5Sch {
  origin o observed via static_analysis @ "f5.rs:10";

  snapshot s_ns_miss by o {
    subject r1: Rec { x = 1; y = 1; c = 10; }
  }
  snapshot s_ns_bad by o {
    subject r1: Rec { name = "bad"; x = 1; y = 1; c = 10; }
  }
  snapshot s_all_ok by o {
    subject r1: Rec { name = "ok"; x = 1; y = 1; c = 10; }
  }
  snapshot s_ineq_bad by o {
    subject r1: Rec { name = "ok"; x = 1; y = 1; c = 5; }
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

    // 1. 非スカラー Missing -> Valid 遷移で base 側評価による偽 Refuted を出さない
    let (d_miss_to_ok, _) = compile_and_run_diff(
        &ctx,
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("s_ns_miss".to_owned()),
            target_snapshot: Some("s_all_ok".to_owned()),
            targets: vec!["R1F5Law.name_and_x".to_owned()],
            ..DiffRequest::default()
        },
    )
    .unwrap();
    assert_eq!(
        d_miss_to_ok.verdict,
        Verdict::Established,
        "{d_miss_to_ok:?}"
    );
    assert_eq!(d_miss_to_ok.exit_code, 0);

    // 2. 非スカラー Violating -> Valid 遷移でも偽 Refuted を出さない
    let (d_bad_to_ok, _) = compile_and_run_diff(
        &ctx,
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("s_ns_bad".to_owned()),
            target_snapshot: Some("s_all_ok".to_owned()),
            targets: vec!["R1F5Law.name_and_x".to_owned()],
            ..DiffRequest::default()
        },
    )
    .unwrap();
    assert_eq!(d_bad_to_ok.verdict, Verdict::Established, "{d_bad_to_ok:?}");

    // 3. 混合制約 (x - y == 0 && c >= 10) の片側違反を見落とさない
    let (d_mixed, _) = compile_and_run_diff(
        &ctx,
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("s_all_ok".to_owned()),
            target_snapshot: Some("s_ineq_bad".to_owned()),
            targets: vec!["R1F5Law.mixed_eq_ineq".to_owned()],
            ..DiffRequest::default()
        },
    )
    .unwrap();
    assert_eq!(d_mixed.verdict, Verdict::Refuted);
    assert_eq!(d_mixed.exit_code, 1);
}

#[test]
fn r1_f6_r1_f7_adaptive_refuted_observe_cost_zero_and_triage_non_scalar_violation() {
    let schema = r#"
schema R1F67Sch version 1 {
  entity Item "it" {
    name: Text "name";
    tag: Z "tag";
    h: Z "h";
  }
}
"#;
    let law = r#"
law R1F67Law using R1F67Sch {
  expose tag_zero(i: Item) {
    reads i.tag;
    observe_cost i.tag = 0;
  }
  invariant required name_ok(i: Item) {
    i.name == "ok"
  }
  invariant required tag_pos(i: Item) {
    i.tag >= 0
  }
  invariant required h_zero(i: Item) {
    i.h == 0
  }
}
"#;
    let map = r#"
archmap R1F67Map using R1F67Sch {
  origin o observed via static_analysis @ "f67.rs:10";
  origin p proposed via llm_candidate @ "f67.rs:20";

  // 非スカラー Known だけを持ち name_ok を満たさないスナップショット
  snapshot s_ns_only_bad by o {
    subject x1: Item { name = "bad"; }
  }

  // スカラー Missing + 候補付きスナップショット (observe_cost = 0 確認)
  snapshot s_cost0 by o {
    subject x1: Item { name = "ok"; }
    candidate x1.tag = 5 by p;
  }
  interpretation ip_c0 on s_cost0 {
    branch ok by o { x1.tag = 5; x1.h = 0; }
    branch ng by o { x1.tag = 6; x1.h = 9; }
  }

  // --adaptive 区別不能分岐（観測可能座標 tag=1 で同一、不可視 h が異なる）
  snapshot s_indist by o {
    subject x1: Item { name = "ok"; tag = 1; }
  }
  interpretation ip_indist on s_indist {
    branch good by o { x1.h = 0; }
    branch bad by o { x1.h = 9; }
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

    // 1. Finding 7: 非スカラー Known のみのスナップショットで不変条件違反を検出して Refuted
    let (tr_ns, _) = compile_and_run_triage(
        &ctx,
        &TriageRequest {
            snapshot: Some("s_ns_only_bad".to_owned()),
            targets: vec!["R1F67Law.name_ok".to_owned()],
            ..TriageRequest::default()
        },
    )
    .unwrap();
    assert_eq!(tr_ns.verdict, Verdict::Refuted, "{tr_ns:?}");
    assert_eq!(tr_ns.exit_code, 1);
    assert!(
        tr_ns
            .findings
            .iter()
            .any(|f| f.code == "non_scalar_invariant_violation")
    );

    // 2. Finding 6b: observe_cost 0 が 1 に丸められず 0 として保存される (triage & plan-obs)
    let (tr_c0, tr_c0_ev) = compile_and_run_triage(
        &ctx,
        &TriageRequest {
            snapshot: Some("s_cost0".to_owned()),
            targets: vec!["R1F67Law.name_ok".to_owned(), "R1F67Law.tag_pos".to_owned()],
            ..TriageRequest::default()
        },
    )
    .unwrap();
    assert_eq!(tr_c0.verdict, Verdict::Established, "{tr_c0:?}");
    assert!(
        tr_c0
            .candidates
            .iter()
            .any(|c| c.cost.as_deref() == Some("0")),
        "expected cost 0 candidate in triage, got: {:?}, env_cert: {:?}",
        tr_c0.candidates,
        tr_c0_ev.certificates["multisource"]
    );

    let (po_c0, _) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::Interpretation,
            interpretation: Some("ip_c0".to_owned()),
            targets: vec!["R1F67Law.h_zero".to_owned()],
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert!(
        po_c0
            .candidates
            .iter()
            .any(|c| c.label.contains("x1.tag") && c.cost.as_deref() == Some("0")),
        "expected cost 0 in plan-obs observations: {:?}",
        po_c0.candidates
    );

    // 3. Finding 6a: --adaptive で区別不能/木検証失敗時に Refuted + reevaluation_verified=false
    let (ad_ref, ad_ev) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::Interpretation,
            interpretation: Some("ip_indist".to_owned()),
            targets: vec!["R1F67Law.h_zero".to_owned()],
            adaptive: true,
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(ad_ref.verdict, Verdict::Refuted, "{ad_ref:?}");
    assert!(
        !ad_ref.proof_scope.as_ref().unwrap().reevaluation_verified,
        "{ad_ev:?}"
    );
    assert!(
        ad_ev.certificates.contains_key("repair_obs"),
        "adaptive certificate expected"
    );
}
