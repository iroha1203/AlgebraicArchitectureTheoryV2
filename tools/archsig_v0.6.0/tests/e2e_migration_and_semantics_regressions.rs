//! 移行計画・`view` 変数捕捉防止・開領域網羅極性・反復塔のインプロセス CLI 回帰テスト。

use crate::e2e_common::TempWs;
use crate::e2e_common::arr_field;
use crate::e2e_common::parse_envelope;
use crate::e2e_common::run_cli_in;
use crate::e2e_common::str_field;
use archsig_ir::WireJson;
use archsig_ir::WireJsonExt;
use archsig_ir::parse_wire_json;

type TRes<T = ()> = Result<T, Box<dyn std::error::Error>>;

fn setup_app_ws(ws: &TempWs, law_src: &str, busy_val: i64, with_complete: bool) -> TRes {
    let schema = "schema App version 1 { entity Account \"a\" { busy: Z \"b\"; } }\n";
    let complete_line = if with_complete {
        "    complete Account by sa;\n"
    } else {
        ""
    };
    let map = format!(
        "archmap M using App {{\n  origin sa observed via static_analysis @ \"src/main.rs:1\";\n  snapshot s1 by sa {{\n{complete_line}    subject acc: Account {{ busy = {busy_val}; }}\n  }}\n}}\n"
    );
    ws.setup_ws(schema, law_src, &map)?;
    Ok(())
}

fn read_wire_json(path: &std::path::Path) -> TRes<WireJson> {
    let bytes = std::fs::read(path)?;
    Ok(parse_wire_json(&bytes)?)
}

fn wire_get<'a>(doc: &'a WireJson, key: &str) -> &'a WireJson {
    match doc {
        WireJson::Obj(map) => map
            .get(key)
            .unwrap_or_else(|| panic!("missing key `{key}` in {doc:?}")),
        _ => panic!("expected object when accessing `{key}`, got {doc:?}"),
    }
}

#[test]
fn real_binary_issue7012_all_four_regressions() -> TRes {
    // --- 1a. 移行計画: 幅制限あり -> 実行可能経路 0 件で Refuted・候補 0 件 ---
    let ws1a = TempWs::new("i7012_mig_a")?;
    setup_app_ws(
        &ws1a,
        r#"law L using App {
  migration rollout(a: Account) {
    max_steps 2;
    max_concurrent_changes 1;
    phase s0 resource 1 when a.busy == 1;
    phase bad resource 1 when a.busy == 0;
    phase good resource 1 when a.busy == 1;
    phase endp resource 1 when a.busy == 1;
    step bad1 from s0 to bad changes [a.busy] cost 1 width 1;
    step bad2 from bad to endp changes [a.busy] cost 1 width 1;
    step good1 from s0 to good changes [a.busy] cost 3 width 2;
    step good2 from good to endp changes [a.busy] cost 3 width 1;
  }
}
"#,
        1,
        false,
    )?;
    let out1a = run_cli_in(
        &ws1a.root,
        &[
            "compose",
            "--migrate",
            "L.rollout",
            "--no-cache",
            "--out",
            "out",
        ],
    );
    assert_eq!(out1a.exit_code, 1, "expected refuted (exit 1)");
    let resp1a = parse_envelope(&out1a)?;
    assert_eq!(str_field(&resp1a, "verdict")?, "refuted");
    assert!(
        arr_field(&resp1a, "candidates")?.is_empty(),
        "refuted migration must emit 0 candidates"
    );

    // --- 1b. 移行計画: 幅制限なし・good1 width 1 -> 費用6の good1 -> good2 のみ、拒否経路と非重複 ---
    let ws1b = TempWs::new("i7012_mig_b")?;
    setup_app_ws(
        &ws1b,
        r#"law L using App {
  migration rollout(a: Account) {
    max_steps 2;
    phase s0 resource 1 when a.busy == 1;
    phase bad resource 1 when a.busy == 0;
    phase good resource 1 when a.busy == 1;
    phase endp resource 1 when a.busy == 1;
    step bad1 from s0 to bad changes [a.busy] cost 1 width 1;
    step bad2 from bad to endp changes [a.busy] cost 1 width 1;
    step good1 from s0 to good changes [a.busy] cost 3 width 1;
    step good2 from good to endp changes [a.busy] cost 3 width 1;
  }
}
"#,
        1,
        false,
    )?;
    let out1b = run_cli_in(
        &ws1b.root,
        &[
            "compose",
            "--migrate",
            "L.rollout",
            "--no-cache",
            "--out",
            "out",
        ],
    );
    assert_eq!(out1b.exit_code, 0, "expected established (exit 0)");
    let resp1b = parse_envelope(&out1b)?;
    assert_eq!(str_field(&resp1b, "verdict")?, "established");
    let cands1b = arr_field(&resp1b, "candidates")?;
    assert_eq!(cands1b.len(), 1, "only good1 -> good2 should be returned");
    let label = str_field(&cands1b[0], "label")?;
    assert!(
        label.contains("good1 -> good2") && label.contains("cost=6"),
        "expected good1 -> good2 (cost=6), got {label}"
    );
    let ev1b = read_wire_json(&ws1b.root.join("out/evidence.json"))?;
    let reeval = wire_get(&ev1b, "reevaluation");
    assert_eq!(
        wire_get(reeval, "protocol_overlap_count"),
        &WireJson::Nat(0)
    );
    assert_eq!(
        wire_get(reeval, "all_candidates_valid"),
        &WireJson::Bool(true)
    );

    // --- 2. view 展開の変数捕捉防止: 束縛変数名の改名（flag / other / c）で判定一致 ---
    for binder in ["flag", "other", "c"] {
        let ws2 = TempWs::new(&format!("i7012_cap_{binder}"))?;
        let schema2 = "schema S version 1 { entity Cell \"cell\" { active: Bool \"enabled\"; x: Z \"value\"; } }\n";
        let map2 = "archmap M using S {\n  origin o observed via static_analysis @ \"src/main.rs:1\";\n  snapshot v by o { subject a: Cell { active = true; x = 0; } }\n}\n";
        let law2 = format!(
            "law L using S {{\n  view id(b: Bool): Bool = let {binder} = false in b;\n  invariant required zero(c: Cell) {{ c.x == 0 }}\n  operation bump(c: Cell, flag: Bool) when c.active and id(flag) {{ c.x' = c.x + 1; }}\n}}\n"
        );
        ws2.setup_ws(schema2, &law2, map2)?;
        let out2 = run_cli_in(
            &ws2.root,
            &[
                "verify",
                "--all-words",
                "--entity",
                "S.Cell",
                "--snapshot",
                "v",
                "--no-cache",
            ],
        );
        assert_eq!(
            out2.exit_code, 1,
            "binder `{binder}` must not capture caller arg `flag`: {}",
            out2.stdout
        );
        let resp2 = parse_envelope(&out2)?;
        assert_eq!(str_field(&resp2, "verdict")?, "refuted");
        let findings2 = arr_field(&resp2, "findings")?;
        assert!(
            findings2
                .iter()
                .any(|f| str_field(f, "code").ok() == Some("safe_scheme_counterexample_word")),
            "expected safe_scheme_counterexample_word for binder `{binder}`"
        );
    }

    // --- 3. let / view 経由の開領域網羅極性 ---
    let law3 = r#"law L using App {
  view negate(b: Bool): Bool = not b;
  invariant required direct(a: Account) { (exists x: Account . x.busy < 0) == false }
  invariant required indirect(a: Account) { let b = (exists x: Account . x.busy < 0) in b == false }
  invariant required via_view(a: Account) { negate(exists x: Account . x.busy < 0) }
  invariant required neg(a: Account) { not (forall x: Account . x.busy >= 0) }
  invariant required neglet(a: Account) { let b = (forall x: Account . x.busy >= 0) in not b }
}
"#;
    let ws3_open = TempWs::new("i7012_od_open")?;
    setup_app_ws(&ws3_open, law3, 1, false)?;
    for t in ["L.direct", "L.indirect", "L.via_view", "L.neg", "L.neglet"] {
        let out = run_cli_in(
            &ws3_open.root,
            &["verify", "--snapshot", "s1", "--target", t, "--no-cache"],
        );
        assert_eq!(
            out.exit_code, 2,
            "open snapshot without complete must return 2 for {t}"
        );
    }

    let ws3_comp = TempWs::new("i7012_od_comp")?;
    setup_app_ws(&ws3_comp, law3, 1, true)?;
    for (t, exp_rc) in [
        ("L.direct", 0),
        ("L.indirect", 0),
        ("L.via_view", 0),
        ("L.neg", 1),
        ("L.neglet", 1),
    ] {
        let out = run_cli_in(
            &ws3_comp.root,
            &["verify", "--snapshot", "s1", "--target", t, "--no-cache"],
        );
        assert_eq!(
            out.exit_code, exp_rc,
            "complete snapshot expected {exp_rc} for {t}"
        );
    }

    let ws3_neg = TempWs::new("i7012_od_neg")?;
    setup_app_ws(&ws3_neg, law3, -1, false)?;
    for (t, exp_rc) in [
        ("L.direct", 1),
        ("L.indirect", 1),
        ("L.via_view", 1),
        ("L.neg", 0),
        ("L.neglet", 0),
    ] {
        let out = run_cli_in(
            &ws3_neg.root,
            &["verify", "--snapshot", "s1", "--target", t, "--no-cache"],
        );
        assert_eq!(
            out.exit_code, exp_rc,
            "negative witness expected {exp_rc} for {t}"
        );
    }

    // --- 4. 反復塔: 恒等対応で有限決定段 0・一意延長 true・非一意証人なし ---
    let ws4 = TempWs::new("i7012_tower_id")?;
    setup_app_ws(
        &ws4,
        r#"law L using App {
  correspondence c(prev: Account -> next: Account) { map prev.busy -> next.busy; }
  migration rollout(a: Account) {
    max_steps 2;
    phase p0 resource 1;
    phase p1 resource 1;
    step hop from p0 to p1 changes [a.busy] cost 1 width 1;
  }
}
"#,
        1,
        false,
    )?;
    let out4 = run_cli_in(
        &ws4.root,
        &[
            "compose",
            "--migrate",
            "L.rollout",
            "--correspondence",
            "L.c",
            "--no-cache",
            "--out",
            "out",
        ],
    );
    assert_eq!(out4.exit_code, 0);
    let ev4 = read_wire_json(&ws4.root.join("out/evidence.json"))?;
    let tl1 = wire_get(wire_get(&ev4, "certificates"), "tower_lim1");
    assert_eq!(
        wire_get(tl1, "finite_determination_stage"),
        &WireJson::Nat(0)
    );
    assert_eq!(
        wire_get(tl1, "unique_global_extension"),
        &WireJson::Bool(true)
    );
    assert_eq!(wire_get(tl1, "verified"), &WireJson::Bool(true));
    if let WireJson::Obj(map) = tl1 {
        assert!(
            !map.contains_key("non_uniqueness_witness"),
            "identity tower must not emit non_uniqueness_witness"
        );
    } else {
        panic!("tower_lim1 must be an object");
    }

    // --- F-1 回帰: when/via なしで全ステップが幅超過 -> 封筒エラー (70) ではなく正当な Refuted (1) ---
    let ws_width_all = TempWs::new("i7012_width_all")?;
    setup_app_ws(
        &ws_width_all,
        r#"law L using App {
  migration too_wide(a: Account) {
    max_steps 2;
    max_concurrent_changes 1;
    phase p0 resource 1;
    phase p1 resource 1;
    step wide_hop from p0 to p1 changes [a.busy] cost 1 width 2;
  }
}
"#,
        1,
        false,
    )?;
    let out_wa = run_cli_in(
        &ws_width_all.root,
        &["compose", "--migrate", "L.too_wide", "--no-cache"],
    );
    assert_eq!(
        out_wa.exit_code, 1,
        "all-width-excluded must return exit 1, got {}: {}",
        out_wa.exit_code, out_wa.stdout
    );
    let resp_wa = parse_envelope(&out_wa)?;
    assert_eq!(str_field(&resp_wa, "verdict")?, "refuted");
    assert!(arr_field(&resp_wa, "candidates")?.is_empty());

    // --- F-4 回帰: 有向フェーズ遷移と明示 `after` の併用は検算スキップせず Undetermined へ fail-closed ---
    let ws_dir_after = TempWs::new("i7012_dir_after")?;
    setup_app_ws(
        &ws_dir_after,
        r#"law L using App {
  migration mixed_after(a: Account) {
    max_steps 2;
    phase p0 resource 1 when a.busy == 1;
    phase p1 resource 1 when a.busy == 1;
    phase p2 resource 1 when a.busy == 1;
    step s1 from p0 to p1 changes [a.busy] cost 1 width 1 after s2;
    step s2 from p1 to p2 changes [a.busy] cost 1 width 1;
  }
}
"#,
        1,
        false,
    )?;
    let out_da = run_cli_in(
        &ws_dir_after.root,
        &["compose", "--migrate", "L.mixed_after", "--no-cache"],
    );
    assert_eq!(
        out_da.exit_code, 2,
        "directed phase + after must fail closed as undetermined (exit 2), got {}: {}",
        out_da.exit_code, out_da.stdout
    );

    // --- F-2 回帰: 極性反転を伴う構造的自己再帰 view でも開領域の未網羅を検出して Undetermined (2) ---
    let ws_rec_view = TempWs::new("i7012_rec_view")?;
    let sch_rec = r#"
schema App version 1 {
  data Nat "nat" { Zero "zero"; Succ(Nat) "succ"; }
  entity Account "a" { busy: Z "b"; }
  entity Holder "h" { n: Nat "n"; }
}
"#;
    let law_rec = r#"
law L using App {
  view alt(n: Nat): Bool = match n {
    Nat.Zero => exists x: Account . x.busy < 0;
    Nat.Succ(m) => not alt(m);
  };
  invariant required check_alt(h: Holder) { alt(h.n) }
}
"#;
    let map_rec = r#"
archmap M using App {
  origin sa observed via static_analysis @ "src/main.rs:1";
  snapshot s1 by sa {
    subject acc: Account { busy = 1; }
    subject h1: Holder { n = Nat.Succ(Nat.Zero); }
  }
}
"#;
    ws_rec_view.setup_ws(sch_rec, law_rec, map_rec)?;
    let out_rv = run_cli_in(
        &ws_rec_view.root,
        &[
            "verify",
            "--snapshot",
            "s1",
            "--target",
            "L.check_alt",
            "--no-cache",
        ],
    );
    assert_eq!(
        out_rv.exit_code, 2,
        "polarity-flipping recursive view without complete must return undetermined (2), got {}: {}",
        out_rv.exit_code, out_rv.stdout
    );
    Ok(())
}

#[test]
fn real_binary_issue7012_review_round2_regressions() -> Result<(), Box<dyn std::error::Error>> {
    // --- F-1a: partial 経路で成立済み exists 不変条件があっても確実な partial 反証を潰さない ---
    let ws_f1a = TempWs::new("i7012_r2_f1a")?;
    let sch_opt = r#"
schema App version 1 {
  entity Account "a" {
    busy: Z "b";
    opt: Bool "o";
  }
}
"#;
    let law_f1a = r#"
law L using App {
  invariant required inv_unsat(a: Account) { a.opt and not a.opt }
  invariant required inv_exists(a: Account) { exists x: Account . x.busy == 1 }
}
"#;
    let map_f1a = r#"
archmap M using App {
  origin sa observed via static_analysis @ "src/main.rs:1";
  snapshot s1 by sa {
    subject acc: Account { busy = 1; opt = missing; }
  }
}
"#;
    ws_f1a.setup_ws(sch_opt, law_f1a, map_f1a)?;
    let out_f1a = run_cli_in(&ws_f1a.root, &["verify", "--snapshot", "s1", "--no-cache"]);
    assert_eq!(
        out_f1a.exit_code, 1,
        "partial refuted inv_unsat must not be swallowed by established inv_exists, got {}: {}",
        out_f1a.exit_code, out_f1a.stdout
    );
    let resp_f1a = parse_envelope(&out_f1a)?;
    assert_eq!(str_field(&resp_f1a, "verdict")?, "refuted");

    // --- F-1b: 複数違反のうち反証保存される具体違反が非保存違反で Undetermined に潰されない ---
    let ws_f1b = TempWs::new("i7012_r2_f1b")?;
    setup_app_ws(
        &ws_f1b,
        r#"law L using App {
  invariant required concrete_fail(a: Account) { a.busy == 999 }
  invariant required open_fail(a: Account) { not (forall x: Account . x.busy >= 0) }
}
"#,
        1,
        false,
    )?;
    let out_f1b = run_cli_in(&ws_f1b.root, &["verify", "--snapshot", "s1", "--no-cache"]);
    assert_eq!(
        out_f1b.exit_code, 1,
        "preserved concrete_fail must return refuted (1), got {}: {}",
        out_f1b.exit_code, out_f1b.stdout
    );
    let resp_f1b = parse_envelope(&out_f1b)?;
    assert_eq!(str_field(&resp_f1b, "verdict")?, "refuted");
    let findings_f1b = arr_field(&resp_f1b, "findings")?;
    assert_eq!(
        findings_f1b.len(),
        1,
        "only open-domain-preserved violation should be emitted, got {findings_f1b:?}"
    );
    assert!(
        out_f1b.stdout.contains("L.concrete_fail") && !out_f1b.stdout.contains("L.open_fail"),
        "preserved finding must belong only to concrete_fail: {}",
        out_f1b.stdout
    );

    // --- F-2a / F-2b: 並列ステージ割当の同時幅合計とステージ数上限の再検算 ---
    let ws_f2 = TempWs::new("i7012_r2_f2")?;
    let sch_xy = r#"
schema App version 1 {
  entity Account "a" {
    x: Z "x";
    y: Z "y";
  }
}
"#;
    let law_f2 = r#"
law L using App {
  migration tight_width_1stage(a: Account) {
    max_steps 1;
    max_concurrent_changes 1;
    step s1 changes [a.x] cost 1 width 1;
    step s2 changes [a.y] cost 1 width 1;
  }
  migration split_2stages(a: Account) {
    max_steps 2;
    max_concurrent_changes 1;
    step s1 changes [a.x] cost 1 width 1;
    step s2 changes [a.y] cost 1 width 1;
  }
  migration parallel_1stage(a: Account) {
    max_steps 1;
    max_concurrent_changes 2;
    step s1 changes [a.x] cost 1 width 1;
    step s2 changes [a.y] cost 1 width 1;
  }
}
"#;
    let map_f2 = r#"
archmap M using App {
  origin sa observed via static_analysis @ "src/main.rs:1";
  snapshot s1 by sa {
    subject acc: Account { x = 0; y = 0; }
  }
}
"#;
    ws_f2.setup_ws(sch_xy, law_f2, map_f2)?;

    let out_tight = run_cli_in(
        &ws_f2.root,
        &["compose", "--migrate", "L.tight_width_1stage", "--no-cache"],
    );
    assert_eq!(
        out_tight.exit_code, 1,
        "two width-1 steps in 1 stage with max_concurrent_changes=1 must be refuted (1), got {}: {}",
        out_tight.exit_code, out_tight.stdout
    );

    let out_split = run_cli_in(
        &ws_f2.root,
        &["compose", "--migrate", "L.split_2stages", "--no-cache"],
    );
    assert_eq!(
        out_split.exit_code, 0,
        "two width-1 steps across 2 stages with max_concurrent_changes=1 must be established (0), got {}: {}",
        out_split.exit_code, out_split.stdout
    );

    let out_par = run_cli_in(
        &ws_f2.root,
        &["compose", "--migrate", "L.parallel_1stage", "--no-cache"],
    );
    assert_eq!(
        out_par.exit_code, 0,
        "two width-1 steps in parallel 1 stage with max_concurrent_changes=2 must be established (0), got {}: {}",
        out_par.exit_code, out_par.stdout
    );

    // --- F-3: start_phase == end_phase + プロトコル + 矛盾 after で空経路すり抜けしない ---
    let ws_f3 = TempWs::new("i7012_r2_f3")?;
    setup_app_ws(
        &ws_f3,
        r#"law L using App {
  migration cyc(a: Account) {
    max_steps 2;
    phase p0 resource 1 when a.busy == 1;
    phase p1 resource 1 when a.busy == 1;
    step s1 from p0 to p1 changes [a.busy] cost 1 width 1 after s2;
    step s2 from p1 to p0 changes [a.busy] cost 1 width 1;
  }
}
"#,
        1,
        false,
    )?;
    let out_f3 = run_cli_in(
        &ws_f3.root,
        &[
            "compose",
            "--migrate",
            "L.cyc",
            "--from-phase",
            "p0",
            "--to-phase",
            "p0",
            "--max-steps",
            "2",
            "--no-cache",
        ],
    );
    assert_eq!(
        out_f3.exit_code, 2,
        "start_phase==end_phase with contradictory after + protocol must fail closed (2), got {}: {}",
        out_f3.exit_code, out_f3.stdout
    );

    // --- Round-3 F-1: 非保存反証 + 欠測依存の確実反証混在 -> partial で確実反証を拾い Refuted (1) ---
    let ws_r3_f1 = TempWs::new("i7012_r3_f1")?;
    let law_r3_f1 = r#"
law L using App {
  invariant required inv_unsat(a: Account) { a.opt and not a.opt }
  invariant required open_fail(a: Account) { not (forall x: Account . x.busy >= 0) }
}
"#;
    ws_r3_f1.setup_ws(sch_opt, law_r3_f1, map_f1a)?;
    let out_r3_f1 = run_cli_in(
        &ws_r3_f1.root,
        &["verify", "--snapshot", "s1", "--no-cache"],
    );
    assert_eq!(
        out_r3_f1.exit_code, 1,
        "partial-preserved refutation must not be bypassed by unpreserved basic-eval refutation, got {}: {}",
        out_r3_f1.exit_code, out_r3_f1.stdout
    );

    // --- Round-3 F-2 / F-3 / F-4: 2フェーズ+無向ステップ、3ステップ幅制約、除外after依存 ---
    let ws_r3_mig = TempWs::new("i7012_r3_mig")?;
    let sch_xyz = r#"
schema App version 1 {
  entity Account "a" {
    x: Z "x";
    y: Z "y";
    z: Z "z";
  }
}
"#;
    let law_r3_mig = r#"
law L using App {
  migration phases_undirected(a: Account) {
    max_steps 2;
    max_concurrent_changes 2;
    phase p0 resource 1;
    phase p1 resource 1;
    bridge b01 between p0 and p1;
    step s1 changes [a.x] cost 1 width 1;
    step s2 changes [a.y] cost 1 width 1;
  }
  migration triple_width_2stages(a: Account) {
    max_steps 2;
    max_concurrent_changes 2;
    step s1 changes [a.x] cost 1 width 1;
    step s2 changes [a.y] cost 1 width 1;
    step s3 changes [a.z] cost 1 width 1;
  }
  migration triple_width_1stage(a: Account) {
    max_steps 1;
    max_concurrent_changes 2;
    step s1 changes [a.x] cost 1 width 1;
    step s2 changes [a.y] cost 1 width 1;
    step s3 changes [a.z] cost 1 width 1;
  }
  migration excluded_after_dep(a: Account) {
    max_steps 2;
    max_concurrent_changes 1;
    step s1 changes [a.x] cost 1 width 2;
    step s2 changes [a.y] cost 1 width 1 after s1;
  }
}
"#;
    let map_xyz = r#"
archmap M using App {
  origin sa observed via static_analysis @ "src/main.rs:1";
  snapshot s1 by sa {
    subject acc: Account { x = 0; y = 0; z = 0; }
  }
}
"#;
    ws_r3_mig.setup_ws(sch_xyz, law_r3_mig, map_xyz)?;

    let out_pu = run_cli_in(
        &ws_r3_mig.root,
        &["compose", "--migrate", "L.phases_undirected", "--no-cache"],
    );
    assert_eq!(
        out_pu.exit_code, 0,
        "2 phases + undirected steps must be established (0), got {}: {}",
        out_pu.exit_code, out_pu.stdout
    );

    let out_tw2 = run_cli_in(
        &ws_r3_mig.root,
        &[
            "compose",
            "--migrate",
            "L.triple_width_2stages",
            "--no-cache",
        ],
    );
    assert_eq!(
        out_tw2.exit_code, 0,
        "3 width-1 steps with max_concurrent_changes=2 and max_steps=2 must be established (0), got {}: {}",
        out_tw2.exit_code, out_tw2.stdout
    );

    let out_tw1 = run_cli_in(
        &ws_r3_mig.root,
        &[
            "compose",
            "--migrate",
            "L.triple_width_1stage",
            "--no-cache",
        ],
    );
    assert_eq!(
        out_tw1.exit_code, 1,
        "3 width-1 steps with max_concurrent_changes=2 and max_steps=1 must be refuted (1), got {}: {}",
        out_tw1.exit_code, out_tw1.stdout
    );

    let out_ead = run_cli_in(
        &ws_r3_mig.root,
        &["compose", "--migrate", "L.excluded_after_dep", "--no-cache"],
    );
    assert_eq!(
        out_ead.exit_code, 1,
        "step depending via after on width-excluded step must be refuted (1), got {}: {}",
        out_ead.exit_code, out_ead.stdout
    );

    // --- Round-4 F-1: 無向ステップ群の一部のみ幅超過 / 除外after依存+独立ステップ -> Refuted (1) ---
    let ws_r4_f1 = TempWs::new("i7012_r4_f1")?;
    let law_r4_f1 = r#"
law L using App {
  migration partial_wide(a: Account) {
    max_steps 2;
    max_concurrent_changes 1;
    step s1 changes [a.x] cost 1 width 2;
    step s2 changes [a.y] cost 1 width 1;
  }
  migration excluded_after_plus_indep(a: Account) {
    max_steps 2;
    max_concurrent_changes 1;
    step s1 changes [a.x] cost 1 width 2;
    step s2 changes [a.y] cost 1 width 1 after s1;
    step s3 changes [a.z] cost 1 width 1;
  }
}
"#;
    ws_r4_f1.setup_ws(sch_xyz, law_r4_f1, map_xyz)?;
    for mig in ["L.partial_wide", "L.excluded_after_plus_indep"] {
        let out = run_cli_in(&ws_r4_f1.root, &["compose", "--migrate", mig, "--no-cache"]);
        assert_eq!(
            out.exit_code, 1,
            "{mig} must be refuted (1) rather than dropping inadmissible undirected step, got {}: {}",
            out.exit_code, out.stdout
        );
        let resp = parse_envelope(&out)?;
        assert_eq!(str_field(&resp, "verdict")?, "refuted");
        assert!(arr_field(&resp, "candidates")?.is_empty());
    }

    // --- Round-4 F-2: 非保存反証 + 欠測 + コレクション forall 混在でも evidence.json の open_domain が上書きされない ---
    let ws_r4_f2 = TempWs::new("i7012_r4_f2")?;
    let law_r4_f2 = r#"
law L using App {
  invariant required open_fail(a: Account) { not (forall x: Account . x.busy >= 0) }
  invariant required missing_with_col(a: Account) { a.opt and (forall y in [a] . y.busy > 0) }
}
"#;
    ws_r4_f2.setup_ws(sch_opt, law_r4_f2, map_f1a)?;
    let out_r4_f2 = run_cli_in(
        &ws_r4_f2.root,
        &["verify", "--snapshot", "s1", "--no-cache"],
    );
    assert_eq!(
        out_r4_f2.exit_code, 2,
        "mixed unpreserved refutation + missing contingent must return undetermined (2), got {}: {}",
        out_r4_f2.exit_code, out_r4_f2.stdout
    );
    let resp_r4_f2 = parse_envelope(&out_r4_f2)?;
    let ev_rel = str_field(&resp_r4_f2, "evidence_ref")?;
    let ev_text = std::fs::read_to_string(ws_r4_f2.root.join(ev_rel))?;
    let ev_doc = parse_wire_json(ev_text.as_bytes())?;
    let ev_compact = ev_doc.to_canonical_json_line();
    assert!(
        ev_compact.contains("\"all_covered\":false") && ev_compact.contains("App.Account"),
        "evidence certificates.open_domain must preserve uncovered App.Account without overwrite: {ev_compact}"
    );

    // --- Round-5 F-1: 量化子自身の束縛変数名がスナップショット subject と同名でも自己参照フィルタを誤解決しない ---
    let ws_r5_f1 = TempWs::new("i7012_r5_f1")?;
    let sch_self = r#"
schema App version 1 {
  entity Account "a" {
    parent: Ref<Account> "p";
    busy: Z "b";
  }
}
"#;
    let law_self = r#"
law L using App {
  invariant required self_ok(dummy: Account) {
    forall acc: Ref<Account> . (acc.parent == acc) implies (acc.busy >= 0)
  }
}
"#;
    let map_self = r#"
archmap M using App {
  origin sa observed via static_analysis @ "src/main.rs:1";
  snapshot s1 by sa {
    subject acc: Account { parent = @s1/acc; busy = 1; }
    complete Account where parent == acc by sa;
  }
}
"#;
    ws_r5_f1.setup_ws(sch_self, law_self, map_self)?;
    let out_r5_f1 = run_cli_in(
        &ws_r5_f1.root,
        &["verify", "--snapshot", "s1", "--no-cache"],
    );
    assert_eq!(
        out_r5_f1.exit_code, 2,
        "self-referential fiber filter `acc.parent == acc` must NOT resolve `acc` to snapshot subject; expected undetermined (2), got {}: {}",
        out_r5_f1.exit_code, out_r5_f1.stdout
    );
    Ok(())
}

#[test]
fn issue7071_wave2_all_regressions() -> TRes {
    // --- S-1 + P-2: LowerIdent subject ref normalization & Entity/Ref/Owned transparency ---
    let ws_s1 = TempWs::new("i7071_s1_p2")?;
    let schema_s1 = r#"
schema S version 1 {
  entity Account "account" {
    primary: Ref<Entry> "primary entry";
    entries: Set<Ref<Entry>> "entry set";
    rates: Map<Ref<Entry>, Z> "entry rates";
  }
  entity Entry owned by acc: Account "owned entry" {
    delta: Z "delta";
  }
  arrow Transfer owned by acc: Account "transfer" {
    from: Entry;
    to: Entry;
  }
}
"#;
    let law_s1 = r#"
law L using S {
  view get_delta(e: Entry): Z = e.delta;

  invariant required ref_and_owned_ok(a: Account, e: Entry, t: Transfer) {
    a.primary.delta == 10
    and t.from.delta + t.to.delta == 30
    and (forall oe in owned<Entry>(a). oe in a.entries and a.rates[oe] >= 1 and get_delta(oe) >= 10)
    and (exists r: Ref<Entry>. r == a.primary)
    and (a.primary == e or a.primary != e)
    and e in a.entries
    and a.rates[e] >= 1
    and get_delta(a.primary) == 10
  }

  invariant optional neg_ref_check(a: Account) {
    forall r: Ref<Entry>. r != a.primary
  }
}
"#;
    let map_s1 = r#"
archmap M using S {
  origin sa observed via static_analysis @ "src/main.rs:1";
  snapshot v1 by sa {
    subject acc1: Account {
      primary = e1;
      entries = {e1, e2};
      rates = map {e1 => 1, e2 => 2};
    }
    subject e1: Entry owned by acc1 {
      delta = 10;
    }
    subject e2: Entry owned by acc1 {
      delta = 20;
    }
    subject t1: Transfer owned by acc1 {
      from = e1;
      to = e2;
    }
    complete Entry by sa;
  }
  snapshot v2 extends v1 by sa {
    update e2 {
      delta = 20;
    }
  }
}
"#;
    ws_s1.setup_ws(schema_s1, law_s1, map_s1)?;
    for snap in ["v1", "v2"] {
        let out = run_cli_in(&ws_s1.root, &["verify", "--snapshot", snap, "--no-cache"]);
        assert_eq!(
            out.exit_code, 0,
            "S-1/P-2 verify on {snap} must be established (0): {}",
            out.stdout
        );
        let neg = run_cli_in(
            &ws_s1.root,
            &[
                "verify",
                "--snapshot",
                snap,
                "--target",
                "L.neg_ref_check",
                "--no-cache",
            ],
        );
        assert_eq!(
            neg.exit_code, 1,
            "S-1 neg_ref_check on {snap} must be refuted (1): {}",
            neg.stdout
        );
    }
    // `record --set primary=e2` with bare LowerIdent works and updates v2
    let rec = run_cli_in(
        &ws_s1.root,
        &[
            "record",
            "--map",
            "maps/m.archmap",
            "--snapshot",
            "v2",
            "--origin",
            "sa",
            "--set",
            "acc1.primary=e2",
        ],
    );
    assert_eq!(
        rec.exit_code, 0,
        "record --set primary=e2 failed: {}",
        rec.stdout
    );

    // Failure case S-1: nonexistent subject ID LowerIdent -> exit 65
    let ws_bad_id = TempWs::new("i7071_bad_id")?;
    let map_bad_id = map_s1.replace("primary = e1;", "primary = nonexistent_e;");
    ws_bad_id.setup_ws(schema_s1, law_s1, &map_bad_id)?;
    let out_bad_id = run_cli_in(&ws_bad_id.root, &["status", "--no-root"]);
    assert_eq!(
        out_bad_id.exit_code, 65,
        "unknown subject must exit 65: {}",
        out_bad_id.stdout
    );

    // Failure case P-2: Ref<Account> == Ref<Entry> -> exit 65
    let ws_bad_cmp = TempWs::new("i7071_bad_cmp")?;
    let law_bad_cmp = r#"
law L using S {
  invariant required bad_cmp(a: Account, e: Entry) {
    a == e
  }
}
"#;
    ws_bad_cmp.setup_ws(schema_s1, law_bad_cmp, map_s1)?;
    let out_bad_cmp = run_cli_in(&ws_bad_cmp.root, &["status", "--no-root"]);
    assert_eq!(
        out_bad_cmp.exit_code, 65,
        "Account == Entry must exit 65: {}",
        out_bad_cmp.stdout
    );

    let ws_bad_narrow = TempWs::new("i7071_bad_narrow")?;
    let law_bad_narrow = r#"
law L using S {
  view need_owned(a: Account, oe: Owned<Entry, a>): Z = oe.delta;
  invariant required bad_narrow(a: Account) {
    need_owned(a, a.primary) >= 0
  }
}
"#;
    ws_bad_narrow.setup_ws(schema_s1, law_bad_narrow, map_s1)?;
    let out_bad_narrow = run_cli_in(&ws_bad_narrow.root, &["status", "--no-root"]);
    assert_eq!(
        out_bad_narrow.exit_code, 65,
        "Ref<Entry> must NOT narrow to Owned<Entry, a>: {}",
        out_bad_narrow.stdout
    );

    // --- S-2: Fn<(...) -> ...> literal retention & pure evaluation ---
    let ws_fn = TempWs::new("i7071_s2_fn")?;
    let schema_fn = r#"
schema S version 1 {
  entity Policy "policy" {
    calc: Fn<(Z) -> Z> "pure calculator";
  }
}
"#;
    let law_fn = r#"
law L using S {
  invariant required ok_calc(p: Policy) {
    p.calc(10) == 15
  }
  invariant optional bad_calc(p: Policy) {
    p.calc(10) == 99
  }
}
"#;
    let map_fn = r#"
archmap M using S {
  origin sa specification via human_adopted note "spec";
  snapshot v1 by sa {
    subject p1: Policy {
      calc = fn (x: Z) => x + 5;
    }
  }
}
"#;
    ws_fn.setup_ws(schema_fn, law_fn, map_fn)?;
    let out_fn_ok = run_cli_in(&ws_fn.root, &["verify", "--no-root", "--no-cache"]);
    assert_eq!(
        out_fn_ok.exit_code, 0,
        "FnCall established expected: {}",
        out_fn_ok.stdout
    );
    let out_fn_bad = run_cli_in(
        &ws_fn.root,
        &[
            "verify",
            "--target",
            "L.bad_calc",
            "--no-root",
            "--no-cache",
        ],
    );
    assert_eq!(
        out_fn_bad.exit_code, 1,
        "FnCall refuted expected: {}",
        out_fn_bad.stdout
    );

    // --- P-1: MAX_VIEW_DEPTH -> exit 2 (resource_limit_exceeded) & eval_if propagation ---
    let ws_p1 = TempWs::new("i7071_p1_depth")?;
    let schema_p1 = r#"
schema S version 1 {
  data NatList "nat list" {
    Nil "empty";
    Cons(Z, NatList) "cons";
  }
  entity Holder "holder" {
    xs: NatList "list";
    flag: Bool "optional flag";
  }
}
"#;
    let law_p1 = r#"
law L using S {
  view len(l: NatList): Z = match l {
    NatList.Nil => 0;
    NatList.Cons(h, t) => 1 + len(t);
  };
  invariant required deep_len(h: Holder) {
    len(h.xs) == 80
  }
  invariant optional if_unknown_propagates(h: Holder) {
    if h.flag then len(h.xs) == 80 else true
  }
}
"#;
    let mut list_lit = "NatList.Nil".to_owned();
    for i in 0..80 {
        list_lit = format!("NatList.Cons({i}, {list_lit})");
    }
    let map_p1 = format!(
        "archmap M using S {{\n  origin sa specification via human_adopted note \"spec\";\n  snapshot v1 by sa {{\n    subject h1: Holder {{\n      xs = {list_lit};\n      flag = missing;\n    }}\n  }}\n}}\n"
    );
    ws_p1.setup_ws(schema_p1, law_p1, &map_p1)?;
    let out_p1 = run_cli_in(&ws_p1.root, &["verify", "--no-root", "--no-cache"]);
    assert_eq!(
        out_p1.exit_code, 2,
        "MAX_VIEW_DEPTH must exit 2 (undetermined), not 65: {}",
        out_p1.stdout
    );
    assert!(
        out_p1.stdout.contains("resource_limit_exceeded"),
        "expected resource_limit_exceeded: {}",
        out_p1.stdout
    );
    assert!(
        !out_p1.stdout.contains("--limit max_view_depth"),
        "fixed max_view_depth must not suggest unknown --limit flag: {}",
        out_p1.stdout
    );
    let out_p1_if = run_cli_in(
        &ws_p1.root,
        &[
            "verify",
            "--target",
            "L.if_unknown_propagates",
            "--no-root",
            "--no-cache",
        ],
    );
    assert_eq!(
        out_p1_if.exit_code, 2,
        "if <unknown> then <limit_err> must exit 2: {}",
        out_p1_if.stdout
    );
    assert!(
        out_p1_if.stdout.contains("resource_limit_exceeded"),
        "eval_if must propagate resource_limit_exceeded instead of swallowing to Unknown: {}",
        out_p1_if.stdout
    );

    // Failure case P-1: non-structural recursive view -> exit 65
    let ws_bad_rec = TempWs::new("i7071_bad_rec")?;
    let law_bad_rec = r#"
law L using S {
  view loop_inf(n: Z): Z = loop_inf(n);
  invariant required bad(h: Holder) { loop_inf(1) == 0 }
}
"#;
    ws_bad_rec.setup_ws(schema_p1, law_bad_rec, &map_p1)?;
    let out_bad_rec = run_cli_in(&ws_bad_rec.root, &["status", "--no-root"]);
    assert_eq!(
        out_bad_rec.exit_code, 65,
        "non-structural recursion must exit 65: {}",
        out_bad_rec.stdout
    );

    // --- M-1: solve --rational-relax with unrelated immutable Z inequality invariant ---
    let ws_m1 = TempWs::new("i7071_m1_relax")?;
    let schema_m1 = r#"
schema S version 1 {
  entity State "state" {
    budget: Z "immutable budget";
    x: Z "mutable x";
  }
}
"#;
    let law_m1 = r#"
law L using S {
  invariant required nonneg_budget(s: State) {
    s.budget >= 0
  }
  invariant required even_target(s: State) {
    s.x == 1
  }
  change step2(s: State, k: Z) {
    allow s.x = s.x + 2 * k;
  }
}
"#;
    let map_m1 = r#"
archmap M using S {
  origin sa specification via human_adopted note "spec";
  snapshot v1 by sa {
    subject s1: State {
      budget = 100;
      x = 0;
    }
  }
}
"#;
    ws_m1.setup_ws(schema_m1, law_m1, map_m1)?;
    let out_m1 = run_cli_in(
        &ws_m1.root,
        &[
            "solve",
            "--change",
            "L.step2",
            "--snapshot",
            "v1",
            "--rational-relax",
            "--no-root",
            "--no-cache",
        ],
    );
    assert_eq!(
        out_m1.exit_code, 1,
        "solve --rational-relax with unrelated immutable Z inequality must decide refuted (1), not integer_inequality_out_of_scope (2): {}",
        out_m1.stdout
    );
    assert!(
        out_m1.stdout.contains("rational_relaxation"),
        "expected rational_relaxation comparison in output: {}",
        out_m1.stdout
    );
    Ok(())
}

/// Issue #7081 (ArchSig v0.6.0 QA Wave 3):
/// - S-1: 400 invariants without `expose` completes fast & low-memory; overlapping explicit `expose`
///   enforces `resource_limit_exceeded` (exit 2) and `--timeout` (exit 124).
/// - P-1: structural recursion of `types_ref_compatible` / `is_ref_assignable` for Option / Tuple /
///   List / Set / Map composite keys, while rejecting mismatched explicit owners, distinct entities,
///   and narrowing into `Owned`.
/// - M-1: fixed `Z` inequalities under local `let` and finite constant-set `forall` evaluate in `solve`
///   (and `--rational-relax`), while mutable `Z` inequalities remain `integer_inequality_out_of_scope` (exit 2).
#[test]
fn issue_7081_qa_wave3_regressions() -> Result<(), Box<dyn std::error::Error>> {
    // --- S-1 (400 invariants without expose + overlapping explicit exposes + --timeout) ---
    let ws_s1_400 = TempWs::new("i7081_s1_400")?;
    let schema_s1 = "schema S version 1 {\n  entity A \"a\" { x: Z \"x\"; }\n}\n";
    let mut law_s1_400 = String::from("law L using S {\n");
    for i in 0..400 {
        law_s1_400.push_str(&format!(
            "  invariant required p_{i:03}(a: A) {{ a.x >= 0 }}\n"
        ));
    }
    law_s1_400.push_str("}\n");
    let map_s1 = "archmap M using S {\n  origin sa specification via human_adopted note \"spec\";\n  snapshot v1 by sa {\n    subject a1: A { x = -1; }\n  }\n}\n";
    ws_s1_400.setup_ws(schema_s1, &law_s1_400, map_s1)?;

    let out_status = run_cli_in(&ws_s1_400.root, &["status", "--no-root"]);
    assert_eq!(
        out_status.exit_code, 0,
        "400 invariants without expose must succeed in status: {}",
        out_status.stdout
    );
    let out_verify = run_cli_in(
        &ws_s1_400.root,
        &[
            "verify",
            "--all-violations",
            "--full-evidence",
            "--no-cache",
            "--no-root",
        ],
    );
    assert_eq!(
        out_verify.exit_code, 1,
        "400 failing invariants must return refuted (1): {}",
        out_verify.stdout
    );

    let ws_s1_exp = TempWs::new("i7081_s1_many_exposes")?;
    let mut law_s1_exp = String::from("law L using S {\n");
    for i in 0..65 {
        law_s1_exp.push_str(&format!("  expose e_{i:02}(a: A) {{ reads a.x; }}\n"));
    }
    law_s1_exp.push_str("  invariant required ok(a: A) { a.x >= 0 }\n}\n");
    ws_s1_exp.setup_ws(schema_s1, &law_s1_exp, map_s1)?;
    let out_limit = run_cli_in(&ws_s1_exp.root, &["status", "--no-root"]);
    assert_eq!(
        out_limit.exit_code, 2,
        "65 overlapping exposes must exit 2 (undetermined / resource_limit_exceeded): {}",
        out_limit.stdout
    );
    assert!(
        out_limit.stdout.contains("resource_limit_exceeded")
            && out_limit.stdout.contains("max_cech_simplices"),
        "expected resource_limit_exceeded for max_cech_simplices: {}",
        out_limit.stdout
    );
    assert!(
        !out_limit.stdout.contains("--limit max_cech_simplices"),
        "fixed max_cech_simplices guard must not suggest unknown --limit flag: {}",
        out_limit.stdout
    );
    // Compute command (`verify`) on 65 overlapping exposes must also exit 2 and pass ResponseEnvelope::validate(true)
    let out_limit_verify = run_cli_in(&ws_s1_exp.root, &["verify", "--no-root", "--no-cache"]);
    assert_eq!(
        out_limit_verify.exit_code, 2,
        "verify on 65 overlapping exposes must exit 2: {}",
        out_limit_verify.stdout
    );
    let parsed_verify_env = archsig_ir::ResponseEnvelope::from_wire_json(
        &archsig_ir::parse_wire_json(out_limit_verify.stdout.as_bytes())?,
    )?;
    parsed_verify_env.validate(true)?;
    let out_timeout = run_cli_in(
        &ws_s1_exp.root,
        &["status", "--timeout", "1ms", "--no-root"],
    );
    assert!(
        matches!(out_timeout.exit_code, 124 | 2),
        "status --timeout 1ms on 65 overlapping exposes must exit 124 (timeout) or 2 (resource_limit_exceeded), not OOM: {}",
        out_timeout.stdout
    );
    // Deterministic in-process Control check for Timeout (124), SIGINT (130), SIGTERM (143)
    for (sig, expected_exit) in [
        (archsig_common::control::Signal::Timeout, 124u8),
        (archsig_common::control::Signal::Int, 130u8),
        (archsig_common::control::Signal::Term, 143u8),
    ] {
        let mut seen = 0usize;
        let ctrl = archsig_common::control::Control::new(move |cp| {
            if cp == archsig_common::control::Checkpoint::FiniteIteration {
                seen += 1;
                if seen >= 2 {
                    return Some(sig);
                }
            }
            None
        });
        let args: Vec<String> = ["status", "--no-root"]
            .into_iter()
            .map(str::to_owned)
            .collect();
        let out = archsig_cli::run_cli_with_control(&args, &ws_s1_exp.root, ctrl);
        assert_eq!(
            out.exit_code, expected_exit,
            "Cech cover construction must honor {sig:?} checkpoint with exit {expected_exit}: {}",
            out.stdout
        );
    }

    // --- P-1 (composite types_ref_compatible / is_ref_assignable) ---
    let ws_p1 = TempWs::new("i7081_p1_composite_ref")?;
    let schema_p1 = r#"
schema Ledger version 1 {
  entity Account "acc" {
    balance: Q "bal";
  }
  entity Entry owned by acc: Account "entry" {
    delta: Q "delta";
    prev: Option<Owned<Entry, acc>> "prev entry";
  }
  entity Graph "graph" {
    pair_ref: (Ref<Entry>, Q) "pair ref";
    edge_set: Set<(Ref<Entry>, Ref<Entry>)> "edge set";
    pair_rates: Map<(Ref<Entry>, Ref<Entry>), Q> "pair rates";
    node_list: List<Ref<Entry>> "node list";
  }
}
"#;
    let law_p1 = r#"
law L using Ledger {
  invariant required no_self_prev(e: Entry) {
    e.prev != some(e)
  }
  invariant required pair_match(g: Graph, e1: Entry, e2: Entry)
    when e1 != e2
  {
    ((e1, e2) in g.edge_set) implies ((g.pair_rates[(e1, e2)] == 10) and (g.pair_ref == (e1, 5)) and (g.node_list == [e1]))
  }
  invariant required bal_target(a: Account) {
    a.balance == 10
  }
  change adj_bal(a: Account, d: Q) {
    allow a.balance = a.balance + d;
  }
}
"#;
    let map_p1 = r#"
archmap M using Ledger {
  origin sa specification via human_adopted note "spec";
  snapshot v1 by sa {
    subject acc1: Account { balance = 0; }
    subject e1: Entry owned by acc1 { delta = 1; prev = none; }
    subject e2: Entry owned by acc1 { delta = 2; prev = some(e1); }
    subject g1: Graph {
      pair_ref = (e1, 5);
      edge_set = {(e1, e2)};
      pair_rates = map {(e1, e2) => 10};
      node_list = [e1];
    }
  }
}
"#;
    ws_p1.setup_ws(schema_p1, law_p1, map_p1)?;
    let out_p1_verify = run_cli_in(
        &ws_p1.root,
        &[
            "verify",
            "--target",
            "L.no_self_prev",
            "--target",
            "L.pair_match",
            "--no-root",
            "--no-cache",
        ],
    );
    assert_eq!(
        out_p1_verify.exit_code, 0,
        "composite Option/Tuple/List/Set/Map ref compatibility must verify cleanly: {}",
        out_p1_verify.stdout
    );
    let out_p1_solve = run_cli_in(
        &ws_p1.root,
        &[
            "solve",
            "--change",
            "L.adj_bal",
            "--snapshot",
            "v1",
            "--no-root",
            "--no-cache",
        ],
    );
    assert_eq!(
        out_p1_solve.exit_code, 0,
        "solve with composite ref invariants must succeed: {}",
        out_p1_solve.stdout
    );

    // Failure cases P-1:
    // (a) distinct explicit owners Option<Owned<Entry, a1>> == Option<Owned<Entry, a2>> -> exit 65
    let ws_p1_bad_owner = TempWs::new("i7081_p1_bad_owner")?;
    let schema_p1_bad = r#"
schema S version 1 {
  entity A "a" { x: Z "x"; }
  entity B "b" { y: Z "y"; }
  entity E owned by a: A "e" {
    v: Z "v";
    prev: Option<Owned<E, a>> "prev";
  }
  entity Holder "h" {
    opt_ref: Option<Ref<E>> "opt ref";
    pair_a: (Ref<A>, Z) "pair a";
    pair_b: (Ref<B>, Z) "pair b";
  }
}
"#;
    let map_p1_bad = r#"
archmap M using S {
  origin sa specification via human_adopted note "spec";
  snapshot v1 by sa {
    subject a1: A { x = 1; }
    subject a2: A { x = 2; }
    subject b1: B { y = 1; }
    subject e1: E owned by a1 { v = 1; prev = none; }
    subject e2: E owned by a2 { v = 2; prev = none; }
    subject h1: Holder { opt_ref = some(e1); pair_a = (a1, 1); pair_b = (b1, 1); }
  }
}
"#;
    let law_p1_bad_owner = r#"
law L using S {
  view cmp(a1: A, a2: A, x1: Option<Owned<E, a1>>, x2: Option<Owned<E, a2>>): Bool = x1 == x2;
  invariant required bad(e1: E) { e1.v >= 0 }
}
"#;
    ws_p1_bad_owner.setup_ws(schema_p1_bad, law_p1_bad_owner, map_p1_bad)?;
    assert_eq!(
        run_cli_in(&ws_p1_bad_owner.root, &["status", "--no-root"]).exit_code,
        65,
        "Option<Owned<E, a1>> == Option<Owned<E, a2>> must be rejected (exit 65)"
    );

    // (b) distinct entities (Ref<A>, Z) == (Ref<B>, Z) -> exit 65
    let ws_p1_bad_ent = TempWs::new("i7081_p1_bad_ent")?;
    let law_p1_bad_ent = r#"
law L using S {
  invariant required bad(h: Holder) { h.pair_a == h.pair_b }
}
"#;
    ws_p1_bad_ent.setup_ws(schema_p1_bad, law_p1_bad_ent, map_p1_bad)?;
    assert_eq!(
        run_cli_in(&ws_p1_bad_ent.root, &["status", "--no-root"]).exit_code,
        65,
        "(Ref<A>, Z) == (Ref<B>, Z) must be rejected (exit 65)"
    );

    // (c) narrowing Option<Ref<E>> -> Option<Owned<E, a>> -> exit 65
    let ws_p1_bad_narrow = TempWs::new("i7081_p1_bad_narrow")?;
    let law_p1_bad_narrow = r#"
law L using S {
  view need_opt_owned(a: A, oe: Option<Owned<E, a>>): Bool = oe == none;
  invariant required bad(a: A, h: Holder) { need_opt_owned(a, h.opt_ref) }
}
"#;
    ws_p1_bad_narrow.setup_ws(schema_p1_bad, law_p1_bad_narrow, map_p1_bad)?;
    assert_eq!(
        run_cli_in(&ws_p1_bad_narrow.root, &["status", "--no-root"]).exit_code,
        65,
        "Option<Ref<E>> must NOT narrow to Option<Owned<E, a>> (exit 65)"
    );

    // --- M-1 (fixed Z inequalities under let and constant-set forall in solve) ---
    let ws_m1_ok = TempWs::new("i7081_m1_local_fixed")?;
    let schema_m1 = r#"
schema S version 1 {
  entity State "state" {
    fixed_cap: Z "fixed cap";
    x: Z "mutable x";
  }
}
"#;
    let law_m1_ok = r#"
law L using S {
  invariant required let_fixed_ok(s: State) {
    let c = s.fixed_cap in c >= 0
  }
  invariant required forall_const_ok(s: State) {
    forall k in {1, 2, 3}. k >= 1
  }
  invariant required target_eq(s: State) {
    s.x == 10
  }
  change step_x(s: State, d: Z) {
    fix s.fixed_cap;
    allow s.x = s.x + d;
  }
}
"#;
    let map_m1 = r#"
archmap M using S {
  origin sa specification via human_adopted note "spec";
  snapshot v1 by sa {
    subject s1: State { fixed_cap = 50; x = 4; }
  }
}
"#;
    ws_m1_ok.setup_ws(schema_m1, law_m1_ok, map_m1)?;
    let out_m1_solve = run_cli_in(
        &ws_m1_ok.root,
        &[
            "solve",
            "--change",
            "L.step_x",
            "--snapshot",
            "v1",
            "--no-root",
            "--no-cache",
        ],
    );
    assert_eq!(
        out_m1_solve.exit_code, 0,
        "solve with let/forall fixed Z inequalities must succeed (exit 0): {}",
        out_m1_solve.stdout
    );
    let out_m1_relax = run_cli_in(
        &ws_m1_ok.root,
        &[
            "solve",
            "--change",
            "L.step_x",
            "--snapshot",
            "v1",
            "--rational-relax",
            "--no-root",
            "--no-cache",
        ],
    );
    assert_eq!(
        out_m1_relax.exit_code, 0,
        "solve --rational-relax with let/forall fixed Z inequalities must succeed (exit 0): {}",
        out_m1_relax.stdout
    );

    // Refuted case M-1: false fixed Z inequality under let -> exit 1 (refuted)
    let ws_m1_refuted = TempWs::new("i7081_m1_refuted")?;
    let law_m1_refuted = r#"
law L using S {
  invariant required let_fixed_false(s: State) {
    let c = s.fixed_cap in c >= 1000
  }
  invariant required target_eq(s: State) {
    s.x == 10
  }
  change step_x(s: State, d: Z) {
    fix s.fixed_cap;
    allow s.x = s.x + d;
  }
}
"#;
    ws_m1_refuted.setup_ws(schema_m1, law_m1_refuted, map_m1)?;
    let out_m1_refuted = run_cli_in(
        &ws_m1_refuted.root,
        &[
            "solve",
            "--change",
            "L.step_x",
            "--snapshot",
            "v1",
            "--no-root",
            "--no-cache",
        ],
    );
    assert_eq!(
        out_m1_refuted.exit_code, 1,
        "false fixed Z inequality under let must refute (exit 1): {}",
        out_m1_refuted.stdout
    );

    // Failure case M-1: mutable Z variable bound via let in inequality -> exit 2 (integer_inequality_out_of_scope)
    let ws_m1_mut = TempWs::new("i7081_m1_mut_let")?;
    let law_m1_mut = r#"
law L using S {
  invariant required let_mutable_ineq(s: State) {
    let m = s.x in m >= 0
  }
  change step_x(s: State, d: Z) {
    fix s.fixed_cap;
    allow s.x = s.x + d;
  }
}
"#;
    ws_m1_mut.setup_ws(schema_m1, law_m1_mut, map_m1)?;
    let out_m1_mut = run_cli_in(
        &ws_m1_mut.root,
        &[
            "solve",
            "--change",
            "L.step_x",
            "--snapshot",
            "v1",
            "--no-root",
            "--no-cache",
        ],
    );
    assert_eq!(
        out_m1_mut.exit_code, 2,
        "mutable Z inequality under let must return exit 2 (integer_inequality_out_of_scope): {}",
        out_m1_mut.stdout
    );
    assert!(
        out_m1_mut
            .stdout
            .contains("integer_inequality_out_of_scope"),
        "expected integer_inequality_out_of_scope: {}",
        out_m1_mut.stdout
    );

    // Review Finding 2 regressions: view param shadowing scalar name & entity param rebinding
    let ws_m1_view = TempWs::new("i7081_m1_view_scope")?;
    let law_m1_view_shadow = r#"
law L using S {
  view check_pos(s: Z): Bool = s >= 0;
  invariant required v_shadow(s: State) {
    check_pos(s.fixed_cap)
  }
  invariant required target_eq(s: State) {
    s.x == 10
  }
  change step_x(s: State, d: Z) {
    fix s.fixed_cap;
    allow s.x = s.x + d;
  }
}
"#;
    ws_m1_view.setup_ws(schema_m1, law_m1_view_shadow, map_m1)?;
    let out_m1_view_shadow = run_cli_in(
        &ws_m1_view.root,
        &[
            "solve",
            "--change",
            "L.step_x",
            "--snapshot",
            "v1",
            "--no-root",
            "--no-cache",
        ],
    );
    assert_eq!(
        out_m1_view_shadow.exit_code, 0,
        "view scalar param shadowing outer entity param must evaluate cleanly: {}",
        out_m1_view_shadow.stdout
    );

    let ws_m1_view_rebind = TempWs::new("i7081_m1_view_rebind")?;
    let law_m1_view_rebind = r#"
law L using S {
  view check_cap(s: State): Bool = s.fixed_cap >= 0;
  invariant required v_rebind(s: State, s2: State) {
    check_cap(s2)
  }
  invariant required target_eq(s: State) {
    s.x == 10
  }
  change step_x(s: State, d: Z) {
    fix s.fixed_cap;
    allow s.x = s.x + d;
  }
}
"#;
    let map_m1_two = r#"
archmap M using S {
  origin sa specification via human_adopted note "spec";
  snapshot v1 by sa {
    subject s1: State { fixed_cap = 50; x = 4; }
    subject s2: State { fixed_cap = -5; x = 4; }
  }
}
"#;
    ws_m1_view_rebind.setup_ws(schema_m1, law_m1_view_rebind, map_m1_two)?;
    let out_m1_view_rebind = run_cli_in(
        &ws_m1_view_rebind.root,
        &[
            "solve",
            "--change",
            "L.step_x",
            "--snapshot",
            "v1",
            "--no-root",
            "--no-cache",
        ],
    );
    assert_eq!(
        out_m1_view_rebind.exit_code, 1,
        "view entity param rebinding must evaluate s2 (-5 < 0) and refute (exit 1), not misread s1: {}",
        out_m1_view_rebind.stdout
    );

    // Review Finding 4 regression: missing fixed Z field under let -> unobserved_dependency with missing_slots
    let ws_m1_missing = TempWs::new("i7081_m1_missing_let")?;
    let map_m1_missing = r#"
archmap M using S {
  origin sa specification via human_adopted note "spec";
  snapshot v1 by sa {
    subject s1: State { fixed_cap = missing; x = 4; }
  }
}
"#;
    ws_m1_missing.setup_ws(schema_m1, law_m1_ok, map_m1_missing)?;
    let out_m1_missing = run_cli_in(
        &ws_m1_missing.root,
        &[
            "solve",
            "--change",
            "L.step_x",
            "--snapshot",
            "v1",
            "--no-root",
            "--no-cache",
        ],
    );
    assert_eq!(
        out_m1_missing.exit_code, 2,
        "missing fixed Z under let must exit 2: {}",
        out_m1_missing.stdout
    );
    assert!(
        out_m1_missing.stdout.contains("unobserved_dependency")
            && out_m1_missing.stdout.contains("fixed_cap"),
        "missing fixed Z under let must report unobserved_dependency with fixed_cap, not integer_inequality_out_of_scope: {}",
        out_m1_missing.stdout
    );
    Ok(())
}

/// Issue #7082 (ArchSig v0.6.0 パフォーマンス監査所見 ①〜⑥):
/// - ① `compose --compare-reading`: 15 重なり expose の診断複体で巨大密行列確保前に exit 2 (`max_int_obs_dim`)、
///   `Control` 中断で exit 124。
/// - ② `build_cech_cover`: 明示 150 重なり expose に対し exit 2 (`max_cech_simplices`) で OOM 防止。
/// - ③ `snapshot extends` 連鎖: 自己参照輸送と `Arc` 共有が成立しつつ `verify` が正常動作。
/// - ④ 深さ 30 ダイヤモンド `view` DAG がメモ化により高速 (< 100ms) に厳密値と `locations` を返し、
///   メモ化不能な指数 `Fn` 呼び出しが `max_eval_steps` (exit 2) で安全停止。
/// - ⑤ 多重ネスト `forall` の累積反復上限超過で exit 2 (`max_enum_points`)、小規模ネストは従来どおり成立/反証。
/// - ⑥ 二項算術（24 段反復二乗）・`sum(...)`・有理数 `Q` 通分で `max_bigint_bits` 超過時に exit 2。
#[test]
fn issue_7082_perf_audit_all_six_regressions() -> Result<(), Box<dyn std::error::Error>> {
    // --- ① compose --compare-reading (15 overlapping exposes -> bounded exit 2, Control -> 124) ---
    let ws_1 = TempWs::new("i7082_1_compare_reading")?;
    let schema_1 = r#"
schema S version 1 {
  entity E "e" { x: Z "x"; y: Z "y"; }
}
"#;
    let mut law_1 = String::from("law Coarse using S {\n");
    for i in 0..15 {
        law_1.push_str(&format!("  expose c_{i:02}(e: E) {{ reads e.x; }}\n"));
    }
    law_1.push_str("  invariant required ok_c(e: E) { e.x == 1 }\n}\nlaw Fine using S {\n");
    for i in 0..15 {
        law_1.push_str(&format!("  expose f_{i:02}(e: E) {{ reads e.x; }}\n"));
    }
    law_1.push_str("  invariant required ok_f(e: E) { e.x == 1 }\n");
    law_1.push_str("  correspondence ref(l: E -> r: E) {\n    map l.x -> r.x;\n  }\n}\n");
    let map_1 = r#"
archmap M using S {
  origin sa specification via human_adopted note "spec";
  snapshot v1 by sa {
    subject e1: E { x = 1; y = 2; }
  }
}
"#;
    ws_1.setup_ws(schema_1, &law_1, map_1)?;
    let out_1 = run_cli_in(
        &ws_1.root,
        &[
            "compose",
            "--compare-reading",
            "--coarse",
            "Coarse",
            "--fine",
            "Fine",
            "--correspondence",
            "Fine.ref",
            "--snapshot",
            "v1",
            "--no-root",
            "--no-cache",
        ],
    );
    assert_eq!(
        out_1.exit_code, 2,
        "15 overlapping exposes in compare-reading must exit 2 (resource_limit_exceeded), not OOM/hang: {}",
        out_1.stdout
    );
    assert!(
        out_1.stdout.contains("resource_limit_exceeded")
            && out_1.stdout.contains("max_int_obs_dim"),
        "expected resource_limit_exceeded on max_int_obs_dim: {}",
        out_1.stdout
    );

    let ctrl_1 =
        archsig_common::control::Control::new(|_| Some(archsig_common::control::Signal::Timeout));
    let args_1: Vec<String> = [
        "compose",
        "--compare-reading",
        "--coarse",
        "Coarse",
        "--fine",
        "Fine",
        "--correspondence",
        "Fine.ref",
        "--snapshot",
        "v1",
        "--no-root",
        "--no-cache",
    ]
    .into_iter()
    .map(str::to_owned)
    .collect();
    let out_1_to = archsig_cli::run_cli_with_control(&args_1, &ws_1.root, ctrl_1);
    assert_eq!(
        out_1_to.exit_code, 124,
        "compare-reading under timeout Control must exit 124: {}",
        out_1_to.stdout
    );

    // --- ② build_cech_cover (150 overlapping explicit exposes -> exit 2 max_cech_simplices) ---
    let ws_2 = TempWs::new("i7082_2_cech_150")?;
    let mut law_2 = String::from("law L using S {\n");
    for i in 0..150 {
        law_2.push_str(&format!("  expose e_{i:03}(e: E) {{ reads e.x; }}\n"));
    }
    law_2.push_str("  invariant required ok(e: E) { e.x >= 0 }\n}\n");
    ws_2.setup_ws(schema_1, &law_2, map_1)?;
    let out_2 = run_cli_in(&ws_2.root, &["status", "--no-root"]);
    assert_eq!(
        out_2.exit_code, 2,
        "150 overlapping explicit exposes must exit 2 (resource_limit_exceeded): {}",
        out_2.stdout
    );
    assert!(
        out_2.stdout.contains("resource_limit_exceeded")
            && out_2.stdout.contains("max_cech_simplices"),
        "expected max_cech_simplices resource_limit_exceeded: {}",
        out_2.stdout
    );

    // --- ③ snapshot extends chain (CoW Arc sharing + self-ref transport) ---
    let ws_3 = TempWs::new("i7082_3_extends_cow")?;
    let schema_3 = r#"
schema S version 1 {
  entity Node "node" {
    v: Z "v";
    next: Option<Ref<Node>> "next";
  }
}
"#;
    let law_3 = r#"
law L using S {
  invariant required self_ref_ok(n: Node) {
    n.v >= 0 and (n.next != some(n))
  }
}
"#;
    let mut map_3 = String::from(
        "archmap M using S {\n  origin sa specification via human_adopted note \"spec\";\n  snapshot v_0 by sa {\n",
    );
    map_3.push_str("    subject n_0: Node { v = 1; next = none; }\n");
    map_3.push_str("    subject n_1: Node { v = 2; next = some(n_0); }\n");
    for i in 2..60 {
        map_3.push_str(&format!(
            "    subject n_{i}: Node {{ v = {i}; next = none; }}\n"
        ));
    }
    map_3.push_str("  }\n");
    for g in 1..20 {
        let prev = g - 1;
        map_3.push_str(&format!(
            "  snapshot v_{g} extends v_{prev} by sa {{\n    update n_0 {{ v = {}; }}\n  }}\n",
            g + 1
        ));
    }
    map_3.push_str("}\n");
    ws_3.setup_ws(schema_3, law_3, &map_3)?;
    let out_3 = run_cli_in(
        &ws_3.root,
        &["verify", "--snapshot", "v_19", "--no-root", "--no-cache"],
    );
    assert_eq!(
        out_3.exit_code, 0,
        "snapshot extends chain verify must preserve semantics and self-ref transport: {}",
        out_3.stdout
    );

    // --- ④ Diamond view DAG (depth 30 < 100ms + exact EvalTrace locations) & Fn step limit ---
    let ws_4 = TempWs::new("i7082_4_diamond_view")?;
    let schema_4 = r#"
schema S version 1 {
  entity A "a" { x: Z "x"; }
}
"#;
    let mut law_4 = String::from("law L using S {\n  view v_0(a: A): Z = a.x;\n");
    for k in 1..=30 {
        let p = k - 1;
        law_4.push_str(&format!(
            "  view v_{k}(a: A): Z = L.v_{p}(a) + L.v_{p}(a);\n"
        ));
    }
    law_4.push_str("  invariant required diamond_ok(a: A) { L.v_30(a) == 1073741824 }\n");
    law_4.push_str("  invariant required diamond_bad(a: A) { L.v_30(a) == 0 }\n}\n");
    let src_dir_4 = ws_4.root.join("src");
    std::fs::create_dir_all(&src_dir_4)?;
    std::fs::write(src_dir_4.join("a.rs"), "pub fn a_x() -> i64 { 1 }\n")?;
    let map_4 = r#"
archmap M using S {
  origin sa observed via static_analysis @ "src/a.rs:1-1";
  snapshot v1 by sa {
    subject a1: A { x = 1; }
  }
}
"#;
    ws_4.setup_ws(schema_4, &law_4, map_4)?;
    let t0 = std::time::Instant::now();
    let out_4_ok = run_cli_in(
        &ws_4.root,
        &["verify", "--target", "L.diamond_ok", "--no-cache"],
    );
    let elapsed_4 = t0.elapsed();
    assert_eq!(
        out_4_ok.exit_code, 0,
        "depth-30 diamond view DAG must evaluate exact 2^30: {}",
        out_4_ok.stdout
    );
    assert!(
        elapsed_4 < std::time::Duration::from_secs(2),
        "depth-30 diamond view DAG took too long: {elapsed_4:?}"
    );
    let out_4_bad = run_cli_in(
        &ws_4.root,
        &["verify", "--target", "L.diamond_bad", "--no-cache"],
    );
    assert_eq!(out_4_bad.exit_code, 1);
    assert!(
        out_4_bad.stdout.contains("src/a.rs"),
        "memoized diamond view must preserve EvalTrace source locations: {}",
        out_4_bad.stdout
    );

    // Non-memoizable exponential view + Fn calls -> stopped by max_eval_steps (exit 2),
    // with no bogus `--limit max_eval_steps` suggestion
    let ws_4_fn = TempWs::new("i7082_4_fn_steps")?;
    let schema_4_fn = r#"
schema S version 1 {
  entity Policy "policy" {
    calc: Fn<(Z) -> Z> "pure calculator";
  }
}
"#;
    let mut exp_views = String::from("  view s0(p: Policy, salt: Z): Z = p.calc(salt);\n");
    for k in 1..=18 {
        let p = k - 1;
        exp_views.push_str(&format!(
            "  view s{k}(p: Policy, salt: Z): Z = s{p}(p, salt * 2) + s{p}(p, salt * 2 + 1);\n"
        ));
    }
    let law_4_fn = format!(
        "law L using S {{\n{exp_views}  invariant required exp_fn(p: Policy) {{\n    s18(p, 0) >= 0\n  }}\n}}\n"
    );
    let map_4_fn = r#"
archmap M using S {
  origin sa specification via human_adopted note "spec";
  snapshot v1 by sa {
    subject p1: Policy {
      calc = fn (x: Z) => x + 1;
    }
  }
}
"#;
    ws_4_fn.setup_ws(schema_4_fn, &law_4_fn, map_4_fn)?;
    let out_4_fn = run_cli_in(&ws_4_fn.root, &["verify", "--no-root", "--no-cache"]);
    assert_eq!(
        out_4_fn.exit_code, 2,
        "exponential Fn calls must stop with exit 2 (max_eval_steps): {}",
        out_4_fn.stdout
    );
    assert!(
        out_4_fn.stdout.contains("resource_limit_exceeded")
            && out_4_fn.stdout.contains("max_eval_steps")
            && !out_4_fn.stdout.contains("--limit max_eval_steps"),
        "expected max_eval_steps without bogus --limit flag: {}",
        out_4_fn.stdout
    );

    // --- ⑤ Nested quantifiers cumulative iteration limit ---
    let ws_5 = TempWs::new("i7082_5_nested_quant")?;
    let schema_5 = r#"
schema S version 1 {
  entity Bag "bag" {
    big: List<Z> "big";
    small: List<Z> "small";
  }
}
"#;
    let law_5 = r#"
law L using S {
  invariant required nested_big(b: Bag) {
    forall x in b.big. forall y in b.big. forall z in b.big. x + y + z >= 0
  }
  invariant required nested_small_ok(b: Bag) {
    forall x in b.small. forall y in b.small. forall z in b.small. x + y + z >= 0
  }
  invariant required nested_small_bad(b: Bag) {
    forall x in b.small. forall y in b.small. forall z in b.small. x + y + z < 5
  }
}
"#;
    let big_items: Vec<String> = (0..20).map(|i| i.to_string()).collect();
    let map_5 = format!(
        "archmap M using S {{\n  origin sa specification via human_adopted note \"spec\";\n  snapshot v1 by sa {{\n    subject b1: Bag {{ big = [{}]; small = [1, 2, 3]; }}\n  }}\n}}\n",
        big_items.join(", ")
    );
    ws_5.setup_ws(schema_5, law_5, &map_5)?;
    let out_5_big = run_cli_in(
        &ws_5.root,
        &[
            "verify",
            "--target",
            "L.nested_big",
            "--no-root",
            "--no-cache",
        ],
    );
    assert_eq!(
        out_5_big.exit_code, 2,
        "3-nested forall over 20 elements (8000 > 512) must exit 2: {}",
        out_5_big.stdout
    );
    assert!(
        out_5_big.stdout.contains("resource_limit_exceeded")
            && out_5_big.stdout.contains("max_enum_points"),
        "expected max_enum_points resource_limit_exceeded: {}",
        out_5_big.stdout
    );
    assert_eq!(
        run_cli_in(
            &ws_5.root,
            &[
                "verify",
                "--target",
                "L.nested_small_ok",
                "--no-root",
                "--no-cache"
            ],
        )
        .exit_code,
        0
    );
    assert_eq!(
        run_cli_in(
            &ws_5.root,
            &[
                "verify",
                "--target",
                "L.nested_small_bad",
                "--no-root",
                "--no-cache"
            ],
        )
        .exit_code,
        1
    );

    // --- ⑥ max_bigint_bits in Mul (24 repeated squarings), sum(...), and Q arithmetic ---
    let ws_6 = TempWs::new("i7082_6_bigint_bits")?;
    let schema_6 = r#"
schema S version 1 {
  entity Num "num" {
    xs: List<Z> "xs";
    qs: List<Q> "qs";
  }
}
"#;
    let mut sq_chain = String::from("let x_0 = 65536 in\n");
    for i in 1..=24 {
        let p = i - 1;
        sq_chain.push_str(&format!("    let x_{i} = x_{p} * x_{p} in\n"));
    }
    sq_chain.push_str("    x_24 >= 0");
    let law_6 = format!(
        r#"law L using S {{
  invariant required mul_squaring(n: Num) {{
    {sq_chain}
  }}
  invariant required sum_overflow(n: Num) {{
    sum(n.xs) >= 0
  }}
  invariant required rat_overflow(n: Num) {{
    sum(n.qs) >= 0
  }}
}}
"#
    );
    let map_6 = r#"
archmap M using S {
  origin sa specification via human_adopted note "spec";
  snapshot v1 by sa {
    subject n1: Num {
      xs = [65535, 65535];
      qs = [1/17, 1/19];
    }
  }
}
"#;
    ws_6.setup_ws(schema_6, &law_6, map_6)?;
    let out_6_mul = run_cli_in(
        &ws_6.root,
        &[
            "verify",
            "--target",
            "L.mul_squaring",
            "--no-root",
            "--no-cache",
        ],
    );
    assert_eq!(
        out_6_mul.exit_code, 2,
        "24 repeated squarings must hit max_bigint_bits (exit 2): {}",
        out_6_mul.stdout
    );
    assert!(
        out_6_mul.stdout.contains("resource_limit_exceeded")
            && out_6_mul.stdout.contains("max_bigint_bits"),
        "expected max_bigint_bits for repeated squaring: {}",
        out_6_mul.stdout
    );

    let out_6_sum = run_cli_in(
        &ws_6.root,
        &[
            "verify",
            "--target",
            "L.sum_overflow",
            "--limit",
            "max_bigint_bits=16",
            "--no-root",
            "--no-cache",
        ],
    );
    assert_eq!(
        out_6_sum.exit_code, 2,
        "sum integer overflow must hit max_bigint_bits (exit 2): {}",
        out_6_sum.stdout
    );
    assert!(
        out_6_sum.stdout.contains("resource_limit_exceeded")
            && out_6_sum.stdout.contains("max_bigint_bits"),
        "expected max_bigint_bits for sum(Z): {}",
        out_6_sum.stdout
    );

    let out_6_rat = run_cli_in(
        &ws_6.root,
        &[
            "verify",
            "--target",
            "L.rat_overflow",
            "--limit",
            "max_bigint_bits=8",
            "--no-root",
            "--no-cache",
        ],
    );
    assert_eq!(
        out_6_rat.exit_code, 2,
        "rational sum denominator overflow (17*19=323 > 2^8) must hit max_bigint_bits (exit 2): {}",
        out_6_rat.stdout
    );
    assert!(
        out_6_rat.stdout.contains("resource_limit_exceeded")
            && out_6_rat.stdout.contains("max_bigint_bits"),
        "expected max_bigint_bits for sum(Q): {}",
        out_6_rat.stdout
    );
    Ok(())
}
