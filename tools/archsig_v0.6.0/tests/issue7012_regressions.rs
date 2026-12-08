//! Issue #7012 実バイナリ E2E 回帰テスト:
//! 1. 移行計画の統合制約・幅制限・独立再検算
//! 2. `view` 展開の変数捕捉防止（`--all-words`）
//! 3. `let`/`view` 経由の開領域網羅極性（正負対照付き）
//! 4. 反復塔の恒等対応における有限決定段 0・一意延長

use crate::e2e_common::{TempWs, arr_field, parse_envelope, run_bin_in, str_field};
use archsig_ir::{WireJson, parse_wire_json};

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
    let out1a = run_bin_in(
        &ws1a.root,
        &[
            "compose",
            "--migrate",
            "L.rollout",
            "--no-cache",
            "--out",
            "out",
        ],
    )?;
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
    let out1b = run_bin_in(
        &ws1b.root,
        &[
            "compose",
            "--migrate",
            "L.rollout",
            "--no-cache",
            "--out",
            "out",
        ],
    )?;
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
        let out2 = run_bin_in(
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
        )?;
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
        let out = run_bin_in(
            &ws3_open.root,
            &["verify", "--snapshot", "s1", "--target", t, "--no-cache"],
        )?;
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
        let out = run_bin_in(
            &ws3_comp.root,
            &["verify", "--snapshot", "s1", "--target", t, "--no-cache"],
        )?;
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
        let out = run_bin_in(
            &ws3_neg.root,
            &["verify", "--snapshot", "s1", "--target", t, "--no-cache"],
        )?;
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
    let out4 = run_bin_in(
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
    )?;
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
    let out_wa = run_bin_in(
        &ws_width_all.root,
        &["compose", "--migrate", "L.too_wide", "--no-cache"],
    )?;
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
    let out_da = run_bin_in(
        &ws_dir_after.root,
        &["compose", "--migrate", "L.mixed_after", "--no-cache"],
    )?;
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
    let out_rv = run_bin_in(
        &ws_rec_view.root,
        &[
            "verify",
            "--snapshot",
            "s1",
            "--target",
            "L.check_alt",
            "--no-cache",
        ],
    )?;
    assert_eq!(
        out_rv.exit_code, 2,
        "polarity-flipping recursive view without complete must return undetermined (2), got {}: {}",
        out_rv.exit_code, out_rv.stdout
    );
    Ok(())
}
