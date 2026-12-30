//! `record`（再観測同期・異由来上書き防止・`--adopt`・削除由来保持）および `triage`（候補比較・テキスト候補）領域 E2E テスト。

use crate::common::{TRes, TempWs, cli, parse_env};
use archsig_ir::{DomainFindingCode, FindingCode, NextAction, Verdict, WireJson, WireJsonExt};
use std::fs;

#[test]
fn issue_8564_record_reobserve_lock_sync_and_non_collateral_relocate() -> TRes {
    let ws = TempWs::new("iss8564_record_lock_relocate")?;
    ws.write(
        "src/quota.py",
        "# quota\n# header\nQUOTA_LIMIT = 100\nQUOTA_BURST = 20\n",
    )?;
    ws.write(
        "src/rate_limit.py",
        "# rate_limit\n# header\nRATE_LIMIT = 50\nRATE_WINDOW = 10\n",
    )?;
    let schema = r#"
schema S64 version 1 {
  entity Quota "quota" {
    limit: Z "limit";
    burst: Z "burst";
  }
  entity Rate "rate" {
    limit: Z "limit";
    window: Z "window";
  }
}
"#;
    let law = r#"
law L64 using S64 {
  invariant required quota_ok(q: Quota) { q.burst <= q.limit }
  invariant required rate_ok(r: Rate) { r.window <= r.limit }
}
"#;
    let map = r#"
archmap M64 using S64 {
  origin sa_quota observed via static_analysis @ "src/quota.py:3-4";
  origin sa_rate observed via static_analysis @ "src/rate_limit.py:3-4";
  snapshot v0 by sa_quota {
    subject q0: Quota by sa_quota @ "src/quota.py:3-4" {
      limit = 100;
      burst = 20;
    }
    subject r0: Rate by sa_rate @ "src/rate_limit.py:3-4" {
      limit = 50;
      window = 10;
    }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;
    assert_eq!(parse_env(&cli(&ws, &["lock"]))?.exit_code, 0);
    assert_eq!(parse_env(&cli(&ws, &["lock", "--check"]))?.exit_code, 0);

    // 1. ソース内容を変更し、明示的 --at で archsig record 再観測 -> lock --rehash 不要で fresh になる
    ws.write(
        "src/quota.py",
        "# quota\n# header\nQUOTA_LIMIT = 120\nQUOTA_BURST = 30\n",
    )?;
    let rec = parse_env(&cli(
        &ws,
        &[
            "record",
            "--map",
            "maps/m.archmap",
            "--snapshot",
            "v0",
            "--origin",
            "sa_quota",
            "--at",
            "src/quota.py:3-4",
            "--set",
            "q0.limit=120",
            "--set",
            "q0.burst=30",
        ],
    ))?;
    assert_eq!(rec.exit_code, 0, "record failed: {rec:?}");
    let chk = parse_env(&cli(&ws, &["lock", "--check"]))?;
    assert_eq!(
        chk.exit_code, 0,
        "#8564 lock --check must pass immediately after explicit --at record: {chk:?}"
    );

    // 2. 別ファイルの純粋行ずれ -> lock --relocate が成功する
    ws.write(
        "src/rate_limit.py",
        "# added comment 1\n# added comment 2\n# rate_limit\n# header\nRATE_LIMIT = 50\nRATE_WINDOW = 10\n",
    )?;
    let reloc = parse_env(&cli(&ws, &["lock", "--relocate"]))?;
    assert_eq!(
        reloc.exit_code, 0,
        "#8564 lock --relocate must succeed on unrelated file line shift: {reloc:?}"
    );
    assert_eq!(parse_env(&cli(&ws, &["lock", "--check"]))?.exit_code, 0);

    // 3. 失敗ケース: 再観測せずにソース内容を改変 -> lock --check (exit 1) / verify --locked (exit 65) が fail-closed で拒否
    ws.write(
        "src/quota.py",
        "# quota\n# header\nQUOTA_LIMIT = 999\nQUOTA_BURST = 30\n",
    )?;
    let chk_stale = parse_env(&cli(&ws, &["lock", "--check"]))?;
    assert_eq!(chk_stale.exit_code, 1, "un-reobserved stale must exit 1");
    let ver_locked = cli(&ws, &["verify", "--snapshot", "v0", "--locked"]);
    assert_eq!(
        ver_locked.exit_code, 65,
        "verify --locked on un-reobserved stale must exit 65: {}",
        ver_locked.stdout
    );

    // 4. 非巻き添え relocate: src/quota.py が stale_content のままでも、無関係な src/rate_limit.py の純粋行ずれは追従成功し、
    //    src/quota.py の stale_content は保護（スキップ警告＋lock --check 引き続き exit 1）される
    ws.write(
        "src/rate_limit.py",
        "# extra shift\n# added comment 1\n# added comment 2\n# rate_limit\n# header\nRATE_LIMIT = 50\nRATE_WINDOW = 10\n",
    )?;
    let partial_reloc = parse_env(&cli(&ws, &["lock", "--relocate"]))?;
    assert_eq!(
        partial_reloc.exit_code, 0,
        "#8564 partial relocate must succeed when unrelated line_shifted anchor relocated: {partial_reloc:?}"
    );
    assert!(
        partial_reloc
            .findings
            .iter()
            .any(|f| f.code == "relocate_skipped"),
        "skipped stale anchor must be reported as warning: {partial_reloc:?}"
    );
    assert_eq!(
        parse_env(&cli(&ws, &["lock", "--check"]))?.exit_code,
        1,
        "un-reobserved stale anchor must remain fail-closed after partial relocate"
    );
    Ok(())
}

#[test]
fn issue_8567_record_cross_origin_overwrite_guard_and_candidate_triage() -> TRes {
    let ws = TempWs::new("iss8567_origin_guard")?;
    ws.write("src/pricing.py", "discount = 200\ncap = 250\n")?;
    let schema = r#"
schema S67 version 1 {
  entity Order "order" {
    discount: Z "discount";
    cap: Z "cap";
  }
}
"#;
    let law = r#"
law L67 using S67 {
  invariant required within_cap(o: Order) { o.discount <= o.cap }
}
"#;
    let map = r#"
archmap M67 using S67 {
  origin sa_0 observed via static_analysis @ "src/pricing.py:1-2";
  snapshot v0 by sa_0 {
    subject o1: Order by sa_0 @ "src/pricing.py:1-2" {
      discount = 200;
      cap = 250;
    }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;
    assert_eq!(parse_env(&cli(&ws, &["lock"]))?.exit_code, 0);

    // 1. static_analysis の discount=200 に対し、異なる値の llm_candidate (discount=300) を --candidate なしで記録 -> exit 65 拒否 + --candidate 誘導
    let blocked = cli(
        &ws,
        &[
            "record",
            "--map",
            "maps/m.archmap",
            "--snapshot",
            "v0",
            "--origin",
            "llm_01",
            "--mode",
            "observed",
            "--via",
            "llm_candidate",
            "--at",
            "src/pricing.py:1-2",
            "--set",
            "o1.discount=300",
        ],
    );
    assert_eq!(
        blocked.exit_code, 65,
        "#8567 conflicting llm_candidate overwrite must exit 65: {}",
        blocked.stdout
    );
    let blocked_env = parse_env(&blocked)?;
    assert!(
        blocked_env
            .issues
            .iter()
            .any(|i| i.code == "cross_origin_overwrite_blocked"),
        "expected cross_origin_overwrite_blocked: {blocked_env:?}"
    );
    assert!(
        blocked_env.next_actions.iter().any(|a| matches!(
            a,
            NextAction::RunCommand { command, .. } if command.contains("--candidate")
        )),
        "expected --candidate guidance in next_actions: {:?}",
        blocked_env.next_actions
    );
    // 既存の static_analysis 事実が上書きされていないこと
    let map_after_block = fs::read_to_string(ws.root.join("maps/m.archmap"))?;
    assert!(
        map_after_block.contains("discount = 200"),
        "existing static_analysis fact must remain intact: {map_after_block}"
    );
    assert!(
        !map_after_block.contains("discount = 300"),
        "blocked llm_candidate value must not be written: {map_after_block}"
    );

    // 2. 同値 (discount=200) の llm_candidate 記録は矛盾しないため許可されるが、元の static_analysis 保護由来は降格させない
    let same_val = parse_env(&cli(
        &ws,
        &[
            "record",
            "--map",
            "maps/m.archmap",
            "--snapshot",
            "v0",
            "--origin",
            "llm_same",
            "--mode",
            "observed",
            "--via",
            "llm_candidate",
            "--at",
            "src/pricing.py:1-2",
            "--set",
            "o1.discount=200",
        ],
    ))?;
    assert_eq!(
        same_val.exit_code, 0,
        "#8567 same-value llm_candidate record must be allowed: {same_val:?}"
    );
    // 2b. 同値 llm_candidate 記録の直後でも、別値 llm_candidate 上書きは依然として cross_origin_overwrite_blocked (exit 65) で拒否される
    let blocked_after_same = cli(
        &ws,
        &[
            "record",
            "--map",
            "maps/m.archmap",
            "--snapshot",
            "v0",
            "--origin",
            "llm_02",
            "--mode",
            "observed",
            "--via",
            "llm_candidate",
            "--at",
            "src/pricing.py:1-2",
            "--set",
            "o1.discount=150",
        ],
    );
    assert_eq!(
        blocked_after_same.exit_code, 65,
        "#8567 conflicting llm_candidate overwrite after same-value llm_candidate must still be blocked: {}",
        blocked_after_same.stdout
    );
    assert!(
        blocked_after_same
            .stdout
            .contains("cross_origin_overwrite_blocked"),
        "stdout={}",
        blocked_after_same.stdout
    );

    // 3. 提案された --candidate 併存記録を実行 -> 成功し、直後の archsig triage が llm_01 候補由来の high_llm_candidate 競合として検出する
    let cand_rec = parse_env(&cli(
        &ws,
        &[
            "record",
            "--map",
            "maps/m.archmap",
            "--snapshot",
            "v0",
            "--candidate",
            "--origin",
            "llm_01",
            "--mode",
            "observed",
            "--via",
            "llm_candidate",
            "--at",
            "src/pricing.py:1-2",
            "--set",
            "o1.discount=300",
        ],
    ))?;
    assert_eq!(
        cand_rec.exit_code, 0,
        "candidate record failed: {cand_rec:?}"
    );
    let tri_out = cli(&ws, &["triage", "--snapshot", "v0"]);
    let tri = parse_env(&tri_out)?;
    assert_eq!(tri.exit_code, 1, "triage must detect conflict: {tri:?}");
    assert!(
        tri_out.stdout.contains("high_llm_candidate") && tri_out.stdout.contains("llm_01"),
        "triage must classify llm_01 candidate conflict as high_llm_candidate: {}",
        tri_out.stdout
    );

    // 4. human_adopted による確定昇格（llm_candidate の上書き）は拒否されないこと
    let human_prom = parse_env(&cli(
        &ws,
        &[
            "record",
            "--map",
            "maps/m.archmap",
            "--snapshot",
            "v0",
            "--origin",
            "human_01",
            "--mode",
            "observed",
            "--via",
            "human_adopted",
            "--at",
            "src/pricing.py:1-2",
            "--set",
            "o1.discount=220",
        ],
    ))?;
    assert_eq!(
        human_prom.exit_code, 0,
        "#8567 human_adopted promotion must succeed: {human_prom:?}"
    );

    // 5. observed_snapshot_mode_violation でも --candidate 誘導の next_actions を返すこと
    let mode_viol = cli(
        &ws,
        &[
            "record",
            "--map",
            "maps/m.archmap",
            "--snapshot",
            "v0",
            "--origin",
            "llm_prop",
            "--mode",
            "proposed",
            "--via",
            "llm_candidate",
            "--at",
            "src/pricing.py:1-2",
            "--subject",
            "o2:Order",
            "--set",
            "discount=10",
            "--set",
            "cap=20",
        ],
    );
    assert_eq!(
        mode_viol.exit_code, 65,
        "observed_snapshot_mode_violation must exit 65: {}",
        mode_viol.stdout
    );
    let mode_env = parse_env(&mode_viol)?;
    assert!(
        mode_env
            .issues
            .iter()
            .any(|i| i.code == "observed_snapshot_mode_violation"),
        "mode_env={mode_env:?}"
    );
    assert!(
        mode_env.next_actions.iter().any(|a| matches!(
            a,
            NextAction::RunCommand { command, .. } if command.contains("--candidate")
        )),
        "expected --candidate guidance on observed_snapshot_mode_violation: {:?}",
        mode_env.next_actions
    );
    Ok(())
}

#[test]
fn round9_review_boundary_regressions() -> TRes {
    // 1. #8566 Major 2 回帰: snap_id ("a_v2") < label_snap_id ("v1") かつ --bind で @v1 参照時、
    //    a_v2 の変更が v1 のドキュメントに上書き消去されず baseline_digest_mismatch を検知すること
    {
        let ws = TempWs::new("iss8566_snap_order_bind")?;
        ws.write("src/a.py", "val = 10\n")?;
        ws.write("src/b.py", "val = 10\n")?;
        let schema = r#"
schema S66B version 1 {
  entity A "a" { v: Z "v"; }
  entity B "b" { v: Z "v"; }
}
"#;
        let law = r#"
law L66B using S66B {
  invariant required pair_ok(a: A, b: B) { a.v <= b.v }
}
"#;
        let map = r#"
archmap M66B using S66B {
  origin sa_a observed via static_analysis @ "src/a.py:1-1";
  origin sa_b observed via static_analysis @ "src/b.py:1-1";
  snapshot v1 by sa_a {
    subject a1: A by sa_a @ "src/a.py:1-1" { v = 10; }
    subject b1: B by sa_b @ "src/b.py:1-1" { v = 10; }
  }
  snapshot a_v2 extends v1 by sa_a {
    update a1 by sa_a @ "src/a.py:1-1" { v = 99; }
  }
}
"#;
        ws.setup_ws(schema, law, map)?;
        assert_eq!(parse_env(&cli(&ws, &["lock"]))?.exit_code, 0);
        let base_v1 = parse_env(&cli(
            &ws,
            &[
                "verify",
                "--snapshot",
                "v1",
                "--bind",
                "b=@v1/b1",
                "--no-cache",
            ],
        ))?;
        assert_eq!(base_v1.exit_code, 0);
        let h_v1 = base_v1.handle.expect("v1 handle");
        // src/b.py に無関係な diff を作り pair_ok 以外をシミュレートせず、明示 --baseline で v1 継承を試す
        // a_v2 上で a1.v=99 に変わっているため、v1 ベースラインの eval_digest とは必ず不一致になるべき
        ws.write("src/unmodeled.py", "x = 1\n")?;
        let diff_u = parse_env(&cli(
            &ws,
            &[
                "diff",
                "--impact",
                "--changed",
                "src/unmodeled.py",
                "--no-cache",
            ],
        ))?;
        let h_dif = diff_u.handle.expect("diff handle");
        let inc_bad = cli(
            &ws,
            &[
                "verify",
                "--snapshot",
                "a_v2",
                "--bind",
                "b=@v1/b1",
                "--from-diff",
                &h_dif,
                "--baseline",
                &h_v1,
                "--no-cache",
            ],
        );
        assert_eq!(
            inc_bad.exit_code, 65,
            "#8566 snap_id < label_snap_id with --bind must detect change and fail-closed with baseline_digest_mismatch: {}",
            inc_bad.stdout
        );
        assert!(
            inc_bad.stdout.contains("baseline_digest_mismatch"),
            "stdout={}",
            inc_bad.stdout
        );
    }

    // 2. #8565 Minor 5 回帰: required 不変条件が 0 件の有効な Law モジュールに対する compose --merge --law-module
    {
        let ws = TempWs::new("iss8565_empty_req_mod")?;
        let schema = r#"
schema S65E version 1 {
  entity Box "box" { a: Q "a"; b: Q "b"; }
}
"#;
        let law = r#"
law EmptyBase using S65E {
  invariant optional opt_note(x: Box) { x.a + x.b <= 0 }
}
law PR1 using S65E {
  invariant required pr1_g(x: Box) { x.a == 1 }
  change c1(x: Box, d: Q) { allow x.a = x.a + d; }
}
law PR2 using S65E {
  invariant required pr2_g(x: Box) { x.b == 1 }
  change c2(x: Box, d: Q) { allow x.b = x.b + d; }
}
"#;
        let map = r#"
archmap M65E using S65E {
  origin o0 specification via human_adopted note "seed";
  snapshot v0 by o0 {
    subject b0: Box { a = 0; b = 0; }
  }
}
"#;
        ws.setup_ws(schema, law, map)?;
        let h1 = format!(
            "{}#0",
            parse_env(&cli(
                &ws,
                &[
                    "solve",
                    "--change",
                    "PR1.c1",
                    "--law-module",
                    "PR1",
                    "--snapshot",
                    "v0",
                ],
            ))?
            .handle
            .expect("h1")
        );
        let h2 = format!(
            "{}#0",
            parse_env(&cli(
                &ws,
                &[
                    "solve",
                    "--change",
                    "PR2.c2",
                    "--law-module",
                    "PR2",
                    "--snapshot",
                    "v0",
                ],
            ))?
            .handle
            .expect("h2")
        );
        // EmptyBase には required invariant が 0 件なので、PR1/PR2 の required にフォールバックせず Established (exit 0)
        let merged = parse_env(&cli(
            &ws,
            &["compose", "--merge", &h1, &h2, "--law-module", "EmptyBase"],
        ))?;
        assert_eq!(merged.exit_code, 0, "EmptyBase merge failed: {merged:?}");
        assert_eq!(merged.verdict, Verdict::Established);
    }

    Ok(())
}

#[test]
fn issue_8579_duplicate_field_assignment_and_same_snapshot_cross_origin_guard() -> TRes {
    let schema = r#"
schema S79 version 1 {
  entity Svc "service" {
    timeout: Z "timeout";
    retries: Z "retries";
  }
}
"#;
    let law = r#"
law L79 using S79 {
  invariant required ok(s: Svc) { s.timeout >= 1 and s.retries >= 0 }
}
"#;

    // 1. subject ブロック内重複フィールド代入 -> status / verify ともに exit 65 (duplicate_field_assignment)
    let ws_dup_subj = TempWs::new("iss8579_dup_subject")?;
    ws_dup_subj.write("src/svc.py", "TIMEOUT = 30\nRETRIES = 3\n")?;
    let map_dup_subj = r#"
archmap M79 using S79 {
  origin sa observed via static_analysis @ "src/svc.py:1-2";
  snapshot v1 by sa {
    subject api: Svc by sa @ "src/svc.py:1-2" {
      timeout = 30;
      timeout = 60;
      retries = 3;
    }
  }
}
"#;
    ws_dup_subj.setup_ws(schema, law, map_dup_subj)?;
    for cmd in [&["status"][..], &["verify", "--snapshot", "v1"][..]] {
        let out = cli(&ws_dup_subj, cmd);
        assert_eq!(
            out.exit_code, 65,
            "duplicate field in subject must exit 65 on {cmd:?}: {}",
            out.stdout
        );
        assert!(
            out.stdout.contains("duplicate_field_assignment"),
            "expected duplicate_field_assignment code: {}",
            out.stdout
        );
    }

    // 2. update ブロック内重複フィールド代入 -> exit 65 (duplicate_field_assignment)
    let ws_dup_upd = TempWs::new("iss8579_dup_update")?;
    ws_dup_upd.write("src/svc.py", "TIMEOUT = 30\nRETRIES = 3\n")?;
    let map_dup_upd = r#"
archmap M79 using S79 {
  origin sa observed via static_analysis @ "src/svc.py:1-2";
  origin hum observed via human_adopted @ "src/svc.py:1-2";
  snapshot v1 by sa {
    subject api: Svc by sa @ "src/svc.py:1-2" {
      timeout = 30;
      retries = 3;
    }
    update api by hum @ "src/svc.py:1-2" {
      timeout = 45;
      timeout = 60;
    }
  }
}
"#;
    ws_dup_upd.setup_ws(schema, law, map_dup_upd)?;
    let out_dup_upd = cli(&ws_dup_upd, &["verify", "--snapshot", "v1"]);
    assert_eq!(out_dup_upd.exit_code, 65, "{}", out_dup_upd.stdout);
    assert!(out_dup_upd.stdout.contains("duplicate_field_assignment"));

    // 3. 同一スナップショット内で static_analysis 確定値を異由来 llm_candidate update で矛盾上書き -> exit 65 (cross_origin_overwrite_blocked)
    let ws_guard = TempWs::new("iss8579_cross_origin_guard")?;
    ws_guard.write("src/svc.py", "TIMEOUT = 30\nRETRIES = 3\n")?;
    let map_guard = r#"
archmap M79 using S79 {
  origin sa observed via static_analysis @ "src/svc.py:1-2";
  origin llm observed via llm_candidate @ "src/svc.py:1-2";
  snapshot v1 by sa {
    subject api: Svc by sa @ "src/svc.py:1-2" {
      timeout = 30;
      retries = 3;
    }
    update api by llm @ "src/svc.py:1-2" {
      timeout = 60;
    }
  }
}
"#;
    ws_guard.setup_ws(schema, law, map_guard)?;
    let out_guard = cli(&ws_guard, &["verify", "--snapshot", "v1"]);
    assert_eq!(
        out_guard.exit_code, 65,
        "cross-origin llm_candidate overwrite in same snapshot must exit 65: {}",
        out_guard.stdout
    );
    assert!(
        out_guard.stdout.contains("cross_origin_overwrite_blocked"),
        "expected cross_origin_overwrite_blocked: {}",
        out_guard.stdout
    );
    assert!(
        out_guard.stdout.contains("triage") && out_guard.stdout.contains("candidate"),
        "error message should guide to candidate + triage: {}",
        out_guard.stdout
    );

    // 3b. proposed スナップショット内でも static_analysis / human_adopted 確定値への異由来 proposed llm_candidate 矛盾上書きは exit 65
    let ws_guard_prop = TempWs::new("iss8579_cross_origin_guard_proposed")?;
    ws_guard_prop.write("src/svc.py", "TIMEOUT = 30\nRETRIES = 3\n")?;
    let map_guard_prop = r#"
archmap M79 using S79 {
  origin sa observed via static_analysis @ "src/svc.py:1-2";
  origin llm proposed via llm_candidate @ "src/svc.py:1-2";
  snapshot v1_prop by llm {
    subject api: Svc by sa @ "src/svc.py:1-2" {
      timeout = 30;
      retries = 3;
    }
    update api by llm @ "src/svc.py:1-2" {
      timeout = 60;
    }
  }
}
"#;
    ws_guard_prop.setup_ws(schema, law, map_guard_prop)?;
    let out_guard_prop = cli(&ws_guard_prop, &["verify", "--snapshot", "v1_prop"]);
    assert_eq!(out_guard_prop.exit_code, 65, "{}", out_guard_prop.stdout);
    assert!(
        out_guard_prop
            .stdout
            .contains("cross_origin_overwrite_blocked"),
        "proposed snapshot cross-origin overwrite must also emit cross_origin_overwrite_blocked: {}",
        out_guard_prop.stdout
    );

    // 4. 負例（正当運用）:
    //    (a) 別スナップショット間 extends + llm_candidate update
    //    (b) 同一スナップショット内 candidate 併存
    //    (c) 同一スナップショット内 human_adopted による確定更新
    //    (d) 同値 llm_candidate update の再記録（保護由来降格なしは単体テストでも検証済み）
    let ws_ok = TempWs::new("iss8579_allowed_evolutions")?;
    ws_ok.write("src/svc.py", "TIMEOUT = 30\nRETRIES = 3\n")?;
    let map_ok = r#"
archmap M79 using S79 {
  origin sa observed via static_analysis @ "src/svc.py:1-2";
  origin hum observed via human_adopted @ "src/svc.py:1-2";
  origin llm_obs observed via llm_candidate @ "src/svc.py:1-2";
  origin llm proposed via llm_candidate @ "src/svc.py:1-2";
  snapshot v1 by sa {
    subject api: Svc by sa @ "src/svc.py:1-2" {
      timeout = 30;
      retries = 3;
    }
    update api by llm_obs @ "src/svc.py:1-2" {
      timeout = 30;
    }
    update api by hum @ "src/svc.py:1-2" {
      retries = 5;
    }
    candidate api.timeout = 90 by llm @ "src/svc.py:1-2";
  }
  snapshot v2 extends v1 by llm {
    update api by llm @ "src/svc.py:1-2" {
      timeout = 45;
    }
  }
}
"#;
    ws_ok.setup_ws(schema, law, map_ok)?;
    assert_eq!(parse_env(&cli(&ws_ok, &["lock"]))?.exit_code, 0);
    let v1 = parse_env(&cli(&ws_ok, &["verify", "--snapshot", "v1"]))?;
    assert_eq!(v1.exit_code, 0, "v1 allowed evolutions must pass: {v1:?}");
    let v2 = parse_env(&cli(&ws_ok, &["verify", "--snapshot", "v2"]))?;
    assert_eq!(v2.exit_code, 0, "v2 extends+update must pass: {v2:?}");

    Ok(())
}

#[test]
fn issue_8579_remove_missing_provenance_preservation_and_llm_over_llm() -> TRes {
    let schema = r#"
schema S79E version 1 {
  entity Svc "service" {
    timeout: Z "timeout";
    retries: Z "retries";
  }
}
"#;
    let law = r#"
law L79E using S79E {
  invariant required ok(s: Svc) { s.timeout >= 100 }
}
"#;

    // 1. update で missing を代入して保護済み static_analysis 値を消す操作 -> cross_origin_overwrite_blocked (exit 65)
    let ws_miss = TempWs::new("iss8579_missing_overwrite")?;
    ws_miss.write("src/svc.py", "TIMEOUT = 30\nRETRIES = 3\n")?;
    let map_miss = r#"
archmap M79E using S79E {
  origin sa observed via static_analysis @ "src/svc.py:1-2";
  origin llm observed via llm_candidate @ "src/svc.py:1-2";
  snapshot v1 by sa {
    subject api: Svc by sa @ "src/svc.py:1-2" {
      timeout = 30;
      retries = 3;
    }
    update api by llm @ "src/svc.py:1-2" {
      timeout = missing;
    }
  }
}
"#;
    ws_miss.setup_ws(schema, law, map_miss)?;
    let out_miss = cli(&ws_miss, &["verify", "--snapshot", "v1"]);
    assert_eq!(out_miss.exit_code, 65, "{}", out_miss.stdout);
    assert!(
        out_miss.stdout.contains("cross_origin_overwrite_blocked"),
        "overwriting protected field with missing must emit cross_origin_overwrite_blocked: {}",
        out_miss.stdout
    );

    // 2. 同値 llm_candidate update 再記録後、MaterializedField の provenance (origin_id) が static_analysis のまま保持されること
    //    (違反レポートの locations[].origin_id が `sa` のまま維持されることで外部観測できる)
    let ws_prov = TempWs::new("iss8579_same_value_provenance")?;
    ws_prov.write("src/svc.py", "TIMEOUT = 30\nRETRIES = 3\n")?;
    let map_prov = r#"
archmap M79E using S79E {
  origin sa observed via static_analysis @ "src/svc.py:1-1";
  origin llm observed via llm_candidate @ "src/svc.py:2-2";
  snapshot v1 by sa {
    subject api: Svc by sa @ "src/svc.py:1-1" {
      timeout = 30;
      retries = 3;
    }
    update api by llm @ "src/svc.py:2-2" {
      timeout = 30;
    }
  }
}
"#;
    ws_prov.setup_ws(schema, law, map_prov)?;
    assert_eq!(parse_env(&cli(&ws_prov, &["lock"]))?.exit_code, 0);
    let ver_prov = parse_env(&cli(&ws_prov, &["verify", "--snapshot", "v1"]))?;
    assert_eq!(ver_prov.exit_code, 1, "timeout=30 violates >=100");
    let viol = ver_prov
        .findings
        .iter()
        .find(|f| f.code == FindingCode::Domain(DomainFindingCode::InvariantViolated))
        .expect("invariant_violated finding");
    assert!(
        !viol.locations.is_empty(),
        "violation must carry provenance locations"
    );
    assert!(
        viol.locations.iter().all(|loc| loc.origin_id == "sa"),
        "same-value llm_candidate re-record must NOT downgrade static_analysis origin_id: {:?}",
        viol.locations
    );

    // 3. 同一スナップショット内で llm_candidate が別の llm_candidate 値を更新するのは許可されること +
    //    remove field / remove subject 後の再代入も許可されること
    let ws_llm = TempWs::new("iss8579_llm_over_llm_and_remove")?;
    ws_llm.write("src/svc.py", "TIMEOUT = 150\nRETRIES = 3\n")?;
    let map_llm = r#"
archmap M79E using S79E {
  origin sa observed via static_analysis @ "src/svc.py:1-2";
  origin llm1 observed via llm_candidate @ "src/svc.py:1-2";
  origin llm2 observed via llm_candidate @ "src/svc.py:1-2";
  snapshot v1 by sa {
    subject api: Svc by llm1 @ "src/svc.py:1-2" {
      timeout = 120;
      retries = 3;
    }
    update api by llm2 @ "src/svc.py:1-2" {
      timeout = 150;
    }
    subject tmp: Svc by sa @ "src/svc.py:1-2" {
      timeout = 100;
      retries = 1;
    }
    remove tmp.timeout;
    update tmp by llm1 @ "src/svc.py:1-2" {
      timeout = 200;
    }
    subject tmp2: Svc by sa @ "src/svc.py:1-2" {
      timeout = 100;
      retries = 1;
    }
    remove subject tmp2;
    subject tmp2: Svc by llm1 @ "src/svc.py:1-2" {
      timeout = 250;
      retries = 2;
    }
  }
}
"#;
    ws_llm.setup_ws(schema, law, map_llm)?;
    assert_eq!(parse_env(&cli(&ws_llm, &["lock"]))?.exit_code, 0);
    let ver_llm = parse_env(&cli(&ws_llm, &["verify", "--snapshot", "v1"]))?;
    assert_eq!(
        ver_llm.exit_code, 0,
        "llm over llm and update after remove field/subject must pass: {ver_llm:?}"
    );

    Ok(())
}

#[test]
fn issue_8590_triage_compare_record_adopt_and_text_candidates() -> TRes {
    let ws = TempWs::new("iss8590_triage_compare")?;
    ws.write("src/csrf.ts", "export const csrf = true;\n")?;
    ws.write("src/jwt.ts", "export const alg = 'RS256';\n")?;

    let schema = r#"
schema S90 version 1 {
  entity CsrfGuard "CSRF middleware behavior" {
    blocks_cross_site: Bool "blocks cross-site JSON POST";
    has_cors_header: Bool "static CORS header present";
  }
  entity JwtConfig "JWT verification config" {
    algo: Text "accepted JWT algorithm";
  }
}
"#;
    let law = r#"
law L90 using S90 {
  invariant required csrf_safe(g: CsrfGuard) {
    g.blocks_cross_site and g.has_cors_header
  }
  invariant required jwt_rs256(j: JwtConfig) {
    j.algo == "RS256"
  }
}
"#;
    let map = r#"
archmap M90 using S90 {
  origin sa_csrf observed via static_analysis @ "src/csrf.ts:1-1";
  origin llm_auditor observed via llm_candidate @ "src/csrf.ts:1-1";
  origin llm_arch observed via llm_candidate @ "src/csrf.ts:1-1";
  origin llm_qa observed via llm_candidate @ "src/csrf.ts:1-1";
  origin sa_jwt observed via static_analysis @ "src/jwt.ts:1-1";
  origin llm_jwt_bad proposed via llm_candidate @ "src/jwt.ts:1-1";

  snapshot obs_auditor by sa_csrf {
    subject g: CsrfGuard by sa_csrf @ "src/csrf.ts:1-1" {
      has_cors_header = true by sa_csrf @ "src/csrf.ts:1-1";
      blocks_cross_site = false by llm_auditor @ "src/csrf.ts:1-1";
    }
    subject j: JwtConfig by sa_jwt @ "src/jwt.ts:1-1" {
      algo = "RS256";
    }
    candidate j.algo = "none" by llm_jwt_bad;
  }

  snapshot obs_arch by sa_csrf {
    subject g: CsrfGuard by sa_csrf @ "src/csrf.ts:1-1" {
      has_cors_header = true by sa_csrf @ "src/csrf.ts:1-1";
      blocks_cross_site = true by llm_arch @ "src/csrf.ts:1-1";
    }
    subject j: JwtConfig by sa_jwt @ "src/jwt.ts:1-1" {
      algo = "RS256";
    }
  }

  snapshot obs_qa by sa_csrf {
    subject g: CsrfGuard by sa_csrf @ "src/csrf.ts:1-1" {
      has_cors_header = true by sa_csrf @ "src/csrf.ts:1-1";
      blocks_cross_site = false by llm_qa @ "src/csrf.ts:1-1";
    }
    subject j: JwtConfig by sa_jwt @ "src/jwt.ts:1-1" {
      algo = "RS256";
    }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;
    assert_eq!(parse_env(&cli(&ws, &["fmt"]))?.exit_code, 0);
    assert_eq!(parse_env(&cli(&ws, &["lock"]))?.exit_code, 0);

    // 1. 全員一致の 2 観測者比較 -> Established (exit 0)
    let cmp_ok = parse_env(&cli(&ws, &["triage", "--compare", "obs_auditor", "obs_qa"]))?;
    assert_eq!(
        cmp_ok.exit_code, 0,
        "agreed observers must pass: {cmp_ok:?}"
    );
    assert_eq!(cmp_ok.verdict, Verdict::Established);

    // 2. 判定反転を含む 3 観測者比較 -> Refuted (exit 1), flips_verdict=true, candidates あり
    let cmp_flip = parse_env(&cli(
        &ws,
        &["triage", "--compare", "obs_auditor", "obs_arch", "obs_qa"],
    ))?;
    assert_eq!(
        cmp_flip.exit_code, 1,
        "disputed observers must refute: {cmp_flip:?}"
    );
    assert_eq!(cmp_flip.verdict, Verdict::Refuted);
    let has_flip_finding = cmp_flip.findings.iter().any(|f| {
        f.detail
            .as_obj("d")
            .ok()
            .and_then(|o| o.get("flips_verdict"))
            == Some(&WireJson::Bool(true))
    });
    assert!(
        has_flip_finding,
        "#8590 triage --compare must flag verdict-flipping disputed slot: {:?}",
        cmp_flip.findings
    );
    assert!(
        !cmp_flip.candidates.is_empty(),
        "#8590 triage --compare must produce adoptable candidates"
    );
    let cmp_handle = cmp_flip.handle.as_deref().expect("triage compare handle");

    // 3. Text 型 candidate の MUS 分離（undetermined にならず Refuted + MUS 返却）
    let tri_text = parse_env(&cli(
        &ws,
        &[
            "triage",
            "--snapshot",
            "obs_auditor",
            "--target",
            "L90.jwt_rs256",
        ],
    ))?;
    assert_eq!(
        tri_text.exit_code, 1,
        "#8590 Text candidate conflict must triage cleanly (not undetermined): {tri_text:?}"
    );
    assert_eq!(tri_text.verdict, Verdict::Refuted);
    assert!(
        tri_text
            .findings
            .iter()
            .any(|f| f.code == FindingCode::Domain(DomainFindingCode::MultisourceConflict)),
        "#8590 Text candidate triage must report MUS conflict: {:?}",
        tri_text.findings
    );

    // 4. record --adopt で人間採択候補を `observed via human_adopted` へ昇格記録 → fmt/lock/verify 整合
    let adopt_out = parse_env(&cli(
        &ws,
        &[
            "record",
            "--map",
            "maps/m.archmap",
            "--adopt",
            &format!("{cmp_handle}#0"),
            "--snapshot",
            "v_adopted",
            "--extends",
            "obs_arch",
            "--origin",
            "human_decided",
        ],
    ))?;
    assert_eq!(
        adopt_out.exit_code, 0,
        "record --adopt failed: {adopt_out:?}"
    );
    assert_eq!(parse_env(&cli(&ws, &["fmt", "--check"]))?.exit_code, 0);
    assert_eq!(parse_env(&cli(&ws, &["lock", "--check"]))?.exit_code, 0);
    // 採択候補 #0 は obs_auditor (blocks_cross_site = false) なので v_adopted は REFUTED へ収束する
    let ver_adopted = parse_env(&cli(&ws, &["verify", "--snapshot", "v_adopted"]))?;
    assert_eq!(ver_adopted.exit_code, 1);
    let map_text = fs::read_to_string(ws.root.join("maps/m.archmap"))?;
    assert!(
        map_text.contains("via human_adopted"),
        "#8590 record --adopt must record `via human_adopted` provenance"
    );

    // 5. 失敗ケース（1 スナップショット・未存在・--aliases 競合・非 triage ハンドル・範囲外 index・改ざん）
    assert_eq!(
        parse_env(&cli(&ws, &["triage", "--compare", "obs_auditor"]))?.exit_code,
        64
    );
    assert_eq!(
        parse_env(&cli(
            &ws,
            &["triage", "--compare", "obs_auditor", "no_such_snap"]
        ))?
        .exit_code,
        65
    );
    assert_eq!(
        parse_env(&cli(
            &ws,
            &[
                "triage",
                "--compare",
                "obs_auditor",
                "obs_arch",
                "--aliases"
            ]
        ))?
        .exit_code,
        64
    );
    let ver_h = ver_adopted.handle.as_deref().expect("verify handle");
    assert_eq!(
        parse_env(&cli(
            &ws,
            &[
                "record",
                "--map",
                "maps/m.archmap",
                "--adopt",
                ver_h,
                "--snapshot",
                "v_bad_adopt",
            ]
        ))?
        .exit_code,
        65
    );
    assert_eq!(
        parse_env(&cli(
            &ws,
            &[
                "record",
                "--map",
                "maps/m.archmap",
                "--adopt",
                &format!("{cmp_handle}#99"),
                "--snapshot",
                "v_bad_adopt2",
            ]
        ))?
        .exit_code,
        65
    );
    // 改ざんされた triage ハンドルを --adopt へ渡した場合は exit 65 で fail-closed 拒否
    let handle_file = ws.root.join(format!(".archsig/store/{cmp_handle}.json"));
    let orig_handle_json = fs::read_to_string(&handle_file)?;
    fs::write(
        &handle_file,
        orig_handle_json.replace("obs_auditor", "tampered_obs"),
    )?;
    assert_eq!(
        parse_env(&cli(
            &ws,
            &[
                "record",
                "--map",
                "maps/m.archmap",
                "--adopt",
                &format!("{cmp_handle}#0"),
                "--snapshot",
                "v_bad_adopt_tampered",
            ]
        ))?
        .exit_code,
        65
    );
    fs::write(&handle_file, orig_handle_json)?;

    // 6. Minor-1 回帰: 通常 triage（非 --compare）ハンドルから `--extends` 省略で record --adopt でき、競合 candidate が除去される
    let tri_text_fresh = parse_env(&cli(
        &ws,
        &[
            "triage",
            "--snapshot",
            "obs_auditor",
            "--target",
            "L90.jwt_rs256",
        ],
    ))?;
    assert_eq!(tri_text_fresh.exit_code, 1);
    let tri_text_h = tri_text_fresh
        .handle
        .as_deref()
        .expect("triage text handle");
    let adopt_normal = parse_env(&cli(
        &ws,
        &[
            "record",
            "--map",
            "maps/m.archmap",
            "--adopt",
            &format!("{tri_text_h}#0"),
            "--snapshot",
            "v_text_adopted",
            "--origin",
            "human_jwt_ok",
        ],
    ))?;
    assert_eq!(
        adopt_normal.exit_code, 0,
        "Minor-1 record --adopt without --extends must inherit base snapshot: {adopt_normal:?}"
    );
    assert_eq!(parse_env(&cli(&ws, &["fmt", "--check"]))?.exit_code, 0);
    assert_eq!(parse_env(&cli(&ws, &["lock", "--check"]))?.exit_code, 0);
    assert_eq!(
        parse_env(&cli(
            &ws,
            &[
                "verify",
                "--snapshot",
                "v_text_adopted",
                "--target",
                "L90.jwt_rs256"
            ]
        ))?
        .exit_code,
        0
    );

    // 7. Major-2 回帰: 同一 subject 上の 2 つの Text 候補フィールド比較 `c.primary == c.backup` で
    //    座標別 text_codecs のインデックス番号誤等置（偽 Established / 偽 Refuted）を起こさないこと
    let ws_t2 = TempWs::new("iss8590_two_text_eq")?;
    ws_t2.write("src/pair.ts", "export const P = 'beta';\n")?;
    let t2_schema = r#"
schema TwoText version 1 {
  entity Pair "two text fields" {
    primary: Text "primary alg";
    backup: Text "backup alg";
  }
}
"#;
    let t2_law = r#"
law TwoTextLaw using TwoText {
  invariant required same_alg(p: Pair) { p.primary == p.backup }
}
"#;
    let t2_map = r#"
archmap TwoTextMap using TwoText {
  origin sa observed via static_analysis @ "src/pair.ts:1-1";
  origin llm1 proposed via llm_candidate @ "src/pair.ts:1-1";
  origin llm2 proposed via llm_candidate @ "src/pair.ts:1-1";
  snapshot s_mismatch by sa {
    subject p: Pair by sa @ "src/pair.ts:1-1" {
      primary = "alpha";
      backup = "beta";
    }
    candidate p.primary = "beta" by llm1;
    candidate p.backup = "gamma" by llm2;
  }
}
"#;
    ws_t2.setup_ws(t2_schema, t2_law, t2_map)?;
    assert_eq!(parse_env(&cli(&ws_t2, &["lock"]))?.exit_code, 0);
    // primary codec: ["alpha"->0, "beta"->1], backup codec: ["beta"->0, "gamma"->1]
    // もしインデックス 0==0 を誤等置すると (alpha, beta) が偽 Established になるが、正しくは Refuted (conflict) でなければならない
    let tri_t2 = parse_env(&cli(&ws_t2, &["triage", "--snapshot", "s_mismatch"]))?;
    assert_eq!(
        tri_t2.exit_code, 1,
        "Major-2 two-Text equality must NOT falsely establish (alpha[0] == beta[0]): {tri_t2:?}"
    );
    assert_eq!(tri_t2.verdict, Verdict::Refuted);

    // 8. Major-5 回帰: `triage --compare S1 S2 --locked` で 2 番目スナップショットのソースが陳腐化していれば exit 65 で拒否
    let ws_lk = TempWs::new("iss8590_compare_locked")?;
    ws_lk.write("src/a.ts", "export const A = 1;\n")?;
    ws_lk.write("src/b.ts", "export const B = 1;\n")?;
    let lk_schema = r#"
schema LkSch version 1 {
  entity Flag "flag" { ok: Bool "ok"; }
}
"#;
    let lk_law = r#"
law LkLaw using LkSch {
  invariant required is_ok(f: Flag) { f.ok }
}
"#;
    let lk_map = r#"
archmap LkMap using LkSch {
  origin oa observed via static_analysis @ "src/a.ts:1-1";
  origin ob observed via static_analysis @ "src/b.ts:1-1";
  snapshot s1 by oa {
    subject f: Flag by oa @ "src/a.ts:1-1" { ok = true; }
  }
  snapshot s2 by ob {
    subject f: Flag by ob @ "src/b.ts:1-1" { ok = true; }
  }
  snapshot s_missing by oa {
    subject f: Flag by oa @ "src/a.ts:1-1" {}
  }
}
"#;
    ws_lk.setup_ws(lk_schema, lk_law, lk_map)?;
    assert_eq!(parse_env(&cli(&ws_lk, &["lock"]))?.exit_code, 0);
    // Minor-2 回帰: Established (s1) vs Undetermined (s_missing) でも flips_verdict=true を検出する
    let cmp_eu = parse_env(&cli(&ws_lk, &["triage", "--compare", "s1", "s_missing"]))?;
    assert_eq!(
        cmp_eu.exit_code, 1,
        "Established vs Undetermined must refute"
    );
    assert!(
        cmp_eu.findings.iter().any(|f| {
            f.detail
                .as_obj("d")
                .ok()
                .and_then(|o| o.get("flips_verdict"))
                == Some(&WireJson::Bool(true))
        }),
        "Minor-2 Established vs Undetermined must set flips_verdict=true: {:?}",
        cmp_eu.findings
    );
    // s2 側の src/b.ts のみを改変して --locked 実行 -> exit 65
    ws_lk.write("src/b.ts", "export const B = 999;\n")?;
    assert_eq!(
        parse_env(&cli(
            &ws_lk,
            &["--locked", "triage", "--compare", "s1", "s2"]
        ))?
        .exit_code,
        65,
        "Major-5 --locked must detect staleness in second compared snapshot"
    );

    // 9. R2 Minor-4 回帰: 3 観測者でスロット別多数決が単一観測者と異なる合成多数決候補を生成するケース
    let ws_maj3 = TempWs::new("iss8590_majority_synth")?;
    ws_maj3.write("src/m3.ts", "export const M3 = 1;\n")?;
    let maj3_schema = r#"
schema Maj3 version 1 {
  entity Tri "three slots" {
    a: Bool "a";
    b: Bool "b";
    c: Bool "c";
  }
}
"#;
    let maj3_law = r#"
law Maj3Law using Maj3 {
  invariant required all_ok(t: Tri) { t.a and t.b and t.c }
}
"#;
    let maj3_map = r#"
archmap Maj3Map using Maj3 {
  origin o1 observed via llm_candidate @ "src/m3.ts:1-1";
  origin o2 observed via llm_candidate @ "src/m3.ts:1-1";
  origin o3 observed via llm_candidate @ "src/m3.ts:1-1";
  snapshot obs1 by o1 { subject t: Tri by o1 @ "src/m3.ts:1-1" { a = true; b = true; c = false; } }
  snapshot obs2 by o2 { subject t: Tri by o2 @ "src/m3.ts:1-1" { a = true; b = false; c = true; } }
  snapshot obs3 by o3 { subject t: Tri by o3 @ "src/m3.ts:1-1" { a = false; b = true; c = true; } }
}
"#;
    ws_maj3.setup_ws(maj3_schema, maj3_law, maj3_map)?;
    assert_eq!(parse_env(&cli(&ws_maj3, &["lock"]))?.exit_code, 0);
    // 多数決は (T, T, T) で、どの単一観測者 (T,T,F)/(T,F,T)/(F,T,T) とも異なる合成多数決候補が生成される
    let cmp_m3 = parse_env(&cli(
        &ws_maj3,
        &["triage", "--compare", "obs1", "obs2", "obs3"],
    ))?;
    assert_eq!(cmp_m3.exit_code, 1);
    assert!(
        cmp_m3
            .candidates
            .iter()
            .any(|c| c.label.contains("majority")),
        "R2 Minor-4 3-observer synthesized majority candidate must be emitted: {:?}",
        cmp_m3.candidates
    );
    // R3 Minor-6 回帰: `-H` 出力に triage --compare の `WireJson::Obj` 形式 `assignments:` が表示される
    let cmp_m3_h = cli(
        &ws_maj3,
        &["triage", "--compare", "obs1", "obs2", "obs3", "-H"],
    );
    assert_eq!(cmp_m3_h.exit_code, 1);
    assert!(
        cmp_m3_h.stdout.contains("assignments:") && cmp_m3_h.stdout.contains("t.a=true"),
        "R3 Minor-6 -H must display triage --compare assignments: {}",
        cmp_m3_h.stdout
    );

    // 10. R3 Major-1 回帰: open_domain の `complete` 宣言差で verify 判定が反転するスナップショット比較で
    //     偽 Established を返さず Refuted + observer_completeness_disagreement を報告すること
    let ws_od = TempWs::new("iss8590_compare_open_domain")?;
    ws_od.write("src/od.ts", "export const OK = true;\n")?;
    let od_schema = r#"
schema Od90 version 1 {
  entity Node "node" { ok: Bool "ok"; }
}
"#;
    let od_law = r#"
law Od90Law using Od90 {
  invariant required all_nodes_ok() { forall n: Node . n.ok }
}
"#;
    let od_map = r#"
archmap Od90Map using Od90 {
  origin sa observed via static_analysis @ "src/od.ts:1-1";
  snapshot s_complete by sa {
    subject n1: Node by sa @ "src/od.ts:1-1" { ok = true; }
    complete Node by sa;
  }
  snapshot s_incomplete by sa {
    subject n1: Node by sa @ "src/od.ts:1-1" { ok = true; }
  }
}
"#;
    ws_od.setup_ws(od_schema, od_law, od_map)?;
    assert_eq!(parse_env(&cli(&ws_od, &["lock"]))?.exit_code, 0);
    let cmp_od = parse_env(&cli(
        &ws_od,
        &["triage", "--compare", "s_complete", "s_incomplete"],
    ))?;
    assert_eq!(
        cmp_od.exit_code, 1,
        "R3 Major-1 open_domain complete divergence must NOT return false Established: {cmp_od:?}"
    );
    assert!(
        !cmp_od.findings.is_empty(),
        "R3 Major-1 Refuted compare must always emit diagnostic findings: {cmp_od:?}"
    );

    // 11. R4 Major-2 回帰: verify_outcomes (`invariants[*].qname`) の正確な読み取りにより、
    //     inv_a は両スナップショット Established・inv_b のみ Undetermined↔Established のとき
    //     inv_a 側分裂スロットが偽 `flips_verdict: true` にならず、inv_b 側のみ `true` となること
    let ws_fv = TempWs::new("iss8590_flips_verdict_precision")?;
    ws_fv.write("src/fv.ts", "export const X = 1;\n")?;
    let fv_schema = r#"
schema Fv90 version 1 {
  entity Alpha "alpha" { a: Z "a"; }
  entity Beta "beta" { b: Bool "b"; }
}
"#;
    let fv_law = r#"
law Fv90Law using Fv90 {
  invariant required inv_a(x: Alpha) { x.a >= 0 }
  invariant required inv_b(y: Beta) { y.b }
}
"#;
    let fv_map = r#"
archmap Fv90Map using Fv90 {
  origin sa observed via static_analysis @ "src/fv.ts:1-1";
  snapshot s_undef by sa {
    subject ax: Alpha by sa @ "src/fv.ts:1-1" { a = 1; }
    subject by_: Beta by sa @ "src/fv.ts:1-1" {}
  }
  snapshot s_ok by sa {
    subject ax: Alpha by sa @ "src/fv.ts:1-1" { a = 2; }
    subject by_: Beta by sa @ "src/fv.ts:1-1" { b = true; }
  }
}
"#;
    ws_fv.setup_ws(fv_schema, fv_law, fv_map)?;
    assert_eq!(parse_env(&cli(&ws_fv, &["lock"]))?.exit_code, 0);
    let cmp_fv = parse_env(&cli(&ws_fv, &["triage", "--compare", "s_undef", "s_ok"]))?;
    assert_eq!(cmp_fv.exit_code, 1);
    let fv_for = |field: &str| -> Option<bool> {
        cmp_fv.findings.iter().find_map(|f| {
            let obj = f.detail.as_obj("d").ok()?;
            if obj.get("field") == Some(&WireJson::Str(field.to_owned())) {
                match obj.get("flips_verdict") {
                    Some(WireJson::Bool(b)) => Some(*b),
                    _ => None,
                }
            } else {
                None
            }
        })
    };
    assert_eq!(
        fv_for("b"),
        Some(true),
        "R4 Major-2 Beta.b causes Undetermined↔Established flip and must be flips_verdict=true: {:?}",
        cmp_fv.findings
    );
    assert_eq!(
        fv_for("a"),
        Some(false),
        "R4 Major-2 Alpha.a is Established in both snapshots and must NOT be false flips_verdict=true: {:?}",
        cmp_fv.findings
    );

    // 12. R5 Major-1 回帰: `--target` で絞り込んだ triage の minimal_support.payload.assignments に
    //     非対象スロットの候補が混入せず、record --adopt が未審査の llm_candidate 既知値を昇格しないこと
    let ws_scope = TempWs::new("iss8590_triage_target_scope")?;
    ws_scope.write("src/sc.ts", "export const X = 1;\n")?;
    let sc_schema = r#"
schema Sc90 version 1 {
  entity Jwt "jwt" { algo: Text "alg"; }
  entity Port "port" { num: Z "port number"; }
}
"#;
    let sc_law = r#"
law Sc90Law using Sc90 {
  invariant required jwt_ok(j: Jwt) { j.algo == "RS256" }
  invariant required port_ok(p: Port) { p.num == 443 }
}
"#;
    let sc_map = r#"
archmap Sc90Map using Sc90 {
  origin sa observed via static_analysis @ "src/sc.ts:1-1";
  origin llm_obs observed via llm_candidate @ "src/sc.ts:1-1";
  origin llm_prop proposed via llm_candidate @ "src/sc.ts:1-1";
  origin sa_prop proposed via static_analysis @ "src/sc.ts:1-1";
  snapshot v1 by sa {
    subject j: Jwt by sa @ "src/sc.ts:1-1" { algo = "RS256"; }
    subject p: Port by llm_obs @ "src/sc.ts:1-1" { num = 80; }
    candidate j.algo = "none" by llm_prop;
    candidate p.num = 443 by sa_prop;
  }
}
"#;
    ws_scope.setup_ws(sc_schema, sc_law, sc_map)?;
    assert_eq!(parse_env(&cli(&ws_scope, &["fmt"]))?.exit_code, 0);
    assert_eq!(parse_env(&cli(&ws_scope, &["lock"]))?.exit_code, 0);
    let sc_tri = parse_env(&cli(
        &ws_scope,
        &["triage", "--snapshot", "v1", "--target", "Sc90Law.jwt_ok"],
    ))?;
    assert_eq!(sc_tri.exit_code, 1);
    let sc_assigns = sc_tri.candidates[0]
        .payload
        .as_obj("p")?
        .get("assignments")
        .and_then(|v| v.as_obj("a").ok())
        .expect("assignments obj");
    assert!(
        sc_assigns.contains_key("j.algo"),
        "target slot j.algo must be present: {sc_assigns:?}"
    );
    assert!(
        !sc_assigns.contains_key("p.num"),
        "R5 Major-1 non-target slot p.num must NOT leak into minimal_support assignments: {sc_assigns:?}"
    );

    // 13. R8 Major-1 回帰:
    //     (a) `@obs1/s1` vs `@obs2/s1`（自己スナップショット Ref）と Set 要素順違いは意味同値で Established (exit 0)
    //     (b) 3 観測者 Ref 多数決（`@obs1/s1`, `@obs2/s1`, `@obs3/s2`）が 2 対 1 で過半数候補を生成する
    //     (c) `record --adopt` で採用した新スナップショット `v_adopted` に旧スナップショット `@obs1/s1` 参照が漏洩しない
    let ws_r8 = TempWs::new("iss8590_r8_ref_set_semantic_compare")?;
    ws_r8.write("src/r8.ts", "export const R8 = 1;\n")?;
    let r8_schema = r#"
schema R8Sch version 1 {
  entity Node "target node" {
    healthy: Bool "node healthy";
  }
  entity Router "router" {
    target: Ref<Node> "active backend";
    tags: Set<Text> "routing tags";
    weight: Z "weight";
  }
}
"#;
    let r8_law = r#"
law R8Law using R8Sch {
  invariant required route_healthy(r: Router) {
    r.target.healthy and r.weight >= 1
  }
}
"#;
    let r8_map = r#"
archmap R8Map using R8Sch {
  origin sa observed via static_analysis @ "src/r8.ts:1-1";
  snapshot obs1 by sa {
    subject s1: Node by sa @ "src/r8.ts:1-1" { healthy = true; }
    subject s2: Node by sa @ "src/r8.ts:1-1" { healthy = false; }
    subject rt: Router by sa @ "src/r8.ts:1-1" {
      target = @obs1/s1;
      tags = {"a", "b"};
      weight = 1;
    }
  }
  snapshot obs2 by sa {
    subject s1: Node by sa @ "src/r8.ts:1-1" { healthy = true; }
    subject s2: Node by sa @ "src/r8.ts:1-1" { healthy = false; }
    subject rt: Router by sa @ "src/r8.ts:1-1" {
      target = @obs2/s1;
      tags = {"b", "a"};
      weight = 1;
    }
  }
  snapshot obs3 by sa {
    subject s1: Node by sa @ "src/r8.ts:1-1" { healthy = true; }
    subject s2: Node by sa @ "src/r8.ts:1-1" { healthy = false; }
    subject rt: Router by sa @ "src/r8.ts:1-1" {
      target = @obs3/s2;
      tags = {"a", "b"};
      weight = 1;
    }
  }
  snapshot obs4 by sa {
    subject s1: Node by sa @ "src/r8.ts:1-1" { healthy = true; }
    subject s2: Node by sa @ "src/r8.ts:1-1" { healthy = false; }
    subject rt: Router by sa @ "src/r8.ts:1-1" {
      target = @obs4/s1;
      tags = {"only_x"};
      weight = 1;
    }
  }
  snapshot obs5 by sa {
    subject s1: Node by sa @ "src/r8.ts:1-1" { healthy = true; }
    subject s2: Node by sa @ "src/r8.ts:1-1" { healthy = false; }
    subject rt: Router by sa @ "src/r8.ts:1-1" {
      target = @obs5/s1;
      tags = {"b", "a"};
      weight = 2;
    }
  }
}
"#;
    ws_r8.setup_ws(r8_schema, r8_law, r8_map)?;
    assert_eq!(parse_env(&cli(&ws_r8, &["lock"]))?.exit_code, 0);
    // (a) obs1 vs obs2: `@obs1/s1` == `@obs2/s1` かつ `{"a","b"}` == `{"b","a"}` -> Established (exit 0)
    let cmp_eq = parse_env(&cli(&ws_r8, &["triage", "--compare", "obs1", "obs2"]))?;
    assert_eq!(
        cmp_eq.exit_code, 0,
        "R8 Major-1 self-snapshot Ref and Set order must be semantically equal (exit 0): {cmp_eq:?}"
    );
    assert_eq!(cmp_eq.verdict, Verdict::Established);

    // (b) 意味重複排除: obs1 (`@obs1/s1`) + obs2 (`@obs2/s1`) vs obs3 (`@obs3/s2`) -> 2 候補
    let cmp_dedup = parse_env(&cli(
        &ws_r8,
        &["triage", "--compare", "obs1", "obs2", "obs3"],
    ))?;
    assert_eq!(cmp_dedup.exit_code, 1);
    assert_eq!(
        cmp_dedup.candidates.len(),
        2,
        "obs1 & obs2 must deduplicate as semantically identical Ref candidate, leaving 2 candidates: {:?}",
        cmp_dedup.candidates
    );
    // (c) 3 観測者多数決合成: obs4=(s1,{"only_x"},1), obs5=(s1,{"b","a"},2), obs3=(s2,{"a","b"},1)
    //     -> majority_vote=(s1,{"a","b"},1) が既存 3 観測者のいずれとも異なる第 4 候補として生成される
    let cmp_maj = parse_env(&cli(
        &ws_r8,
        &["triage", "--compare", "obs4", "obs5", "obs3"],
    ))?;
    assert_eq!(cmp_maj.exit_code, 1);
    assert!(
        cmp_maj.candidates.iter().any(|c| {
            c.payload.as_obj("p").ok().and_then(|p| p.get("consensus"))
                == Some(&WireJson::Str("majority_vote".to_owned()))
        }),
        "R8 Major-1 3-observer Ref+Set majority_vote candidate must be synthesized: {:?}",
        cmp_maj.candidates
    );
    let r8_maj_idx = cmp_maj
        .candidates
        .iter()
        .position(|c| {
            c.payload.as_obj("p").ok().and_then(|p| p.get("consensus"))
                == Some(&WireJson::Str("majority_vote".to_owned()))
        })
        .expect("majority_vote index");
    let r8_h = cmp_maj
        .handle
        .as_deref()
        .expect("r8 triage compare majority handle");

    // (d) `record --adopt` 時に旧スナップショット `@obs4/s1` ではなく自己参照 `s1` として記録される
    let adopt_r8 = parse_env(&cli(
        &ws_r8,
        &[
            "record",
            "--map",
            "maps/m.archmap",
            "--adopt",
            &format!("{r8_h}#{r8_maj_idx}"),
            "--snapshot",
            "v_adopted",
            "--extends",
            "obs3",
            "--origin",
            "human_r8",
        ],
    ))?;
    assert_eq!(
        adopt_r8.exit_code, 0,
        "record --adopt for Ref candidate failed: {adopt_r8:?}"
    );
    let map_after_r8 = fs::read_to_string(ws_r8.root.join("maps/m.archmap"))?;
    let adopted_section = map_after_r8
        .split("snapshot v_adopted")
        .nth(1)
        .expect("v_adopted section must exist");
    assert!(
        !adopted_section.contains("@obs4/")
            && !adopted_section.contains("@obs5/")
            && !adopted_section.contains("@obs3/")
            && adopted_section.contains("target = s1"),
        "R8 Major-1 record --adopt must write self-snapshot ref `target = s1` without leaking `@obs*/`:\n{adopted_section}"
    );
    let ver_r8_adopted = parse_env(&cli(&ws_r8, &["verify", "--snapshot", "v_adopted"]))?;
    assert_eq!(
        ver_r8_adopted.exit_code, 0,
        "verify on v_adopted must pass: {ver_r8_adopted:?}"
    );
    Ok(())
}
