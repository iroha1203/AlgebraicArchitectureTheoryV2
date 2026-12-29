//! Round 9 QA Issues #8564–#8567 回帰テスト群。

use crate::common;

use archsig_ir::{NextAction, Verdict};
use common::{TRes, TempWs, cli, parse_env};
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
fn issue_8565_compose_merge_law_module() -> TRes {
    let ws = TempWs::new("iss8565_compose_law_module")?;
    let schema = r#"
schema S65 version 1 {
  entity Sys "sys" {
    x1: Q "x1";
    x2: Q "x2";
    x3: Q "x3";
    x4: Q "x4";
  }
}
"#;
    let law_base = r#"
law Base using S65 {
  invariant required sum_cap(s: Sys) { s.x1 + s.x2 + s.x3 + s.x4 <= 3 }
}
"#;
    let law_prs = r#"
law PR1 using S65 {
  invariant required pr1_goal(s: Sys) { s.x1 == 1 }
  change edit_x1(s: Sys, d: Q) {
    allow s.x1 = s.x1 + d;
  }
}
law PR2 using S65 {
  invariant required pr2_goal(s: Sys) { s.x2 == 1 }
  change edit_x2(s: Sys, d: Q) {
    allow s.x2 = s.x2 + d;
  }
}
law PR3 using S65 {
  invariant required pr3_goal(s: Sys) { s.x3 == 1 }
  change edit_x3(s: Sys, d: Q) {
    allow s.x3 = s.x3 + d;
  }
}
law PR4 using S65 {
  invariant required pr4_goal(s: Sys) { s.x4 == 1 }
  change edit_x4(s: Sys, d: Q) {
    allow s.x4 = s.x4 + d;
  }
}
"#;
    let map = r#"
archmap M65 using S65 {
  origin o0 specification via human_adopted note "seed";
  snapshot v0 by o0 {
    subject s0: Sys {
      x1 = 0;
      x2 = 0;
      x3 = 0;
      x4 = 0;
    }
  }
}
"#;
    ws.write(
        "archsig.workspace",
        r#"
workspace W65 {
  root ".";
  schemas ["schemas/s.atoms"];
  laws ["laws/base.law", "laws/prs.law"];
  maps ["maps/m.archmap"];
  default_snapshot v0;
}
"#,
    )?;
    ws.write("schemas/s.atoms", schema)?;
    ws.write("laws/base.law", law_base)?;
    ws.write("laws/prs.law", law_prs)?;
    ws.write("maps/m.archmap", map)?;

    // 1. help に --law-module が含まれること
    let help = cli(&ws, &["compose", "--help"]);
    assert_eq!(help.exit_code, 0);
    assert!(
        help.stdout.contains("--law-module"),
        "compose --help missing --law-module: {}",
        help.stdout
    );

    // 2. 各 PR を --law-module PR_i で独立求解（同一ワークスペース統一 ir_digest）
    let mut handles = Vec::new();
    for (mod_name, ch_name) in [
        ("PR1", "PR1.edit_x1"),
        ("PR2", "PR2.edit_x2"),
        ("PR3", "PR3.edit_x3"),
        ("PR4", "PR4.edit_x4"),
    ] {
        let sol = parse_env(&cli(
            &ws,
            &[
                "solve",
                "--change",
                ch_name,
                "--law-module",
                mod_name,
                "--snapshot",
                "v0",
            ],
        ))?;
        assert_eq!(sol.exit_code, 0, "solve {mod_name} failed: {sol:?}");
        handles.push(format!("{}#0", sol.handle.expect("solve handle")));
    }

    // 3. 2 枝合流: --law-module Base のみで評価すると x1+x2 = 2 <= 3 で Established (exit 0)
    //    （--law-module なしだと PR3/PR4 の goal 未達で Refuted になるが、Base 指定なら成功する）
    let merge_2 = parse_env(&cli(
        &ws,
        &[
            "compose",
            "--merge",
            &handles[0],
            &handles[1],
            "--law-module",
            "Base",
        ],
    ))?;
    assert_eq!(
        merge_2.exit_code, 0,
        "#8565 2-way merge --law-module Base must succeed: {merge_2:?}"
    );
    assert_eq!(merge_2.verdict, Verdict::Established);

    // 4. 4 枝 Borromean 合流: 1+1+1+1 = 4 > 3 で Base.sum_cap に違反 -> Refuted (exit 1)
    let merge_4 = parse_env(&cli(
        &ws,
        &[
            "compose",
            "--merge",
            &handles[0],
            &handles[1],
            &handles[2],
            &handles[3],
            "--law-module",
            "Base",
        ],
    ))?;
    assert_eq!(
        merge_4.exit_code, 1,
        "#8565 4-way Borromean merge violating Base must be Refuted (exit 1): {merge_4:?}"
    );
    assert_eq!(merge_4.verdict, Verdict::Refuted);

    // 5. 存在しない --law-module UnknownMod -> fail-closed exit 65
    let merge_unk = cli(
        &ws,
        &[
            "compose",
            "--merge",
            &handles[0],
            &handles[1],
            "--law-module",
            "UnknownMod",
        ],
    );
    assert_eq!(
        merge_unk.exit_code, 65,
        "#8565 unknown --law-module must exit 65: {}",
        merge_unk.stdout
    );
    assert!(
        merge_unk.stdout.contains("unknown_law_module"),
        "stdout={}",
        merge_unk.stdout
    );

    // 6. --merge 以外の compose モードで --law-module 指定 -> exit 64 (conflicting_flags)
    let bad_mode = cli(
        &ws,
        &[
            "compose",
            "--assemble",
            "--snapshots",
            "v0",
            "--law-module",
            "Base",
        ],
    );
    assert_eq!(bad_mode.exit_code, 64, "stdout={}", bad_mode.stdout);
    Ok(())
}

#[test]
fn issue_8566_incremental_verify_equivalence_and_determinism() -> TRes {
    let ws = TempWs::new("iss8566_inc_verify")?;
    let mut schema = String::from("schema S66 version 1 {\n");
    let mut law = String::from("law L66 using S66 {\n");
    let mut map = String::from("archmap M66 using S66 {\n");
    for m in 0..12 {
        ws.write(
            &format!("src/mod_{m}.py"),
            &format!("# mod {m}\nf0 = 10\nf1 = 20\n"),
        )?;
        schema.push_str(&format!(
            "  entity Mod{m} \"m{m}\" {{ f0: Z \"f0\"; f1: Z \"f1\"; }}\n"
        ));
        law.push_str(&format!(
            "  invariant required inv_{m}(x: Mod{m}) {{ x.f0 <= x.f1 }}\n"
        ));
        map.push_str(&format!(
            "  origin sa_{m} observed via static_analysis @ \"src/mod_{m}.py:2-3\";\n"
        ));
    }
    schema.push_str("}\n");
    law.push_str("}\n");
    map.push_str("  snapshot v0 by sa_0 {\n");
    for m in 0..12 {
        map.push_str(&format!(
            "    subject s_{m}: Mod{m} by sa_{m} @ \"src/mod_{m}.py:2-3\" {{ f0 = 10; f1 = 20; }}\n"
        ));
    }
    map.push_str("  }\n}\n");
    ws.setup_ws(&schema, &law, &map)?;
    assert_eq!(parse_env(&cli(&ws, &["lock"]))?.exit_code, 0);

    // 複数の履歴 verify ハンドルを作成
    for rev in 1..=5 {
        ws.write(
            "src/mod_0.py",
            &format!("# mod 0 r{rev}\nf0 = {rev}\nf1 = 20\n"),
        )?;
        assert_eq!(
            parse_env(&cli(
                &ws,
                &[
                    "record",
                    "--map",
                    "maps/m.archmap",
                    "--snapshot",
                    "v0",
                    "--origin",
                    "sa_0",
                    "--at",
                    "src/mod_0.py:2-3",
                    "--set",
                    &format!("s_0.f0={rev}"),
                ],
            ))?
            .exit_code,
            0
        );
        assert_eq!(
            parse_env(&cli(&ws, &["verify", "--snapshot", "v0", "--no-cache"]))?.exit_code,
            0
        );
    }

    // 1 ファイル変更 -> diff --impact -> verify --from-diff (--jobs 1 vs 4 決定論一致 + フル一致)
    ws.write("src/mod_0.py", "# mod 0 ok\nf0 = 15\nf1 = 20\n")?;
    assert_eq!(
        parse_env(&cli(
            &ws,
            &[
                "record",
                "--map",
                "maps/m.archmap",
                "--snapshot",
                "v0",
                "--origin",
                "sa_0",
                "--at",
                "src/mod_0.py:2-3",
                "--set",
                "s_0.f0=15",
            ],
        ))?
        .exit_code,
        0
    );
    let diff = parse_env(&cli(
        &ws,
        &[
            "diff",
            "--impact",
            "--changed",
            "src/mod_0.py",
            "--no-cache",
        ],
    ))?;
    assert_eq!(diff.exit_code, 0);
    let h_imp = diff.handle.expect("diff handle");

    let inc_j1 = cli(
        &ws,
        &[
            "verify",
            "--from-diff",
            &h_imp,
            "--snapshot",
            "v0",
            "--no-cache",
            "--jobs",
            "1",
        ],
    );
    let inc_j4 = cli(
        &ws,
        &[
            "verify",
            "--from-diff",
            &h_imp,
            "--snapshot",
            "v0",
            "--no-cache",
            "--jobs",
            "4",
        ],
    );
    assert_eq!(inc_j1.exit_code, 0, "inc_j1={}", inc_j1.stdout);
    assert_eq!(
        inc_j1.stdout, inc_j4.stdout,
        "#8566 verify --from-diff --jobs 1 vs 4 must be byte-identical"
    );

    // 違反混入ケース: フル verify と同一の違反 (exit 1) を検出すること
    ws.write("src/mod_0.py", "# mod 0 viol\nf0 = 99\nf1 = 20\n")?;
    assert_eq!(
        parse_env(&cli(
            &ws,
            &[
                "record",
                "--map",
                "maps/m.archmap",
                "--snapshot",
                "v0",
                "--origin",
                "sa_0",
                "--at",
                "src/mod_0.py:2-3",
                "--set",
                "s_0.f0=99",
            ],
        ))?
        .exit_code,
        0
    );
    let diff_v = parse_env(&cli(
        &ws,
        &[
            "diff",
            "--impact",
            "--changed",
            "src/mod_0.py",
            "--no-cache",
        ],
    ))?;
    let h_imp_v = diff_v.handle.expect("diff viol handle");
    let full_v = parse_env(&cli(&ws, &["verify", "--snapshot", "v0", "--no-cache"]))?;
    let inc_v = parse_env(&cli(
        &ws,
        &[
            "verify",
            "--from-diff",
            &h_imp_v,
            "--snapshot",
            "v0",
            "--no-cache",
        ],
    ))?;
    assert_eq!(full_v.exit_code, 1);
    assert_eq!(inc_v.exit_code, 1, "#8566 violation must not be missed");
    assert_eq!(full_v.findings.len(), inc_v.findings.len());
    assert_eq!(full_v.findings[0].code, inc_v.findings[0].code);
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
