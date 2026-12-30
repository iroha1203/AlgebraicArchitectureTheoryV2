//! `diff`（`--changed-diff` ハンク解析・ヘッダファンアウト）および `-H` 人間可読出力・`explain`・`next_actions` 領域 E2E テスト。

use crate::common::fixtures::write_two_invariant_workspace;
use crate::common::{TRes, TempWs, cli, contains_japanese, parse_env};
use archsig_ir::{DomainFindingCode, FindingCode, NextAction, Verdict, WireJsonExt};
use std::fs;

#[test]
fn g2_human_suggested_locations_and_why_not_surface_dsl_no_triple_output() -> TRes {
    let ws = TempWs::new("g2_locs_and_whynot")?;
    ws.write(
        "src/account.rs",
        "pub struct Account { pub balance: i64, pub limit: i64 }\n",
    )?;
    ws.write(
        "archsig.workspace",
        r#"workspace UxCheck {
  root ".";
  schemas ["schemas/acc.atoms"];
  laws ["laws/acc.law"];
  maps ["maps/acc.archmap"];
  default_snapshot s0;
}
"#,
    )?;
    ws.write(
        "schemas/acc.atoms",
        r#"schema Acc version 1 {
  entity Account "account" {
    balance: Z "balance";
    limit: Z "limit";
  }
}
"#,
    )?;
    ws.write(
        "laws/acc.law",
        r#"law AccLaw using Acc {
  invariant required within_limit(a: Account) {
    a.balance <= a.limit
  }

  change raise_balance(a: Account, delta: Z) {
    allow a.balance = a.balance + delta;
    goal a.balance == 100;
  }
}
"#,
    )?;
    ws.write(
        "maps/acc.archmap",
        r#"archmap AccMap using Acc {
  origin src_acc observed via static_analysis @ "src/account.rs:1-1";
  snapshot s0 by src_acc {
    subject a1: Account by src_acc {
      balance = 10 by src_acc;
      limit = missing;
    }
  }
  snapshot s_full by src_acc {
    subject a1: Account by src_acc {
      balance = 10 by src_acc;
      limit = 50 by src_acc;
    }
  }
}
"#,
    )?;
    assert_eq!(cli(&ws, &["lock"]).exit_code, 0);

    // 1. `-H` で欠測スロットおよび `RecordObservation` の `suggested_locations` (`path:L1-L2`) が出力される。
    let ver_h = cli(&ws, &["-H", "verify", "--snapshot", "s0"]);
    assert_eq!(ver_h.exit_code, 2);
    assert!(
        ver_h.stdout.contains("Missing Slots"),
        "expected Missing Slots:\n{}",
        ver_h.stdout
    );
    assert!(
        ver_h.stdout.contains("at src/account.rs:1-1"),
        "expected suggested_locations under Missing Slots in -H:\n{}",
        ver_h.stdout
    );

    let plan_h = cli(&ws, &["-H", "plan-obs", "--snapshot", "s0"]);
    assert_eq!(plan_h.exit_code, 0);
    assert!(
        plan_h.stdout.contains("[record_observation]"),
        "expected record_observation:\n{}",
        plan_h.stdout
    );
    assert!(
        plan_h.stdout.contains("at src/account.rs:1-1"),
        "expected suggested_locations under [record_observation] in -H:\n{}",
        plan_h.stdout
    );

    // 2. `solve --why-not -H`: 表面 DSL 表記であり、生 IR AST ダンプや 3 重出力を含まない。
    let wn_h = cli(
        &ws,
        &[
            "-H",
            "solve",
            "--snapshot",
            "s_full",
            "--change",
            "AccLaw.raise_balance",
            "--why-not",
            "a1.balance=20",
        ],
    );
    assert_eq!(wn_h.exit_code, 1);
    assert!(
        wn_h.stdout.contains("a.balance == 100"),
        "expected surface DSL goal expression in why-not -H:\n{}",
        wn_h.stdout
    );
    assert!(
        !wn_h.stdout.contains("@Acc.Account")
            && !wn_h.stdout.contains(":Z)")
            && !wn_h.stdout.contains(":Bool)"),
        "why-not -H must not dump raw IR AST:\n{}",
        wn_h.stdout
    );
    let findings_section = wn_h
        .stdout
        .split("\nFindings (")
        .nth(1)
        .unwrap_or(&wn_h.stdout);
    let goal_occurrences = findings_section.matches("a.balance == 100").count();
    assert_eq!(
        goal_occurrences, 1,
        "goal expression should appear once in Findings block, got {goal_occurrences}:\n{findings_section}"
    );

    Ok(())
}

#[test]
fn g2_human_demangling_expanded_containers_and_explain_drifted() -> TRes {
    let ws = TempWs::new("g2_demangle_explain")?;
    write_two_invariant_workspace(&ws, 10, 2)?;
    assert_eq!(cli(&ws, &["lock"]).exit_code, 0);

    // 1. `verify` を実行し、`explain -H`（一致時）で証跡要約が展開されること & 日本語混在ゼロを確認。
    let v_env = parse_env(&cli(&ws, &["verify"]))?;
    let vh = v_env.handle.as_deref().unwrap().to_owned();

    let exp_json = parse_env(&cli(&ws, &["explain", &vh]))?;
    for f in &exp_json.findings {
        assert!(
            !f.title.contains("観測")
                && !f.title.contains("適用条件")
                && !f.title.contains("バックエンド")
                && !f.title.contains("再評価"),
            "explain finding title must be unified in English: {}",
            f.title
        );
    }

    let exp_h = cli(&ws, &["-H", "explain", &vh]);
    assert_eq!(exp_h.exit_code, 0);
    assert!(
        !exp_h.stdout.contains("object(3 keys:"),
        "explain -H certificate summaries should expand inline:\n{}",
        exp_h.stdout
    );
    assert!(
        exp_h.stdout.contains("checked: true"),
        "explain -H section 4 should render human-readable reevaluation:\n{}",
        exp_h.stdout
    );

    // 2. ワークスペースを変更して `ir_sync == "drifted"` にし、`explain` が警告と `next_actions[]` を出すことを確認。
    write_two_invariant_workspace(&ws, 99, 2)?;
    assert_eq!(cli(&ws, &["lock", "--rehash"]).exit_code, 0);
    let exp_drift_json = parse_env(&cli(&ws, &["explain", &vh]))?;
    assert!(
        exp_drift_json.next_actions.iter().any(|a| matches!(
            a,
            NextAction::RunCommand { command, .. } if command == "archsig verify --snapshot s0"
        )),
        "drifted explain must emit next_actions[] to re-run `archsig verify --snapshot s0`: {:?}",
        exp_drift_json.next_actions
    );
    let exp_drift_h = cli(&ws, &["-H", "explain", &vh]);
    assert!(
        exp_drift_h.stdout.contains("WARNING [DRIFTED]"),
        "drifted explain -H must display explicit drift warning:\n{}",
        exp_drift_h.stdout
    );
    assert!(
        exp_drift_h.stdout.contains("Next Actions"),
        "drifted explain -H must render Next Actions:\n{}",
        exp_drift_h.stdout
    );

    // 3. `compose --internal-replace -H`: 内部マングル名 (`ext_Shop_Item_leaked_ext` 等) が `Item.leaked_ext` へ復元され、
    //    小さな配列が `array(1 item(s))` に潰れず直接表示される。
    let ws2 = TempWs::new("g2_demangle_ir")?;
    ws2.write(
        "archsig.workspace",
        r#"workspace ReplCheck {
  root ".";
  schemas ["schemas/shop.atoms"];
  laws ["laws/before.law", "laws/after.law"];
  maps ["maps/shop.archmap"];
  default_snapshot s0;
}
"#,
    )?;
    ws2.write(
        "schemas/shop.atoms",
        r#"schema Shop version 1 {
  entity Item "item" {
    pub_val: Q "public value";
    secret_a: Q "internal a";
    leaked_ext: Q "external value";
  }
}
"#,
    )?;
    ws2.write(
        "laws/before.law",
        r#"law Before using Shop {
  expose public_if(x: Item) {
    reads x.pub_val;
  }
  invariant required rel(x: Item) {
    x.pub_val == x.secret_a
  }
}
"#,
    )?;
    ws2.write(
        "laws/after.law",
        r#"law After using Shop {
  invariant required rel_bad(x: Item) {
    x.pub_val == x.secret_a + x.leaked_ext
  }
}
"#,
    )?;
    ws2.write(
        "maps/shop.archmap",
        r#"archmap ShopMap using Shop {
  origin src specification via static_analysis note "fixture";
  snapshot s0 by src {
    subject i1: Item {
      pub_val = 2;
      secret_a = 2;
      leaked_ext = 0;
    }
  }
}
"#,
    )?;
    let rep_h = cli(
        &ws2,
        &[
            "-H",
            "compose",
            "--internal-replace",
            "--expose",
            "Before.public_if",
            "--before-law",
            "Before",
            "--after-law",
            "After",
        ],
    );
    assert_eq!(
        rep_h.exit_code, 2,
        "compose --internal-replace output:\nstdout={}\nstderr={}",
        rep_h.stdout, rep_h.stderr
    );
    assert!(
        !rep_h.stdout.contains("ext_Shop_Item_secret_a")
            && !rep_h.stdout.contains("ext_Shop_Item_leaked_ext")
            && !rep_h.stdout.contains("s_Shop_Item_pub_val"),
        "internal mangled names must be demangled in -H:\n{}",
        rep_h.stdout
    );
    assert!(
        !rep_h.stdout.contains("array(1 item(s))"),
        "small arrays must expand inline instead of array(1 item(s)):\n{}",
        rep_h.stdout
    );
    assert!(
        rep_h.stdout.contains("Item.secret_a"),
        "expected demangled `Item.secret_a` in -H:\n{}",
        rep_h.stdout
    );

    Ok(())
}

#[test]
fn g2_cleanups_tags_init_validation_compose_help_typo_and_silence_no_raw_json() -> TRes {
    let ws = TempWs::new("g2_cleanups")?;
    write_two_invariant_workspace(&ws, 10, 2)?;
    assert_eq!(cli(&ws, &["lock"]).exit_code, 0);

    // 1. `help` / `status` / `version` / `init` の `-H` に `[candidate_solution` 誤タグが出ない。
    for args in [
        &["-H", "help"][..],
        &["-H", "status"][..],
        &["-H", "version"][..],
    ] {
        let out = cli(&ws, args);
        assert_eq!(out.exit_code, 0);
        assert!(
            !out.stdout.contains("[candidate_solution"),
            "{args:?} -H must not show [candidate_solution] tag:\n{}",
            out.stdout
        );
    }

    // 厳密に 16 個のトップレベルコマンドを維持していることも検証。
    let help_env = parse_env(&cli(&ws, &["help"]))?;
    let cmds = help_env.findings[0]
        .detail
        .as_obj("help")?
        .get("commands")
        .unwrap()
        .as_arr("commands")?;
    assert_eq!(cmds.len(), 16, "top-level command count must remain 16");

    // 2. `init --name` の不正引数で exit 64 `invalid_workspace_name`（架空の archsig.workspace syntax_error やディレクトリ生成なし）。
    let init_ws = TempWs::new("g2_init_validate")?;
    for bad_name in ["bad-name", "lowercase", "Bool", "123Start"] {
        let sub = init_ws.root.join(format!("dir_{bad_name}"));
        let sub_s = sub.to_string_lossy().to_string();
        let out = cli(&init_ws, &["init", "--name", bad_name, "--dir", &sub_s]);
        assert_eq!(
            out.exit_code, 64,
            "bad --name `{bad_name}` must return exit 64: {}",
            out.stdout
        );
        let env = parse_env(&out)?;
        assert_eq!(env.issues[0].code, "invalid_workspace_name");
        assert!(
            env.issues[0].path.is_none(),
            "CLI usage error must not cite a phantom archsig.workspace path: {:?}",
            env.issues[0]
        );
        assert!(
            !sub.exists(),
            "failed init --name must not create target directory"
        );
    }
    let ok_sub = init_ws.root.join("good_ws");
    let ok_sub_s = ok_sub.to_string_lossy().to_string();
    let ok_init = cli(
        &init_ws,
        &["-H", "init", "--name", "ValidWs", "--dir", &ok_sub_s],
    );
    assert_eq!(ok_init.exit_code, 0);
    assert!(!ok_init.stdout.contains("[candidate_solution"));

    // 3. `compose --help -H` の必須／任意フラグ表記修正（`visibility` は `--change DECL` 必須、`assemble` は `--snapshots` 必須）。
    let comp_help = cli(&ws, &["-H", "help", "compose"]);
    assert_eq!(comp_help.exit_code, 0);
    assert!(
        comp_help
            .stdout
            .contains("--visibility --expose DECL... --change DECL [--snapshot ID]"),
        "compose --help must mark --change DECL required for visibility:\n{}",
        comp_help.stdout
    );
    assert!(
        comp_help.stdout.contains(
            "--assemble --snapshots S1,S2... (--correspondence DECL... | --join L==R...)"
        ),
        "compose --help must mark --snapshots and (--correspondence | --join) required for assemble:\n{}",
        comp_help.stdout
    );

    // 4. `verify --all-words --dual-probe`: typo `一次非減性` が消え `一次非被約性` になっている。
    let ws_dual = TempWs::new("g2_dual_typo")?;
    ws_dual.write(
        "archsig.workspace",
        r#"workspace DualTypo {
  root ".";
  schemas ["schemas/d.atoms"];
  laws ["laws/d.law"];
  maps ["maps/d.archmap"];
  default_snapshot s0;
}
"#,
    )?;
    ws_dual.write(
        "schemas/d.atoms",
        r#"schema D version 1 {
  entity Counter "counter" { x: Q "x"; }
}
"#,
    )?;
    ws_dual.write(
        "laws/d.law",
        r#"law DLaw using D {
  operation bump(c: Counter) {
    c.x' = c.x + 1;
  }
  invariant required quad_zero(c: Counter) {
    c.x * c.x == 0
  }
}
"#,
    )?;
    ws_dual.write(
        "maps/d.archmap",
        r#"archmap DMap using D {
  origin src specification via static_analysis note "fixture";
  snapshot s0 by src {
    subject c0: Counter {
      x = 0;
    }
  }
}
"#,
    )?;
    let dual_out = cli(&ws_dual, &["verify", "--all-words", "--dual-probe"]);
    let dual_env = parse_env(&dual_out)?;
    assert_eq!(dual_env.verdict, Verdict::Refuted);
    let dual_titles: Vec<&str> = dual_env.findings.iter().map(|f| f.title.as_str()).collect();
    assert!(
        dual_titles.iter().all(|t| !t.contains("一次非減性")),
        "typo 一次非減性 must not appear: {dual_titles:?}"
    );
    assert!(
        dual_titles.iter().any(|t| t.contains("一次非被約性")),
        "expected 一次非被約性 in dual probe finding: {dual_titles:?}"
    );

    // 5. 非線形 Q 点存在の `SilenceReason` が生 JSON (`{"kind":` 等) を埋め込まず平文で出力される。
    let ws_nl = TempWs::new("g2_silence_plain")?;
    ws_nl.write(
        "archsig.workspace",
        r#"workspace NlPlain {
  root ".";
  schemas ["schemas/nl.atoms"];
  laws ["laws/nl.law"];
  maps ["maps/nl.archmap"];
  default_snapshot s0;
}
"#,
    )?;
    ws_nl.write(
        "schemas/nl.atoms",
        r#"schema Nl version 1 {
  entity Node "node" { x: Q "x"; }
}
"#,
    )?;
    ws_nl.write(
        "laws/nl.law",
        r#"law NlLaw using Nl {
  invariant required curve(n: Node) {
    n.x * n.x + 1 == 0
  }
  change move(n: Node, v: Q) {
    allow n.x = v;
  }
}
"#,
    )?;
    ws_nl.write(
        "maps/nl.archmap",
        r#"archmap NlMap using Nl {
  origin src specification via static_analysis note "fixture";
  snapshot s0 by src {
    subject n1: Node { x = 0; }
  }
}
"#,
    )?;
    let nl_out = cli(&ws_nl, &["-H", "solve", "--change", "NlLaw.move"]);
    assert_eq!(nl_out.exit_code, 2);
    assert!(
        !nl_out.stdout.contains("{\"kind\":") && !nl_out.stdout.contains("{\"detail\":"),
        "SilenceReason error string must not embed raw JSON:\n{}",
        nl_out.stdout
    );

    Ok(())
}

#[test]
fn g2_r1_audit_english_explain_demangle_guard_drifted_flags_compose_merge_and_implies() -> TRes {
    let ws = TempWs::new("g2_r1_audit")?;
    write_two_invariant_workspace(&ws, 10, 2)?;
    ws.write("src/ext_Http_client.rs", "pub fn client() {}\n")?;
    assert_eq!(cli(&ws, &["lock"]).exit_code, 0);

    // Major-3: `explain` JSON (`backend_reasons` 含む) および `-H` 全文に日本語文字が混在しない。
    let v_snap = parse_env(&cli(&ws, &["verify", "--snapshot", "s0"]))?;
    let vh = v_snap.handle.as_deref().unwrap().to_owned();
    let exp_json_out = cli(&ws, &["explain", &vh]);
    assert_eq!(exp_json_out.exit_code, 0);
    assert!(
        !contains_japanese(&exp_json_out.stdout),
        "explain JSON must not mix Japanese into backend_reasons/findings:\n{}",
        exp_json_out.stdout
    );
    let exp_h = cli(&ws, &["-H", "explain", &vh]);
    assert_eq!(exp_h.exit_code, 0);
    assert!(
        !contains_japanese(&exp_h.stdout),
        "explain -H must not mix Japanese into output:\n{}",
        exp_h.stdout
    );

    // Minor-2: drifted `verify --snapshot s0` の再実行コマンドに `--snapshot s0` が引き継がれる。
    write_two_invariant_workspace(&ws, 20, 2)?;
    assert_eq!(cli(&ws, &["lock", "--rehash"]).exit_code, 0);
    let exp_drift = parse_env(&cli(&ws, &["explain", &vh]))?;
    assert!(
        exp_drift.next_actions.iter().any(|a| matches!(
            a,
            NextAction::RunCommand { command, .. } if command == "archsig verify --snapshot s0"
        )),
        "drifted explain must preserve --snapshot s0 in next_actions: {:?}",
        exp_drift.next_actions
    );

    // Minor-1: ファイルパス `src/ext_Http_client.rs` が `-H` デマングルで破壊されない。
    let diff_h = cli(
        &ws,
        &[
            "-H",
            "diff",
            "--impact",
            "--changed",
            "src/ext_Http_client.rs",
        ],
    );
    assert_eq!(diff_h.exit_code, 0);
    assert!(
        diff_h.stdout.contains("src/ext_Http_client.rs"),
        "path-like `src/ext_Http_client.rs` must not be corrupted by demangler:\n{}",
        diff_h.stdout
    );

    // Minor-3: `help compose -H` が `--merge` の 3 つの入力形態（H1 H2... | --expose ... | --correspondence ...）を正確に表記する。
    let comp_help = cli(&ws, &["-H", "help", "compose"]);
    assert_eq!(comp_help.exit_code, 0);
    assert!(
        comp_help.stdout.contains(
            "--merge (H1 H2... [--correspondence DECL]... | --expose E1,E2,E3... [--correspondence DECL]... | --correspondence DECL...)"
        ),
        "compose --merge help must document all three valid merge forms:\n{}",
        comp_help.stdout
    );

    // Minor-4: `solve --why-not -H` の `implies` 表面構文が `implies` キーワードで出力される（`==>` にならない）。
    let wn_ws = TempWs::new("g2_r1_implies")?;
    wn_ws.write(
        "archsig.workspace",
        r#"workspace ImpWs {
  root ".";
  schemas ["schemas/i.atoms"];
  laws ["laws/i.law"];
  maps ["maps/i.archmap"];
  default_snapshot s0;
}
"#,
    )?;
    wn_ws.write(
        "schemas/i.atoms",
        r#"schema I version 1 {
  entity Account "acc" {
    tier: Z "tier";
    balance: Z "bal";
  }
}
"#,
    )?;
    wn_ws.write(
        "laws/i.law",
        r#"law ILaw using I {
  invariant required cap(a: Account) {
    a.balance <= 50
  }
  change set_bal(a: Account, v: Z) {
    allow a.balance = v;
    goal a.tier >= 1 implies a.balance == 100;
  }
}
"#,
    )?;
    wn_ws.write(
        "maps/i.archmap",
        r#"archmap IMap using I {
  origin src specification via static_analysis note "fixture";
  snapshot s0 by src {
    subject a1: Account {
      tier = 1;
      balance = 10;
    }
  }
}
"#,
    )?;
    let wn_imp = cli(
        &wn_ws,
        &[
            "-H",
            "solve",
            "--change",
            "ILaw.set_bal",
            "--why-not",
            "a1.balance=20",
        ],
    );
    assert_eq!(wn_imp.exit_code, 1, "wn_imp stdout:\n{}", wn_imp.stdout);
    assert!(
        wn_imp
            .stdout
            .contains("a.tier >= 1 implies a.balance == 100"),
        "why-not -H must format implies with DSL keyword `implies`:\n{}",
        wn_imp.stdout
    );
    assert!(
        !wn_imp.stdout.contains("==>"),
        "why-not -H must not emit `==>`:\n{}",
        wn_imp.stdout
    );

    // Minor-1 (R2): top-level finding `detail.path` でも `v_Foo_Bar_baz.rs` のような 3 セグメントパスがデマングル破壊されない。
    ws.write("src/v_Foo_Bar_baz.rs", "pub fn baz() {}\n")?;
    let diff_vpath = cli(
        &ws,
        &[
            "-H",
            "diff",
            "--impact",
            "--changed",
            "src/v_Foo_Bar_baz.rs",
        ],
    );
    assert_eq!(diff_vpath.exit_code, 0);
    assert!(
        diff_vpath.stdout.contains("path=src/v_Foo_Bar_baz.rs")
            && diff_vpath.stdout.contains("`src/v_Foo_Bar_baz.rs`")
            && !diff_vpath.stdout.contains("src/Bar.baz.rs"),
        "title/detail path must not demangle path-like filename:\n{}",
        diff_vpath.stdout
    );

    Ok(())
}

#[test]
fn issue_8589_diff_changed_diff_hunks_and_snapshot_header_fanout() -> TRes {
    let ws = TempWs::new("iss8589_diff_hunk")?;
    let mut lines = Vec::new();
    for i in 1..=40 {
        lines.push(format!("line_{i} = {i}"));
    }
    ws.write("src/multi.py", &(lines.join("\n") + "\n"))?;
    ws.write("src/header.py", "MANIFEST = 1\n")?;
    ws.write("src/only_a.py", "A = 10\n")?;

    let schema = r#"
schema S89 version 1 {
  entity PartA "first section" {
    a: Z "value a";
  }
  entity PartB "second section" {
    b: Z "value b";
  }
  entity WithMissing "entity with unobserved field" {
    known_v: Z "observed field";
    unobs_v: Z "missing field";
  }
}
"#;
    let law = r#"
law L89 using S89 {
  invariant required inv_a(x: PartA) { x.a >= 0 }
  invariant required inv_b(y: PartB) { y.b >= 0 }
  invariant required inv_m(m: WithMissing) { m.known_v >= 0 and m.unobs_v >= 0 }
}
"#;
    let map = r#"
archmap M89 using S89 {
  origin o_header observed via static_analysis @ "src/header.py:1-1";
  origin o_a observed via static_analysis @ "src/multi.py:1-5";
  origin o_b observed via static_analysis @ "src/multi.py:30-35";
  origin o_only_a observed via static_analysis @ "src/only_a.py:1-1";

  snapshot v1 by o_header {
    subject pa: PartA by o_a @ "src/multi.py:1-5" {
      a = 1;
    }
    subject pb: PartB by o_b @ "src/multi.py:30-35" {
      b = 2;
    }
    subject wm: WithMissing {
      known_v = 10 by o_only_a @ "src/only_a.py:1-1";
    }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;
    assert_eq!(parse_env(&cli(&ws, &["fmt"]))?.exit_code, 0);
    assert_eq!(parse_env(&cli(&ws, &["lock"]))?.exit_code, 0);

    // 1. 同一ファイル内で L30-35 のみ変更（-U3 コンテキスト付き Unified Diff） -> inv_b のみ影響・inv_a は影響外
    let patch_b = "\
diff --git a/src/multi.py b/src/multi.py
--- a/src/multi.py
+++ b/src/multi.py
@@ -29,7 +29,7 @@
 line_29 = 29
 line_30 = 30
 line_31 = 31
-line_32 = 32
+line_32 = 999
 line_33 = 33
 line_34 = 34
 line_35 = 35
";
    ws.write("b_only.patch", patch_b)?;
    let d_b = parse_env(&cli(
        &ws,
        &["diff", "--impact", "--changed-diff", "b_only.patch"],
    ))?;
    assert_eq!(d_b.exit_code, 0, "diff --changed-diff b_only: {d_b:?}");
    let impacted_b: Vec<&str> = d_b
        .candidates
        .iter()
        .filter(|c| c.kind == "impacted_declaration")
        .map(|c| c.label.as_str())
        .collect();
    assert!(
        impacted_b.contains(&"L89.inv_b"),
        "#8589 L32 hunk must impact L89.inv_b: {impacted_b:?}"
    );
    assert!(
        !impacted_b.contains(&"L89.inv_a"),
        "#8589 L32 hunk must NOT impact L89.inv_a (L1-5): {impacted_b:?}"
    );

    // diff ハンドルが verify --from-diff / plan-obs --test-cases --from-diff へ連鎖すること
    let diff_h = d_b.handle.as_deref().expect("diff handle");
    let base_v = parse_env(&cli(
        &ws,
        &[
            "verify",
            "--snapshot",
            "v1",
            "--target",
            "L89.inv_a",
            "--target",
            "L89.inv_b",
        ],
    ))?;
    assert_eq!(base_v.exit_code, 0);
    let inc_v = parse_env(&cli(
        &ws,
        &[
            "verify",
            "--snapshot",
            "v1",
            "--from-diff",
            diff_h,
            "--baseline",
            base_v.handle.as_deref().expect("base verify handle"),
            "--target",
            "L89.inv_a",
            "--target",
            "L89.inv_b",
        ],
    ))?;
    assert_eq!(inc_v.exit_code, 0, "verify --from-diff chain: {inc_v:?}");
    let tc_v = parse_env(&cli(
        &ws,
        &[
            "plan-obs",
            "--test-cases",
            "--from-diff",
            diff_h,
            "--snapshot",
            "v1",
        ],
    ))?;
    assert_eq!(tc_v.exit_code, 0, "plan-obs --from-diff chain: {tc_v:?}");

    // 2. 同一ファイル内のアンカー外行（L15）のみ変更 -> unmodeled_changed_path、影響宣言 0 件
    let patch_outside = "\
--- a/src/multi.py
+++ b/src/multi.py
@@ -15,1 +15,1 @@
-line_15 = 15
+line_15 = 150
";
    ws.write("outside.patch", patch_outside)?;
    let d_out = parse_env(&cli(
        &ws,
        &["diff", "--impact", "--changed-diff", "outside.patch"],
    ))?;
    assert_eq!(d_out.exit_code, 0);
    assert!(
        d_out.candidates.is_empty(),
        "#8589 outside-anchor hunk must have 0 impacted decls: {:?}",
        d_out.candidates
    );
    assert!(
        d_out
            .findings
            .iter()
            .any(|f| f.code == FindingCode::Domain(DomainFindingCode::UnmodeledChangedPath)),
        "#8589 outside-anchor hunk must emit unmodeled_changed_path: {:?}",
        d_out.findings
    );

    // 3. スナップショット起点 `o_header`（src/header.py）のみ変更しても、`wm` の欠測フィールドや他 subject へ過剰ファンアウトしない
    let d_hdr = parse_env(&cli(
        &ws,
        &["diff", "--impact", "--changed", "src/header.py"],
    ))?;
    assert_eq!(d_hdr.exit_code, 0);
    assert!(
        d_hdr.candidates.is_empty(),
        "#8589 snapshot header origin change must not fan out to subjects with own field origins: {:?}",
        d_hdr.candidates
    );

    // 4. 失敗ケース: --impact なし・重複 stdin・存在しないファイル・NUL バイト・ハンク欠如の不正 diff
    assert_eq!(
        parse_env(&cli(&ws, &["diff", "--changed-diff", "b_only.patch"]))?.exit_code,
        64
    );
    assert_eq!(
        parse_env(&cli(
            &ws,
            &[
                "diff",
                "--impact",
                "--changed-diff",
                "-",
                "--changed-diff",
                "-"
            ]
        ))?
        .exit_code,
        64
    );
    assert_eq!(
        parse_env(&cli(
            &ws,
            &["diff", "--impact", "--changed", "-", "--changed-diff", "-"]
        ))?
        .exit_code,
        64
    );
    assert_eq!(
        parse_env(&cli(
            &ws,
            &["diff", "--impact", "--changed-diff", "nonexistent.patch"]
        ))?
        .exit_code,
        65
    );
    fs::write(
        ws.root.join("nul.patch"),
        b"--- a/x\n+++ b/x\n@@ -1 +1 @@\n\0\n",
    )?;
    assert_eq!(
        parse_env(&cli(
            &ws,
            &["diff", "--impact", "--changed-diff", "nul.patch"]
        ))?
        .exit_code,
        65
    );
    ws.write(
        "no_hunk.patch",
        "diff --git a/src/multi.py b/src/multi.py\n--- a/src/multi.py\n+++ b/src/multi.py\n",
    )?;
    assert_eq!(
        parse_env(&cli(
            &ws,
            &["diff", "--impact", "--changed-diff", "no_hunk.patch"]
        ))?
        .exit_code,
        65
    );
    ws.write("garbage.patch", "just some random non-diff text\n")?;
    assert_eq!(
        parse_env(&cli(
            &ws,
            &["diff", "--impact", "--changed-diff", "garbage.patch"]
        ))?
        .exit_code,
        65
    );

    // 5. Major-4 回帰: ハンク本文内に `--- ` / `+++ ` を含む削除・追加行があってもヘッダ誤認せず抽出できる
    let patch_triple_dash = "\
--- a/src/multi.py
+++ b/src/multi.py
@@ -31,2 +31,2 @@
--- comment line deleted
+++ comment line added
 line_32 = 32
";
    ws.write("triple_dash.patch", patch_triple_dash)?;
    let d_td = parse_env(&cli(
        &ws,
        &["diff", "--impact", "--changed-diff", "triple_dash.patch"],
    ))?;
    assert_eq!(
        d_td.exit_code, 0,
        "Major-4 hunk body starting with `--- `/`+++ ` must parse cleanly: {d_td:?}"
    );
    let impacted_td: Vec<&str> = d_td
        .candidates
        .iter()
        .filter(|c| c.kind == "impacted_declaration")
        .map(|c| c.label.as_str())
        .collect();
    assert!(impacted_td.contains(&"L89.inv_b"), "{impacted_td:?}");
    assert!(!impacted_td.contains(&"L89.inv_a"), "{impacted_td:?}");

    // 6. ファイル削除ハンク (`+++ /dev/null`) はファイル全体影響として L89.inv_a / inv_b 両方を拾う
    let patch_del = "\
--- a/src/multi.py
+++ /dev/null
@@ -1,2 +0,0 @@
-line_1 = 1
-line_2 = 2
";
    ws.write("delete_file.patch", patch_del)?;
    let d_del = parse_env(&cli(
        &ws,
        &["diff", "--impact", "--changed-diff", "delete_file.patch"],
    ))?;
    assert_eq!(d_del.exit_code, 0, "file deletion diff failed: {d_del:?}");
    let impacted_del: Vec<&str> = d_del
        .candidates
        .iter()
        .filter(|c| c.kind == "impacted_declaration")
        .map(|c| c.label.as_str())
        .collect();
    assert!(
        impacted_del.contains(&"L89.inv_a") && impacted_del.contains(&"L89.inv_b"),
        "file deletion must impact all declarations anchored in deleted file: {impacted_del:?}"
    );
    assert!(
        !d_del
            .findings
            .iter()
            .any(|f| f.code == FindingCode::Domain(DomainFindingCode::UnmodeledChangedPath)),
        "R4 Major-1 file deletion must NOT emit phantom unmodeled_changed_path (`:1-2`): {:?}",
        d_del.findings
    );

    // 7. Major-4 回帰: plain diff で 1 ファイル目にハンク欠如＋2 ファイル目ありの不正入力を fail-closed 拒否
    ws.write(
        "plain_hunkless_first.patch",
        "--- a/src/header.py\n+++ b/src/header.py\n--- a/src/multi.py\n+++ b/src/multi.py\n@@ -32,1 +32,1 @@\n-line_32 = 32\n+line_32 = 33\n",
    )?;
    assert_eq!(
        parse_env(&cli(
            &ws,
            &[
                "diff",
                "--impact",
                "--changed-diff",
                "plain_hunkless_first.patch"
            ]
        ))?
        .exit_code,
        65
    );

    // 8. Major-3 回帰: 同一ファイルに重なりアンカー (1-20, 15-35) や `:file` アンカーが併存しても推移展開で非重なり宣言へ誤波及しない
    let ws_ov = TempWs::new("iss8589_non_transitive")?;
    let mut ov_lines = Vec::new();
    for i in 1..=40 {
        ov_lines.push(format!("v{i} = {i}"));
    }
    ws_ov.write("src/ov.py", &(ov_lines.join("\n") + "\n"))?;
    let ov_schema = r#"
schema OvSch version 1 {
  entity SegA "1-20" { a: Z "a"; }
  entity SegB "15-35" { b: Z "b"; }
  entity SegFile "whole file" { f: Z "f"; }
}
"#;
    let ov_law = r#"
law OvLaw using OvSch {
  invariant required inv_a(x: SegA) { x.a >= 0 }
  invariant required inv_b(y: SegB) { y.b >= 0 }
  invariant required inv_f(z: SegFile) { z.f >= 0 }
}
"#;
    let ov_map = r#"
archmap OvMap using OvSch {
  origin oa observed via static_analysis @ "src/ov.py:1-20";
  origin ob observed via static_analysis @ "src/ov.py:15-35";
  origin ofile observed via static_analysis @ "src/ov.py";
  snapshot v1 by ofile {
    subject sa: SegA by oa @ "src/ov.py:1-20" { a = 1; }
    subject sb: SegB by ob @ "src/ov.py:15-35" { b = 2; }
    subject sf: SegFile by ofile @ "src/ov.py" { f = 3; }
  }
}
"#;
    ws_ov.setup_ws(ov_schema, ov_law, ov_map)?;
    assert_eq!(parse_env(&cli(&ws_ov, &["lock"]))?.exit_code, 0);
    ws_ov.write(
        "line30.patch",
        "--- a/src/ov.py\n+++ b/src/ov.py\n@@ -30,1 +30,1 @@\n-v30 = 30\n+v30 = 300\n",
    )?;
    let d_ov = parse_env(&cli(
        &ws_ov,
        &["diff", "--impact", "--changed-diff", "line30.patch"],
    ))?;
    assert_eq!(d_ov.exit_code, 0);
    let impacted_ov: Vec<&str> = d_ov
        .candidates
        .iter()
        .filter(|c| c.kind == "impacted_declaration")
        .map(|c| c.label.as_str())
        .collect();
    assert!(
        impacted_ov.contains(&"OvLaw.inv_b") && impacted_ov.contains(&"OvLaw.inv_f"),
        "line 30 must impact 15-35 and :file anchors: {impacted_ov:?}"
    );
    assert!(
        !impacted_ov.contains(&"OvLaw.inv_a"),
        "Major-3 non-transitive check: line 30 must NOT leak transitively into 1-20 anchor OvLaw.inv_a: {impacted_ov:?}"
    );

    // 9. R2 Major-1 回帰: 前半の行数挿入シフト後に旧 32 行目へ純挿入した diff でも変更前ロック済みアンカー L30-35 を取りこぼさない
    let patch_shifted_ins = "\
--- a/src/multi.py
+++ b/src/multi.py
@@ -15,0 +16,10 @@
+ins1 = 1
+ins2 = 2
+ins3 = 3
+ins4 = 4
+ins5 = 5
+ins6 = 6
+ins7 = 7
+ins8 = 8
+ins9 = 9
+ins10 = 10
@@ -32,0 +43,1 @@
+ins_in_b = 42
";
    ws.write("shifted_ins.patch", patch_shifted_ins)?;
    let d_si = parse_env(&cli(
        &ws,
        &["diff", "--impact", "--changed-diff", "shifted_ins.patch"],
    ))?;
    assert_eq!(d_si.exit_code, 0, "shifted insertion diff failed: {d_si:?}");
    let impacted_si: Vec<&str> = d_si
        .candidates
        .iter()
        .filter(|c| c.kind == "impacted_declaration")
        .map(|c| c.label.as_str())
        .collect();
    assert!(
        impacted_si.contains(&"L89.inv_b"),
        "R2 Major-1 shifted pure insertion must still impact pre-edit anchor L89.inv_b (30-35): {impacted_si:?}"
    );
    assert!(
        !impacted_si.contains(&"L89.inv_a"),
        "R2 Major-1 shifted pure insertion must NOT impact L89.inv_a (1-5): {impacted_si:?}"
    );

    // 10. R2 Major-2 回帰: (a) リネーム＋編集 diff で旧パスアンカーを取りこぼさない、(b) `+++` 欠落 diff を exit 65 で拒否
    let patch_rename = "\
diff --git a/src/multi.py b/src/multi_renamed.py
similarity index 90%
rename from src/multi.py
rename to src/multi_renamed.py
--- a/src/multi.py
+++ b/src/multi_renamed.py
@@ -32,1 +32,1 @@
-line_32 = 32
+line_32 = 999
";
    ws.write("rename.patch", patch_rename)?;
    let d_ren = parse_env(&cli(
        &ws,
        &["diff", "--impact", "--changed-diff", "rename.patch"],
    ))?;
    assert_eq!(d_ren.exit_code, 0, "rename diff failed: {d_ren:?}");
    let impacted_ren: Vec<&str> = d_ren
        .candidates
        .iter()
        .filter(|c| c.kind == "impacted_declaration")
        .map(|c| c.label.as_str())
        .collect();
    assert!(
        impacted_ren.contains(&"L89.inv_a") && impacted_ren.contains(&"L89.inv_b"),
        "R2 Major-2 rename diff must impact declarations anchored on old path: {impacted_ren:?}"
    );
    ws.write(
        "missing_plus_header.patch",
        "--- a/src/multi.py\n@@ -32,1 +32,1 @@\n-line_32 = 32\n+line_32 = 999\n",
    )?;
    assert_eq!(
        parse_env(&cli(
            &ws,
            &[
                "diff",
                "--impact",
                "--changed-diff",
                "missing_plus_header.patch"
            ]
        ))?
        .exit_code,
        65,
        "R2 Major-2 diff missing `+++` header must fail-closed with exit 65"
    );

    // 11. R7 Minor-2 回帰: `v2 extends v1 by o_h2 { update wm { known_v = 20 by o_a; } }` で
    // 親ヘッダ起点 `o_h1` のファイル変更が `v2.wm` の Missing スロットへ過剰ファンアウトしない
    let ws_ext = TempWs::new("iss8589_r7_extends_fanout")?;
    ws_ext.write("src/h1.py", "H1 = 1\n")?;
    ws_ext.write("src/h2.py", "H2 = 2\n")?;
    ws_ext.write("src/field_a.py", "FA = 10\n")?;
    let ext_schema = r#"
schema ExtSch version 1 {
  entity WithMissing "entity with missing slot" {
    known_v: Z "known field";
    miss_v: Z "missing field";
  }
}
"#;
    let ext_law = r#"
law ExtLaw using ExtSch {
  invariant required inv_miss(w: WithMissing) { w.miss_v >= 0 }
}
"#;
    let ext_map = r#"
archmap ExtMap using ExtSch {
  origin o_h1 observed via static_analysis @ "src/h1.py:1-1";
  origin o_h2 observed via static_analysis @ "src/h2.py:1-1";
  origin o_a observed via static_analysis @ "src/field_a.py:1-1";
  snapshot v1 by o_h1 {
    subject wm: WithMissing {
      known_v = 10 by o_a;
    }
  }
  snapshot v2 extends v1 by o_h2 {
    update wm {
      known_v = 20 by o_a;
    }
  }
}
"#;
    ws_ext.setup_ws(ext_schema, ext_law, ext_map)?;
    assert_eq!(parse_env(&cli(&ws_ext, &["lock"]))?.exit_code, 0);
    let d_h1 = parse_env(&cli(
        &ws_ext,
        &["diff", "--impact", "--changed", "src/h1.py"],
    ))?;
    assert_eq!(d_h1.exit_code, 0);
    let impacted_h1: Vec<&str> = d_h1
        .candidates
        .iter()
        .filter(|c| c.kind == "impacted_declaration")
        .map(|c| c.label.as_str())
        .collect();
    assert!(
        !impacted_h1.contains(&"ExtLaw.inv_miss"),
        "R7 Minor-2 parent header `src/h1.py` must NOT fanout to updated child subject Missing slot: {impacted_h1:?}"
    );
    let d_fa = parse_env(&cli(
        &ws_ext,
        &["diff", "--impact", "--changed", "src/field_a.py"],
    ))?;
    assert_eq!(d_fa.exit_code, 0);
    let impacted_fa: Vec<&str> = d_fa
        .candidates
        .iter()
        .filter(|c| c.kind == "impacted_declaration")
        .map(|c| c.label.as_str())
        .collect();
    assert!(
        impacted_fa.contains(&"ExtLaw.inv_miss"),
        "R7 Minor-2 explicit field anchor `src/field_a.py` must impact ExtLaw.inv_miss: {impacted_fa:?}"
    );
    Ok(())
}

#[test]
fn issues_8555_8556_8557_regressions() -> TRes {
    // #8555: next_actions, init --dir, triage --law-module & baseline violation, no spurious tla export
    {
        let ws = TempWs::new("iss8555_ux")?;
        let schema = r#"
schema S55 version 1 {
  entity Item "i" {
    v: Z "v";
  }
}
"#;
        let law = r#"
law Mod1 using S55 {
  invariant required eq10(i: Item) { i.v == 10 }
  change fix_v(i: Item, d: Z) { allow i.v = i.v + d; }
}
law ModIneq using S55 {
  invariant required pos(i: Item) { i.v > 0 }
  change fix_v(i: Item, d: Z) { allow i.v = i.v + d; }
}
law Mod2 using S55 {
  invariant required small(i: Item) { i.v < 100 }
}
"#;
        let map = r#"
archmap M55 using S55 {
  origin o1 observed via static_analysis @ "a.rs:1-1";
  origin o2 proposed via llm_candidate @ "a.rs:1-1";
  snapshot v0 by o1 {
    subject it: Item { v = -5; }
    candidate it.v = -1 by o2;
  }
}
"#;
        ws.write("a.rs", "let v = -5;\n")?;
        ws.setup_ws(schema, law, map)?;

        // Refuted verify emits next_actions with explain & solve
        let ver = cli(&ws, &["verify", "--law-module", "Mod1"]);
        assert_eq!(ver.exit_code, 1);
        assert!(
            ver.stdout.contains("archsig explain") && ver.stdout.contains("archsig solve"),
            "#8555 refuted verify must emit explain & solve next_actions: {}",
            ver.stdout
        );

        // Single concrete solve emits verify --on & record --on
        let sol = cli(
            &ws,
            &["solve", "--change", "Mod1.fix_v", "--law-module", "Mod1"],
        );
        assert_eq!(sol.exit_code, 0, "sol={}", sol.stdout);
        assert!(
            sol.stdout.contains("archsig verify --on")
                && sol.stdout.contains("archsig record --on"),
            "#8555 concrete solve must emit verify --on & record --on: {}",
            sol.stdout
        );

        // UNDETERMINED without operation must NOT recommend tla export
        let undet = cli(
            &ws,
            &[
                "solve",
                "--change",
                "ModIneq.fix_v",
                "--law-module",
                "ModIneq",
            ],
        );
        assert_eq!(undet.exit_code, 2, "undet={}", undet.stdout);
        assert!(
            !undet.stdout.contains("tla export"),
            "#8555 UNDETERMINED without operation must NOT recommend tla export: {}",
            undet.stdout
        );

        // init --dir includes --workspace
        let init_sub = ws.root.join("sub_init");
        let init_out = cli(&ws, &["init", "--dir", init_sub.to_str().unwrap()]);
        assert_eq!(init_out.exit_code, 0, "init={}", init_out.stdout);
        assert!(
            init_out.stdout.contains("--workspace"),
            "#8555 init --dir must include --workspace in next_actions: {}",
            init_out.stdout
        );

        // triage --law-module Mod2 does not report Mod1's baseline_violation; Mod1 detects baseline_violation; NonExistent exits 64/65
        let tr2 = cli(&ws, &["triage", "--law-module", "Mod2"]);
        assert!(
            !tr2.stdout.contains("baseline_violation"),
            "tr2={}",
            tr2.stdout
        );
        let tr1 = cli(&ws, &["triage", "--law-module", "Mod1"]);
        assert_eq!(tr1.exit_code, 1, "tr1={}", tr1.stdout);
        assert!(
            tr1.stdout.contains("baseline_violation"),
            "#8555 baseline violation must be explicitly reported: {}",
            tr1.stdout
        );
        let tr_bad = cli(&ws, &["triage", "--law-module", "NonExistent"]);
        assert!(
            tr_bad.exit_code == 64 || tr_bad.exit_code == 65,
            "#8555 unknown --law-module must exit 64/65: {}",
            tr_bad.stdout
        );
    }

    // #8556: solve --optimize Q inequalities, scope vs cost, --from pareto#0 -> verify --on, fixed nonlinear folding
    {
        let ws = TempWs::new("iss8556_opt")?;
        let schema = r#"
schema S56 version 1 {
  entity Plan "p" {
    a: Q "a";
    b: Q "b";
    c: Q "c";
    k: Q "k";
  }
}
"#;
        let law = r#"
law L56 using S56 {
  invariant required ge10(p: Plan) { p.a + p.b + p.c >= 10 }
  invariant required fixed_nl(p: Plan) { p.k * p.k == 4 }
  change tune(p: Plan, da: Q, db: Q, dc: Q) {
    fix p.k;
    allow p.a = p.a + da cost 10;
    allow p.b = p.b + db cost 1;
    allow p.c = p.c + dc cost 2;
  }
}
"#;
        let map = r#"
archmap M56 using S56 {
  origin o1 specification via human_adopted note "seed";
  snapshot v0 by o1 {
    subject p1: Plan { a = 0; b = 0; c = 0; k = 2; }
  }
}
"#;
        ws.setup_ws(schema, law, map)?;
        let opt_cost = parse_env(&cli(
            &ws,
            &["solve", "--change", "L56.tune", "--optimize", "cost"],
        ))?;
        assert_eq!(
            opt_cost.exit_code, 0,
            "#8556 Q ineq + fixed_nl opt_cost: {opt_cost:?}"
        );
        let pareto_h = opt_cost.handle.expect("pareto handle");

        // Synthesize concrete patch from Pareto handle #0 and verify --on
        let concrete = parse_env(&cli(&ws, &["solve", "--from", &format!("{pareto_h}#0")]))?;
        assert_eq!(
            concrete.exit_code, 0,
            "#8556 --from pareto#0 must synthesize concrete patch: {concrete:?}"
        );
        let ch_h = concrete.handle.expect("concrete handle");
        let ver_c = cli(&ws, &["verify", "--on", &format!("{ch_h}#0")]);
        assert_eq!(
            ver_c.exit_code, 0,
            "#8556 verify --on synthesized patch must pass: {}",
            ver_c.stdout
        );

        // Distinguish --optimize scope (|scope|=1, cost=10) vs --optimize cost (|scope|=2, cost=3)
        let ws2 = TempWs::new("iss8556_scope_vs_cost")?;
        let sch2 = r#"
schema S56b version 1 {
  entity E "e" {
    a: Q "a";
    b: Q "b";
    c: Q "c";
  }
}
"#;
        let law2 = r#"
law L56b using S56b {
  invariant required eq1(e: E) { e.a + e.b == 10 }
  invariant required eq2(e: E) { e.a + e.c == 10 }
  change ch(e: E, da: Q, db: Q, dc: Q) {
    allow e.a = e.a + da cost 10;
    allow e.b = e.b + db cost 1;
    allow e.c = e.c + dc cost 2;
  }
}
"#;
        let map2 = r#"
archmap M56b using S56b {
  origin o1 specification via human_adopted note "seed";
  snapshot v0 by o1 { subject e1: E { a = 0; b = 0; c = 0; } }
}
"#;
        ws2.setup_ws(sch2, law2, map2)?;
        let sc = cli(
            &ws2,
            &["solve", "--change", "L56b.ch", "--optimize", "scope"],
        );
        let co = cli(
            &ws2,
            &["solve", "--change", "L56b.ch", "--optimize", "cost"],
        );
        assert_eq!(sc.exit_code, 0, "sc={}", sc.stdout);
        assert_eq!(co.exit_code, 0, "co={}", co.stdout);
        assert!(
            sc.stdout.contains("\"scope_size\":1"),
            "#8556 --optimize scope must pick |scope|=1: {}",
            sc.stdout
        );
        assert!(
            co.stdout.contains("\"scope_cost\":\"3\""),
            "#8556 --optimize cost must pick cost=3: {}",
            co.stdout
        );
    }

    // #8557: solve --future-req Z --rational-relax, cross-module, repeated; compose --visibility real field names & blind-spot finding
    {
        let ws = TempWs::new("iss8557_fr_vis")?;
        let schema = r#"
schema S57 version 1 {
  entity Svc "s" {
    cap: Z "cap";
    used: Z "used";
    secret: Z "secret";
  }
}
"#;
        let law = r#"
law Core using S57 {
  invariant required bal(s: Svc) { s.cap - s.used == 0 }
  change tune(s: Svc, dc: Z, du: Z) {
    allow s.cap = s.cap + dc;
    allow s.used = s.used + du;
  }
  expose pub(s: Svc) {
    reads s.cap;
    optional_reads s.used cost 1;
    optional_reads s.secret cost 2;
  }
}
law Roadmap using S57 {
  invariant required grow1(s: Svc, r1: Z) { s.cap - r1 == 0 }
  invariant required grow2(s: Svc, r2: Z) { s.used - r2 == 0 }
}
"#;
        let map = r#"
archmap M57 using S57 {
  origin o1 specification via human_adopted note "seed";
  snapshot v0 by o1 { subject s1: Svc { cap = 5; used = 5; secret = 1; } }
}
"#;
        ws.setup_ws(schema, law, map)?;
        let fr = cli(
            &ws,
            &[
                "solve",
                "--law-module",
                "Core",
                "--change",
                "tune",
                "--future-req",
                "Roadmap.grow1",
                "--future-req",
                "Roadmap.grow2",
                "--rational-relax",
            ],
        );
        assert_eq!(
            fr.exit_code, 1,
            "#8557 Z --future-req --rational-relax + cross-module + repeated must evaluate (obstructed on coupled r1/r2): {}",
            fr.stdout
        );
        assert!(
            fr.stdout.contains("future_req_lift_obstructed")
                && fr.stdout.contains("explicit Z -> Q rational relaxation"),
            "#8557 expected lift obstruction and explicit --rational-relax caveat: {}",
            fr.stdout
        );

        let ws_vis = TempWs::new("iss8557_vis_only")?;
        let law_vis = r#"
law CoreVis using S57 {
  invariant required bal(s: Svc) { s.cap - s.used == 0 }
  change tune(s: Svc, dc: Z, du: Z) {
    allow s.cap = s.cap + dc;
    allow s.used = s.used + du;
  }
  expose pub(s: Svc) {
    reads s.cap;
    optional_reads s.used cost 1;
    optional_reads s.secret cost 2;
  }
}
"#;
        ws_vis.setup_ws(schema, law_vis, map)?;
        let vis = cli(
            &ws_vis,
            &[
                "compose",
                "--visibility",
                "--expose",
                "CoreVis.pub",
                "--change",
                "CoreVis.tune",
            ],
        );
        assert!(
            !vis.stdout.contains("::opt_"),
            "#8557 compose --visibility must print real DSL field names, not ::opt_: {}",
            vis.stdout
        );
        assert!(
            vis.stdout.contains("s.used"),
            "#8557 expected real field name s.used in visibility output: {}",
            vis.stdout
        );
        assert!(
            vis.stdout.contains("coverage_gap"),
            "#8557 expected coverage_gap blind-spot finding in visibility output: {}",
            vis.stdout
        );
    }

    Ok(())
}

#[test]
fn diff_impact_pre_relocate_preserves_declared_line_range_when_byte_span_drifted() -> TRes {
    let ws = TempWs::new("diff_pre_relocate_line_span")?;
    ws.write(
        "src/auth.rs",
        "pub fn check_token() -> bool {\n    true\n}\n",
    )?;
    let schema = r#"
schema AuthS version 1 {
  entity Auth "auth" {
    enforced: Bool "enforced";
  }
}
"#;
    let law = r#"
law AuthL using AuthS {
  invariant required must_enforce(a: Auth) { a.enforced == true }
}
"#;
    let map = r#"
archmap AuthM using AuthS {
  origin o_auth observed via static_analysis @ "src/auth.rs:1-2";
  snapshot v1 by o_auth {
    subject auth_svc: Auth by o_auth @ "src/auth.rs:1-2" {
      enforced = true;
    }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;
    assert_eq!(parse_env(&cli(&ws, &["lock"]))?.exit_code, 0);

    // Prepend 2 lines so anchored excerpt shifts from lines 1-2 to lines 3-4 while archsig.lock still holds old byte_span
    ws.write(
        "src/auth.rs",
        "// header line 1\n// header line 2\npub fn check_token() -> bool {\n    true\n}\n",
    )?;

    // Before `lock --relocate`: diff --impact must keep declared 1-2 (not stale byte_span re-projected to 1-3)
    let diff_pre = parse_env(&cli(&ws, &["diff", "--impact"]))?;
    assert_eq!(diff_pre.exit_code, 0, "diff_pre={diff_pre:?}");
    let auth_locs_pre: Vec<(usize, usize)> = diff_pre
        .findings
        .iter()
        .flat_map(|f| f.locations.iter())
        .filter(|loc| loc.path == "src/auth.rs")
        .map(|loc| (loc.line_start, loc.line_end))
        .collect();
    assert!(
        !auth_locs_pre.is_empty() && auth_locs_pre.iter().all(|&(s, e)| s == 1 && e == 2),
        "#8633 pre-relocate diff --impact must preserve declared line range (1, 2), got: {auth_locs_pre:?}"
    );

    // After `lock --relocate`: diff --impact --changed src/auth.rs reports relocated (3, 4)
    assert_eq!(parse_env(&cli(&ws, &["lock", "--relocate"]))?.exit_code, 0);
    let diff_post = parse_env(&cli(&ws, &["diff", "--impact", "--changed", "src/auth.rs"]))?;
    assert_eq!(diff_post.exit_code, 0, "diff_post={diff_post:?}");
    let auth_locs_post: Vec<(usize, usize)> = diff_post
        .findings
        .iter()
        .flat_map(|f| f.locations.iter())
        .filter(|loc| loc.path == "src/auth.rs")
        .map(|loc| (loc.line_start, loc.line_end))
        .collect();
    assert!(
        !auth_locs_post.is_empty() && auth_locs_post.iter().all(|&(s, e)| s == 3 && e == 4),
        "#8633 post-relocate diff --impact must report relocated (3, 4), got: {auth_locs_post:?}"
    );
    Ok(())
}
