//! v0.6.1 Group G（AC13）E2E 回帰テスト:
//! - G1: `diff --impact` の未モデル化パス分類・重複 `--changed -` 拒否・単一パス増分再検証（`verify --from-diff`）
//! - G2: `-H` の `suggested_locations`・表面 DSL `why-not`（3 重出力解消）・小配列/オブジェクト/証跡展開・
//!   内部マングル名復元・`explain` 英語統一/`drifted` 警告+`next_actions[]`・誤タグ・typo・生 JSON 解消・
//!   `init --name` CLI バリデーション・`compose --help` 必須/任意フラグ表記修正

use crate::common::{TRes, TempWs, cli, parse_env};
use archsig_ir::{
    DomainFindingCode, FindingCode, NextAction, Verdict, WireJsonExt, store::load_evidence,
};

fn write_two_invariant_workspace(ws: &TempWs, balance_val: i64, tier_val: i64) -> TRes {
    ws.write(
        "src/balance.rs",
        &format!("pub const BALANCE: i64 = {balance_val};\n"),
    )?;
    ws.write(
        "src/tier.rs",
        &format!("pub const TIER: i64 = {tier_val};\n"),
    )?;
    ws.write("src/unmodeled.rs", "pub fn helper() -> i64 { 42 }\n")?;
    ws.write(
        "archsig.workspace",
        r#"workspace BankApp {
  root ".";
  schemas ["schemas/bank.atoms"];
  laws ["laws/bank.law"];
  maps ["maps/bank.archmap"];
  default_snapshot s0;
}
"#,
    )?;
    ws.write(
        "schemas/bank.atoms",
        r#"schema Bank version 1 {
  entity Account "account" {
    balance: Z "balance";
    tier: Z "tier";
  }
}
"#,
    )?;
    ws.write(
        "laws/bank.law",
        r#"law BankLaw using Bank {
  invariant required balance_nonneg(a: Account) {
    a.balance >= 0
  }

  invariant required tier_valid(a: Account) {
    a.tier >= 1 and a.tier <= 3
  }
}
"#,
    )?;
    ws.write(
        "maps/bank.archmap",
        &format!(
            r#"archmap BankMap using Bank {{
  origin bal_src observed via static_analysis @ "src/balance.rs:1-1";
  origin tier_src observed via static_analysis @ "src/tier.rs:1-1";
  snapshot s0 by bal_src {{
    subject acc1: Account by bal_src {{
      balance = {balance_val} by bal_src;
      tier = {tier_val} by tier_src;
    }}
  }}
}}
"#
        ),
    )?;
    Ok(())
}

#[test]
fn g1_diff_impact_unmodeled_paths_and_human_tag() -> TRes {
    let ws = TempWs::new("g1_diff_impact")?;
    write_two_invariant_workspace(&ws, 10, 2)?;
    assert_eq!(cli(&ws, &["lock"]).exit_code, 0);

    // 1. 直接 `--changed` でモデル化済み＋未モデル化パスを渡す。
    let out_direct = cli(
        &ws,
        &[
            "diff",
            "--impact",
            "--changed",
            "src/balance.rs",
            "--changed",
            "src/unmodeled.rs",
        ],
    );
    let env_direct = parse_env(&out_direct)?;
    assert_eq!(env_direct.verdict, Verdict::Established);
    assert!(
        env_direct.summary.contains("1 unmodeled"),
        "summary should mention unmodeled path count: {}",
        env_direct.summary
    );
    assert!(
        env_direct
            .findings
            .iter()
            .any(|f| f.code == FindingCode::Domain(DomainFindingCode::UnmodeledChangedPath)),
        "expected unmodeled_changed_path finding"
    );
    assert!(
        env_direct.findings.iter().any(|f| f.code
            == FindingCode::Domain(DomainFindingCode::ImpactedLawDecl)
            && f.title.contains("BankLaw.balance_nonneg")),
        "expected impacted_law_decl for BankLaw.balance_nonneg"
    );
    let diff_handle = env_direct.handle.as_deref().expect("diff handle");
    assert!(
        env_direct.next_actions.iter().any(|a| matches!(
            a,
            NextAction::RunCommand { command, .. }
                if command == &format!("archsig verify --from-diff {diff_handle}")
        )),
        "diff --impact should propose `archsig verify --from-diff <handle>`: {:?}",
        env_direct.next_actions
    );

    // `-H` では `[regression / ...]` ではなく `[impact / ...]` で表示される。
    let out_human = cli(
        &ws,
        &[
            "-H",
            "diff",
            "--impact",
            "--changed",
            "src/balance.rs",
            "--changed",
            "src/unmodeled.rs",
        ],
    );
    assert_eq!(out_human.exit_code, 0);
    assert!(
        out_human.stdout.contains("[impact / warning]"),
        "expected [impact / warning] in -H output:\n{}",
        out_human.stdout
    );
    assert!(
        !out_human.stdout.contains("[regression /"),
        "diff --impact -H must not mis-tag as [regression / ...]:\n{}",
        out_human.stdout
    );

    // 2. 重複 `--changed -` は fail-closed (exit 64)。
    let dup = cli(
        &ws,
        &["diff", "--impact", "--changed", "-", "--changed", "-"],
    );
    assert_eq!(dup.exit_code, 64);

    Ok(())
}

#[test]
fn g1_incremental_verify_from_diff_parity_and_fail_closed() -> TRes {
    let ws = TempWs::new("g1_incremental_verify")?;
    write_two_invariant_workspace(&ws, 10, 2)?;
    assert_eq!(cli(&ws, &["lock"]).exit_code, 0);
    let state_dir = ws.root.join(".archsig");

    // ベースライン verify 未実行のまま `--from-diff` は fail-closed (exit 65: baseline_not_found)。
    let d0 = parse_env(&cli(
        &ws,
        &["diff", "--impact", "--changed", "src/balance.rs"],
    ))?;
    let d0_h = d0.handle.as_deref().expect("d0 handle");
    let no_base = cli(&ws, &["verify", "--from-diff", d0_h]);
    assert_eq!(no_base.exit_code, 65);
    assert!(
        no_base.stdout.contains("baseline_not_found"),
        "expected baseline_not_found: {}",
        no_base.stdout
    );

    // 1. ベースライン `verify` を実行（両不変条件 established）。
    let base_env = parse_env(&cli(&ws, &["verify"]))?;
    assert_eq!(base_env.verdict, Verdict::Established);
    let base_h = base_env.handle.as_deref().expect("base handle").to_owned();

    // 2. `src/balance.rs` と `balance` だけ違反値 (-5) へ変更し、`diff --impact` -> `verify --from-diff`。
    write_two_invariant_workspace(&ws, -5, 2)?;
    assert_eq!(cli(&ws, &["lock", "--rehash"]).exit_code, 0);
    let diff1 = parse_env(&cli(
        &ws,
        &[
            "diff",
            "--impact",
            "--changed",
            "src/balance.rs",
            "--changed",
            "src/unmodeled.rs",
        ],
    ))?;
    let diff1_h = diff1.handle.as_deref().expect("diff1 handle").to_owned();

    let inc_refuted = parse_env(&cli(&ws, &["verify", "--from-diff", &diff1_h]))?;
    let full_refuted = parse_env(&cli(&ws, &["verify", "--no-cache"]))?;

    assert_eq!(
        inc_refuted.verdict,
        Verdict::Refuted,
        "inc_refuted was {:?}: summary={}, issues={:?}",
        inc_refuted.verdict,
        inc_refuted.summary,
        inc_refuted.issues
    );
    assert_eq!(inc_refuted.verdict, full_refuted.verdict);
    assert_eq!(inc_refuted.exit_code, full_refuted.exit_code);
    assert_eq!(inc_refuted.summary, full_refuted.summary);
    assert_eq!(inc_refuted.findings, full_refuted.findings);

    let inc_h = inc_refuted.handle.as_deref().expect("inc handle");
    let inc_ev = load_evidence(&state_dir, inc_h)?;
    let inc_cert = inc_ev
        .certificates
        .get("incremental_verify")
        .expect("incremental_verify cert")
        .as_obj("incremental_verify")?;
    assert_eq!(
        inc_cert
            .get("from_diff_handle")
            .and_then(|v| v.as_str("h").ok()),
        Some(diff1_h.as_str())
    );
    assert_eq!(
        inc_cert
            .get("baseline_handle")
            .and_then(|v| v.as_str("h").ok()),
        Some(base_h.as_str())
    );
    let reverified: Vec<String> = inc_cert
        .get("reverified_invariants")
        .unwrap()
        .as_arr("rev")?
        .iter()
        .map(|v| v.as_str("s").unwrap().to_owned())
        .collect();
    let inherited: Vec<String> = inc_cert
        .get("inherited_invariants")
        .unwrap()
        .as_arr("inh")?
        .iter()
        .map(|v| v.as_str("s").unwrap().to_owned())
        .collect();
    assert_eq!(reverified, vec!["BankLaw.balance_nonneg"]);
    assert_eq!(inherited, vec!["BankLaw.tier_valid"]);

    // 3. 非影響側 `balance` は違反のまま、影響側 `tier` だけ正常値へ変更 -> 非影響の `refuted` を引き継いで全件 `verify` と一致！
    let diff_tier = parse_env(&cli(&ws, &["diff", "--impact", "--changed", "src/tier.rs"]))?;
    let diff_tier_h = diff_tier
        .handle
        .as_deref()
        .expect("diff_tier handle")
        .to_owned();
    let inc_inh_refuted = parse_env(&cli(
        &ws,
        &["verify", "--from-diff", &diff_tier_h, "--baseline", inc_h],
    ))?;
    assert_eq!(inc_inh_refuted.verdict, Verdict::Refuted);
    assert_eq!(inc_inh_refuted.findings, full_refuted.findings);

    // 4. `balance` を正常値へ修正し、`--baseline` 明示で増分再検証 -> 全件 `verify` と一致（established）。
    write_two_invariant_workspace(&ws, 25, 2)?;
    assert_eq!(cli(&ws, &["lock", "--rehash"]).exit_code, 0);
    let diff2 = parse_env(&cli(
        &ws,
        &["diff", "--impact", "--changed", "src/balance.rs"],
    ))?;
    let diff2_h = diff2.handle.as_deref().expect("diff2 handle").to_owned();
    let inc_ok = parse_env(&cli(
        &ws,
        &["verify", "--from-diff", &diff2_h, "--baseline", &base_h],
    ))?;
    let full_ok = parse_env(&cli(&ws, &["verify", "--no-cache"]))?;
    assert_eq!(inc_ok.verdict, Verdict::Established);
    assert_eq!(inc_ok.summary, full_ok.summary);
    assert_eq!(inc_ok.findings, full_ok.findings);

    // 5. Fail-closed 負例:
    // (a) diff ハンドル生成後にワークスペースを編集 -> stale_diff_handle (exit 65)
    write_two_invariant_workspace(&ws, 30, 2)?;
    assert_eq!(cli(&ws, &["lock", "--rehash"]).exit_code, 0);
    let stale_diff = cli(
        &ws,
        &["verify", "--from-diff", &diff2_h, "--baseline", &base_h],
    );
    assert_eq!(stale_diff.exit_code, 65);
    assert!(
        stale_diff.stdout.contains("stale_diff_handle"),
        "expected stale_diff_handle: {}",
        stale_diff.stdout
    );

    // (b) 非影響側 (`tier`) も変更したのに `src/balance.rs` だけの diff を使い古いベースラインを指定 -> baseline_digest_mismatch (exit 65)
    write_two_invariant_workspace(&ws, 30, 99)?;
    assert_eq!(cli(&ws, &["lock", "--rehash"]).exit_code, 0);
    let diff_partial = parse_env(&cli(
        &ws,
        &["diff", "--impact", "--changed", "src/balance.rs"],
    ))?;
    let diff_partial_h = diff_partial.handle.as_deref().unwrap();
    let mismatch = cli(
        &ws,
        &[
            "verify",
            "--from-diff",
            diff_partial_h,
            "--baseline",
            &base_h,
        ],
    );
    assert_eq!(mismatch.exit_code, 65);
    assert!(
        mismatch.stdout.contains("baseline_digest_mismatch"),
        "expected baseline_digest_mismatch: {}",
        mismatch.stdout
    );

    // (c) ハンドル種別不一致 / フラグ衝突
    let wrong_diff = cli(&ws, &["verify", "--from-diff", &base_h]);
    assert_eq!(wrong_diff.exit_code, 65);
    assert!(wrong_diff.stdout.contains("invalid_diff_handle"));

    let wrong_base = cli(
        &ws,
        &[
            "verify",
            "--from-diff",
            diff_partial_h,
            "--baseline",
            diff_partial_h,
        ],
    );
    assert_eq!(wrong_base.exit_code, 65);
    assert!(wrong_base.stdout.contains("invalid_baseline_handle"));

    let bad_flag = cli(&ws, &["verify", "--baseline", &base_h]);
    assert_eq!(bad_flag.exit_code, 64);
    assert!(bad_flag.stdout.contains("conflicting_flags"));

    Ok(())
}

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

fn contains_japanese(s: &str) -> bool {
    s.chars().any(|c| {
        matches!(
            c as u32,
            0x3040..=0x309F | 0x30A0..=0x30FF | 0x4E00..=0x9FFF | 0x3000..=0x303F
        )
    })
}

#[test]
fn g1_r1_audit_fn_call_and_limits_invalidate_incremental_baseline() -> TRes {
    // Major-1: `FnCall` (`IrValue::Fn`) を含む invariant は `.archmap` の任意フィールド変更で
    // `eval_digest` が無効化され、偽の `ESTABLISHED` 継承を起こさない。
    let ws_fn = TempWs::new("g1_r1_fn_call")?;
    ws_fn.write("src/fn.rs", "pub fn calc() -> i64 { 1 }\n")?;
    ws_fn.write("src/other.rs", "pub const OTHER: i64 = 1;\n")?;
    ws_fn.write("src/secret.rs", "pub const SECRET: i64 = 5;\n")?;
    ws_fn.write(
        "archsig.workspace",
        r#"workspace FnInc {
  root ".";
  schemas ["schemas/f.atoms"];
  laws ["laws/f.law"];
  maps ["maps/f.archmap"];
  default_snapshot s0;
}
"#,
    )?;
    ws_fn.write(
        "schemas/f.atoms",
        r#"schema F version 1 {
  entity Box "box" {
    f: Fn<(Ref<Box>) -> Z> "callable";
    secret: Z "secret";
  }
  entity Aux "aux" {
    other: Z "other";
  }
}
"#,
    )?;
    ws_fn.write(
        "laws/f.law",
        r#"law FLaw using F {
  invariant required fn_ok(b: Box) {
    b.f(b) >= 0
  }
  invariant required other_ok(u: Aux) {
    u.other >= 0
  }
}
"#,
    )?;
    let write_fn_map = |secret: i64| -> TRes {
        ws_fn.write(
            "maps/f.archmap",
            &format!(
                r#"archmap FMap using F {{
  origin fn_src observed via static_analysis @ "src/fn.rs:1-1";
  origin other_src observed via static_analysis @ "src/other.rs:1-1";
  origin sec_src observed via static_analysis @ "src/secret.rs:1-1";
  snapshot s0 by fn_src {{
    subject b1: Box by fn_src {{
      f = fn(x: Ref<Box>) => x.secret by fn_src;
      secret = {secret} by sec_src;
    }}
    subject u1: Aux by other_src {{
      other = 1 by other_src;
    }}
  }}
}}
"#
            ),
        )?;
        Ok(())
    };
    write_fn_map(5)?;
    let fn_lock = cli(&ws_fn, &["lock"]);
    assert_eq!(fn_lock.exit_code, 0, "fn_lock failed: {}", fn_lock.stdout);
    let fn_base = parse_env(&cli(&ws_fn, &["verify"]))?;
    assert_eq!(fn_base.verdict, Verdict::Established);
    let fn_base_h = fn_base.handle.as_deref().unwrap();

    // `secret` を -1 に変更（`fn_ok` は構文上 `b.secret` を参照していないが `b.f(b)` が実行時に参照する）。
    // `--changed src/other.rs` だけを渡した diff でも、`fn_ok` の `eval_digest` が `full_ir_digest` により
    // 不一致となり fail-closed (exit 65) する。
    write_fn_map(-1)?;
    ws_fn.write("src/secret.rs", "pub const SECRET: i64 = -1;\n")?;
    assert_eq!(cli(&ws_fn, &["lock", "--rehash"]).exit_code, 0);

    let diff_fn = parse_env(&cli(
        &ws_fn,
        &["diff", "--impact", "--changed", "src/other.rs"],
    ))?;
    let diff_fn_h = diff_fn.handle.as_deref().unwrap();
    let inc_fn_auto = cli(&ws_fn, &["verify", "--from-diff", diff_fn_h]);
    assert_eq!(
        inc_fn_auto.exit_code, 65,
        "FnCall invariant auto-discover must fail-closed when runtime-referenced field changed: {}",
        inc_fn_auto.stdout
    );
    assert!(
        parse_env(&inc_fn_auto)?
            .issues
            .iter()
            .any(|i| i.code == "baseline_not_found"),
        "expected baseline_not_found on auto-discover"
    );
    let inc_fn_exp = cli(
        &ws_fn,
        &["verify", "--from-diff", diff_fn_h, "--baseline", fn_base_h],
    );
    assert_eq!(
        inc_fn_exp.exit_code, 65,
        "FnCall invariant explicit --baseline must fail-closed with baseline_digest_mismatch: {}",
        inc_fn_exp.stdout
    );
    assert!(
        parse_env(&inc_fn_exp)?
            .issues
            .iter()
            .any(|i| i.code == "baseline_digest_mismatch"),
        "expected baseline_digest_mismatch on explicit --baseline"
    );

    // Major-2: `--limit max_bigint_bits=...` の変更が `eval_digest` に含まれ、偽継承しない。
    let ws_lim = TempWs::new("g1_r1_limits")?;
    ws_lim.write("src/x.rs", "pub const X: i64 = 2;\n")?;
    ws_lim.write("src/y.rs", "pub const Y: i64 = 1;\n")?;
    ws_lim.write(
        "archsig.workspace",
        r#"workspace LimInc {
  root ".";
  schemas ["schemas/l.atoms"];
  laws ["laws/l.law"];
  maps ["maps/l.archmap"];
  default_snapshot s0;
}
"#,
    )?;
    ws_lim.write(
        "schemas/l.atoms",
        r#"schema L version 1 {
  entity Num "num" {
    x: Z "x";
    y: Z "y";
  }
}
"#,
    )?;
    ws_lim.write(
        "laws/l.law",
        r#"law LLaw using L {
  invariant required pow_ok(n: Num) {
    n.x ^ 20 >= 0
  }
  invariant required y_ok(n: Num) {
    n.y >= 0
  }
}
"#,
    )?;
    ws_lim.write(
        "maps/l.archmap",
        r#"archmap LMap using L {
  origin x_src observed via static_analysis @ "src/x.rs:1-1";
  origin y_src observed via static_analysis @ "src/y.rs:1-1";
  snapshot s0 by x_src {
    subject n1: Num by x_src {
      x = 2 by x_src;
      y = 1 by y_src;
    }
  }
}
"#,
    )?;
    assert_eq!(cli(&ws_lim, &["lock"]).exit_code, 0);
    let lim_base = parse_env(&cli(&ws_lim, &["verify"]))?;
    assert_eq!(lim_base.verdict, Verdict::Established);
    let lim_base_h = lim_base.handle.as_deref().unwrap();
    let diff_lim = parse_env(&cli(
        &ws_lim,
        &[
            "--limit",
            "max_bigint_bits=16",
            "diff",
            "--impact",
            "--changed",
            "src/y.rs",
        ],
    ))?;
    let diff_lim_h = diff_lim.handle.as_deref().unwrap();
    let inc_lim_auto = cli(
        &ws_lim,
        &[
            "--limit",
            "max_bigint_bits=16",
            "verify",
            "--from-diff",
            diff_lim_h,
        ],
    );
    assert_eq!(
        inc_lim_auto.exit_code, 65,
        "tighter max_bigint_bits must invalidate auto-discovered baseline eval_digest: {}",
        inc_lim_auto.stdout
    );
    let inc_lim_exp = cli(
        &ws_lim,
        &[
            "--limit",
            "max_bigint_bits=16",
            "verify",
            "--from-diff",
            diff_lim_h,
            "--baseline",
            lim_base_h,
        ],
    );
    assert_eq!(
        inc_lim_exp.exit_code, 65,
        "tighter max_bigint_bits explicit --baseline must fail-closed: {}",
        inc_lim_exp.stdout
    );
    assert!(
        parse_env(&inc_lim_exp)?
            .issues
            .iter()
            .any(|i| i.code == "baseline_digest_mismatch"),
        "expected baseline_digest_mismatch for max_bigint_bits change, got: {}",
        inc_lim_exp.stdout
    );

    Ok(())
}

#[test]
fn g1_r1_audit_finding_id_baseline_parity_and_partial_verdict_sync() -> TRes {
    // Major-4a: 複数 baseline で `Finding.id` (`f_viol_0` vs `f_viol_1`) だけが異なっても
    // `ambiguous_baseline` に誤判定されず正しく継承できる。
    let ws = TempWs::new("g1_r1_finding_id")?;
    write_two_invariant_workspace(&ws, -5, 9)?; // 両方の invariant が refuted
    assert_eq!(cli(&ws, &["lock"]).exit_code, 0);

    // Baseline 1: 全 invariant 検証 (`balance_nonneg` = f_viol_0, `tier_valid` = f_viol_1)
    let v_all = parse_env(&cli(&ws, &["verify"]))?;
    assert_eq!(v_all.verdict, Verdict::Refuted);
    // Baseline 2: `--target BankLaw.tier_valid` 単独検証 (`tier_valid` = f_viol_0)
    let v_one = parse_env(&cli(&ws, &["verify", "--target", "BankLaw.tier_valid"]))?;
    assert_eq!(v_one.verdict, Verdict::Refuted);

    // `balance.rs` だけ変更（`balance_nonneg` のみ再評価、`tier_valid` は自動探索ベースラインから継承）
    let diff = parse_env(&cli(
        &ws,
        &["diff", "--impact", "--changed", "src/balance.rs"],
    ))?;
    let diff_h = diff.handle.as_deref().unwrap();
    let inc = cli(&ws, &["verify", "--from-diff", diff_h]);
    assert_eq!(
        inc.exit_code, 1,
        "auto-discovered baselines differing only in Finding.id must not trigger ambiguous_baseline: {}",
        inc.stdout
    );
    let inc_env = parse_env(&inc)?;
    assert_eq!(inc_env.verdict, Verdict::Refuted);
    assert!(
        inc_env
            .issues
            .iter()
            .all(|i| i.code != "ambiguous_baseline"),
        "unexpected ambiguous_baseline: {:?}",
        inc_env.issues
    );

    // Major-4b: 影響 invariant が partial (supervaluation) を経て `ESTABLISHED` になっても
    // `certificates["verify_outcomes"]["overall_verdict"] == "established"` かつ
    // `certificates["incremental_verify"]["unmodeled_paths"]` が保持される。
    let ws_p = TempWs::new("g1_r1_partial_sync")?;
    ws_p.write("src/balance.rs", "pub const BALANCE: Option<i64> = None;\n")?;
    ws_p.write("src/tier.rs", "pub const TIER: i64 = 2;\n")?;
    ws_p.write("src/unmodeled.rs", "pub fn u() {}\n")?;
    ws_p.write(
        "archsig.workspace",
        r#"workspace PartialSync {
  root ".";
  schemas ["schemas/p.atoms"];
  laws ["laws/p.law"];
  maps ["maps/p.archmap"];
  default_snapshot s0;
}
"#,
    )?;
    ws_p.write(
        "schemas/p.atoms",
        r#"schema P version 1 {
  entity Account "acc" {
    balance: Z "balance";
    tier: Z "tier";
  }
}
"#,
    )?;
    ws_p.write(
        "laws/p.law",
        r#"law PLaw using P {
  invariant required bal_or_tier(a: Account) {
    a.tier >= 1 or a.balance >= 0
  }
  invariant required tier_ok(a: Account) {
    a.tier >= 1
  }
}
"#,
    )?;
    ws_p.write(
        "maps/p.archmap",
        r#"archmap PMap using P {
  origin bal_src observed via static_analysis @ "src/balance.rs:1-1";
  origin tier_src observed via static_analysis @ "src/tier.rs:1-1";
  snapshot s0 by bal_src {
    subject a1: Account by bal_src {
      tier = 2 by tier_src;
    }
  }
}
"#,
    )?;
    let p_lock = cli(&ws_p, &["lock"]);
    assert_eq!(p_lock.exit_code, 0, "p_lock failed: {}", p_lock.stdout);
    let base_p = parse_env(&cli(&ws_p, &["verify"]))?;
    assert_eq!(base_p.verdict, Verdict::Established);

    let diff_p = parse_env(&cli(
        &ws_p,
        &[
            "diff",
            "--impact",
            "--changed",
            "src/balance.rs",
            "--changed",
            "src/unmodeled.rs",
        ],
    ))?;
    let diff_p_h = diff_p.handle.as_deref().unwrap();
    let inc_p = cli(&ws_p, &["verify", "--from-diff", diff_p_h]);
    assert_eq!(inc_p.exit_code, 0, "stdout: {}", inc_p.stdout);
    let inc_p_env = parse_env(&inc_p)?;
    assert_eq!(inc_p_env.verdict, Verdict::Established);
    let inc_p_ev = load_evidence(
        &ws_p.root.join(".archsig"),
        inc_p_env.handle.as_deref().expect("inc_p handle"),
    )?;
    assert_eq!(
        inc_p_ev
            .certificates
            .get("verify_outcomes")
            .and_then(|v| v.as_obj("vo").ok())
            .and_then(|m| m.get("overall_verdict"))
            .and_then(|v| v.as_str("ov").ok()),
        Some("established"),
        "verify_outcomes.overall_verdict must stay in sync with final envelope verdict: {:?}",
        inc_p_ev.certificates.get("verify_outcomes")
    );
    let unmodeled = inc_p_ev
        .certificates
        .get("incremental_verify")
        .and_then(|v| v.as_obj("iv").ok())
        .and_then(|m| m.get("unmodeled_paths"))
        .and_then(|v| v.as_arr("up").ok())
        .unwrap_or(&[]);
    assert_eq!(unmodeled.len(), 1);
    assert_eq!(unmodeled[0].as_str("p").ok(), Some("src/unmodeled.rs"));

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
fn g1_r2_audit_nested_data_type_invalidates_eval_digest() -> TRes {
    // Major-1 (R2): `data Outer = Wrap(Inner)` の内側 `data Inner` の定義変更が
    // `inv_outer` の `eval_digest` を無効化し、偽の `ESTABLISHED` 継承を起こさない。
    let ws = TempWs::new("g1_r2_nested_data")?;
    ws.write("src/box.rs", "pub const BOX: i64 = 1;\n")?;
    ws.write("src/other.rs", "pub const OTHER: i64 = 1;\n")?;
    ws.write(
        "archsig.workspace",
        r#"workspace NestedDataInc {
  root ".";
  schemas ["schemas/nd.atoms"];
  laws ["laws/nd.law"];
  maps ["maps/nd.archmap"];
  default_snapshot s0;
}
"#,
    )?;
    let write_schema = |inner_def: &str| -> TRes {
        ws.write(
            "schemas/nd.atoms",
            &format!(
                r#"schema ND version 1 {{
  data Inner "inner" {{
    {inner_def}
  }}
  data Outer "outer" {{
    Wrap(Inner) "wrap";
  }}
  entity Box "box" {{
    o: Outer "outer";
  }}
  entity Aux "aux" {{
    other: Z "other";
  }}
}}
"#
            ),
        )?;
        Ok(())
    };
    write_schema(r#"Only "only";"#)?;
    ws.write(
        "laws/nd.law",
        r#"law NDLaw using ND {
  invariant required inv_outer(b: Box) {
    forall x: Outer. x == b.o
  }
  invariant required other_ok(u: Aux) {
    u.other >= 0
  }
}
"#,
    )?;
    ws.write(
        "maps/nd.archmap",
        r#"archmap NDMap using ND {
  origin box_src observed via static_analysis @ "src/box.rs:1-1";
  origin other_src observed via static_analysis @ "src/other.rs:1-1";
  snapshot s0 by box_src {
    subject b1: Box by box_src {
      o = Wrap(Only) by box_src;
    }
    subject u1: Aux by other_src {
      other = 1 by other_src;
    }
  }
}
"#,
    )?;
    let lk = cli(&ws, &["lock"]);
    assert_eq!(lk.exit_code, 0, "lock failed: {}", lk.stdout);
    let base = parse_env(&cli(&ws, &["verify"]))?;
    assert_eq!(base.verdict, Verdict::Established);
    let base_h = base.handle.as_deref().unwrap().to_owned();

    // 内側 `Inner` にコンストラクタ `Extra` を追加（`inv_outer` は全件 verify で REFUTED になる）。
    // `src/other.rs` だけ変更した diff に対し、`verify --from-diff` は偽の ESTABLISHED を継承してはならない。
    write_schema("Only \"only\";\n    Extra \"extra\";")?;
    assert_eq!(cli(&ws, &["lock", "--rehash"]).exit_code, 0);
    let diff = parse_env(&cli(
        &ws,
        &["diff", "--impact", "--changed", "src/other.rs"],
    ))?;
    let diff_h = diff.handle.as_deref().unwrap();

    let inc_auto = cli(&ws, &["verify", "--from-diff", diff_h]);
    assert_eq!(
        inc_auto.exit_code, 65,
        "nested data change must invalidate auto-discovered baseline: {}",
        inc_auto.stdout
    );
    assert!(
        parse_env(&inc_auto)?
            .issues
            .iter()
            .any(|i| i.code == "baseline_not_found"),
        "expected baseline_not_found on auto-discover: {}",
        inc_auto.stdout
    );

    let inc_exp = cli(
        &ws,
        &["verify", "--from-diff", diff_h, "--baseline", &base_h],
    );
    assert_eq!(
        inc_exp.exit_code, 65,
        "nested data change must fail-closed with baseline_digest_mismatch: {}",
        inc_exp.stdout
    );
    assert!(
        parse_env(&inc_exp)?
            .issues
            .iter()
            .any(|i| i.code == "baseline_digest_mismatch"),
        "expected baseline_digest_mismatch on explicit --baseline: {}",
        inc_exp.stdout
    );

    // 全件 `verify` は実際に `REFUTED` を返すことを確認。
    let full = parse_env(&cli(&ws, &["verify", "--no-cache"]))?;
    assert_eq!(full.verdict, Verdict::Refuted);

    Ok(())
}
