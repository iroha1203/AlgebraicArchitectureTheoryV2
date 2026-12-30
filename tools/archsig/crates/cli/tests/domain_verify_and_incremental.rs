//! `verify`（増分検証 `--from-diff`・`--include-optional`・`--jobs`・キャッシュ隔離・改ざん検出）領域 E2E テスト。

use crate::common::fixtures::write_two_invariant_workspace;
use crate::common::{TRes, TempWs, cli, parse_env};
use archsig_ir::{
    DomainFindingCode, FindingCode, NextAction, Severity, Verdict, WireJson, WireJsonExt,
    store::load_evidence,
};
use std::fs;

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

#[test]
fn issues_8552_8553_8554_regressions() -> TRes {
    // #8552: verify --from-diff with 0 unaffected / ancestor --baseline / --snapshot S --locked
    {
        let ws = TempWs::new("iss8552_incremental_locked")?;
        ws.write("src/a.rs", "let a = 1;\n")?;
        ws.write("src/b.rs", "let b = 2;\n")?;
        let schema = r#"
schema S52 version 1 {
  entity A "a" { v: Z "v"; }
  entity B "b" { w: Z "w"; }
}
"#;
        let law = r#"
law L52 using S52 {
  invariant required a_pos(a: A) { a.v > 0 }
  invariant required b_pos(b: B) { b.w > 0 }
}
"#;
        let map = r#"
archmap M52 using S52 {
  origin oa1 observed via static_analysis @ "src/a.rs:1-1";
  origin ob1 observed via static_analysis @ "src/b.rs:1-1";
  snapshot v1 by oa1 {
    subject a1: A { v = 1; }
    subject b1: B { w = 2 by ob1; }
  }
}
"#;
        ws.setup_ws(schema, law, map)?;
        assert_eq!(cli(&ws, &["lock"]).exit_code, 0);
        let ver_v1 = parse_env(&cli(&ws, &["verify", "--snapshot", "v1"]))?;
        assert_eq!(ver_v1.exit_code, 0);
        let h_v1 = ver_v1.handle.expect("v1 verify handle");

        // Edit src/a.rs and record v2 extends v1 with new anchor on src/a.rs
        ws.write("src/a.rs", "let a = 10;\n")?;
        let map_v2 = r#"
archmap M52 using S52 {
  origin oa1 observed via static_analysis @ "src/a.rs:1-1";
  origin ob1 observed via static_analysis @ "src/b.rs:1-1";
  origin oa2 observed via static_analysis @ "src/a.rs:1-1";
  snapshot v1 by oa1 {
    subject a1: A { v = 1; }
    subject b1: B { w = 2 by ob1; }
  }
  snapshot v2 extends v1 by oa2 {
    update a1 { v = 10; }
  }
}
"#;
        ws.write("maps/m.archmap", map_v2)?;
        // Refresh lock so oa2 & ob1 are fresh, then verify --snapshot v2 --from-diff --baseline h_v1
        assert_eq!(cli(&ws, &["lock", "--rehash"]).exit_code, 0);
        let dif_a = parse_env(&cli(&ws, &["diff", "--impact", "--changed", "src/a.rs"]))?;
        let h_dif_a = dif_a.handle.expect("diff handle");
        let inc_anc = cli(
            &ws,
            &[
                "verify",
                "--snapshot",
                "v2",
                "--from-diff",
                &h_dif_a,
                "--baseline",
                &h_v1,
            ],
        );
        assert_eq!(
            inc_anc.exit_code, 0,
            "#8552 ancestor --baseline v1 must work for v2 extends v1: {}",
            inc_anc.stdout
        );

        // 0 unaffected invariants (both src/a.rs and src/b.rs changed) succeeds without prior v2 baseline
        let dif_ab = parse_env(&cli(
            &ws,
            &["diff", "--impact", "--changed", "src/a.rs,src/b.rs"],
        ))?;
        let h_dif_ab = dif_ab.handle.expect("diff ab handle");
        let inc_zero = cli(
            &ws,
            &["verify", "--snapshot", "v2", "--from-diff", &h_dif_ab],
        );
        assert_eq!(
            inc_zero.exit_code, 0,
            "#8552 0 unaffected invariants must succeed without baseline: {}",
            inc_zero.stdout
        );

        // --snapshot v2 --locked: v1 has an old anchor on src/old.rs that goes stale,
        // while v2 replaces it with src/new.rs (fresh) -> --snapshot v2 --locked must pass!
        ws.write("src/old.rs", "let old = 1;\n")?;
        ws.write("src/new.rs", "let new = 10;\n")?;
        let map_locked = r#"
archmap M52 using S52 {
  origin o_old observed via static_analysis @ "src/old.rs:1-1";
  origin o_new observed via static_analysis @ "src/new.rs:1-1";
  snapshot v1 by o_old {
    subject a1: A { v = 1; }
  }
  snapshot v2 extends v1 by o_new {
    update a1 { v = 10; }
  }
}
"#;
        ws.write("maps/m.archmap", map_locked)?;
        assert_eq!(cli(&ws, &["lock", "--rehash"]).exit_code, 0);
        // Make src/old.rs stale; v2's anchor is src/new.rs (fresh)
        ws.write("src/old.rs", "let old = 999;\n")?;
        let v2_locked_ok = cli(&ws, &["verify", "--snapshot", "v2", "--locked"]);
        assert_eq!(
            v2_locked_ok.exit_code, 0,
            "#8552 --snapshot v2 --locked should pass when v2 anchors are fresh: {}",
            v2_locked_ok.stdout
        );
        // Make src/new.rs stale -> --snapshot v2 --locked must fail-closed (exit 65)
        ws.write("src/new.rs", "let new = 999;\n")?;
        let v2_locked_fail = cli(&ws, &["verify", "--snapshot", "v2", "--locked"]);
        assert_eq!(
            v2_locked_fail.exit_code, 65,
            "#8552 --snapshot v2 --locked must reject stale v2 anchor: {}",
            v2_locked_fail.stdout
        );
    }

    // #8553: TLA+ lasso back-edge action, multi-entity deadlock --from-tla, --from-mapping --law-module re-scoping
    {
        let ws = TempWs::new("iss8553_tla")?;
        let schema = r#"
schema S53 version 1 {
  entity Worker "w" {
    st: Z "st";
  }
  entity Queue "q" {
    sz: Z "sz";
  }
}
"#;
        let law = r#"
law ModA using S53 {
  view done(w: Worker): Bool = w.st == 2;
  operation step_a(w: Worker) when w.st < 2 { w.st' = 1 - w.st; }
  operation pair_op(w: Worker, q: Queue) when w.st == 0 and q.sz == 0 {
    w.st' = 1;
    q.sz' = 1;
  }
}
law ModB using S53 {
  view done(w: Worker): Bool = w.st == 2;
  operation step_a(w: Worker) when w.st < 2 { w.st' = 1 - w.st; }
}
law ModDl using S53 {
  operation pair_op(w: Worker, q: Queue) when w.st == 0 and q.sz == 0 {
    w.st' = 1;
    q.sz' = 1;
  }
}
law ModNoView using S53 {
  operation step_a(w: Worker) when w.st < 2 { w.st' = 1 - w.st; }
}
"#;
        let map = r#"
archmap M53 using S53 {
  origin o1 specification via human_adopted note "seed";
  snapshot v0 by o1 {
    subject w1: Worker { st = 0; }
    subject q1: Queue { sz = 0; }
  }
}
"#;
        ws.setup_ws(schema, law, map)?;
        let exp = cli(
            &ws,
            &[
                "tla",
                "export",
                "--snapshot",
                "v0",
                "--law-module",
                "ModA",
                "--subject",
                "w1",
                "--op",
                "step_a",
                "--bound",
                "st=0..2",
                "--eventually",
                "done",
                "--out",
                "tla_a",
                "--create-parents",
            ],
        );
        assert_eq!(exp.exit_code, 0, "exp={}", exp.stdout);

        // --from-mapping --law-module ModB re-scopes view `done` to ModB.done
        let re_exp = cli(
            &ws,
            &[
                "tla",
                "export",
                "--from-mapping",
                "tla_a/tla-mapping.json",
                "--law-module",
                "ModB",
                "--out",
                "tla_b",
                "--create-parents",
            ],
        );
        assert_eq!(
            re_exp.exit_code, 0,
            "#8553 --from-mapping --law-module ModB must re-scope view: {}",
            re_exp.stdout
        );

        // --from-mapping --law-module ModNoView fails (exit 65) because `done` does not exist in ModNoView
        let re_fail = cli(
            &ws,
            &[
                "tla",
                "export",
                "--from-mapping",
                "tla_a/tla-mapping.json",
                "--law-module",
                "ModNoView",
                "--out",
                "tla_noview",
                "--create-parents",
            ],
        );
        assert_eq!(
            re_fail.exit_code, 65,
            "#8553 missing view in overridden --law-module must exit 65: {}",
            re_fail.stdout
        );

        // Lasso back-edge action preserved into plan-obs --test-cases --from-tla
        let lasso_log = "TLC2 Version 2026.12.27\nParsing file ModA_v0.tla\nError: Temporal property Prop_done was violated.\nError: The following behavior constitutes a counter-example:\nState 1: <Initial predicate>\n/\\ st = 0\nState 2: <Action_step_a line 10, col 1 to line 12, col 1 of module ModA_v0>\n/\\ st = 1\nBack to state 1: <Action_step_a line 10, col 1 to line 12, col 1 of module ModA_v0>\n4 states generated, 2 distinct states found, 0 states left on queue.\nFinished in 00s at (2026-12-27 11:26:13)\n";
        ws.write("tla_a/lasso.log", lasso_log)?;
        let ing = parse_env(&cli(
            &ws,
            &[
                "tla",
                "ingest",
                "--mapping",
                "tla_a/tla-mapping.json",
                "--tlc-log",
                "tla_a/lasso.log",
                "--map",
                "maps/m.archmap",
                "--snapshot",
                "v_lasso",
            ],
        ))?;
        assert_eq!(ing.exit_code, 1);
        let h_tla = ing.handle.expect("tla handle");
        let tc = cli(
            &ws,
            &["plan-obs", "--test-cases", "--from-tla", &h_tla, "-H"],
        );
        assert_eq!(tc.exit_code, 0, "tc={}", tc.stdout);
        assert!(
            tc.stdout.contains("Back to State 1") && tc.stdout.contains("step_a"),
            "#8553 lasso back-edge action must appear in TC-TLA-01: {}",
            tc.stdout
        );

        // Multi-entity deadlock --from-tla
        let exp_dl = cli(
            &ws,
            &[
                "tla",
                "export",
                "--snapshot",
                "v0",
                "--law-module",
                "ModDl",
                "--subject",
                "w1",
                "--subject",
                "q1",
                "--op",
                "pair_op",
                "--bound",
                "st=0..2",
                "--bound",
                "sz=0..2",
                "--out",
                "tla_dl",
                "--create-parents",
            ],
        );
        assert_eq!(exp_dl.exit_code, 0, "exp_dl={}", exp_dl.stdout);
        let dl_log = "TLC2 Version 2026.12.27\nParsing file ModDl_v0.tla\nError: Deadlock reached.\nError: The following behavior constitutes a counter-example:\nState 1: <Initial predicate>\n/\\ w1_st = 0\n/\\ q1_sz = 0\nState 2: <Action_pair_op_w1_q1 line 10, col 1 to line 14, col 1 of module ModDl_v0>\n/\\ w1_st = 1\n/\\ q1_sz = 1\n2 states generated, 2 distinct states found, 0 states left on queue.\nFinished in 00s at (2026-12-27 11:26:13)\n";
        ws.write("tla_dl/dl.log", dl_log)?;
        let ing_dl = parse_env(&cli(
            &ws,
            &[
                "tla",
                "ingest",
                "--mapping",
                "tla_dl/tla-mapping.json",
                "--tlc-log",
                "tla_dl/dl.log",
                "--map",
                "maps/m.archmap",
                "--snapshot",
                "v_dl",
            ],
        ))?;
        assert_eq!(ing_dl.exit_code, 1);
        let h_dl = ing_dl.handle.expect("dl handle");
        let tc_dl = cli(&ws, &["plan-obs", "--test-cases", "--from-tla", &h_dl]);
        assert_eq!(
            tc_dl.exit_code, 0,
            "#8553 multi-entity deadlock --from-tla must succeed: {}",
            tc_dl.stdout
        );
    }

    // #8554: 3-branch compose --merge on Z + linear inequalities -> ESTABLISHED + verify --on
    {
        let ws = TempWs::new("iss8554_merge3")?;
        let schema = r#"
schema S54 version 1 {
  entity Budget "b" {
    x: Z "x";
    y: Z "y";
    z: Z "z";
  }
}
"#;
        let law = r#"
law L54 using S54 {
  invariant required cap(b: Budget) { b.x + b.y + b.z <= 10 }
  change c1(b: Budget) { allow b.x = 3; goal b.x' == 3; }
  change c2(b: Budget) { allow b.y = 3; goal b.y' == 3; }
  change c3(b: Budget) { allow b.z = 3; goal b.z' == 3; }
  change c3_bad(b: Budget) { allow b.z = 8; goal b.z' == 8; }
}
"#;
        let map = r#"
archmap M54 using S54 {
  origin o1 specification via human_adopted note "seed";
  snapshot v0 by o1 { subject b1: Budget { x = 0; y = 0; z = 0; } }
}
"#;
        ws.setup_ws(schema, law, map)?;
        let h1 = parse_env(&cli(&ws, &["solve", "--change", "L54.c1"]))?
            .handle
            .unwrap();
        let h2 = parse_env(&cli(&ws, &["solve", "--change", "L54.c2"]))?
            .handle
            .unwrap();
        let h3 = parse_env(&cli(&ws, &["solve", "--change", "L54.c3"]))?
            .handle
            .unwrap();
        let h3_bad = parse_env(&cli(&ws, &["solve", "--change", "L54.c3_bad"]))?
            .handle
            .unwrap();

        let m_ok = parse_env(&cli(
            &ws,
            &[
                "compose",
                "--merge",
                &format!("{h1}#0"),
                &format!("{h2}#0"),
                &format!("{h3}#0"),
            ],
        ))?;
        assert_eq!(
            m_ok.exit_code, 0,
            "#8554 3-branch Z ineq merge ok: {m_ok:?}"
        );
        let hm = m_ok.handle.expect("merge handle");
        let ver_m = cli(&ws, &["verify", "--on", &format!("{hm}#0")]);
        assert_eq!(
            ver_m.exit_code, 0,
            "#8554 verify --on 3-branch merged handle must succeed: {}",
            ver_m.stdout
        );

        let m_bad = cli(
            &ws,
            &[
                "compose",
                "--merge",
                &format!("{h1}#0"),
                &format!("{h2}#0"),
                &format!("{h3_bad}#0"),
            ],
        );
        assert_eq!(
            m_bad.exit_code, 1,
            "#8554 violating 3-branch merge must be refuted: {}",
            m_bad.stdout
        );
    }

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
fn issue_8578_incremental_verify_determinism_jobs_and_tamper_fail_closed() -> TRes {
    let ws = TempWs::new("iss8578_inc_det_tamper")?;
    ws.write("src/m0.py", "VAL = 10\nCAP = 100\n")?;
    ws.write("src/m1.py", "VAL = 20\nCAP = 100\n")?;
    let schema = r#"
schema S78 version 1 {
  entity M0 "mod 0" { val: Z "v"; cap: Z "c"; }
  entity M1 "mod 1" { val: Z "v"; cap: Z "c"; }
}
"#;
    let law = r#"
law L78 using S78 {
  invariant required ok0(x: M0) { x.val >= 0 and x.val <= x.cap }
  invariant required ok1(x: M1) { x.val >= 0 and x.val <= x.cap }
}
"#;
    let map = r#"
archmap M78 using S78 {
  origin sa0 observed via static_analysis @ "src/m0.py:1-2";
  origin sa1 observed via static_analysis @ "src/m1.py:1-2";
  snapshot v0 by sa0 {
    subject a0: M0 by sa0 @ "src/m0.py:1-2" { val = 10; cap = 100; }
    subject b0: M1 by sa1 @ "src/m1.py:1-2" { val = 20; cap = 100; }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;
    assert_eq!(parse_env(&cli(&ws, &["lock"]))?.exit_code, 0);

    let base_env = parse_env(&cli(
        &ws,
        &["verify", "--snapshot", "v0", "--no-cache", "--locked"],
    ))?;
    assert_eq!(base_env.exit_code, 0);
    let h_base = base_env.handle.clone().expect("base handle");

    // 1 ファイル変更 + record + diff --impact
    ws.write("src/m0.py", "VAL = 25\nCAP = 100\n")?;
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
                "sa0",
                "--at",
                "src/m0.py:1-2",
                "--set",
                "a0.val=25",
            ],
        ))?
        .exit_code,
        0
    );
    let diff_env = parse_env(&cli(
        &ws,
        &[
            "diff",
            "--impact",
            "--changed",
            "src/m0.py",
            "--no-cache",
            "--locked",
        ],
    ))?;
    assert_eq!(diff_env.exit_code, 0);
    let h_diff = diff_env.handle.clone().expect("diff handle");

    // 1. --jobs 1 と --jobs 4 と --locked のバイト完全決定論一致
    let inc_j1 = cli(
        &ws,
        &[
            "verify",
            "--from-diff",
            &h_diff,
            "--baseline",
            &h_base,
            "--snapshot",
            "v0",
            "--no-cache",
            "--locked",
            "--jobs",
            "1",
        ],
    );
    let inc_j4 = cli(
        &ws,
        &[
            "verify",
            "--from-diff",
            &h_diff,
            "--baseline",
            &h_base,
            "--snapshot",
            "v0",
            "--no-cache",
            "--locked",
            "--jobs",
            "4",
        ],
    );
    assert_eq!(inc_j1.exit_code, 0, "inc_j1 failed: {}", inc_j1.stdout);
    assert_eq!(
        inc_j1.stdout, inc_j4.stdout,
        "--jobs 1 and --jobs 4 must produce byte-identical stdout"
    );

    // フル verify との判定・findings 一致
    let full_env = parse_env(&cli(
        &ws,
        &["verify", "--snapshot", "v0", "--no-cache", "--locked"],
    ))?;
    let inc_env = parse_env(&inc_j1)?;
    assert_eq!(inc_env.verdict, full_env.verdict);
    assert_eq!(inc_env.findings, full_env.findings);

    // 2. 改ざん検知 A: ベースライン evidence の inputs.observed_facts 内 1 バイト改ざん -> exit 65
    let ev_path = ws.root.join(format!(".archsig/evidence/{h_base}.json"));
    let orig_ev = fs::read_to_string(&ev_path)?;
    let tampered_inputs = orig_ev.replacen("\"src/m0.py\"", "\"src/m9.py\"", 1);
    assert_ne!(
        orig_ev, tampered_inputs,
        "tamper replacement must take effect"
    );
    fs::write(&ev_path, &tampered_inputs)?;
    let res_tamper_inputs = cli(
        &ws,
        &[
            "verify",
            "--from-diff",
            &h_diff,
            "--baseline",
            &h_base,
            "--snapshot",
            "v0",
            "--no-cache",
        ],
    );
    assert_eq!(
        res_tamper_inputs.exit_code, 65,
        "1-byte tamper in baseline evidence inputs must exit 65: {}",
        res_tamper_inputs.stdout
    );
    fs::write(&ev_path, &orig_ev)?;

    // 3. 改ざん検知 B: ベースライン evidence の certificates 内 1 バイト改ざん -> exit 65
    let tampered_certs = orig_ev.replacen("\"checked_tuples\": 2", "\"checked_tuples\": 3", 1);
    assert_ne!(
        orig_ev, tampered_certs,
        "cert tamper replacement must take effect"
    );
    fs::write(&ev_path, &tampered_certs)?;
    let res_tamper_certs = cli(
        &ws,
        &[
            "verify",
            "--from-diff",
            &h_diff,
            "--baseline",
            &h_base,
            "--snapshot",
            "v0",
            "--no-cache",
        ],
    );
    assert_eq!(
        res_tamper_certs.exit_code, 65,
        "1-byte tamper in baseline evidence certificates must exit 65: {}",
        res_tamper_certs.stdout
    );
    fs::write(&ev_path, &orig_ev)?;

    // 4. 改ざん検知 C: ベースライン store/<h_base>.json 内 1 バイト改ざん -> exit 65
    let store_path = ws.root.join(format!(".archsig/store/{h_base}.json"));
    let orig_store = fs::read_to_string(&store_path)?;
    let tampered_store = orig_store.replacen("\"established\"", "\"refuted\"", 1);
    assert_ne!(
        orig_store, tampered_store,
        "store tamper replacement must take effect"
    );
    fs::write(&store_path, &tampered_store)?;
    let res_tamper_store = cli(
        &ws,
        &[
            "verify",
            "--from-diff",
            &h_diff,
            "--baseline",
            &h_base,
            "--snapshot",
            "v0",
            "--no-cache",
        ],
    );
    assert_eq!(
        res_tamper_store.exit_code, 65,
        "1-byte tamper in baseline store must exit 65: {}",
        res_tamper_store.stdout
    );
    fs::write(&store_path, &orig_store)?;

    // 復元後は再び exit 0 で成功すること
    let restored = cli(
        &ws,
        &[
            "verify",
            "--from-diff",
            &h_diff,
            "--baseline",
            &h_base,
            "--snapshot",
            "v0",
            "--no-cache",
        ],
    );
    assert_eq!(
        restored.exit_code, 0,
        "restored baseline must succeed: {}",
        restored.stdout
    );

    Ok(())
}

#[test]
fn issue_8591_verify_include_optional_and_cache_isolation() -> TRes {
    let ws = TempWs::new("iss8591_verify_opt")?;
    ws.write("src/web.py", "HTTP_ONLY = True\nSECURE = False\n")?;

    let schema = r#"
schema S91 version 1 {
  entity WebCfg "web settings" {
    http_only: Bool "HttpOnly cookie flag";
    secure: Bool "Secure cookie flag";
  }
}
"#;
    let law = r#"
law L91 using S91 {
  invariant required req_http_only(w: WebCfg) { w.http_only }
  invariant optional opt_secure(w: WebCfg) { w.secure }
}
"#;
    let map = r#"
archmap M91 using S91 {
  origin sa observed via static_analysis @ "src/web.py:1-2";
  snapshot v_dev by sa {
    subject w1: WebCfg by sa @ "src/web.py:1-2" {
      http_only = true;
      secure = false;
    }
  }
  snapshot v_bad by sa {
    subject w1: WebCfg by sa @ "src/web.py:1-2" {
      http_only = false;
      secure = false;
    }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;
    assert_eq!(parse_env(&cli(&ws, &["fmt"]))?.exit_code, 0);
    assert_eq!(parse_env(&cli(&ws, &["lock"]))?.exit_code, 0);

    // 1. フラグなし: required 全通過 -> exit 0・findings 0 件
    let v_plain = parse_env(&cli(&ws, &["verify", "--snapshot", "v_dev"]))?;
    assert_eq!(v_plain.exit_code, 0);
    assert_eq!(v_plain.verdict, Verdict::Established);
    assert!(v_plain.findings.is_empty());

    // 2. --include-optional: required 全通過＋optional 違反 -> exit 0 維持 + warning finding (role=optional)
    let v_opt = parse_env(&cli(
        &ws,
        &["verify", "--snapshot", "v_dev", "--include-optional"],
    ))?;
    assert_eq!(
        v_opt.exit_code, 0,
        "optional violation must not block exit 0: {v_opt:?}"
    );
    assert_eq!(v_opt.verdict, Verdict::Established);
    assert_eq!(v_opt.findings.len(), 1);
    assert_eq!(v_opt.findings[0].severity, Severity::Warning);
    assert_eq!(
        v_opt.findings[0].detail.as_obj("d")?.get("role"),
        Some(&WireJson::Str("optional".to_owned()))
    );

    // キャッシュ非汚染: 再度フラグなしで実行しても warning が漏れない
    let v_plain_cached = parse_env(&cli(&ws, &["verify", "--snapshot", "v_dev"]))?;
    assert_eq!(v_plain_cached.exit_code, 0);
    assert!(v_plain_cached.findings.is_empty());

    // 3. required 違反 + optional 違反併存 -> exit 1 (Refuted), blocking + warning 両方報告
    let v_both = parse_env(&cli(
        &ws,
        &["verify", "--snapshot", "v_bad", "--include-optional"],
    ))?;
    assert_eq!(v_both.exit_code, 1);
    assert_eq!(v_both.verdict, Verdict::Refuted);
    assert!(
        v_both
            .findings
            .iter()
            .any(|f| f.severity == Severity::Blocking)
    );
    assert!(
        v_both
            .findings
            .iter()
            .any(|f| f.severity == Severity::Warning)
    );

    // 4. --jobs 1 vs --jobs 4 バイト完全決定論
    let j1 = cli(
        &ws,
        &[
            "verify",
            "--snapshot",
            "v_dev",
            "--include-optional",
            "--jobs",
            "1",
            "--no-cache",
        ],
    );
    let j4 = cli(
        &ws,
        &[
            "verify",
            "--snapshot",
            "v_dev",
            "--include-optional",
            "--jobs",
            "4",
            "--no-cache",
        ],
    );
    assert_eq!(j1.exit_code, 0);
    assert_eq!(j1.stdout, j4.stdout);

    // 5. 競合フラグ fail-closed (exit 64)
    assert_eq!(
        parse_env(&cli(&ws, &["verify", "--all-words", "--include-optional"]))?.exit_code,
        64
    );
    assert_eq!(
        parse_env(&cli(
            &ws,
            &["verify", "--closed-scope", "--include-optional"]
        ))?
        .exit_code,
        64
    );

    // 6. Major-1 回帰: 欠測あり partial 経路での `--include-optional` が
    //    (a) required 全補完成立時に偽 Undetermined / 偽 Refuted に化けず Established + warning を返すこと
    //    (b) required 欠測で Undetermined のときも optional warning を保持すること
    let ws_p = TempWs::new("iss8591_partial_opt")?;
    ws_p.write("src/p.py", "X = 1\n")?;
    let p_schema = r#"
schema P91 version 1 {
  entity Cfg "partial config" {
    a: Bool "tautology var";
    b: Bool "required flag";
    opt_flag: Bool "optional hardening flag";
  }
}
"#;
    let p_law = r#"
law P91Law using P91 {
  invariant required taut_req(c: Cfg) { c.a or (not c.a) }
  invariant required need_b(c: Cfg) { c.b }
  invariant optional opt_hard(c: Cfg) { c.opt_flag }
}
"#;
    let p_map = r#"
archmap P91Map using P91 {
  origin sa observed via static_analysis @ "src/p.py:1-1";
  snapshot s_partial_ok by sa {
    subject c1: Cfg by sa @ "src/p.py:1-1" {
      b = true;
      opt_flag = false;
    }
  }
  snapshot s_partial_ref by sa {
    subject c1: Cfg by sa @ "src/p.py:1-1" {
      b = false;
      opt_flag = false;
    }
  }
}
"#;
    ws_p.setup_ws(p_schema, p_law, p_map)?;
    assert_eq!(parse_env(&cli(&ws_p, &["lock"]))?.exit_code, 0);
    // (a) `a` が欠測なので partial 経路に入るが、taut_req は全補完成立・need_b は既知成立・opt_hard のみ違反 -> Established (exit 0) + 1 warning
    let p_ok = parse_env(&cli(
        &ws_p,
        &["verify", "--snapshot", "s_partial_ok", "--include-optional"],
    ))?;
    assert_eq!(
        p_ok.exit_code, 0,
        "Major-1 partial + --include-optional must remain Established (exit 0), not false Undetermined/Refuted: {p_ok:?}"
    );
    assert_eq!(p_ok.verdict, Verdict::Established);
    assert_eq!(p_ok.findings.len(), 1);
    assert_eq!(p_ok.findings[0].severity, Severity::Warning);
    assert_eq!(
        p_ok.findings[0].detail.as_obj("d")?.get("role"),
        Some(&WireJson::Str("optional".to_owned()))
    );
    // (b) required 違反 + 欠測 + optional 違反 -> Refuted (exit 1) かつ blocking + warning 両方保持
    let p_ref = parse_env(&cli(
        &ws_p,
        &[
            "verify",
            "--snapshot",
            "s_partial_ref",
            "--include-optional",
        ],
    ))?;
    assert_eq!(p_ref.exit_code, 1);
    assert!(
        p_ref
            .findings
            .iter()
            .any(|f| f.severity == Severity::Blocking)
    );
    assert!(
        p_ref
            .findings
            .iter()
            .any(|f| f.severity == Severity::Warning)
    );

    // 7. `--from-diff` と `--include-optional` の併用
    let d_h = parse_env(&cli(&ws, &["diff", "--impact", "--changed", "src/web.py"]))?;
    assert_eq!(d_h.exit_code, 0);
    let v_from_diff = parse_env(&cli(
        &ws,
        &[
            "verify",
            "--snapshot",
            "v_dev",
            "--from-diff",
            d_h.handle.as_deref().expect("diff handle"),
            "--include-optional",
        ],
    ))?;
    assert_eq!(v_from_diff.exit_code, 0);
    assert_eq!(v_from_diff.findings.len(), 1);
    assert_eq!(v_from_diff.findings[0].severity, Severity::Warning);

    // 8. R2 Major-4 & Minor-4 回帰:
    //    (a) optional 不変条件が未観測 (Undetermined) でも封筒検証を通過し exit 0 + warning で返すこと
    //    (b) `--eval --include-optional` は exit 64 で拒否されること
    let ws_ou = TempWs::new("iss8591_opt_undet")?;
    ws_ou.write("src/u.py", "U = 1\n")?;
    let ou_schema = r#"
schema OU91 version 1 {
  entity Svc "svc" {
    req_ok: Bool "required";
    opt_unobs: Bool "unobserved optional";
  }
}
"#;
    let ou_law = r#"
law OU91Law using OU91 {
  invariant required r_ok(s: Svc) { s.req_ok }
  invariant optional o_ok(s: Svc) { s.opt_unobs }
  view v_req(s: Svc) : Bool = s.req_ok;
}
"#;
    let ou_map = r#"
archmap OU91Map using OU91 {
  origin sa observed via static_analysis @ "src/u.py:1-1";
  snapshot v1 by sa {
    subject s1: Svc by sa @ "src/u.py:1-1" {
      req_ok = true;
    }
  }
}
"#;
    ws_ou.setup_ws(ou_schema, ou_law, ou_map)?;
    assert_eq!(parse_env(&cli(&ws_ou, &["lock"]))?.exit_code, 0);
    let ou_res = parse_env(&cli(
        &ws_ou,
        &["verify", "--snapshot", "v1", "--include-optional"],
    ))?;
    assert_eq!(
        ou_res.exit_code, 0,
        "R2 Major-4 unobserved optional invariant must remain Established (exit 0) and pass envelope validation: {ou_res:?}"
    );
    assert_eq!(ou_res.findings.len(), 1);
    assert_eq!(ou_res.findings[0].severity, Severity::Warning);
    assert_eq!(
        ou_res.findings[0].detail.as_obj("d")?.get("role"),
        Some(&WireJson::Str("optional".to_owned()))
    );
    assert_eq!(
        parse_env(&cli(
            &ws_ou,
            &[
                "verify",
                "--eval",
                "OU91Law.v_req",
                "--bind",
                "s=@v1/s1",
                "--include-optional"
            ]
        ))?
        .exit_code,
        64,
        "--eval --include-optional must fail-closed with exit 64"
    );

    // 9. R3 Minor-3 回帰: required の open_domain 未網羅に optional 警告が併存しても `applicability_satisfied` が誤反転しないこと、
    //    および optional 内未網羅型全体 forall が warning_undetermined になること
    let ws_od91 = TempWs::new("iss8591_open_domain_opt")?;
    ws_od91.write("src/od91.py", "OK = True\n")?;
    let od91_schema = r#"
schema Od91 version 1 {
  entity Svc "svc" {
    req_ok: Bool "req";
    opt_ok: Bool "opt";
  }
}
"#;
    let od91_law = r#"
law Od91Law using Od91 {
  invariant required all_req() { forall s: Svc . s.req_ok }
  invariant optional opt_check(s: Svc) { s.opt_ok }
}
"#;
    let od91_map = r#"
archmap Od91Map using Od91 {
  origin sa observed via static_analysis @ "src/od91.py:1-1";
  snapshot v_open by sa {
    subject s1: Svc by sa @ "src/od91.py:1-1" {
      req_ok = true;
      opt_ok = false;
    }
  }
}
"#;
    ws_od91.setup_ws(od91_schema, od91_law, od91_map)?;
    assert_eq!(parse_env(&cli(&ws_od91, &["lock"]))?.exit_code, 0);
    let v_open_plain = parse_env(&cli(&ws_od91, &["verify", "--snapshot", "v_open"]))?;
    let v_open_opt = parse_env(&cli(
        &ws_od91,
        &["verify", "--snapshot", "v_open", "--include-optional"],
    ))?;
    assert_eq!(v_open_plain.exit_code, 2);
    assert_eq!(v_open_opt.exit_code, 2);
    assert_eq!(
        v_open_opt
            .proof_scope
            .as_ref()
            .map(|p| p.applicability_satisfied),
        v_open_plain
            .proof_scope
            .as_ref()
            .map(|p| p.applicability_satisfied),
        "R3 Minor-3 optional warning must NOT flip open_domain applicability_satisfied"
    );
    Ok(())
}
