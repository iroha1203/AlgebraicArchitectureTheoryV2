//! Issue #6913 CLI 回帰テスト:
//! - Area 1: 同一 `--origin` 再利用時の事実単位 `--at`・`lock --relocate` 後の `verify` 1-based 位置・
//!   冪等 `--subject` upsert・`--remove --origin`・`--batch <FILE>` の原子的適用
//! - Area 2: 文脈キーワードを含むワークスペースでの `fmt --check` / `lock` / `verify` / `solve`
//! - Area 4: `tla export` の `--no-check-deadlock` と `--check-deadlock true --no-check-deadlock` 競合 exit 64

use crate::common;

use archsig_ir::{NextAction, Verdict};
use common::{TRes, TempWs, cli, parse_env};
use std::fs;

const SCHEMA_BILLING: &str = r#"schema Billing version 1 {
  entity Invoice {
    amount: Z "invoice total";
    discount: Z "discount amount";
  }
}
"#;

const LAW_BILLING: &str = r#"law BillingLaw using Billing {
  invariant required discount_cap(i: Invoice) { i.discount <= i.amount }
}
"#;

#[test]
fn sequential_record_reuses_origin_relocates_fact_anchors_and_shifts_verify_location() -> TRes {
    let ws = TempWs::new("record_relocate_verify")?;
    ws.setup_ws(
        SCHEMA_BILLING,
        LAW_BILLING,
        "archmap M using Billing {\n}\n",
    )?;
    ws.write(
        "src/main.rs",
        "fn line1() {}\nfn line2_amount() {}\nfn line3_discount() {}\nfn line4_other() {}\n",
    )?;

    // 1 回目: sa_billing (src/main.rs:2-2) で amount を記録
    let out1 = cli(
        &ws,
        &[
            "record",
            "--snapshot",
            "s1",
            "--origin",
            "sa_billing",
            "--via",
            "static_analysis",
            "--mode",
            "observed",
            "--at",
            "src/main.rs:2-2",
            "--subject",
            "inv1:Invoice",
            "--set",
            "amount=100",
        ],
    );
    assert_eq!(out1.exit_code, 0, "record 1 failed: {}", out1.stdout);

    // 2 回目: 同じ --origin sa_billing と別の --at (src/main.rs:3-3) で discount を違反値で記録
    let out2 = cli(
        &ws,
        &[
            "record",
            "--snapshot",
            "s1",
            "--origin",
            "sa_billing",
            "--via",
            "static_analysis",
            "--mode",
            "observed",
            "--at",
            "src/main.rs:3-3",
            "--subject",
            "inv1:Invoice",
            "--set",
            "discount=150",
        ],
    );
    assert_eq!(out2.exit_code, 0, "record 2 failed: {}", out2.stdout);

    let map_text = fs::read_to_string(ws.root.join("maps/m.archmap"))?;
    assert_eq!(map_text.matches("origin sa_billing ").count(), 1);
    assert!(map_text.contains("subject inv1: Invoice by sa_billing @ \"src/main.rs:2-2\""));
    assert!(map_text.contains("amount = 100;"));
    assert!(map_text.contains("discount = 150 @ \"src/main.rs:3-3\";"));

    let lock_text = fs::read_to_string(ws.root.join("archsig.lock"))?;
    assert!(lock_text.contains("2-2"));
    assert!(lock_text.contains("3-3"));

    // ソース先頭に 3 行挿入 -> `lock --relocate` -> `verify` が移動後の 1-based 行 (6) を報告
    ws.write(
        "src/main.rs",
        "// pad1\n// pad2\n// pad3\nfn line1() {}\nfn line2_amount() {}\nfn line3_discount() {}\nfn line4_other() {}\n",
    )?;
    let reloc = cli(&ws, &["lock", "--relocate"]);
    assert_eq!(reloc.exit_code, 0, "relocate failed: {}", reloc.stdout);

    let ver = cli(&ws, &["verify", "--snapshot", "s1"]);
    assert_eq!(ver.exit_code, 1, "verify should refute: {}", ver.stdout);
    let env = parse_env(&ver)?;
    assert_eq!(env.verdict, Verdict::Refuted);
    let has_shifted_loc = env.findings.iter().any(|f| {
        f.locations
            .iter()
            .any(|loc| loc.path == "src/main.rs" && loc.line_start == 6)
    });
    assert!(
        has_shifted_loc,
        "expected verify finding at shifted line 6, got: {:?}",
        env.findings
    );
    Ok(())
}

#[test]
fn idempotent_subject_upsert_and_extends_type_check() -> TRes {
    let ws = TempWs::new("idempotent_subject")?;
    ws.setup_ws(
        "schema Billing version 1 {\n  entity Invoice {\n    amount: Z \"a\";\n    discount: Z \"d\";\n  }\n  entity Order {\n    amount: Z \"a\";\n  }\n}\n",
        LAW_BILLING,
        "archmap M using Billing {\n  origin sa observed via static_analysis @ \"src/main.rs:1-1\";\n  snapshot base by sa {\n    subject inv1: Invoice by sa {\n      amount = 50;\n    }\n  }\n}\n",
    )?;

    // 同一スナップショットへ同一型/型省略での --subject 追記は冪等統合
    let same = cli(
        &ws,
        &[
            "record",
            "--snapshot",
            "base",
            "--origin",
            "sa",
            "--via",
            "static_analysis",
            "--mode",
            "observed",
            "--at",
            "src/main.rs:2-2",
            "--subject",
            "inv1:Invoice",
            "--set",
            "discount=10",
        ],
    );
    assert_eq!(same.exit_code, 0, "same snapshot upsert: {}", same.stdout);

    // 親スナップショットの subject に対する extends 子スナップショットでも同名 subject の型が一致すれば通る
    let child_ok = cli(
        &ws,
        &[
            "record",
            "--snapshot",
            "child",
            "--extends",
            "base",
            "--origin",
            "sa",
            "--via",
            "static_analysis",
            "--mode",
            "observed",
            "--at",
            "src/main.rs:3-3",
            "--subject",
            "inv1:Invoice",
            "--set",
            "discount=20",
        ],
    );
    assert_eq!(
        child_ok.exit_code, 0,
        "extends child upsert: {}",
        child_ok.stdout
    );

    // 別型を同名 subject に指定すると exit 65 (`subject_type_mismatch`)
    let mismatch = cli(
        &ws,
        &[
            "record",
            "--snapshot",
            "base",
            "--origin",
            "sa",
            "--via",
            "static_analysis",
            "--mode",
            "observed",
            "--at",
            "src/main.rs:4-4",
            "--subject",
            "inv1:Order",
            "--set",
            "amount=99",
        ],
    );
    assert_eq!(mismatch.exit_code, 65, "mismatch out={}", mismatch.stdout);
    let env = parse_env(&mismatch)?;
    assert!(
        env.issues.iter().any(|i| i.code == "subject_type_mismatch"),
        "expected subject_type_mismatch, got {:?}",
        env.issues
    );

    // `--set` なしで既存非空 subject に新しい `--at` だけを付ける再指定は
    // 孤立アンカーを `archsig.lock` に残さず exit 65 (`subject_anchor_without_fields`) で拒否し、
    // 一方 `--set` なしの空 subject に新しい `--at` を付ける場合は `subject` 本体へ書き込まれる
    let lock_before = fs::read_to_string(ws.root.join("archsig.lock"))?;
    let no_fields_new_at = cli(
        &ws,
        &[
            "record",
            "--snapshot",
            "base",
            "--origin",
            "sa",
            "--via",
            "static_analysis",
            "--mode",
            "observed",
            "--at",
            "src/main.rs:4-4",
            "--subject",
            "inv1:Invoice",
        ],
    );
    assert_eq!(
        no_fields_new_at.exit_code, 65,
        "{}",
        no_fields_new_at.stdout
    );
    let nf_env = parse_env(&no_fields_new_at)?;
    assert!(
        nf_env
            .issues
            .iter()
            .any(|i| i.code == "subject_anchor_without_fields")
    );
    assert_eq!(
        fs::read_to_string(ws.root.join("archsig.lock"))?,
        lock_before
    );

    let add_empty_subj = cli(
        &ws,
        &[
            "record",
            "--snapshot",
            "base",
            "--origin",
            "sa",
            "--via",
            "static_analysis",
            "--mode",
            "observed",
            "--subject",
            "inv_empty:Invoice",
        ],
    );
    assert_eq!(add_empty_subj.exit_code, 0, "{}", add_empty_subj.stdout);
    let attach_empty_at = cli(
        &ws,
        &[
            "record",
            "--snapshot",
            "base",
            "--origin",
            "sa",
            "--via",
            "static_analysis",
            "--mode",
            "observed",
            "--at",
            "src/main.rs:4-4",
            "--subject",
            "inv_empty:Invoice",
        ],
    );
    assert_eq!(attach_empty_at.exit_code, 0, "{}", attach_empty_at.stdout);
    let map_after = fs::read_to_string(ws.root.join("maps/m.archmap"))?;
    assert!(map_after.contains("subject inv_empty: Invoice by sa @ \"src/main.rs:4-4\""));
    let locked_cli = cli(&ws, &["lock", "--check"]);
    assert_eq!(
        locked_cli.exit_code, 0,
        "lock --check: {}",
        locked_cli.stdout
    );
    Ok(())
}

#[test]
fn remove_candidate_with_origin_filter_preserves_other_origins() -> TRes {
    let ws = TempWs::new("remove_origin")?;
    ws.setup_ws(
        SCHEMA_BILLING,
        LAW_BILLING,
        r#"archmap M using Billing {
  origin sa_one proposed via static_analysis note "one";
  origin llm_two proposed via llm_candidate note "two";
  snapshot s1 by sa_one {
    subject inv1: Invoice by sa_one {
      amount = 100;
    }
    candidate inv1.discount = 20 by sa_one;
    candidate inv1.discount = 30 by llm_two;
  }
}
"#,
    )?;

    let rem = cli(
        &ws,
        &[
            "record",
            "--snapshot",
            "s1",
            "--origin",
            "sa_one",
            "--remove",
            "candidate",
            "inv1.discount",
        ],
    );
    assert_eq!(rem.exit_code, 0, "remove failed: {}", rem.stdout);

    let updated = fs::read_to_string(ws.root.join("maps/m.archmap"))?;
    assert!(updated.contains("remove candidate inv1.discount by sa_one;"));
    assert!(updated.contains("candidate inv1.discount = 30 by llm_two;"));

    let checked = archsig_lang::check::load_workspace(&ws.root.join("archsig.workspace"))?;
    let cands = &checked.archmap.snapshots["s1"].candidates;
    assert_eq!(cands.len(), 1);
    assert_eq!(cands[0].origin_id, "llm_two");

    // `--extends` 併用時は明示 `@origin`（`TARGET@origin`）で特定由来のみ除去できること
    let rem_ext = cli(
        &ws,
        &[
            "record",
            "--snapshot",
            "s2",
            "--extends",
            "s1",
            "--origin",
            "sa_one",
            "--remove",
            "candidate",
            "inv1.discount@llm_two",
        ],
    );
    assert_eq!(
        rem_ext.exit_code, 0,
        "extends remove failed: {}",
        rem_ext.stdout
    );
    let updated_ext = fs::read_to_string(ws.root.join("maps/m.archmap"))?;
    assert!(updated_ext.contains("remove candidate inv1.discount by llm_two;"));
    Ok(())
}

#[test]
fn record_batch_file_jsonl_json_array_and_atomic_rollback() -> TRes {
    let ws = TempWs::new("record_batch_file")?;
    ws.setup_ws(
        SCHEMA_BILLING,
        LAW_BILLING,
        "archmap M using Billing {\n}\n",
    )?;
    ws.write(
        "src/main.rs",
        "fn a() {}\nfn b() {}\nfn c() {}\nfn d() {}\n",
    )?;

    // 1. JSONL 形式での一括記録
    let jsonl = concat!(
        "{\"snapshot\":\"s1\",\"origin\":\"sa_batch\",\"via\":\"static_analysis\",\"mode\":\"observed\",\"at\":\"src/main.rs:1-1\",\"subject\":\"inv1:Invoice\",\"set\":{\"amount\":\"100\"}}\n",
        "{\"snapshot\":\"s1\",\"origin\":\"sa_batch\",\"via\":\"static_analysis\",\"mode\":\"observed\",\"at\":\"src/main.rs:2-2\",\"subject\":\"inv1:Invoice\",\"set\":{\"discount\":\"10\"}}\n"
    );
    let batch_jsonl = ws.write("batch.jsonl", jsonl)?;
    let out1 = cli(&ws, &["record", "--batch", batch_jsonl.to_str().unwrap()]);
    assert_eq!(out1.exit_code, 0, "batch jsonl failed: {}", out1.stdout);
    let map1 = fs::read_to_string(ws.root.join("maps/m.archmap"))?;
    assert!(map1.contains("subject inv1: Invoice by sa_batch @ \"src/main.rs:1-1\""));
    assert!(map1.contains("amount = 100;"));
    assert!(map1.contains("discount = 10 @ \"src/main.rs:2-2\";"));

    // 2. JSON 配列形式での一括記録
    let json_arr = r#"[
      {"snapshot":"s1","origin":"sa_batch","via":"static_analysis","mode":"observed","at":"src/main.rs:3-3","subject":"inv2:Invoice","set":{"amount":"200","discount":"20"}}
    ]"#;
    let batch_json = ws.write("batch.json", json_arr)?;
    let out2 = cli(&ws, &["record", "--batch", batch_json.to_str().unwrap()]);
    assert_eq!(
        out2.exit_code, 0,
        "batch json array failed: {}",
        out2.stdout
    );

    // 3. 2 件目が失敗する場合、1 件目も含めてロールバック（原子的不変）
    let before_map = fs::read_to_string(ws.root.join("maps/m.archmap"))?;
    let before_lock = fs::read_to_string(ws.root.join("archsig.lock"))?;
    let bad_batch = concat!(
        "{\"snapshot\":\"s1\",\"origin\":\"sa_batch\",\"via\":\"static_analysis\",\"mode\":\"observed\",\"at\":\"src/main.rs:4-4\",\"subject\":\"inv3:Invoice\",\"set\":{\"amount\":\"300\"}}\n",
        "{\"snapshot\":\"s1\",\"origin\":\"sa_batch\",\"via\":\"static_analysis\",\"mode\":\"observed\",\"at\":\"src/main.rs:999-999\",\"subject\":\"inv3:Invoice\",\"set\":{\"discount\":\"50\"}}\n"
    );
    let bad_path = ws.write("bad.jsonl", bad_batch)?;
    let fail = cli(&ws, &["record", "--batch", bad_path.to_str().unwrap()]);
    assert_eq!(fail.exit_code, 65, "invalid line range should exit 65");
    assert_eq!(
        fs::read_to_string(ws.root.join("maps/m.archmap"))?,
        before_map
    );
    assert_eq!(
        fs::read_to_string(ws.root.join("archsig.lock"))?,
        before_lock
    );

    // 4. Finding [1] 回帰: set 文字列に不正な値式（浮動小数点 "1.5" / 構文エラー）を渡しても Missing に変換せず exit 65 で拒否
    let bad_val_batch = "{\"snapshot\":\"s1\",\"origin\":\"sa_batch\",\"via\":\"static_analysis\",\"mode\":\"observed\",\"at\":\"src/main.rs:4-4\",\"subject\":\"inv3:Invoice\",\"set\":{\"amount\":\"1.5\"}}\n";
    let bad_val_path = ws.write("bad_val.jsonl", bad_val_batch)?;
    let fail_val = cli(&ws, &["record", "--batch", bad_val_path.to_str().unwrap()]);
    assert_eq!(
        fail_val.exit_code, 65,
        "invalid float in batch set must exit 65: {}",
        fail_val.stdout
    );
    assert_eq!(
        fs::read_to_string(ws.root.join("maps/m.archmap"))?,
        before_map
    );

    let bad_syn_batch = "{\"snapshot\":\"s1\",\"origin\":\"sa_batch\",\"via\":\"static_analysis\",\"mode\":\"observed\",\"at\":\"src/main.rs:4-4\",\"subject\":\"inv3:Invoice\",\"set\":{\"amount\":\"bad + syntax\"}}\n";
    let bad_syn_path = ws.write("bad_syn.jsonl", bad_syn_batch)?;
    let fail_syn = cli(&ws, &["record", "--batch", bad_syn_path.to_str().unwrap()]);
    assert_eq!(
        fail_syn.exit_code, 65,
        "invalid expr syntax in batch set must exit 65: {}",
        fail_syn.stdout
    );
    assert_eq!(
        fs::read_to_string(ws.root.join("maps/m.archmap"))?,
        before_map
    );

    // 5. Finding [3] 回帰: 同一 --batch 内で親スナップショット作成＋ extends 子スナップショットへの同一 subject 再指定
    let ext_batch = concat!(
        "{\"snapshot\":\"s_parent\",\"origin\":\"sa_batch\",\"via\":\"static_analysis\",\"mode\":\"observed\",\"at\":\"src/main.rs:1-1\",\"subject\":\"inv4:Invoice\",\"set\":{\"amount\":\"500\"}}\n",
        "{\"snapshot\":\"s_child\",\"extends\":\"s_parent\",\"origin\":\"sa_batch\",\"via\":\"static_analysis\",\"mode\":\"observed\",\"at\":\"src/main.rs:2-2\",\"subject\":\"inv4:Invoice\",\"set\":{\"discount\":\"10\"}}\n"
    );
    let ext_path = ws.write("same_batch_extends.jsonl", ext_batch)?;
    let ok_ext = cli(&ws, &["record", "--batch", ext_path.to_str().unwrap()]);
    assert_eq!(
        ok_ext.exit_code, 0,
        "same-batch parent+extends upsert failed: {}",
        ok_ext.stdout
    );

    // 6. batch の `"set": null` 含む pure remove が origin 絞込を維持すること + trace の空 on_types (exit 64)
    let rem_null_batch = concat!(
        "{\"snapshot\":\"s_child\",\"origin\":\"sa_rem\",\"via\":\"static_analysis\",\"mode\":\"observed\",\"at\":\"src/main.rs:1-1\",\"candidate\":true,\"set\":{\"inv4.discount\":\"25\"}}\n",
        "{\"snapshot\":\"s_child\",\"origin\":\"llm_keep\",\"via\":\"llm_candidate\",\"mode\":\"proposed\",\"note\":\"seed llm\",\"candidate\":true,\"set\":{\"inv4.discount\":\"35\"}}\n",
        "{\"snapshot\":\"s_child\",\"origin\":\"sa_rem\",\"remove\":\"candidate inv4.discount\",\"set\":null}\n"
    );
    let rem_null_path = ws.write("rem_null.jsonl", rem_null_batch)?;
    let ok_rem_null = cli(&ws, &["record", "--batch", rem_null_path.to_str().unwrap()]);
    assert_eq!(
        ok_rem_null.exit_code, 0,
        "pure remove with set:null should keep origin filter: {}",
        ok_rem_null.stdout
    );
    let checked_rem = archsig_lang::check::load_workspace(&ws.root.join("archsig.workspace"))?;
    let cands_rem = &checked_rem.archmap.snapshots["s_child"].candidates;
    assert_eq!(cands_rem.len(), 1);
    assert_eq!(cands_rem[0].origin_id, "llm_keep");

    let bad_trace_batch = "{\"origin\":\"sa_batch\",\"mode\":\"proposed\",\"via\":\"runtime_observation\",\"note\":\"bad trace\",\"trace\":\"tr1\",\"on\":\"@inv4\",\"observing\":\"Z\",\"entries\":[\"[]=>0\"]}\n";
    let bad_trace_path = ws.write("bad_trace.jsonl", bad_trace_batch)?;
    let err_trace = cli(
        &ws,
        &["record", "--batch", bad_trace_path.to_str().unwrap()],
    );
    assert_eq!(
        err_trace.exit_code, 64,
        "empty trace on_types must exit 64: {}",
        err_trace.stdout
    );
    let env_trace = parse_env(&err_trace)?;
    assert!(env_trace.issues.iter().any(|i| i.code == "missing_on"));
    Ok(())
}

#[test]
fn contextual_keywords_cli_end_to_end_fmt_lock_verify_solve() -> TRes {
    let ws = TempWs::new("ctx_cli_e2e")?;
    ws.setup_ws(
        r#"schema CtxCli version 1 {
  entity Config {
    version: Z "cfg version";
    count: Z "active count";
    limit: Z "upper bound";
  }
}
"#,
        r#"law CtxCliLaw using CtxCli {
  invariant required bounded(c: Config) { c.count <= c.limit and c.version >= 1 }
  change relax(c: Config) {
    fix c.version;
    fix c.limit;
    allow c.count = 3 cost 1;
    goal c.count' <= c.limit;
  }
}
"#,
        r#"archmap CtxCliMap using CtxCli {
  origin sa observed via static_analysis @ "src/main.rs:1-1";

  snapshot s1 by sa {
    subject c1: Config by sa {
      version = 1;
      count = 5;
      limit = 3;
    }
  }
}
"#,
    )?;

    let fmt_rewrite = cli(&ws, &["fmt"]);
    assert_eq!(
        fmt_rewrite.exit_code, 0,
        "fmt failed: {}",
        fmt_rewrite.stdout
    );
    let fmt = cli(&ws, &["fmt", "--check"]);
    assert_eq!(fmt.exit_code, 0, "fmt --check failed: {}", fmt.stdout);

    let lock = cli(&ws, &["lock"]);
    assert_eq!(lock.exit_code, 0, "lock failed: {}", lock.stdout);

    let ver = cli(&ws, &["verify", "--snapshot", "s1"]);
    assert_eq!(ver.exit_code, 1, "verify should refute count > limit");

    let solve = cli(
        &ws,
        &["solve", "--snapshot", "s1", "--change", "CtxCliLaw.relax"],
    );
    assert_eq!(solve.exit_code, 0, "solve failed: {}", solve.stdout);
    let env = parse_env(&solve)?;
    assert_eq!(env.verdict, Verdict::Established);
    Ok(())
}

#[test]
fn tla_export_no_check_deadlock_and_conflict_flag() -> TRes {
    let ws = TempWs::new("tla_deadlock_cli")?;
    ws.setup_ws(
        r#"schema Counter version 1 {
  entity Box {
    count: Z "counter";
  }
}
"#,
        r#"law CounterLaw using Counter {
  invariant required nonneg(b: Box) { b.count >= 0 }
  operation inc(b: Box) when b.count < 2 {
    b.count' = b.count + 1;
  }
}
"#,
        "archmap M using Counter {\n  origin o proposed via human_adopted note \"seed\";\n  snapshot s1 by o {\n    subject b: Box by o {\n      count = 0;\n    }\n  }\n}\n",
    )?;

    // デフォルトは CHECK_DEADLOCK TRUE
    let out_def = cli(
        &ws,
        &[
            "tla",
            "export",
            "--law-module",
            "CounterLaw",
            "--bound",
            "count=0..2",
            "--out",
            "tla_default",
            "--create-parents",
        ],
    );
    assert_eq!(out_def.exit_code, 0, "default export: {}", out_def.stdout);
    let cfg_def = fs::read_to_string(ws.root.join("tla_default/CounterLaw_s1.cfg"))?;
    assert!(cfg_def.contains("CHECK_DEADLOCK TRUE"), "cfg={cfg_def}");

    // `--no-check-deadlock` は CHECK_DEADLOCK FALSE
    let out_no = cli(
        &ws,
        &[
            "tla",
            "export",
            "--law-module",
            "CounterLaw",
            "--bound",
            "count=0..2",
            "--no-check-deadlock",
            "--out",
            "tla_no_dl",
            "--create-parents",
        ],
    );
    assert_eq!(out_no.exit_code, 0, "no-deadlock export: {}", out_no.stdout);
    let cfg_no = fs::read_to_string(ws.root.join("tla_no_dl/CounterLaw_s1.cfg"))?;
    assert!(cfg_no.contains("CHECK_DEADLOCK FALSE"), "cfg={cfg_no}");

    // CLI next_actions が runnable な `--map` と `--out .archsig/tla/run1 --create-parents` を含む
    let env_def = parse_env(&out_def)?;
    let has_map_hint = env_def.next_actions.iter().any(|na| match na {
        NextAction::RunTla { command, .. } | NextAction::RunCommand { command, .. } => {
            command.contains("tla ingest")
                && command.contains("--map")
                && command.contains("maps/m.archmap")
        }
        _ => false,
    });
    assert!(
        has_map_hint,
        "expected tla ingest --map in next_actions: {:?}",
        env_def.next_actions
    );

    // 競合指定 `--check-deadlock true --no-check-deadlock` は exit 64
    let conflict = cli(
        &ws,
        &[
            "tla",
            "export",
            "--law-module",
            "CounterLaw",
            "--bound",
            "count=0..2",
            "--check-deadlock",
            "true",
            "--no-check-deadlock",
            "--out",
            "tla_bad",
            "--create-parents",
        ],
    );
    assert_eq!(conflict.exit_code, 64);
    Ok(())
}

#[test]
fn field_only_anchors_do_not_leak_unrelated_field_location_into_verify() -> TRes {
    let ws = TempWs::new("field_only_no_leak")?;
    ws.setup_ws(
        r#"schema S version 1 {
  entity Pair {
    a_unrelated: Z "first";
    b_checked: Z "second";
  }
}
"#,
        r#"law L using S {
  invariant required positive_b(p: Pair) { p.b_checked >= 0 }
}
"#,
        r#"archmap M using S {
  origin sa observed via static_analysis;
  snapshot s1 by sa {
    subject p1: Pair by sa {
      a_unrelated = 1 @ "src/main.rs:1-1";
      b_checked = -5 @ "src/main.rs:3-3";
    }
  }
}
"#,
    )?;
    let ver = cli(&ws, &["verify", "--snapshot", "s1"]);
    assert_eq!(
        ver.exit_code, 1,
        "verify should refute b_checked < 0: {}",
        ver.stdout
    );
    let env = parse_env(&ver)?;
    assert!(
        env.findings.iter().any(|f| {
            f.locations
                .iter()
                .any(|loc| loc.path == "src/main.rs" && loc.line_start == 3)
                && !f
                    .locations
                    .iter()
                    .any(|loc| loc.path == "src/main.rs" && loc.line_start == 1)
        }),
        "unrelated field line 1 should not leak into verify locations: {:?}",
        env.findings
    );
    Ok(())
}

#[test]
fn upsert_subject_cross_origin_uses_new_origin_anchor_instead_of_first_container_anchor() -> TRes {
    let ws = TempWs::new("cross_origin_upsert")?;
    ws.setup_ws(
        SCHEMA_BILLING,
        LAW_BILLING,
        r#"archmap M using Billing {
  origin o1 observed via static_analysis @ "src/main.rs:1-1";
  origin o2 observed via static_analysis @ "src/main.rs:4-4";
  snapshot s1 by o1 {
    subject inv1: Invoice by o1 @ "src/main.rs:1-1" {
      amount = 10;
    }
  }
}
"#,
    )?;
    let out = cli(
        &ws,
        &[
            "record",
            "--snapshot",
            "s1",
            "--origin",
            "o2",
            "--via",
            "static_analysis",
            "--mode",
            "observed",
            "--subject",
            "inv1:Invoice",
            "--set",
            "discount=50",
        ],
    );
    assert_eq!(
        out.exit_code, 0,
        "cross-origin upsert failed: {}",
        out.stdout
    );

    let ver = cli(&ws, &["verify", "--snapshot", "s1"]);
    assert_eq!(ver.exit_code, 1);
    let env = parse_env(&ver)?;
    let has_o2_anchor = env.findings.iter().any(|f| {
        f.locations
            .iter()
            .any(|loc| loc.origin_id == "o2" && loc.line_start == 4)
    });
    assert!(
        has_o2_anchor,
        "expected o2 field to resolve o2 anchor at line 4, got: {:?}",
        env.findings
    );

    // 同一 --at を別 origin（origin 側アンカーなし）で再指定してもフィールドへ --at が引き継がれること
    let ws2 = TempWs::new("cross_origin_same_at")?;
    ws2.setup_ws(
        SCHEMA_BILLING,
        LAW_BILLING,
        r#"archmap M using Billing {
  origin o1 observed via static_analysis;
  origin o2 observed via static_analysis;
  snapshot s1 by o1 {
    subject inv1: Invoice by o1 @ "src/main.rs:1-1" {
      amount = 10;
    }
  }
}
"#,
    )?;
    let out_same_at = cli(
        &ws2,
        &[
            "record",
            "--snapshot",
            "s1",
            "--origin",
            "o2",
            "--via",
            "static_analysis",
            "--mode",
            "observed",
            "--at",
            "src/main.rs:1-1",
            "--subject",
            "inv1:Invoice",
            "--set",
            "discount=50",
        ],
    );
    assert_eq!(
        out_same_at.exit_code, 0,
        "cross-origin same --at upsert failed: {}",
        out_same_at.stdout
    );
    let map_same_at = fs::read_to_string(ws2.root.join("maps/m.archmap"))?;
    assert!(
        map_same_at.contains("discount = 50 by o2 @ \"src/main.rs:1-1\";"),
        "expected explicit anchor on o2 field: {map_same_at}"
    );
    Ok(())
}

#[test]
fn record_single_and_batch_share_equivalent_archmap_output_and_item_errors() -> TRes {
    let setup = |name: &str| -> Result<TempWs, Box<dyn std::error::Error>> {
        let ws = TempWs::new(name)?;
        ws.setup_ws(
            SCHEMA_BILLING,
            LAW_BILLING,
            "archmap M using Billing {\n}\n",
        )?;
        ws.write(
            "src/main.rs",
            "fn f1() {}\nfn f2() {}\nfn f3() {}\nfn f4() {}\n",
        )?;
        Ok(ws)
    };

    let ws_single = setup("record_equiv_single")?;
    let ws_batch = setup("record_equiv_batch")?;

    let single_cmds: [&[&str]; 6] = [
        &[
            "record",
            "--snapshot",
            "s1",
            "--origin",
            "sa_field",
            "--via",
            "static_analysis",
            "--mode",
            "observed",
            "--at",
            "src/main.rs:2-2",
            "--subject",
            "inv0:Invoice",
            "--set",
            "amount=50",
        ],
        &[
            "record",
            "--snapshot",
            "s1",
            "--origin",
            "sa_main",
            "--via",
            "static_analysis",
            "--mode",
            "observed",
            "--at",
            "src/main.rs:1-1",
            "--subject",
            "inv1:Invoice",
            "--set",
            "amount=100",
        ],
        &[
            "record",
            "--snapshot",
            "s1",
            "--origin",
            "sa_field",
            "--via",
            "static_analysis",
            "--mode",
            "observed",
            "--at",
            "src/main.rs:2-2",
            "--subject",
            "inv1:Invoice",
            "--set",
            "discount=10",
        ],
        &[
            "record",
            "--snapshot",
            "s1",
            "--origin",
            "sa_cand",
            "--via",
            "static_analysis",
            "--mode",
            "observed",
            "--at",
            "src/main.rs:3-3",
            "--candidate",
            "--set",
            "inv1.discount=25",
        ],
        &[
            "record",
            "--snapshot",
            "s1",
            "--origin",
            "sa_comp",
            "--via",
            "static_analysis",
            "--mode",
            "observed",
            "--at",
            "src/main.rs:4-4",
            "--complete",
            "Invoice",
        ],
        &[
            "record",
            "--snapshot",
            "s1",
            "--origin",
            "sa_cand",
            "--remove",
            "candidate",
            "inv1.discount",
        ],
    ];
    for args in single_cmds {
        let out = cli(&ws_single, args);
        assert_eq!(out.exit_code, 0, "single record failed: {}", out.stdout);
    }

    let batch_json = r#"[
      {"snapshot":"s1","origin":"sa_field","via":"static_analysis","mode":"observed","at":"src/main.rs:2-2","subject":"inv0:Invoice","set":{"amount":"50"}},
      {"snapshot":"s1","origin":"sa_main","via":"static_analysis","mode":"observed","at":"src/main.rs:1-1","subject":"inv1:Invoice","set":{"amount":"100","discount":{"value":"10","origin":"sa_field","at":"src/main.rs:2-2"}}},
      {"snapshot":"s1","origin":"sa_cand","via":"static_analysis","mode":"observed","at":"src/main.rs:3-3","candidate":true,"set":{"inv1.discount":"25"}},
      {"snapshot":"s1","origin":"sa_comp","via":"static_analysis","mode":"observed","at":"src/main.rs:4-4","complete":"Invoice"},
      {"snapshot":"s1","origin":"sa_cand","remove":"candidate inv1.discount","set":null}
    ]"#;
    let batch_path = ws_batch.write("equiv.json", batch_json)?;
    let batch_out = cli(
        &ws_batch,
        &["record", "--batch", batch_path.to_str().unwrap()],
    );
    assert_eq!(
        batch_out.exit_code, 0,
        "batch record failed: {}",
        batch_out.stdout
    );

    assert_eq!(
        fs::read_to_string(ws_single.root.join("maps/m.archmap"))?,
        fs::read_to_string(ws_batch.root.join("maps/m.archmap"))?,
        "equivalent single and batch record calls must produce byte-identical ArchMap"
    );

    // Mid-batch item #2 error: candidate set without subject must report `batch item #2:` and roll back item #1.
    let before_map = fs::read_to_string(ws_batch.root.join("maps/m.archmap"))?;
    let before_lock = fs::read_to_string(ws_batch.root.join("archsig.lock"))?;
    let fail_batch = concat!(
        "{\"snapshot\":\"s1\",\"origin\":\"sa_main\",\"via\":\"static_analysis\",\"mode\":\"observed\",\"at\":\"src/main.rs:1-1\",\"subject\":\"inv2:Invoice\",\"set\":{\"amount\":\"300\"}}\n",
        "{\"snapshot\":\"s1\",\"origin\":\"sa_cand\",\"via\":\"static_analysis\",\"mode\":\"observed\",\"at\":\"src/main.rs:3-3\",\"candidate\":true,\"set\":[\"amount=42\"]}\n"
    );
    let fail_path = ws_batch.write("fail_item2.jsonl", fail_batch)?;
    let fail_out = cli(
        &ws_batch,
        &["record", "--batch", fail_path.to_str().unwrap()],
    );
    assert_ne!(fail_out.exit_code, 0);
    assert!(
        fail_out.stdout.contains("batch item #2:") || fail_out.stderr.contains("batch item #2:"),
        "expected item-numbered error in output: stdout={} stderr={}",
        fail_out.stdout,
        fail_out.stderr
    );
    assert_eq!(
        fs::read_to_string(ws_batch.root.join("maps/m.archmap"))?,
        before_map,
        "failed item #2 must roll back ArchMap edits from item #1"
    );
    assert_eq!(
        fs::read_to_string(ws_batch.root.join("archsig.lock"))?,
        before_lock,
        "failed item #2 must roll back archsig.lock edits from item #1"
    );
    Ok(())
}
