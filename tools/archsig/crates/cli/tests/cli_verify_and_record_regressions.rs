//! CLI `verify`・`record`・`lock`・`status`・`freshness`・バッチ入力の回帰テスト。

use crate::common::TRes;
use crate::common::TempWs;
use crate::common::cli;
use crate::common::parse_env;
use archsig_ir::NextAction;
use archsig_ir::UndeterminedCode;
use archsig_ir::Verdict;
use archsig_ir::WireJson;
use archsig_ir::WireJsonExt;
use std::fs;

// --- merged from issue6912_cli_regressions ---

const BASE_SCHEMA: &str = r#"
schema S version 1 {
  entity Acct "acct" {
    bal: Q "bal";
  }
}
"#;

const BASE_LAW: &str = r#"
law R using S {
  invariant required b0(a: Acct) { a.bal >= 0 }
  invariant required b1(a: Acct) { a.bal <= 100 }
  change fix_bal(a: Acct, d: Q) { allow a.bal = a.bal + d; }
}
"#;

const BASE_MAP: &str = r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/main.rs:1-1";
  snapshot v0 by o0 {
    subject a1: Acct { bal = 5; }
  }
}
"#;

#[test]
fn issue6912_cli_freshness_error_locations_help_mode_flags_show_and_human() -> TRes {
    // 1. Unlocked workspace (missing archsig.lock) must report `unchecked`, never `fresh`
    let ws = TempWs::new("cli_6912")?;
    ws.setup_ws(BASE_SCHEMA, BASE_LAW, BASE_MAP)?;
    let v_unlocked = parse_env(&cli(&ws, &["verify", "--snapshot", "v0"]))?;
    assert_eq!(
        v_unlocked.proof_scope.as_ref().map(|p| p.source_freshness),
        Some(archsig_ir::SourceFreshness::Unchecked)
    );

    // 2. After `lock`, freshness becomes `fresh`; modifying source flips cache hit & store to `stale`
    assert_eq!(cli(&ws, &["lock"]).exit_code, 0);
    let v_fresh = parse_env(&cli(&ws, &["verify", "--snapshot", "v0"]))?;
    assert_eq!(
        v_fresh.proof_scope.as_ref().map(|p| p.source_freshness),
        Some(archsig_ir::SourceFreshness::Fresh)
    );
    let vh = v_fresh.handle.clone().ok_or("missing verify handle")?;
    ws.write("src/main.rs", "fn modified() {}\n")?;
    let v_stale = parse_env(&cli(&ws, &["verify", "--snapshot", "v0"]))?;
    assert_eq!(
        v_stale.proof_scope.as_ref().map(|p| p.source_freshness),
        Some(archsig_ir::SourceFreshness::Stale)
    );
    let stored = archsig_ir::store::load_handle(&ws.root.join(".archsig"), &vh)?;
    assert_eq!(
        stored.envelope.proof_scope.map(|p| p.source_freshness),
        Some(archsig_ir::SourceFreshness::Stale)
    );

    // 3. All 15 commands + `tla export` + `tla ingest` accept `--help` and `-h` with exit 0
    for cmd_help in [
        &["init", "--help"][..],
        &["fmt", "--help"][..],
        &["lock", "--help"][..],
        &["status", "--help"][..],
        &["record", "--help"][..],
        &["verify", "--help"][..],
        &["solve", "--help"][..],
        &["compose", "--help"][..],
        &["triage", "--help"][..],
        &["plan-obs", "--help"][..],
        &["diff", "--help"][..],
        &["show", "--help"][..],
        &["tla", "--help"][..],
        &["tla", "export", "--help"][..],
        &["tla", "ingest", "--help"][..],
        &["version", "--help"][..],
        &["help", "--help"][..],
        &["verify", "-h"][..],
        &["tla", "export", "-h"][..],
    ] {
        let out = cli(&ws, cmd_help);
        assert_eq!(
            out.exit_code, 0,
            "help failed for {cmd_help:?}: {}",
            out.stdout
        );
    }

    // 4. Out-of-mode flags must exit 64 (`conflicting_flags`)
    for bad_mode_args in [
        &["verify", "--expose", "R.api", "--change", "R.fix_bal"][..],
        &["verify", "--dual-probe"][..],
        &["verify", "--entity", "S.Acct"][..],
        &["verify", "--eval", "R.v", "--target", "R.b0"][..],
        &["verify", "--on", "h_sol_000000000000#0", "--closed-scope"][..],
        &["solve", "--change", "R.fix_bal", "--req-dir", "d=1"][..],
        &[
            "solve",
            "--change",
            "R.fix_bal",
            "--future-req",
            "R.b0",
            "--optimize",
            "cost",
        ][..],
        &["compose", "--assemble", "--before-law", "R"][..],
        &["compose", "--visibility", "--join", "a.x==b.y"][..],
        &["compose", "--visibility", "--correspondence", "R.c"][..],
        &["compose", "--migrate", "R.m", "--coarse", "R"][..],
        &["triage", "--expose", "R.api"][..],
        &["triage", "--correspondence", "R.c"][..],
        &["plan-obs", "--adaptive"][..],
        &["plan-obs", "--max-state-dim", "2"][..],
        &["plan-obs", "--expose", "R.api"][..],
        &["diff", "--changed", "src/main.rs", "v0", "v0"][..],
        &["diff", "--impact", "--snf-reuse"][..],
    ] {
        let out = cli(&ws, bad_mode_args);
        assert_eq!(
            out.exit_code, 64,
            "expected exit 64 for {bad_mode_args:?}, got {}: {}",
            out.exit_code, out.stdout
        );
    }

    // 5. `show <handle>#2` preserves index=2, stored findings, summary, and proof_scope
    let ws_show = TempWs::new("cli_6912_show")?;
    let show3_schema = r#"
schema S version 1 {
  data Mode "mode" { A "a"; B "b"; C "c"; D "d"; }
  entity Box "box" { m: Mode "m"; }
}
"#;
    let show3_law = r#"
law R using S {
  invariant required not_b(x: Box) { x.m != Mode.B }
  change pick(x: Box, nm: Mode) { allow x.m = nm; }
}
"#;
    let show_map = r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/main.rs:1-1";
  snapshot v0 by o0 {
    subject b1: Box { m = Mode.B; }
  }
}
"#;
    ws_show.setup_ws(show3_schema, show3_law, show_map)?;
    assert_eq!(cli(&ws_show, &["lock"]).exit_code, 0);
    let slv = parse_env(&cli(
        &ws_show,
        &["solve", "--change", "R.pick", "--snapshot", "v0"],
    ))?;
    assert_eq!(slv.verdict, Verdict::Established);
    assert!(slv.candidates.len() >= 3, "{:?}", slv.candidates);
    let sh_id = slv.handle.as_ref().ok_or("missing solve handle")?;
    let shown2 = parse_env(&cli(&ws_show, &["show", &format!("{sh_id}#2")]))?;
    assert_eq!(shown2.candidates.len(), 1);
    assert_eq!(shown2.candidates[0].index, 2);
    assert_eq!(shown2.proof_scope, slv.proof_scope);
    assert!(shown2.summary.contains(&slv.summary));

    // Also verify `show` on a refuted verify handle preserves stored findings
    let v_ref = parse_env(&cli(&ws_show, &["verify", "--snapshot", "v0"]))?;
    assert_eq!(v_ref.verdict, Verdict::Refuted);
    let vh_ref = v_ref.handle.as_ref().ok_or("missing verify handle")?;
    let shown_ref = parse_env(&cli(&ws_show, &["show", vh_ref]))?;
    assert!(
        shown_ref
            .findings
            .iter()
            .any(|f| f.code == "invariant_violated"),
        "expected preserved violation finding in {:?}",
        shown_ref.findings
    );

    // `-H` renders violation rule/subject and candidate changes
    let v_human = cli(&ws_show, &["-H", "verify", "--snapshot", "v0"]);
    assert_eq!(v_human.exit_code, 1);
    assert!(v_human.stdout.contains("R.not_b"), "{}", v_human.stdout);
    assert!(v_human.stdout.contains("x=@v0/b1"), "{}", v_human.stdout);
    let s_human = cli(
        &ws_show,
        &["-H", "solve", "--change", "R.pick", "--snapshot", "v0"],
    );
    assert_eq!(s_human.exit_code, 0);
    assert!(
        s_human.stdout.contains("changes: b1.m="),
        "{}",
        s_human.stdout
    );

    // 6. DSL error location (`path`, 1-based `line`, 1-based `col`) across all 4 input file types
    let ws_err = TempWs::new("cli_6912_errloc")?;
    ws_err.setup_ws(BASE_SCHEMA, BASE_LAW, BASE_MAP)?;

    // 6a. `.atoms` type/syntax error
    ws_err.write(
        "schemas/s.atoms",
        "schema S version 1 {\n  entity Acct \"acct\" {\n    bal: UnknownTy \"bal\";\n  }\n}\n",
    )?;
    let e_atom = parse_env(&cli(&ws_err, &["verify"]))?;
    assert_eq!(e_atom.exit_code, 65);
    assert!(
        e_atom.issues[0]
            .path
            .as_deref()
            .is_some_and(|p| p.ends_with("s.atoms"))
    );
    assert_eq!(e_atom.issues[0].line, Some(3));
    assert!(e_atom.issues[0].col.is_some_and(|c| c >= 1));

    // 6b. `.law` type error (never mistake dotted identifier `Acct.bal` as path)
    ws_err.write("schemas/s.atoms", BASE_SCHEMA)?;
    ws_err.write(
        "laws/l.law",
        "law R using S {\n  invariant required b0(a: Acct) {\n    a.bal == true\n  }\n}\n",
    )?;
    let e_law = parse_env(&cli(&ws_err, &["verify"]))?;
    assert_eq!(e_law.exit_code, 65);
    assert!(
        e_law.issues[0]
            .path
            .as_deref()
            .is_some_and(|p| p.ends_with("l.law"))
    );
    assert_eq!(e_law.issues[0].line, Some(3));
    assert!(e_law.issues[0].col.is_some_and(|c| c >= 1));

    // 6c. `.archmap` type/syntax error
    ws_err.write("laws/l.law", BASE_LAW)?;
    ws_err.write(
        "maps/m.archmap",
        "archmap M using S {\n  origin o0 observed via static_analysis @ \"src/main.rs:1-1\";\n  snapshot v0 by o0 {\n    subject a1: Acct { bal = true; }\n  }\n}\n",
    )?;
    let e_map = parse_env(&cli(&ws_err, &["verify"]))?;
    assert_eq!(e_map.exit_code, 65);
    assert!(
        e_map.issues[0]
            .path
            .as_deref()
            .is_some_and(|p| p.ends_with("m.archmap"))
    );
    assert_eq!(e_map.issues[0].line, Some(4));
    assert!(e_map.issues[0].col.is_some_and(|c| c >= 1));

    // 6d. `archsig.workspace` error (both syntax/limit error and unknown default_snapshot)
    ws_err.write("maps/m.archmap", BASE_MAP)?;
    ws_err.write(
        "archsig.workspace",
        "workspace T {\n  root \".\";\n  schemas [\"schemas/s.atoms\"];\n  laws [\"laws/l.law\"];\n  maps [\"maps/m.archmap\"];\n  default_snapshot missing_snap;\n}\n",
    )?;
    let e_ws = parse_env(&cli(&ws_err, &["verify"]))?;
    assert_eq!(e_ws.exit_code, 65);
    assert!(
        e_ws.issues[0]
            .path
            .as_deref()
            .is_some_and(|p| p.ends_with("archsig.workspace")),
        "{:?}",
        e_ws.issues
    );
    assert_eq!(e_ws.issues[0].line, Some(6));
    assert!(e_ws.issues[0].col.is_some_and(|c| c >= 1));

    Ok(())
}

// --- merged from issue6913_cli_regressions ---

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

// --- merged from issue6928_cli_regressions ---

#[test]
fn e2e_complete_lock_open_domain_quantifier_migrate_and_closed_scope() -> TRes {
    let ws = TempWs::new("issue6928_e2e")?;
    let schema = r#"
schema App version 1 {
  data Tier "tier" { Free "free"; Pro "pro"; }
  entity Account "account" {
    tier: Tier "tier";
    active: Bool "active";
    busy: Q "busy";
    quota: Q "quota";
  }
}
"#;
    let law = r#"
law Policy using App {
  expose patch_busy(a: Account) { reads a.busy; }
  expose patch_quota(a: Account) { reads a.quota; }

  invariant required all_accounts_ok(a: Account) {
    forall x: Account . x.quota >= 0
  }
  invariant required quota_eq(a: Account) {
    a.quota == 10
  }
  invariant required amb_busy_zero(a: Account) {
    a.busy == 0
  }
  invariant required active_tier(a: Account) {
    (a.active == true and a.tier == Tier.Pro) or (a.active == false and a.tier == Tier.Free)
  }

  change fix_tier(a: Account) {
    allow a.tier = Tier.Pro cost 1;
    allow a.tier = Tier.Free cost 1;
    fix a.active;
    fix a.busy;
    fix a.quota;
  }
  change fix_nothing(a: Account) {
    fix a.busy;
    fix a.quota;
  }

  operation drain(a: Account) when a.busy == 1 {
    a.busy' = 0;
  }
  migration direct_bad(a: Account) {
    max_steps 1;
    phase live resource 1 when a.busy == 1;
    phase stopped resource 1 when a.busy == 0;
    step hop from live to stopped changes [a.busy] cost 1 width 1;
  }
  migration two_routes(a: Account) {
    max_steps 2;
    phase s0 resource 1;
    phase s1 resource 1;
    phase s2 resource 1;
    step e1a from s0 to s1 changes [a.busy] cost 1 width 1;
    step e1b from s0 to s1 changes [a.quota] cost 1 width 1;
    step e2 from s1 to s2 changes [a.busy] cost 1 width 1;
  }
}
"#;
    let map = r#"
archmap AppMap using App {
  origin sa observed via static_analysis @ "src/main.rs:1-4";
  snapshot s1 by sa {
    subject acc1: Account { tier = Tier.Free; active = true; busy = 1; quota = 5; }
  }
  snapshot s_part by sa {
    subject acc_p: Account { tier = Tier.Pro; busy = 1; quota = 5; }
  }
  snapshot s_closed by sa {
    subject acc_c: Account { tier = Tier.Pro; active = true; busy = 1; quota = -1; }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;

    // 1. Lock init
    let lock_out = cli(&ws, &["lock"]);
    assert_eq!(
        parse_env(&lock_out)?.verdict,
        Verdict::Established,
        "lock={}",
        lock_out.stdout
    );

    // 2. Verify without `complete Account` -> Undetermined (unobserved_dependency)
    //    and returned `--origin` command in `next_actions` works directly when executed.
    let ver_uncov = parse_env(&cli(
        &ws,
        &[
            "verify",
            "--snapshot",
            "s1",
            "--target",
            "Policy.all_accounts_ok",
        ],
    ))?;
    assert_eq!(ver_uncov.verdict, Verdict::Undetermined);
    assert_eq!(
        ver_uncov.findings[0].code,
        UndeterminedCode::UnobservedDependency.as_str()
    );
    let has_valid_origin_flag = ver_uncov.next_actions.iter().any(|a| match a {
        archsig_ir::NextAction::RunCommand { command, .. } => {
            command.contains("--complete")
                && command.contains("--origin <origin>")
                && !command.contains("--by <origin>")
        }
        _ => false,
    });
    assert!(
        has_valid_origin_flag,
        "next_actions={:?}",
        ver_uncov.next_actions
    );

    // 3. `archsig record --complete Account` -> now `verify` is Established
    let rec_comp = parse_env(&cli(
        &ws,
        &[
            "record",
            "--map",
            "maps/m.archmap",
            "--snapshot",
            "s1",
            "--origin",
            "sa",
            "--at",
            "src/main.rs:1-4",
            "--via",
            "static_analysis",
            "--complete",
            "Account",
        ],
    ))?;
    assert_eq!(rec_comp.verdict, Verdict::Established, "rec={rec_comp:?}");

    let ver_cov = parse_env(&cli(
        &ws,
        &[
            "verify",
            "--snapshot",
            "s1",
            "--target",
            "Policy.all_accounts_ok",
            "--locked",
        ],
    ))?;
    assert_eq!(ver_cov.verdict, Verdict::Established);

    // 4. Modify anchored source lines -> `--locked` detects drift on complete anchor -> exit 65
    ws.write(
        "src/main.rs",
        "// shifted line\nfn a() {}\nfn b() {}\nfn c() {}\nfn d() {}\n",
    )?;
    let ver_drift = cli(
        &ws,
        &[
            "verify",
            "--snapshot",
            "s1",
            "--target",
            "Policy.all_accounts_ok",
            "--locked",
        ],
    );
    assert_eq!(ver_drift.exit_code, 65, "drift={}", ver_drift.stdout);

    // Relocate lock recovers cleanly
    assert_eq!(
        parse_env(&cli(&ws, &["lock", "--relocate"]))?.verdict,
        Verdict::Established
    );
    assert_eq!(
        parse_env(&cli(
            &ws,
            &[
                "verify",
                "--snapshot",
                "s1",
                "--target",
                "Policy.all_accounts_ok",
                "--locked",
            ],
        ))?
        .verdict,
        Verdict::Established
    );

    // 5. `solve` on `s_part` and `plan-obs --change` without `--interpretation`
    let slv = cli(
        &ws,
        &[
            "solve",
            "--change",
            "Policy.fix_tier",
            "--target",
            "Policy.active_tier",
            "--snapshot",
            "s_part",
            "--full-evidence",
        ],
    );
    let e_slv = parse_env(&slv)?;
    assert_eq!(e_slv.verdict, Verdict::Undetermined);
    assert!(slv.stdout.contains("quantifier_hierarchy"));

    let po_chg = cli(
        &ws,
        &[
            "plan-obs",
            "--snapshot",
            "s_part",
            "--change",
            "Policy.fix_tier",
            "--target",
            "Policy.active_tier",
            "--full-evidence",
        ],
    );
    let e_po = parse_env(&po_chg)?;
    assert_eq!(
        e_po.verdict,
        Verdict::Established,
        "po_chg={}",
        po_chg.stdout
    );
    assert!(po_chg.stdout.contains("quantifier_hierarchy"));

    // 6. `compose --migrate` (equal-cost paths + protocol violation)
    let mig_opt = parse_env(&cli(
        &ws,
        &[
            "compose",
            "--migrate",
            "Policy.two_routes",
            "--max-steps",
            "2",
        ],
    ))?;
    assert_eq!(mig_opt.verdict, Verdict::Established);
    assert!(mig_opt.candidates.len() >= 2);

    let mig_bad = parse_env(&cli(
        &ws,
        &[
            "compose",
            "--migrate",
            "Policy.direct_bad",
            "--max-steps",
            "1",
        ],
    ))?;
    assert_eq!(mig_bad.verdict, Verdict::Refuted, "mig_bad={mig_bad:?}");

    // 7. `verify --closed-scope` with `--bind` rejected with exit 64 (`conflicting_flags`)
    let cs_bind = cli(
        &ws,
        &[
            "verify",
            "--closed-scope",
            "--snapshot",
            "s_closed",
            "--target",
            "Policy.quota_eq",
            "--expose",
            "Policy.patch_busy,Policy.patch_quota",
            "--change",
            "Policy.fix_nothing",
            "--bind",
            "a=@s_closed/acc_c",
        ],
    );
    assert_eq!(cs_bind.exit_code, 64, "cs_bind={}", cs_bind.stdout);

    // 8. `verify --closed-scope` with 2 exposes + real ambient invariant verifies ambient_pullback_verified
    let cs = cli(
        &ws,
        &[
            "verify",
            "--closed-scope",
            "--snapshot",
            "s_closed",
            "--target",
            "Policy.quota_eq",
            "--expose",
            "Policy.patch_busy,Policy.patch_quota",
            "--change",
            "Policy.fix_nothing",
            "--full-evidence",
        ],
    );
    let cs_env = parse_env(&cs)?;
    assert_eq!(cs_env.verdict, Verdict::Refuted);
    let ev_path = ws.root.join(cs_env.evidence_ref.as_deref().unwrap());
    let ev_text = fs::read_to_string(ev_path)?;
    let ev_wire = archsig_ir::json_wire::parse_wire_json(ev_text.as_bytes())?;
    let or = ev_wire.as_obj("ev")?["certificates"].as_obj("c")?["open_repair"].as_obj("or")?;
    assert!(
        or["closed_impossibility"].as_obj("ci")?["ambient_pullback_verified"]
            .as_bool("b")
            .unwrap()
    );

    // 9. `record --remove complete Account` and `record --batch` complete registration/removal
    let rem_comp = parse_env(&cli(
        &ws,
        &[
            "record",
            "--map",
            "maps/m.archmap",
            "--snapshot",
            "s1",
            "--origin",
            "sa",
            "--remove",
            "complete",
            "Account",
        ],
    ))?;
    assert_eq!(rem_comp.verdict, Verdict::Established, "rem={rem_comp:?}");
    let ver_after_rem = parse_env(&cli(
        &ws,
        &[
            "verify",
            "--snapshot",
            "s1",
            "--target",
            "Policy.all_accounts_ok",
        ],
    ))?;
    assert_eq!(ver_after_rem.verdict, Verdict::Undetermined);

    let batch_json =
        r#"[{"snapshot":"s1","origin":"sa","at":"src/main.rs:1-4","complete":"Account"}]"#;
    ws.write("batch_complete.json", batch_json)?;
    let batch_add = parse_env(&cli(
        &ws,
        &[
            "record",
            "--map",
            "maps/m.archmap",
            "--batch",
            "batch_complete.json",
        ],
    ))?;
    assert_eq!(
        batch_add.verdict,
        Verdict::Established,
        "batch_add={batch_add:?}"
    );
    let ver_after_batch = parse_env(&cli(
        &ws,
        &[
            "verify",
            "--snapshot",
            "s1",
            "--target",
            "Policy.all_accounts_ok",
        ],
    ))?;
    assert_eq!(ver_after_batch.verdict, Verdict::Established);

    let batch_rem_json = r#"[{"snapshot":"s1","remove":"complete Account"}]"#;
    ws.write("batch_complete_rem.json", batch_rem_json)?;
    let batch_rem = parse_env(&cli(
        &ws,
        &[
            "record",
            "--map",
            "maps/m.archmap",
            "--batch",
            "batch_complete_rem.json",
        ],
    ))?;
    assert_eq!(
        batch_rem.verdict,
        Verdict::Established,
        "batch_rem={batch_rem:?}"
    );
    let ver_after_batch_rem = parse_env(&cli(
        &ws,
        &[
            "verify",
            "--snapshot",
            "s1",
            "--target",
            "Policy.all_accounts_ok",
        ],
    ))?;
    assert_eq!(ver_after_batch_rem.verdict, Verdict::Undetermined);

    // 10. CLI conflicting_flags: `record --where` without `--complete`/`--interpretation`,
    //     and `record --complete` with `--trace` -> exit 64
    let bad_where = cli(
        &ws,
        &[
            "record",
            "--map",
            "maps/m.archmap",
            "--snapshot",
            "s1",
            "--origin",
            "sa",
            "--where",
            "quota==acc1",
        ],
    );
    assert_eq!(bad_where.exit_code, 64, "bad_where={}", bad_where.stdout);
    let bad_comp_trace = cli(
        &ws,
        &[
            "record",
            "--map",
            "maps/m.archmap",
            "--trace",
            "t1",
            "--on",
            "Account",
            "--observing",
            "Q",
            "--origin",
            "sa",
            "--entry",
            "[]=0",
            "--complete",
            "Account",
        ],
    );
    assert_eq!(
        bad_comp_trace.exit_code, 64,
        "bad_comp_trace={}",
        bad_comp_trace.stdout
    );

    Ok(())
}

// --- merged from issue7005_wave4_cli ---

fn setup_70_violations_ws(name: &str) -> TRes<TempWs> {
    let ws = TempWs::new(name)?;
    let schema = "schema VSch version 1 {\n  entity Item \"item\" {\n    v: Z \"v\";\n  }\n}\n";
    let law = "law VLaw using VSch {\n  invariant required positive(it: Item) { it.v > 0 }\n}\n";
    let mut map = String::from(
        "archmap VMap using VSch {\n  origin o1 observed via static_analysis @ \"src/a.rs:1-2\";\n  snapshot s0 by o1 {\n",
    );
    for i in 0..70 {
        map.push_str(&format!("    subject item_{i:02}: Item {{ v = -1; }}\n"));
    }
    map.push_str("    subject item_ok: Item { v = 5; }\n  }\n}\n");
    ws.setup_ws(schema, law, &map)?;
    Ok(ws)
}

#[test]
fn p14_cli_verify_default_50_max_violations_all_violations_cache_and_errors() -> TRes<()> {
    let ws = setup_70_violations_ws("i7005_w4_p14_cli")?;

    // 1. 既定: 50 件表示・total_violations=70・truncated=true
    let out_def = cli(&ws, &["verify", "--snapshot", "s0"]);
    assert_eq!(out_def.exit_code, 1, "stderr={}", out_def.stderr);
    let env_def = parse_env(&out_def)?;
    assert_eq!(env_def.verdict, Verdict::Refuted);
    assert_eq!(env_def.findings.len(), 50);
    assert!(env_def.summary.contains("50 of 70"));
    assert!(env_def.summary.contains("truncated"));
    let first_detail = env_def.findings[0].detail.as_obj("d")?;
    assert_eq!(
        first_detail.get("total_violations"),
        Some(&WireJson::Nat(70))
    );
    assert_eq!(first_detail.get("truncated"), Some(&WireJson::Bool(true)));

    // 2. `--max-violations 5`（キャッシュ有効のままでも既定 50 と分離して 5 件返ること）
    let out_5 = cli(
        &ws,
        &["verify", "--snapshot", "s0", "--max-violations", "5"],
    );
    assert_eq!(out_5.exit_code, 1);
    let env_5 = parse_env(&out_5)?;
    assert_eq!(env_5.findings.len(), 5);
    assert!(env_5.summary.contains("5 of 70"));
    assert_ne!(env_def.handle, env_5.handle);

    // 3. `--all-violations`（70 件全件・truncated=false）
    let out_all = cli(&ws, &["verify", "--snapshot", "s0", "--all-violations"]);
    assert_eq!(out_all.exit_code, 1);
    let env_all = parse_env(&out_all)?;
    assert_eq!(env_all.findings.len(), 70);
    assert!(!env_all.summary.contains("truncated"));
    let all_detail = env_all.findings[69].detail.as_obj("d")?;
    assert_eq!(all_detail.get("violation_index"), Some(&WireJson::Nat(69)));
    assert_eq!(all_detail.get("total_violations"), Some(&WireJson::Nat(70)));
    assert_eq!(all_detail.get("truncated"), Some(&WireJson::Bool(false)));

    // 4. `-H` 人間向け出力に件数と打ち切り案内が出ること
    let out_h = cli(&ws, &["verify", "--snapshot", "s0", "-H"]);
    assert_eq!(out_h.exit_code, 1);
    assert!(out_h.stdout.contains("50 of 70"));
    assert!(out_h.stdout.contains("--all-violations"));

    // 5. `--max-violations 0` / 非整数 / `--max-violations`+`--all-violations` / `--all-violations`+`--all-words` は exit 64
    for bad_args in [
        vec!["verify", "--snapshot", "s0", "--max-violations", "0"],
        vec!["verify", "--snapshot", "s0", "--max-violations", "abc"],
        vec![
            "verify",
            "--snapshot",
            "s0",
            "--max-violations",
            "5",
            "--all-violations",
        ],
        vec![
            "verify",
            "--snapshot",
            "s0",
            "--all-violations",
            "--all-words",
        ],
    ] {
        let out = cli(&ws, &bad_args);
        assert_eq!(
            out.exit_code, 64,
            "expected exit 64 for {bad_args:?}, got {}: stdout={} stderr={}",
            out.exit_code, out.stdout, out.stderr
        );
    }
    Ok(())
}

#[test]
fn verify_refuted_propagates_explicit_snapshot_to_solve_next_actions() -> TRes {
    let ws = TempWs::new("verify_snapshot_next_action")?;
    let schema = r#"
schema SnapS version 1 {
  entity Svc "svc" {
    timeout: Z "timeout";
  }
}
"#;
    let law = r#"
law SnapL using SnapS {
  invariant required ok_timeout(s: Svc) { s.timeout <= 100 }
  change fix_timeout(s: Svc, d: Z) {
    allow s.timeout = s.timeout + d cost 1;
    goal d >= -200 and d <= 0;
  }
}
"#;
    let map = r#"
archmap SnapM using SnapS {
  origin o1 observed via static_analysis @ "src/main.rs:1-2";
  snapshot v1 by o1 {
    subject s1: Svc { timeout = 80; }
  }
  snapshot v2 extends v1 by o1 {
    update s1 { timeout = 150; }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;
    ws.write(
        "archsig.workspace",
        "workspace SnapWs {\n  root \".\";\n  schemas [\"schemas/s.atoms\"];\n  laws [\"laws/l.law\"];\n  maps [\"maps/m.archmap\"];\n  default_snapshot v1;\n}\n",
    )?;
    assert_eq!(cli(&ws, &["lock"]).exit_code, 0);

    let ver_v2 = cli(&ws, &["verify", "--snapshot", "v2"]);
    assert_eq!(ver_v2.exit_code, 1, "stdout={}", ver_v2.stdout);
    let env_v2 = parse_env(&ver_v2)?;
    assert!(
        env_v2.next_actions.iter().any(|a| matches!(
            a,
            archsig_ir::NextAction::RunCommand { command, .. }
                if command.contains("archsig solve --change SnapL.fix_timeout --snapshot v2")
        )),
        "verify --snapshot v2 next_actions must include --snapshot v2: {:?}",
        env_v2.next_actions
    );
    Ok(())
}

#[test]
fn record_warns_on_schema_digest_mismatch_with_zero_drifted_anchors() -> TRes {
    let ws = TempWs::new("record_schema_mismatch_warn")?;
    ws.setup_ws(
        SCHEMA_BILLING,
        LAW_BILLING,
        r#"archmap M using Billing {
  origin o1 observed via static_analysis @ "src/main.rs:1-1";
  snapshot v1 by o1 {
    subject inv1: Invoice { amount = 100; discount = 10; }
  }
}
"#,
    )?;
    assert_eq!(cli(&ws, &["lock"]).exit_code, 0);

    // Edit schema without changing source files -> schema_digest_mismatch only (0 drifted source anchors)
    ws.write(
        "schemas/s.atoms",
        r#"schema Billing version 1 {
  entity Invoice "invoice" {
    amount: Q "amount";
    discount: Q "discount";
    memo: Option<Text> "optional memo";
  }
}
"#,
    )?;

    let rec = cli(
        &ws,
        &[
            "record",
            "--snapshot",
            "v2",
            "--extends",
            "v1",
            "--origin",
            "o1",
            "--subject",
            "inv1:Invoice",
            "--set",
            "discount=15",
        ],
    );
    assert_eq!(rec.exit_code, 0, "stdout={}", rec.stdout);
    let env_rec = parse_env(&rec)?;
    assert!(
        env_rec
            .findings
            .iter()
            .any(|f| f.code == "schema_digest_mismatch"),
        "record must warn on schema_digest_mismatch: {:?}",
        env_rec.findings
    );
    assert!(
        env_rec.next_actions.iter().any(|a| matches!(
            a,
            archsig_ir::NextAction::AskHuman { reason, .. }
                if reason.contains("0 drifted source anchors")
                    && reason.contains("archsig lock --rehash")
        )),
        "record next_actions must guide schema-only rehash: {:?}",
        env_rec.next_actions
    );

    let lk_chk = cli(&ws, &["lock", "--check"]);
    assert_eq!(lk_chk.exit_code, 1);
    let env_chk = parse_env(&lk_chk)?;
    assert!(
        env_chk.next_actions.iter().any(|a| matches!(
            a,
            archsig_ir::NextAction::AskHuman { reason, .. }
                if reason.contains("0 drifted source anchors")
                    && reason.contains("archsig lock --rehash")
        )),
        "lock --check next_actions must clarify 0 drifted source anchors: {:?}",
        env_chk.next_actions
    );
    Ok(())
}
