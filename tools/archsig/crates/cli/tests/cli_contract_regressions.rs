//! PR #6900 `$tool-review` 指摘（F-1〜F-8）および追加網羅経路の回帰テスト群。

use crate::common;

use archsig_cli::{CliOutput, run_cli_with_control};
use archsig_common::control::{Checkpoint, Control, Signal};
use archsig_ir::{InterruptKind, Verdict};
use common::{TRes, TempWs, cli, parse_env};
use std::fs;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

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

fn cli_ctrl(ws: &TempWs, args: &[&str], control: Control) -> CliOutput {
    let owned: Vec<String> = args.iter().map(|s| (*s).to_owned()).collect();
    run_cli_with_control(&owned, &ws.root, control)
}

#[test]
fn f1_post_load_interrupt_preserves_exit_code() -> TRes {
    let ws = TempWs::new("rev_f1")?;
    ws.setup_ws(BASE_SCHEMA, BASE_LAW, BASE_MAP)?;

    // 1 回目の Checkpoint::Work (lib.rs 先頭) は通過し、2 回目 (load_workspace_context 直後/IR 構築前) で中断させる
    for (sig, exp_code, exp_kind) in [
        (Signal::Timeout, 124, InterruptKind::Timeout),
        (Signal::Int, 130, InterruptKind::Sigint),
        (Signal::Term, 143, InterruptKind::Sigterm),
    ] {
        let hits = Arc::new(AtomicUsize::new(0));
        let ctrl = Control::new(move |cp| {
            if cp == Checkpoint::Work {
                let prev = hits.fetch_add(1, Ordering::Relaxed);
                if prev >= 1 {
                    return Some(sig);
                }
            }
            None
        });
        let out = cli_ctrl(&ws, &["verify", "--snapshot", "v0"], ctrl);
        assert_eq!(out.exit_code, exp_code, "out={}", out.stdout);
        let env = parse_env(&out)?;
        assert_eq!(env.verdict, Verdict::Interrupted);
        assert_eq!(env.interrupt_kind, Some(exp_kind));
    }
    Ok(())
}

#[test]
fn f2_verify_on_handle_with_jobs_parallel_determinism() -> TRes {
    let ws = TempWs::new("rev_f2")?;
    let map = r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/main.rs:1-1";
  snapshot v0 by o0 {
    subject a1: Acct { bal = -5; }
  }
}
"#;
    ws.setup_ws(BASE_SCHEMA, BASE_LAW, map)?;
    let slv = parse_env(&cli(
        &ws,
        &["solve", "--change", "R.fix_bal", "--snapshot", "v0"],
    ))?;
    assert_eq!(slv.verdict, Verdict::Established);
    let h0 = format!("{}#0", slv.handle.as_deref().ok_or("missing handle")?);

    let j1 = cli(
        &ws,
        &[
            "verify",
            "--on",
            &h0,
            "--target",
            "R.b0",
            "--target",
            "R.b1",
            "--jobs",
            "1",
            "--no-cache",
        ],
    );
    let j4 = cli(
        &ws,
        &[
            "verify",
            "--on",
            &h0,
            "--target",
            "R.b0",
            "--target",
            "R.b1",
            "--jobs",
            "4",
            "--no-cache",
        ],
    );
    assert_eq!(j1.exit_code, 0, "j1={}", j1.stdout);
    assert_eq!(j1.stdout, j4.stdout);
    Ok(())
}

#[test]
fn f3_record_preserves_locked_anchor_and_schema_digests() -> TRes {
    let ws = TempWs::new("rev_f3")?;
    ws.setup_ws(BASE_SCHEMA, BASE_LAW, BASE_MAP)?;
    assert_eq!(parse_env(&cli(&ws, &["lock"]))?.exit_code, 0);

    // 既存ロック対象ファイルとスキーマを変更し陳腐化を発生させる
    ws.write("src/main.rs", "fn changed_body() {}\nfn b() {}\n")?;
    ws.write(
        "schemas/s.atoms",
        r#"
schema S version 1 {
  entity Acct "acct" {
    bal: Q "bal";
  }
  entity Extra "extra" {
    v: Q "v";
  }
}
"#,
    )?;

    // 1) 既存 origin o0 の同一属性再利用 record でもロック済み digest を上書きせずドリフト警告を出す
    let rec1 = parse_env(&cli(
        &ws,
        &[
            "record",
            "--map",
            "maps/m.archmap",
            "--snapshot",
            "v1",
            "--extends",
            "v0",
            "--origin",
            "o0",
            "--mode",
            "observed",
            "--via",
            "static_analysis",
            "--at",
            "src/main.rs:1-1",
            "--set",
            "a1.bal=6",
        ],
    ))?;
    assert_eq!(rec1.exit_code, 0);
    assert!(
        rec1.findings
            .iter()
            .any(|f| f.code == "existing_anchor_drift_preserved"),
        "rec1={rec1:?}"
    );

    // 2) 新規 origin 名で同一範囲 (src/main.rs:1-1) を指しても既存ロック済み excerpt_digest は保護される
    let rec2 = parse_env(&cli(
        &ws,
        &[
            "record",
            "--map",
            "maps/m.archmap",
            "--snapshot",
            "v2",
            "--extends",
            "v0",
            "--origin",
            "o_dup_anchor",
            "--mode",
            "observed",
            "--via",
            "static_analysis",
            "--at",
            "src/main.rs:1-1",
            "--set",
            "a1.bal=7",
        ],
    ))?;
    assert_eq!(rec2.exit_code, 0);
    assert!(
        rec2.findings
            .iter()
            .any(|f| f.code == "existing_anchor_drift_preserved"),
        "rec2={rec2:?}"
    );

    // スキーマとソースアンカーの両方の陳腐化が維持されていることを確認
    let st = parse_env(&cli(&ws, &["status", "--freshness"]))?;
    assert_eq!(st.verdict, Verdict::Refuted);
    assert!(
        st.findings
            .iter()
            .any(|f| f.code == "schema_digest_mismatch"),
        "st={st:?}"
    );
    Ok(())
}

#[test]
fn f5_and_f6_error_non_mutation_conflicting_bounds_and_valueless_flags() -> TRes {
    let ws = TempWs::new("rev_f56")?;
    ws.setup_ws(BASE_SCHEMA, BASE_LAW, BASE_MAP)?;
    ws.write(
        "schemas/s.atoms",
        "schema S version 1 { entity Acct \"acct\" { bal : Q \"bal\"; } }",
    )?;
    let schema_before = fs::read_to_string(ws.root.join("schemas/s.atoms"))?;
    ws.write("laws/bad.law", "law Bad { broken syntax")?;

    // F-5a: fmt で後続ファイルに構文エラー (exit 65) があるとき、先頭ファイルを書き換えない
    let fmt_err = cli(&ws, &["fmt", "schemas/s.atoms", "laws/bad.law"]);
    assert_eq!(fmt_err.exit_code, 65, "fmt_err={}", fmt_err.stdout);
    assert_eq!(
        fs::read_to_string(ws.root.join("schemas/s.atoms"))?,
        schema_before
    );

    // 正常な workspace に戻す
    ws.write("schemas/s.atoms", BASE_SCHEMA)?;
    ws.write("laws/l.law", BASE_LAW)?;
    ws.write(
        "archsig.workspace",
        "workspace T {\n  root \".\";\n  schemas [\"schemas/s.atoms\"];\n  laws [\"laws/l.law\"];\n  maps [\"maps/m.archmap\"];\n}\n",
    )?;
    fs::create_dir_all(ws.root.join("existing_out"))?;
    let map_before = fs::read_to_string(ws.root.join("maps/m.archmap"))?;

    // F-5b: --out <existing_dir> (exit 64) 時は record も verify ストアも副作用を起こさない
    let rec_out = cli(
        &ws,
        &[
            "record",
            "--out",
            "existing_out",
            "--map",
            "maps/m.archmap",
            "--snapshot",
            "v1",
            "--origin",
            "o0",
            "--set",
            "a1.bal=1",
        ],
    );
    assert_eq!(rec_out.exit_code, 64);
    assert_eq!(
        fs::read_to_string(ws.root.join("maps/m.archmap"))?,
        map_before
    );

    let ver_out = cli(&ws, &["verify", "--out", "existing_out"]);
    assert_eq!(ver_out.exit_code, 64);
    assert!(!ws.root.join(".archsig/store").exists());

    // F-6a: tla export の重複 --bound / --param は exit 65
    let dup_b = cli(
        &ws,
        &[
            "tla",
            "export",
            "--law-module",
            "R",
            "--snapshot",
            "v0",
            "--bound",
            "bal=0..5",
            "--bound",
            "bal=0..10",
            "--out",
            "tla_out1",
        ],
    );
    assert_eq!(dup_b.exit_code, 65, "dup_b={}", dup_b.stdout);

    let dup_p = cli(
        &ws,
        &[
            "tla",
            "export",
            "--law-module",
            "R",
            "--snapshot",
            "v0",
            "--param",
            "d=1..2",
            "--param",
            "d=1..3",
            "--out",
            "tla_out2",
        ],
    );
    assert_eq!(dup_p.exit_code, 65, "dup_p={}", dup_p.stdout);

    // F-6b: 値なし真偽値フラグへの `=...` 指定は exit 64
    for bad_args in [
        &["verify", "--all-words=false"][..],
        &["verify", "--dual-probe=true"][..],
        &["verify", "--closed-scope=false"][..],
        &["solve", "--change", "R.fix_bal", "--diagnose=false"][..],
        &["solve", "--change", "R.fix_bal", "--rational-relax=false"][..],
        &[
            "record",
            "--candidate=false",
            "--snapshot",
            "v0",
            "--origin",
            "o0",
        ][..],
        &["lock", "--check=false"][..],
        &["compose", "--merge=h1,h2"][..],
        &["triage", "--aliases=false"][..],
        &["plan-obs", "--check-fibers=false"][..],
        &["diff", "--impact=false"][..],
        &["show", "h_x", "--evidence=false"][..],
    ] {
        let res = cli(&ws, bad_args);
        assert_eq!(res.exit_code, 64, "args={bad_args:?} out={}", res.stdout);
    }
    Ok(())
}

#[test]
fn f7_rehash_record_modes_stale_handle_write_lock_and_unsupported() -> TRes {
    let ws = TempWs::new("rev_f7")?;
    let schema = r#"
schema S version 1 {
  entity Acct "acct" {
    bal: Q "bal";
    mode_k: Q "mode_k";
  }
}
"#;
    let law = r#"
law R using S {
  expose api(a: Acct) { reads a.bal; }
  invariant required ok(a: Acct) { a.bal == 5 }
  operation inc_bal(a: Acct) { a.bal' = a.bal + 1; }
  change fix_bal(a: Acct, d: Q) { allow a.bal = a.bal + d; }
}
law Fine using S {
  invariant required ok(a: Acct) { a.bal == 9 }
}
"#;
    let map = r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/main.rs:1-1";
  origin o_sp specification via human_adopted note "s";
  snapshot v0 by o0 {
    subject a1: Acct { bal = 5; mode_k = 1; }
  }
  interpretation interp1 on v0 {
    branch b1 by o_sp { a1.bal = 5; }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;
    let lock_out = cli(&ws, &["lock"]);
    assert_eq!(lock_out.exit_code, 0, "lock_out={}", lock_out.stdout);

    // lock --rehash
    ws.write("src/main.rs", "fn modified_content() {}\nfn b() {}\n")?;
    assert_eq!(parse_env(&cli(&ws, &["status"]))?.verdict, Verdict::Refuted);
    let reh = parse_env(&cli(
        &ws,
        &["lock", "--rehash", "--anchor", "src/main.rs:1-1"],
    ))?;
    assert_eq!(reh.exit_code, 0);
    assert_eq!(
        parse_env(&cli(&ws, &["status", "--freshness"]))?.verdict,
        Verdict::Established
    );

    // record --interpretation / --trace / --candidate --alias / --remove candidate / conflicting flags
    assert_eq!(
        parse_env(&cli(
            &ws,
            &[
                "record",
                "--map",
                "maps/m.archmap",
                "--origin",
                "o_spec",
                "--mode",
                "specification",
                "--via",
                "human_adopted",
                "--note",
                "spec",
                "--interpretation",
                "interp1",
                "--on",
                "v0",
                "--branch",
                "b2",
                "--param",
                "k: Q",
                "--where",
                "k >= 1",
                "--set",
                "a1.mode_k=2",
            ]
        ))?
        .exit_code,
        0
    );
    assert_eq!(
        parse_env(&cli(
            &ws,
            &[
                "record",
                "--map",
                "maps/m.archmap",
                "--origin",
                "o_spec",
                "--trace",
                "tr1",
                "--on",
                "S.Acct",
                "--observing",
                "Q",
                "--entry",
                "[]=5",
                "--entry",
                "[inc_bal]=6",
            ]
        ))?
        .exit_code,
        0
    );
    assert_eq!(
        cli(
            &ws,
            &[
                "record",
                "--interpretation",
                "interp1",
                "--snapshot",
                "v0",
                "--origin",
                "o_spec",
            ]
        )
        .exit_code,
        64
    );

    // plan-obs --check-fibers & compose --compare-reading
    let cf = parse_env(&cli(
        &ws,
        &[
            "plan-obs",
            "--check-fibers",
            "--snapshot",
            "v0",
            "--target",
            "R.ok",
            "--expose",
            "R.api",
        ],
    ))?;
    assert_eq!(cf.verdict, Verdict::Established, "cf={cf:?}");

    let cr = parse_env(&cli(
        &ws,
        &[
            "compose",
            "--compare-reading",
            "--coarse",
            "R",
            "--fine",
            "Fine",
        ],
    ))?;
    assert_eq!(cr.verdict, Verdict::Refuted, "cr={cr:?}");

    // exit 69 (Unsupported): tla export on non-discrete Q entity fields
    let e69 = cli(
        &ws,
        &[
            "tla",
            "export",
            "--law-module",
            "R",
            "--snapshot",
            "v0",
            "--out",
            "unsup_tla",
        ],
    );
    assert_eq!(e69.exit_code, 69, "e69={}", e69.stdout);

    // stale_handle detection after input change
    let slv = parse_env(&cli(
        &ws,
        &["solve", "--change", "R.fix_bal", "--snapshot", "v0"],
    ))?;
    let h0 = format!("{}#0", slv.handle.as_deref().ok_or("missing h")?);
    ws.write(
        "laws/l.law",
        &format!(
            "{law}\nlaw Extra using S {{ invariant required e(a: Acct) {{ a.bal <= 50 }} }}\n"
        ),
    )?;
    let stale_out = cli(&ws, &["verify", "--on", &h0]);
    assert_eq!(stale_out.exit_code, 65);
    assert!(stale_out.stdout.contains("stale_handle"));

    // exit 70: .archsig/write.lock contention (held by active OS lock)
    {
        let _active_lock = archsig_common::fs::WriteLockGuard::acquire(&ws.root)
            .map_err(|e| format!("acquire lock: {}", e.message))?;
        let busy = cli(
            &ws,
            &[
                "record",
                "--map",
                "maps/m.archmap",
                "--snapshot",
                "v1",
                "--extends",
                "v0",
                "--origin",
                "o0",
                "--set",
                "a1.bal=9",
            ],
        );
        assert_eq!(busy.exit_code, 70, "busy={}", busy.stdout);
    }

    // symlink rejection
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(ws.root.join("src/main.rs"), ws.root.join("link_out"))?;
        let sym = cli(&ws, &["verify", "--out", "link_out", "--overwrite"]);
        assert!(matches!(sym.exit_code, 64 | 65), "sym={}", sym.stdout);
    }
    Ok(())
}

#[test]
fn rerun1_origin_provenance_cross_origin_remove_and_tla_ingest_freshness() -> TRes {
    let ws = TempWs::new("rev_rr1")?;
    let schema = r#"
schema S version 1 {
  entity Acct "acct" {
    bal: Z "bal";
  }
}
"#;
    let law = r#"
law R using S {
  invariant required bal_ok(a: Acct) { a.bal >= 0 }
  operation step_ok(a: Acct) { a.bal' = a.bal; }
}
"#;
    let map = r#"
archmap M using S {
  origin o_sa observed via static_analysis @ "src/main.rs:1-1";
  origin o_spec specification via human_adopted note "spec";
  snapshot v0 by o_sa {
    subject a1: Acct { bal = 5; }
    subject a2: Acct { bal = 5; }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;
    assert_eq!(parse_env(&cli(&ws, &["lock"]))?.exit_code, 0);

    // 1. Finding 1: --via 省略時および非 static_analysis での --mode 省略時は exit 64 で拒否（既定値捏造なし）
    for bad_rec in [
        &[
            "record",
            "--map",
            "maps/m.archmap",
            "--snapshot",
            "v1",
            "--origin",
            "o_no_via",
            "--mode",
            "proposed",
            "--note",
            "missing via",
            "--set",
            "a1.bal=1",
        ][..],
        &[
            "record",
            "--map",
            "maps/m.archmap",
            "--snapshot",
            "v1",
            "--origin",
            "o_llm_no_mode",
            "--via",
            "llm_candidate",
            "--note",
            "missing mode",
            "--set",
            "a1.bal=1",
        ][..],
        &[
            "record",
            "--map",
            "maps/m.archmap",
            "--snapshot",
            "v1",
            "--origin",
            "o_rt_no_mode",
            "--via",
            "runtime_observation",
            "--at",
            "src/main.rs:1-1",
            "--set",
            "a1.bal=1",
        ][..],
        &[
            "record",
            "--map",
            "maps/m.archmap",
            "--snapshot",
            "v1",
            "--origin",
            "o_hum_no_mode",
            "--via",
            "human_adopted",
            "--note",
            "spec",
            "--set",
            "a1.bal=1",
        ][..],
    ] {
        let out = cli(&ws, bad_rec);
        assert_eq!(out.exit_code, 64, "bad_rec={bad_rec:?} out={}", out.stdout);
    }

    // 2. Finding 2: 別 origin の candidate 除去 + `@origin` 指定除去 + `--candidate --alias`
    assert_eq!(
        parse_env(&cli(
            &ws,
            &[
                "record",
                "--map",
                "maps/m.archmap",
                "--snapshot",
                "v0",
                "--candidate",
                "--origin",
                "o_llm",
                "--mode",
                "proposed",
                "--via",
                "llm_candidate",
                "--note",
                "cand",
                "--set",
                "a1.bal=-9",
                "--alias",
                "a1==a2",
            ]
        ))?
        .exit_code,
        0
    );
    let tri_before = parse_env(&cli(&ws, &["triage", "--snapshot", "v0"]))?;
    assert_eq!(tri_before.verdict, Verdict::Refuted);

    // `v1` で別 origin `o_sa` として `--remove candidate a1.bal` すれば `o_llm` 候補も除去される
    let rem_out = cli(
        &ws,
        &[
            "record",
            "--map",
            "maps/m.archmap",
            "--snapshot",
            "v1",
            "--extends",
            "v0",
            "--origin",
            "o_sa",
            "--remove",
            "candidate",
            "a1.bal",
            "--remove",
            "candidate",
            "a1==a2@o_llm",
        ],
    );
    assert_eq!(rem_out.exit_code, 0, "rem_out={}", rem_out.stdout);
    let tri_after = parse_env(&cli(&ws, &["triage", "--snapshot", "v1"]))?;
    assert_eq!(
        tri_after.verdict,
        Verdict::Established,
        "tri_after={tri_after:?}"
    );

    // 3. tla ingest のワークスペース鮮度検査 (fresh -> stale)
    let exp = parse_env(&cli(
        &ws,
        &[
            "tla",
            "export",
            "--law-module",
            "R",
            "--snapshot",
            "v0",
            "--subject",
            "a1",
            "--bound",
            "bal=0..10",
            "--out",
            "tla_dir",
        ],
    ))?;
    assert_eq!(exp.verdict, Verdict::Established, "exp={exp:?}");
    ws.write(
        "tla_dir/tlc.log",
        "TLC2 Version 2.18\nParsing file /tmp/R_v0.tla\nModel checking completed. No error has been found.\n12 states generated, 6 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 2.\n",
    )?;
    let ing_fresh = parse_env(&cli(
        &ws,
        &[
            "tla",
            "ingest",
            "--mapping",
            "tla_dir/tla-mapping.json",
            "--tlc-log",
            "tla_dir/tlc.log",
            "--map",
            "maps/m.archmap",
            "--snapshot",
            "v_tlc_fresh",
        ],
    ))?;
    assert_eq!(
        ing_fresh.verdict,
        Verdict::Established,
        "ing_fresh={ing_fresh:?}"
    );
    assert_eq!(
        ing_fresh.proof_scope.as_ref().map(|p| p.source_freshness),
        Some(archsig_ir::SourceFreshness::Fresh)
    );

    ws.write("src/main.rs", "fn drifted_for_ingest() {}\n")?;
    let ing_stale = parse_env(&cli(
        &ws,
        &[
            "tla",
            "ingest",
            "--mapping",
            "tla_dir/tla-mapping.json",
            "--tlc-log",
            "tla_dir/tlc.log",
            "--map",
            "maps/m.archmap",
            "--snapshot",
            "v_tlc_stale",
        ],
    ))?;
    assert_eq!(
        ing_stale.proof_scope.as_ref().map(|p| p.source_freshness),
        Some(archsig_ir::SourceFreshness::Stale)
    );
    Ok(())
}

#[test]
fn real_workspace_whole_file_and_line_shifted_diff_impact() -> TRes {
    let ws = TempWs::new("rev_impact_real")?;
    ws.write("src/whole.rs", "pub fn w1() -> i64 { 1 }\n")?;
    ws.write("src/shared.rs", "pub fn first() {}\npub fn second() {}\n")?;
    let schema = r#"
schema ImpactSch version 1 {
  entity Rec "rec" {
    w: Z "whole anchored value";
    a: Z "first line value";
    b: Z "second line value";
  }
}
"#;
    let law = r#"
law ImpactRules using ImpactSch {
  invariant required check_whole(r: Rec) { r.w >= 0 }
  invariant required check_a(r: Rec) { r.a >= 0 }
  invariant required check_b(r: Rec) { r.b >= 0 }
}
"#;
    let map = r#"
archmap ImpactMap using ImpactSch {
  origin o_whole observed via static_analysis @ "src/whole.rs";
  origin o_line1 observed via static_analysis @ "src/shared.rs:1-1";
  origin o_line2 observed via static_analysis @ "src/shared.rs:2-2";
  snapshot v0 by o_line1 {
    subject r0: Rec { w = 1 by o_whole; a = 2 by o_line1; b = 3 by o_line2; }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;
    assert_eq!(parse_env(&cli(&ws, &["lock"]))?.exit_code, 0);

    // 1. Modify only `src/whole.rs` (whole-file anchor `@ "src/whole.rs"`):
    //    real `diff --impact` must hit `check_whole` and NOT pull in `check_a` / `check_b`.
    ws.write("src/whole.rs", "pub fn w1() -> i64 { 2 }\n")?;
    let imp_whole = cli(&ws, &["diff", "--impact"]);
    assert_eq!(imp_whole.exit_code, 0, "stdout={}", imp_whole.stdout);
    assert!(
        imp_whole.stdout.contains("ImpactRules.check_whole"),
        "stdout={}",
        imp_whole.stdout
    );
    assert!(
        !imp_whole.stdout.contains("ImpactRules.check_a"),
        "stdout={}",
        imp_whole.stdout
    );
    assert!(
        !imp_whole.stdout.contains("ImpactRules.check_b"),
        "stdout={}",
        imp_whole.stdout
    );

    // 2. Relock with `--rehash`, then insert a comment line ONLY between line 1 and line 2 of
    //    `src/shared.rs` so `o_line1` remains Fresh while `o_line2` becomes `LineShifted`.
    //    `diff --impact` must hit `check_b` and isolate both `check_a` and `check_whole`.
    assert_eq!(parse_env(&cli(&ws, &["lock", "--rehash"]))?.exit_code, 0);
    ws.write(
        "src/shared.rs",
        "pub fn first() {}\n// extra padding\npub fn second() {}\n",
    )?;
    let st = cli(&ws, &["status", "--freshness"]);
    assert!(
        st.stdout.contains("\"code\":\"line_shifted\""),
        "expected line_shifted in status stdout={}",
        st.stdout
    );
    let imp_shift = cli(&ws, &["diff", "--impact"]);
    assert_eq!(imp_shift.exit_code, 0, "stdout={}", imp_shift.stdout);
    assert!(
        imp_shift.stdout.contains("ImpactRules.check_b"),
        "stdout={}",
        imp_shift.stdout
    );
    assert!(
        !imp_shift.stdout.contains("ImpactRules.check_a")
            && !imp_shift.stdout.contains("ImpactRules.check_whole"),
        "stdout={}",
        imp_shift.stdout
    );
    Ok(())
}

#[test]
fn issue8532_verify_coexisting_missing_zero_arg_summary_and_refuted_findings() -> TRes {
    // 1. 同一 invariant 内での確定反例 + 欠測並存、別 invariant 間での確定反例 + 欠測並存、0 引数 invariant サマリ
    let ws = TempWs::new("8532_verify")?;
    ws.write("src/a.rs", "fn a() {}\n")?;
    ws.setup_ws(
        r#"
schema S version 1 {
  entity Item "item" {
    v: Z "val";
    w: Z "weight";
  }
}
"#,
        r#"
law Rules using S {
  invariant required pos_v(x: Item) { x.v >= 0 }
  invariant required pos_w(x: Item) { x.w >= 0 }
  invariant required all_pos() { forall x: Item. x.v >= 0 }
}
"#,
        r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/a.rs:1-1";
  snapshot v1 by o0 {
    complete Item by o0 @ "src/a.rs:1-1";
    subject bad: Item { v = -1; w = 5; }
    subject miss_same: Item { v = missing; w = missing; }
  }
}
"#,
    )?;
    let lk = parse_env(&cli(&ws, &["lock"]))?;
    assert_eq!(lk.exit_code, 0, "lk={lk:?}");

    // 1a. 同一 invariant (pos_v) 内で確定反例 (bad) と欠測 (miss_same) が並存
    let v_same = parse_env(&cli(&ws, &["verify", "--target", "Rules.pos_v"]))?;
    assert_eq!(v_same.verdict, Verdict::Refuted);
    assert_eq!(v_same.exit_code, 1);
    assert!(
        v_same
            .findings
            .iter()
            .any(|f| f.code == "invariant_violated"),
        "v_same={v_same:?}"
    );
    assert!(
        v_same
            .findings
            .iter()
            .any(|f| f.code == "unobserved_dependency"),
        "v_same={v_same:?}"
    );
    assert!(!v_same.missing_slots.is_empty(), "v_same={v_same:?}");
    assert!(!v_same.next_actions.is_empty(), "v_same={v_same:?}");

    // 1b. 別 invariant 間 (pos_v refuted, pos_w missing) の並存
    let v_cross = parse_env(&cli(
        &ws,
        &[
            "verify",
            "--target",
            "Rules.pos_v",
            "--target",
            "Rules.pos_w",
        ],
    ))?;
    assert_eq!(v_cross.verdict, Verdict::Refuted);
    assert!(!v_cross.missing_slots.is_empty(), "v_cross={v_cross:?}");

    // 1c. 0 引数 invariant 違反の summary が "violated at " で途切れないこと
    let v_zero = parse_env(&cli(&ws, &["verify", "--target", "Rules.all_pos"]))?;
    assert_eq!(v_zero.verdict, Verdict::Refuted);
    assert!(
        !v_zero.summary.ends_with("violated at "),
        "summary must not end with trailing 'violated at ': {}",
        v_zero.summary
    );
    assert!(
        !v_zero.summary.contains("violated at "),
        "0-arg invariant summary should not contain 'violated at ': {}",
        v_zero.summary
    );

    // 2. solve (有界整数差分不等式の矛盾サイクル) の refuted で findings が非空であること
    let ws_diff = TempWs::new("8532_solve_diff")?;
    ws_diff.write("src/a.rs", "fn a() {}\n")?;
    ws_diff.setup_ws(
        r#"
schema S version 1 {
  entity Pair "pair" {
    x: Z "x";
    y: Z "y";
  }
}
"#,
        r#"
law Rules using S {
  invariant required cycle(p: Pair) {
    p.x >= 0 and p.x <= 5 and p.y >= 0 and p.y <= 5 and
    p.x - p.y <= -2 and p.y - p.x <= -2
  }
  change adj(p: Pair, dx: Z, dy: Z) {
    allow p.x = p.x + dx;
    allow p.y = p.y + dy;
  }
}
"#,
        r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/a.rs:1-1";
  snapshot v1 by o0 {
    subject p1: Pair { x = 0; y = 0; }
  }
}
"#,
    )?;
    let sol = parse_env(&cli(
        &ws_diff,
        &["solve", "--change", "Rules.adj", "--snapshot", "v1"],
    ))?;
    assert_eq!(sol.verdict, Verdict::Refuted, "sol={sol:?}");
    assert!(
        !sol.findings.is_empty(),
        "bounded integer difference UNSAT must emit at least one finding: {sol:?}"
    );

    // 3. triage --aliases (矛盾する別名候補) の refuted で findings が非空であること
    let ws_alias = TempWs::new("8532_triage_alias")?;
    ws_alias.write("src/a.rs", "fn a() {}\n")?;
    ws_alias.setup_ws(
        r#"
schema S version 1 {
  entity Node "node" {
    v: Z "v";
  }
}
"#,
        r#"
law Rules using S {
  expose pub(n: Node) { reads n.v; }
}
"#,
        r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/a.rs:1-1";
  origin o_llm proposed via llm_candidate note "alias hypothesis";
  snapshot v1 by o0 {
    subject n1: Node { v = 1; }
    subject n2: Node { v = 2; }
    candidate alias n1 == n2 by o_llm;
  }
}
"#,
    )?;
    let tr = parse_env(&cli(
        &ws_alias,
        &["triage", "--aliases", "--snapshot", "v1"],
    ))?;
    assert_eq!(tr.verdict, Verdict::Refuted, "tr={tr:?}");
    assert!(
        !tr.findings.is_empty(),
        "triage --aliases refuted must emit at least one finding: {tr:?}"
    );
    Ok(())
}

#[test]
fn issue8533_record_on_resolves_relative_map_against_workspace_from_external_cwd() -> TRes {
    let ws = TempWs::new("8533_ws")?;
    let ext_cwd = TempWs::new("8533_ext_cwd")?;
    ws.write("src/a.rs", "fn a() {}\n")?;
    ws.setup_ws(
        r#"
schema S version 1 {
  entity Acct "acct" {
    bal: Q "bal";
  }
}
"#,
        r#"
law Rules using S {
  invariant required target_bal(a: Acct) { a.bal == 10 }
  change fix_bal(a: Acct, d: Q) {
    allow a.bal = a.bal + d;
  }
}
"#,
        r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/a.rs:1-1";
  snapshot v0 by o0 {
    subject a1: Acct { bal = 5; }
  }
}
"#,
    )?;
    let lk = parse_env(&cli(&ws, &["lock"]))?;
    assert_eq!(lk.exit_code, 0, "lk={lk:?}");
    let sol = parse_env(&cli(
        &ws,
        &["solve", "--change", "Rules.fix_bal", "--snapshot", "v0"],
    ))?;
    assert_eq!(sol.verdict, Verdict::Established, "sol={sol:?}");
    let h = sol.handle.as_deref().ok_or("missing solve handle")?;

    // ワークスペースとは異なる CWD から --workspace <ws/archsig.workspace> --map maps/m.archmap --on <h>#0 を実行
    let ws_file = ws.root.join("archsig.workspace");
    let ws_str = ws_file.to_string_lossy().into_owned();
    let on_arg = format!("{h}#0");
    let rec = parse_env(&cli(
        &ext_cwd,
        &[
            "record",
            "--workspace",
            &ws_str,
            "--map",
            "maps/m.archmap",
            "--on",
            &on_arg,
            "--snapshot",
            "cand_0",
        ],
    ))?;
    assert_eq!(
        rec.exit_code, 0,
        "record --on from external CWD failed: {rec:?}"
    );
    let map_text = fs::read_to_string(ws.root.join("maps/m.archmap"))?;
    assert!(
        map_text.contains("snapshot cand_0"),
        "expected materialized snapshot cand_0 in maps/m.archmap:\n{map_text}"
    );
    Ok(())
}
