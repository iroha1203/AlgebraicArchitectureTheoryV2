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
    ws.write("src/other.rs", "fn other() {}\n")?;
    let map_with_two_files = r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/main.rs:1-1";
  origin o_other observed via static_analysis @ "src/other.rs:1-1";
  snapshot v0 by o0 {
    subject a1: Acct by o0 @ "src/main.rs:1-1" {
      bal = 5;
    }
    subject a2: Acct by o_other @ "src/other.rs:1-1" {
      bal = 10;
    }
  }
}
"#;
    ws.setup_ws(BASE_SCHEMA, BASE_LAW, map_with_two_files)?;
    assert_eq!(parse_env(&cli(&ws, &["lock"]))?.exit_code, 0);

    // 既存ロック対象ファイル（未再観測側 src/other.rs と再観測側 src/main.rs）とスキーマを変更し陳腐化を発生させる
    ws.write("src/main.rs", "fn changed_body() {}\nfn b() {}\n")?;
    ws.write("src/other.rs", "fn other_changed() {}\n")?;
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

    // 1) 明示的 --at src/main.rs:1-1 の再観測は当該アンカーを同期しつつ、未再観測の src/other.rs:1-1 のロック済み digest を保護してドリフト警告を出す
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

    // 2) 新規 origin 名で src/main.rs:1-1 を記録しても、未再観測の src/other.rs:1-1 のロック済み digest は保護される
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

    // スキーマと未再観測ソースアンカーの両方の陳腐化が維持されていることを確認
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
        "TLC2 Version 2.18\nParsing file /tmp/R_v0.tla\nModel checking completed. No error has been found.\n12 states generated, 6 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 2.\nFinished in 00s at (2026-12-27 00:00:00)\n",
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

#[test]
fn issues_8536_to_8546_qa_remediation_regressions() -> TRes {
    // 1. #8536 + #8540: solve --optimize (repair_obs & finite)
    {
        let ws = TempWs::new("iss8536_8540")?;
        let schema = r#"
schema MemS version 1 {
  data Mode "mode" { A "a"; B "b"; }
  entity Cfg "cfg" {
    multipart_mb: Q "multipart";
    req_buf_mb: Q "req_buf";
    mode: Mode "mode";
  }
  entity IntCfg "int_cfg" {
    a: Z "a";
  }
}
"#;
        let law = r#"
law MemLaw using MemS {
  invariant required sum_48(c: Cfg) { c.multipart_mb + c.req_buf_mb == 48 }
  change balance_mem_exact(c: Cfg, dm: Q, dr: Q) {
    allow c.multipart_mb = c.multipart_mb + dm cost 5;
    allow c.req_buf_mb = c.req_buf_mb + dr cost 1;
  }
  change impossible_finite(c: Cfg, m: Mode) {
    allow c.mode = m cost 1;
    goal c.mode' == Mode.A and c.mode' == Mode.B;
  }
  change impossible_int(x: IntCfg, d: Z) {
    allow x.a = x.a + d cost 1;
    goal 2 * x.a' == 1;
  }
}
"#;
        let map = r#"
archmap MemMap using MemS {
  origin o1 specification via human_adopted note "seed";
  snapshot v0 by o1 {
    subject c0: Cfg { multipart_mb = 32; req_buf_mb = 2; mode = Mode.A; }
    subject i0: IntCfg { a = 0; }
  }
}
"#;
        ws.setup_ws(schema, law, map)?;
        // #8536: v0 violates sum_48 => scope_empty must NOT dominate solvable scope (cost=1)
        let opt_ok = parse_env(&cli(
            &ws,
            &[
                "solve",
                "--snapshot",
                "v0",
                "--change",
                "MemLaw.balance_mem_exact",
                "--target",
                "MemLaw.sum_48",
                "--optimize",
                "cost",
            ],
        ))?;
        assert_eq!(opt_ok.exit_code, 0, "opt_ok={opt_ok:?}");
        assert!(!opt_ok.candidates.is_empty());
        assert!(
            opt_ok
                .candidates
                .iter()
                .all(|c| !c.label.starts_with("scope_empty")),
            "#8536: v0_solvable=false scope_empty must not appear in candidates: {:?}",
            opt_ok.candidates
        );
        assert!(
            opt_ok
                .candidates
                .iter()
                .any(|c| c.label.contains("scope_cost=1")),
            "#8536: expected minimal solvable scope_cost=1 candidate: {:?}",
            opt_ok.candidates
        );

        // #8540 (1): finite unsatisfiable with --optimize cost -> exit 1 (Refuted), not exit 70
        let fin_unsat = parse_env(&cli(
            &ws,
            &[
                "solve",
                "--snapshot",
                "v0",
                "--change",
                "MemLaw.impossible_finite",
                "--target",
                "MemLaw.sum_48",
                "--optimize",
                "cost",
            ],
        ))?;
        assert_eq!(fin_unsat.exit_code, 1, "fin_unsat={fin_unsat:?}");
        assert_eq!(fin_unsat.verdict, Verdict::Refuted);

        // #8540 (2): closed affine Z integrality gap with --optimize cost -> exit 1 (Refuted), not exit 0
        let int_unsat = parse_env(&cli(
            &ws,
            &[
                "solve",
                "--snapshot",
                "v0",
                "--change",
                "MemLaw.impossible_int",
                "--optimize",
                "cost",
            ],
        ))?;
        assert_eq!(int_unsat.exit_code, 1, "int_unsat={int_unsat:?}");
        assert_eq!(int_unsat.verdict, Verdict::Refuted);
    }

    // 2. #8537: plan-obs --op-graph --law-module filters guarded_operations
    {
        let ws = TempWs::new("iss8537")?;
        let schema = r#"
schema GSch version 1 {
  entity E "e" { x: Z "x"; }
}
"#;
        let law = r#"
law ModA using GSch {
  operation op_a(e: E) when e.x > 0 { e.x' = e.x - 1; }
}
law ModB using GSch {
  operation op_b(e: E) when e.x < 10 { e.x' = e.x + 1; }
}
"#;
        let map = r#"
archmap GMap using GSch {
  origin o1 specification via human_adopted note "seed";
  snapshot v0 by o1 { subject e0: E { x = 1; } }
}
"#;
        ws.setup_ws(schema, law, map)?;
        let res = cli(
            &ws,
            &[
                "plan-obs",
                "--op-graph",
                "--snapshot",
                "v0",
                "--law-module",
                "ModA",
            ],
        );
        assert_eq!(res.exit_code, 2, "stdout={}", res.stdout);
        assert!(res.stdout.contains("ModA.op_a"), "stdout={}", res.stdout);
        assert!(!res.stdout.contains("ModB.op_b"), "stdout={}", res.stdout);
    }

    // 3. #8539: compose --merge (4-branch Borromean conflict refuted + 3-branch updates materialized for verify --on)
    {
        let ws = TempWs::new("iss8539")?;
        let schema = r#"
schema BorrS version 1 {
  entity Node "n" {
    a: Q "a";
    b: Q "b";
    c: Q "c";
    d: Q "d";
  }
}
"#;
        let law = r#"
law BorrLaw using BorrS {
  invariant required no_all_one(n: Node) { n.a * n.b * n.c * n.d == 0 }
  change set_a(n: Node, v: Q) { allow n.a = v; goal n.a' == 1; }
  change set_b(n: Node, v: Q) { allow n.b = v; goal n.b' == 1; }
  change set_c(n: Node, v: Q) { allow n.c = v; goal n.c' == 1; }
  change set_d(n: Node, v: Q) { allow n.d = v; goal n.d' == 1; }
}
"#;
        let map = r#"
archmap BorrMap using BorrS {
  origin o1 specification via human_adopted note "seed";
  snapshot v0 by o1 { subject n0: Node { a = 0; b = 0; c = 0; d = 0; } }
}
"#;
        ws.setup_ws(schema, law, map)?;
        let h1 = parse_env(&cli(&ws, &["solve", "--change", "BorrLaw.set_a"]))?
            .handle
            .unwrap();
        let h2 = parse_env(&cli(&ws, &["solve", "--change", "BorrLaw.set_b"]))?
            .handle
            .unwrap();
        let h3 = parse_env(&cli(&ws, &["solve", "--change", "BorrLaw.set_c"]))?
            .handle
            .unwrap();
        let h4 = parse_env(&cli(&ws, &["solve", "--change", "BorrLaw.set_d"]))?
            .handle
            .unwrap();

        // 4-branch Borromean conflict -> exit 1 (Refuted)
        let m4 = parse_env(&cli(
            &ws,
            &[
                "compose",
                "--merge",
                &format!("{h1}#0"),
                &format!("{h2}#0"),
                &format!("{h3}#0"),
                &format!("{h4}#0"),
            ],
        ))?;
        assert_eq!(
            m4.exit_code, 1,
            "#8539 4-branch Borromean must refute: {m4:?}"
        );
        assert_eq!(m4.verdict, Verdict::Refuted);

        // 3-branch valid merge -> exit 0, assignments materialized, verify --on works
        let m3 = parse_env(&cli(
            &ws,
            &[
                "compose",
                "--merge",
                &format!("{h1}#0"),
                &format!("{h2}#0"),
                &format!("{h3}#0"),
            ],
        ))?;
        assert_eq!(m3.exit_code, 0, "m3={m3:?}");
        let m3_h = m3.handle.clone().unwrap();
        let archsig_ir::WireJson::Obj(p0) = &m3.candidates[0].payload else {
            panic!("expected Obj candidate payload");
        };
        let archsig_ir::WireJson::Arr(assigns) =
            p0.get("assignments").expect("missing assignments")
        else {
            panic!("expected assignments array");
        };
        assert_eq!(
            assigns.len(),
            3,
            "expected 3 merged assignments: {assigns:?}"
        );
        let v_on = parse_env(&cli(&ws, &["verify", "--on", &format!("{m3_h}#0")]))?;
        assert_eq!(
            v_on.exit_code, 0,
            "verify --on 3-branch merge failed: {v_on:?}"
        );
    }

    // 4. #8541: >16384-bit Fp modulus max_bigint_bits pre-check & alternating-sign poly DAG squaring
    {
        let ws = TempWs::new("iss8541_fp")?;
        let big_p = format!("1{}", "0".repeat(6050));
        let schema = format!(
            "schema BigFp version 1 {{\n  entity E \"e\" {{ x: Fp({big_p}) \"x\"; }}\n}}\n"
        );
        let law = "law BigLaw using BigFp {\n  invariant required ok(e: E) { e.x == e.x }\n}\n";
        let map = "archmap BigMap using BigFp {\n  origin o1 specification via human_adopted note \"s\";\n  snapshot v0 by o1 { subject e0: E { x = 0 mod 2; } }\n}\n";
        ws.setup_ws(&schema, law, map)?;
        let res = cli(&ws, &["verify"]);
        assert_eq!(
            res.exit_code, 2,
            "#8541 huge Fp must hit max_bigint_bits: {}",
            res.stdout
        );
        assert!(
            res.stdout.contains("resource_limit_exceeded"),
            "stdout={}",
            res.stdout
        );
    }
    {
        let ws = TempWs::new("iss8541_poly")?;
        let schema = "schema PolyS version 1 {\n  entity P \"p\" { x: Z \"x\"; }\n}\n";
        let law = r#"
law PolyLaw using PolyS {
  invariant required deg(p: P) {
    let a1 = (p.x - 1) * (p.x - 1) in
    let a2 = a1 * a1 in
    let a3 = a2 * a2 in
    let a4 = a3 * a3 in
    let a5 = a4 * a4 in
    let a6 = a5 * a5 in
    let a7 = a6 * a6 in
    let a8 = a7 * a7 in
    let a9 = a8 * a8 in
    let a10 = a9 * a9 in
    let a11 = a10 * a10 in
    let a12 = a11 * a11 in
    let a13 = a12 * a12 in
    let a14 = a13 * a13 in
    a14 == 0
  }
  change ch(p: P, d: Z) { allow p.x = p.x + d; }
}
"#;
        let map = "archmap PolyMap using PolyS {\n  origin o1 specification via human_adopted note \"s\";\n  snapshot v0 by o1 { subject p0: P { x = 2; } }\n}\n";
        ws.setup_ws(schema, law, map)?;
        let res = cli(&ws, &["solve", "--change", "PolyLaw.ch"]);
        assert_eq!(
            res.exit_code, 2,
            "#8541 poly DAG squaring must exit 2: {}",
            res.stdout
        );
        assert!(
            res.stdout.contains("resource_limit_exceeded"),
            "stdout={}",
            res.stdout
        );
    }

    // 5. #8543 (evidence/store tampering), #8544 (limit=0, timeout=0, test-cases limit), #8545 (CLI conflicts), #8542 (lock dup), #8546 (-0 mod p, invisible unicode)
    {
        let ws = TempWs::new("iss8542_8546")?;
        ws.write("src/a.rs", "fn a() {}\n")?;
        let schema = r#"
schema CSch version 1 {
  entity E "e" {
    x: Z "x";
    tag: Fp(7) "tag";
  }
}
"#;
        let law = r#"
law CLaw using CSch {
  invariant required pos(e: E) { e.x >= 0 }
  change fix_x(e: E, d: Z) { allow e.x = e.x + d; }
}
"#;
        let map = r#"
archmap CMap using CSch {
  origin o1 observed via static_analysis @ "src/a.rs:1-1";
  snapshot v0 by o1 { subject e0: E { x = 1; tag = 0 mod 7; } }
}
"#;
        ws.setup_ws(schema, law, map)?;
        assert_eq!(cli(&ws, &["lock"]).exit_code, 0);

        // #8543: tamper evidence and store -> show / explain exit 65
        let ver = parse_env(&cli(&ws, &["verify"]))?;
        assert_eq!(ver.exit_code, 0);
        let h = ver.handle.unwrap();
        let ev_path = ws.root.join(".archsig/evidence").join(format!("{h}.json"));
        let ev_orig = fs::read_to_string(&ev_path)?;
        fs::write(&ev_path, ev_orig.replace("\"v0\"", "\"v_tampered\""))?;
        assert_eq!(cli(&ws, &["show", &h, "--evidence"]).exit_code, 65);
        assert_eq!(cli(&ws, &["explain", &h]).exit_code, 65);
        fs::write(&ev_path, &ev_orig)?;

        let st_path = ws.root.join(".archsig/store").join(format!("{h}.json"));
        let st_orig = fs::read_to_string(&st_path)?;
        fs::write(
            &st_path,
            st_orig.replace("invariant(s) established", "invariant(s) TAMPERED"),
        )?;
        assert_eq!(cli(&ws, &["show", &h]).exit_code, 65);
        fs::write(&st_path, &st_orig)?;

        // #8544: --limit KEY=0, --timeout 0ms -> exit 64
        assert_eq!(
            cli(&ws, &["--limit", "max_enum_points=0", "version"]).exit_code,
            64
        );
        assert_eq!(cli(&ws, &["--timeout", "0ms", "version"]).exit_code, 64);

        // #8545: conflicting flags & empty --why-not -> exit 64
        assert_eq!(
            cli(&ws, &["--format", "json", "-H", "version"]).exit_code,
            64
        );
        assert_eq!(
            cli(&ws, &["--root", "/nonexistent", "--no-root", "verify"]).exit_code,
            64
        );
        assert_eq!(
            cli(&ws, &["--locked", "--no-root", "version"]).exit_code,
            64
        );
        assert_eq!(
            cli(&ws, &["verify", "--snapshot", "v0", "--snapshot", "v0"]).exit_code,
            64
        );
        assert_eq!(
            cli(&ws, &["--jobs", "1", "--jobs", "2", "version"]).exit_code,
            64
        );
        assert_eq!(
            cli(&ws, &["solve", "--change", "CLaw.fix_x", "--why-not", ""]).exit_code,
            64
        );

        // #8542(3): duplicate schema entry in archsig.lock -> exit 65
        let lock_path = ws.root.join("archsig.lock");
        let lock_orig = fs::read_to_string(&lock_path)?;
        let dup_lock = lock_orig.replacen(
            "schema CSch",
            "schema CSch version 1 digest \"sha256:0000000000000000000000000000000000000000000000000000000000000000\";\n  schema CSch",
            1,
        );
        fs::write(&lock_path, dup_lock)?;
        assert_eq!(cli(&ws, &["lock", "--check"]).exit_code, 65);
        fs::write(&lock_path, lock_orig)?;

        // #8546(1): -0 mod 7 forbidden in .law
        ws.write(
            "laws/neg0.law",
            "law NegZero using CSch {\n  invariant required bad(e: E) { e.tag == -0 mod 7 }\n}\n",
        )?;
        assert_eq!(cli(&ws, &["fmt", "--check", "laws/neg0.law"]).exit_code, 65);

        // #8546(2): invisible Unicode U+061C (ALM) / U+00AD (SHY) / U+2060 (WJ) rejected
        for ch in ['\u{061C}', '\u{00AD}', '\u{2060}'] {
            ws.write(
                "schemas/inv.atoms",
                &format!("schema InvS version 1 {{\n  entity E \"{ch}\" {{ x: Z \"x\"; }}\n}}\n"),
            )?;
            assert_eq!(
                cli(&ws, &["fmt", "--check", "schemas/inv.atoms"]).exit_code,
                65
            );
        }
    }

    // 6. #8538 (singular past-tense liveness) + #8542 (tla-mapping metadata tamper & missing .tla/.cfg) + #8546(3) (Finished-in & _ce collision)
    {
        let ws = TempWs::new("iss8538_8542_8546")?;
        let schema = r#"
schema TlaS version 1 {
  entity Counter "c" {
    x: Z "x";
  }
}
"#;
        let law = r#"
law TlaLaw using TlaS {
  view done(c: Counter): Bool = c.x == 5;
  invariant required in_range(c: Counter) { c.x <= 3 }
  operation inc(c: Counter) when c.x < 4 { c.x' = c.x + 1; }
}
"#;
        let map = r#"
archmap TlaMap using TlaS {
  origin o1 specification via human_adopted note "seed";
  snapshot v0 by o1 {
    subject s_a: Counter { x = 0; }
    subject s_a_ce: Counter { x = 0; }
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
                "TlaLaw",
                "--subject",
                "s_a",
                "--bound",
                "x=0..5",
                "--eventually",
                "done",
                "--fairness",
                "weak",
                "--out",
                "tla_run",
                "--create-parents",
            ],
        );
        assert_eq!(exp.exit_code, 0, "exp={}", exp.stdout);

        // #8538 + #8546(3): singular past-tense liveness log + s_a_ce already exists -> s_a_ce_2 collision avoidance
        let live_log = "TLC2 Version 2026.12.27\nParsing file TlaLaw_v0.tla\nError: Temporal property Prop_done was violated.\nError: The following behavior constitutes a counter-example:\nState 1: <Initial predicate>\n/\\ x = 0\nState 2: <Action_inc line 10, col 1 to line 12, col 1 of module TlaLaw_v0>\n/\\ x = 1\nBack to state 1: <Action_inc line 10, col 1 to line 12, col 1 of module TlaLaw_v0>\n4 states generated, 2 distinct states found, 0 states left on queue.\nFinished in 00s at (2026-12-27 11:26:13)\n";
        ws.write("tla_run/live.log", live_log)?;
        let ing_live = cli(
            &ws,
            &[
                "tla",
                "ingest",
                "--mapping",
                "tla_run/tla-mapping.json",
                "--tlc-log",
                "tla_run/live.log",
                "--map",
                "maps/m.archmap",
                "--snapshot",
                "tla_live_ce",
            ],
        );
        assert_eq!(
            ing_live.exit_code, 1,
            "#8538+#8546 live ingest failed: {}",
            ing_live.stdout
        );
        assert!(
            ing_live.stdout.contains("tla_liveness_violated"),
            "stdout={}",
            ing_live.stdout
        );
        let map_after = fs::read_to_string(ws.root.join("maps/m.archmap"))?;
        assert!(
            map_after.contains("subject s_a_ce_2"),
            "#8546 expected sequential suffix s_a_ce_2:\n{map_after}"
        );

        // #8546(3): truncated log without Finished in -> exit 65
        let trunc_log = live_log.replace("Finished in 00s at (2026-12-27 11:26:13)\n", "");
        ws.write("tla_run/trunc.log", &trunc_log)?;
        assert_eq!(
            cli(
                &ws,
                &[
                    "tla",
                    "ingest",
                    "--mapping",
                    "tla_run/tla-mapping.json",
                    "--tlc-log",
                    "tla_run/trunc.log",
                    "--map",
                    "maps/m.archmap",
                    "--snapshot",
                    "tla_trunc",
                ],
            )
            .exit_code,
            65
        );

        // #8542(1): tamper variables[].bound in tla-mapping.json -> exit 65
        let m_path = ws.root.join("tla_run/tla-mapping.json");
        let m_orig = fs::read_to_string(&m_path)?;
        let m_tampered = m_orig.replace("0..5", "0..999999");
        assert_ne!(
            m_tampered, m_orig,
            "bound string must exist in tla-mapping.json"
        );
        fs::write(&m_path, m_tampered)?;
        assert_eq!(
            cli(
                &ws,
                &[
                    "tla",
                    "ingest",
                    "--mapping",
                    "tla_run/tla-mapping.json",
                    "--tlc-log",
                    "tla_run/live.log",
                    "--map",
                    "maps/m.archmap",
                    "--snapshot",
                    "tla_bad_bound",
                ],
            )
            .exit_code,
            65
        );
        fs::write(&m_path, &m_orig)?;

        // #8542(2): remove .tla file -> exit 65 fail-closed
        let tla_file = ws.root.join("tla_run/TlaLaw_v0.tla");
        fs::remove_file(&tla_file)?;
        assert_eq!(
            cli(
                &ws,
                &[
                    "tla",
                    "ingest",
                    "--mapping",
                    "tla_run/tla-mapping.json",
                    "--tlc-log",
                    "tla_run/live.log",
                    "--map",
                    "maps/m.archmap",
                    "--snapshot",
                    "tla_missing_tla",
                ],
            )
            .exit_code,
            65
        );
    }

    Ok(())
}

#[test]
fn issues_8536_to_8547_r1_review_regressions() -> Result<(), Box<dyn std::error::Error>> {
    // R1 Major-1: missing store_digest and deleted store/<H>.json must both fail-closed (exit 65)
    {
        let ws = TempWs::new("r1_store_fail_closed")?;
        let schema = "schema S version 1 {\n  entity E \"e\" { x: Z \"x\"; }\n}\n";
        let law = r#"
law L using S {
  invariant required ok(e: E) { e.x == 2 }
  change ch(e: E, d: Z) { allow e.x = e.x + d; goal e.x' == 2; }
}
"#;
        let map = "archmap M using S {\n  origin o1 specification via human_adopted note \"s\";\n  snapshot v0 by o1 { subject e0: E { x = 1; } }\n}\n";
        ws.setup_ws(schema, law, map)?;
        let solved = parse_env(&cli(&ws, &["solve", "--change", "L.ch"]))?;
        assert_eq!(solved.exit_code, 0);
        let h = solved.handle.clone().expect("handle");

        let store_path = ws.root.join(format!(".archsig/store/{h}.json"));
        let orig_store = fs::read_to_string(&store_path)?;
        // Strip store_digest field from store/<H>.json (keeping valid JSON) -> must reject as corrupted_store (exit 65)
        let mut parsed = archsig_ir::parse_wire_json(orig_store.as_bytes())?;
        if let archsig_ir::WireJson::Obj(ref mut map) = parsed {
            assert!(map.remove("store_digest").is_some());
        }
        use archsig_ir::WireJsonExt as _;
        fs::write(&store_path, parsed.to_pretty_json())?;
        let res_no_digest = cli(&ws, &["verify", "--on", &format!("{h}#0")]);
        assert_eq!(
            res_no_digest.exit_code, 65,
            "missing store_digest must fail-closed: {}",
            res_no_digest.stdout
        );
        assert!(
            res_no_digest.stdout.contains("corrupted_store"),
            "stdout={}",
            res_no_digest.stdout
        );

        // Delete store/<H>.json while leaving evidence/<H>.json -> load_evidence must fail-closed (exit 65)
        fs::remove_file(&store_path)?;
        let ev_err = archsig_ir::store::load_evidence(&ws.root.join(".archsig"), &h)
            .expect_err("load_evidence must reject missing store/<H>.json");
        assert_eq!(ev_err.code, "corrupted_evidence");

        // Restore store for cleanliness
        fs::write(&store_path, orig_store)?;
    }

    // R1 Major-2: merge with both Undetermined (unknown slot) and Refuted invariants must return Refuted (not masked by Undetermined)
    {
        let ws = TempWs::new("r1_merge_refuted_over_undet")?;
        let schema = r#"
schema M3U version 1 {
  entity Other "o" {
    u: Q "unobserved";
  }
  entity N "n" {
    a: Q "a";
    b: Q "b";
  }
}
"#;
        let law = r#"
law M3ULaw using M3U {
  invariant required a_undet(o: Other) { o.u == 0 }
  invariant required z_joint_limit(n: N) { n.a * n.b == 0 }
  change bump_a(n: N, v: Q) { allow n.a = v; goal n.a' == 1; }
  change bump_b(n: N, v: Q) { allow n.b = v; goal n.b' == 1; }
}
"#;
        let map = r#"
archmap M3UMap using M3U {
  origin o1 specification via human_adopted note "seed";
  snapshot v0 by o1 {
    subject o0: Other {}
    subject n0: N { a = 0; b = 0; }
  }
}
"#;
        ws.setup_ws(schema, law, map)?;
        let out_a = cli(&ws, &["solve", "--change", "M3ULaw.bump_a"]);
        assert_eq!(out_a.exit_code, 0, "bump_a={}", out_a.stdout);
        let ha = parse_env(&out_a)?.handle.expect("ha");
        let hb = parse_env(&cli(&ws, &["solve", "--change", "M3ULaw.bump_b"]))?
            .handle
            .expect("hb");
        let merged = cli(
            &ws,
            &["compose", "--merge", &format!("{ha}#0"), &format!("{hb}#0")],
        );
        assert_eq!(
            merged.exit_code, 1,
            "Refuted invariant must not be masked by Undetermined invariant: {}",
            merged.stdout
        );
        assert!(
            merged.stdout.contains("merged_invariant_violated"),
            "stdout={}",
            merged.stdout
        );
    }

    // R1 Major-3: 1-hop change syntax from inputs-and-dsl.md parses and solves cleanly
    {
        let ws = TempWs::new("r1_inputs_dsl_example")?;
        let schema = r#"
schema Layered version 1 {
  data Layer "layer" { Domain "d"; App "a"; Infra "i"; }
  entity System "sys" { version: Z "ver"; }
  entity Module owned by sys: System "owned module" {
    layer: Layer "layer";
    limit: Z "limit";
  }
}
"#;
        let law = r#"
law ArchitectureRules using Layered {
  invariant required limit_nonneg(s: System, m: Owned<Module, s>) { m.limit >= 0 }
  change reclassify_module(s: System, m: Owned<Module, s>, target_layer: Layer) {
    fix m.limit;
    allow m.layer = target_layer cost 1;
    goal m.layer' == Layer.App;
  }
}
"#;
        let map = r#"
archmap LayeredObs using Layered {
  origin o1 specification via human_adopted note "seed";
  snapshot v0 by o1 {
    subject sys: System { version = 1; }
    subject m1: Module owned by sys { layer = Layer.Infra; limit = 2; }
  }
}
"#;
        ws.setup_ws(schema, law, map)?;
        let res = cli(
            &ws,
            &["solve", "--change", "ArchitectureRules.reclassify_module"],
        );
        assert_eq!(
            res.exit_code, 0,
            "inputs-and-dsl.md 1-hop change must solve cleanly: {}",
            res.stdout
        );
    }

    // R1 Minor-1 & Minor-3 & Minor-4: plan-obs --test-cases limit -> exit 2 + adjust_limit,
    // --why-not "," -> exit 64, and SHIGURE_LIMIT_KEYS error_envelope -> adjust_limit
    {
        let ws = TempWs::new("r1_minor_cli_checks")?;
        let schema = r#"
schema TcS version 1 {
  data Color "color" { R "r"; G "g"; B "b"; }
  entity E "e" {
    c1: Color "c1";
    c2: Color "c2";
  }
}
"#;
        let law = r#"
law TcL using TcS {
  invariant required ok(e: E) { e.c1 != Color.B and (forall x: Color. x == x) }
  change ch(e: E, x: Color) { allow e.c1 = x; }
}
"#;
        let map = r#"
archmap TcM using TcS {
  origin o1 specification via human_adopted note "seed";
  snapshot v0 by o1 {
    subject e0: E { c1 = Color.R; c2 = Color.G; }
  }
}
"#;
        ws.setup_ws(schema, law, map)?;

        // Minor-1: plan-obs --test-cases --limit max_enum_points=1 -> exit 2 + resource_limit_exceeded + adjust_limit
        let tc = cli(
            &ws,
            &["plan-obs", "--test-cases", "--limit", "max_enum_points=1"],
        );
        assert_eq!(
            tc.exit_code, 2,
            "plan-obs --test-cases must exit 2 on max_enum_points=1: {}",
            tc.stdout
        );
        assert!(
            tc.stdout.contains("resource_limit_exceeded"),
            "stdout={}",
            tc.stdout
        );
        assert!(
            tc.stdout.contains("\"adjust_limit\""),
            "expected adjust_limit next_action: {}",
            tc.stdout
        );

        // Minor-3: --why-not "," -> exit 64 invalid_why_not
        let wn = cli(&ws, &["solve", "--change", "TcL.ch", "--why-not", ","]);
        assert_eq!(
            wn.exit_code, 64,
            "--why-not ',' must exit 64: {}",
            wn.stdout
        );
        assert!(
            wn.stdout.contains("invalid_why_not"),
            "stdout={}",
            wn.stdout
        );

        // Minor-4: SHIGURE_LIMIT_KEYS in error_envelope (max_bigint_bits during parse/check) emits adjust_limit
        let big_p = format!("1{}", "0".repeat(6050));
        let ws_fp = TempWs::new("r1_minor4_adjust_limit")?;
        let s_fp = format!(
            "schema BigFp2 version 1 {{\n  entity E \"e\" {{ x: Fp({big_p}) \"x\"; }}\n}}\n"
        );
        let l_fp = "law BigLaw2 using BigFp2 {\n  invariant required ok(e: E) { e.x == e.x }\n}\n";
        let m_fp = "archmap BigMap2 using BigFp2 {\n  origin o1 specification via human_adopted note \"s\";\n  snapshot v0 by o1 { subject e0: E { x = 0 mod 2; } }\n}\n";
        ws_fp.setup_ws(&s_fp, l_fp, m_fp)?;
        let res_fp = cli(&ws_fp, &["verify"]);
        assert_eq!(res_fp.exit_code, 2, "stdout={}", res_fp.stdout);
        assert!(
            res_fp.stdout.contains("\"adjust_limit\""),
            "expected adjust_limit for max_bigint_bits: {}",
            res_fp.stdout
        );
    }

    Ok(())
}
