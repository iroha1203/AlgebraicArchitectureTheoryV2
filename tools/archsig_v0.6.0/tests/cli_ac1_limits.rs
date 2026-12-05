//! AC1 リソース暴走ガード・`--max-file-bytes`・`--shigure-limit`・JSON 深さ制限の実バイナリ CLI E2E テスト。

use crate::common::cli::{arr, bin, get, num, run_binary, s, workdir};
use archsig_common::{canonical::sha256_digest, json::parse};
use std::path::{Path, PathBuf};

fn shigure_fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/shigure-ledger")
        .join(name)
}

fn write_tiny_ledger_law(dir: &Path) -> PathBuf {
    let law_path = dir.join("tiny_ledger.law");
    std::fs::write(
        &law_path,
        r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading TinyLedger {
  use vocabulary LedgerVocab version "1" digest "sha256:cb35ebe9d9af7271972225abdcd0993b4ae6051104a331f094dd45cea9f4daae";
  view read_balance(a: Account): Q = a.balance;
}
"#,
    )
    .unwrap();
    law_path
}

fn assert_stderr_code(run: &crate::common::cli::BinaryRun, exit_code: i32, err_code: &str) {
    assert_eq!(
        run.code, exit_code,
        "stdout={}\nstderr={}",
        run.stdout, run.stderr
    );
    assert!(
        run.stdout.is_empty(),
        "expected empty stdout, got {}",
        run.stdout
    );
    let receipt = parse(run.stderr.as_bytes()).unwrap();
    assert_eq!(num(get(&receipt, "exit_code")), exit_code as u64);
    let issue = &arr(get(&receipt, "issues"))[0];
    assert_eq!(s(get(issue, "code")), err_code);
}

#[test]
fn cli_max_file_bytes_bounds_check_run_evidence_fibers_and_reuse() {
    let dir = workdir("ac1-file-bytes");
    let def = shigure_fixture("ledger.atoms.json");
    let law = write_tiny_ledger_law(&dir);
    let map = shigure_fixture("ledger.archmap.json");

    // check: input exceeding --max-file-bytes fails cleanly with exit 74
    let r_check = run_binary(
        &dir,
        &[
            "check",
            "--atom-definition",
            def.to_str().unwrap(),
            "--law",
            law.to_str().unwrap(),
            "--archmap",
            map.to_str().unwrap(),
            "--max-file-bytes",
            "32",
        ],
    );
    assert_stderr_code(&r_check, 74, "io");

    // run: input exceeding --max-file-bytes fails cleanly with exit 74
    let r_run = run_binary(
        &dir,
        &[
            "run",
            "--atom-definition",
            def.to_str().unwrap(),
            "--law",
            law.to_str().unwrap(),
            "--archmap",
            map.to_str().unwrap(),
            "--ask",
            "bal=evaluate(TinyLedger.read_balance,a=@snap1/acc1)",
            "--max-file-bytes",
            "32",
        ],
    );
    assert_stderr_code(&r_run, 74, "io");

    // evidence: oversized source file fails with exit 74
    let ev_data = "0123456789abcdef0123456789abcdef0123456789abcdef";
    let ev_src = dir.join("ev_src");
    std::fs::write(&ev_src, ev_data).unwrap();
    let ev_map = dir.join("ev_map.json");
    std::fs::write(
        &ev_map,
        format!(
            r#"{{"sources":[{{"id":"code","digest":"{}","revision":"r1"}}],"origins":[{{"id":"o","locations":[{{"source":"code"}}]}}],"snapshots":[{{"id":"v","atoms":[{{"id":"a","value":true,"origin":"o"}}]}}]}}"#,
            sha256_digest(ev_data.as_bytes())
        ),
    )
    .unwrap();
    let r_ev = run_binary(
        &dir,
        &[
            "evidence",
            "--archmap",
            ev_map.to_str().unwrap(),
            "--atom",
            "v/a",
            "--source",
            &format!("code={}", ev_src.display()),
            "--max-file-bytes",
            "16",
        ],
    );
    assert_stderr_code(&r_ev, 74, "io");

    // law-fibers: oversized table fails with exit 74
    let table = dir.join("table.json");
    std::fs::write(
        &table,
        r#"{"scope":"m","sources":["a"],"laws":["l"],"q":{"a":"1"},"v":{"a":{"l":"ok"}}}"#,
    )
    .unwrap();
    let r_fib = run_binary(
        &dir,
        &[
            "law-fibers",
            "--table",
            table.to_str().unwrap(),
            "--max-file-bytes",
            "16",
        ],
    );
    assert_stderr_code(&r_fib, 74, "io");

    // --reuse: baseline result.json larger than --max-file-bytes triggers warning & recomputes
    let saved_dir = dir.join("saved");
    let baseline = run_binary(
        &dir,
        &[
            "run",
            "--atom-definition",
            def.to_str().unwrap(),
            "--law",
            law.to_str().unwrap(),
            "--archmap",
            map.to_str().unwrap(),
            "--ask",
            "bal=evaluate(TinyLedger.read_balance,a=@snap1/acc1)",
            "--out",
            saved_dir.to_str().unwrap(),
        ],
    );
    assert_eq!(baseline.code, 0, "stderr={}", baseline.stderr);
    let reuse_limit = [def.as_path(), law.as_path(), map.as_path()]
        .into_iter()
        .map(|p| std::fs::metadata(p).unwrap().len())
        .max()
        .unwrap();
    let res_path = saved_dir.join("result.json");
    let res_len = std::fs::metadata(&res_path).unwrap().len();
    if res_len <= reuse_limit {
        use std::io::Write;
        let mut f = std::fs::OpenOptions::new()
            .append(true)
            .open(&res_path)
            .unwrap();
        let pad = " ".repeat((reuse_limit - res_len) as usize + 64);
        f.write_all(pad.as_bytes()).unwrap();
    }
    assert!(std::fs::metadata(&res_path).unwrap().len() > reuse_limit);
    let limit_arg = reuse_limit.to_string();
    let r_reuse = run_binary(
        &dir,
        &[
            "run",
            "--atom-definition",
            def.to_str().unwrap(),
            "--law",
            law.to_str().unwrap(),
            "--archmap",
            map.to_str().unwrap(),
            "--ask",
            "bal=evaluate(TinyLedger.read_balance,a=@snap1/acc1)",
            "--reuse",
            saved_dir.to_str().unwrap(),
            "--max-file-bytes",
            &limit_arg,
        ],
    );
    assert_eq!(r_reuse.code, 0, "stderr={}", r_reuse.stderr);
    let summary = parse(r_reuse.stdout.as_bytes()).unwrap();
    let warnings = arr(get(&summary, "warnings"));
    assert_eq!(warnings.len(), 1);
    assert_eq!(s(get(get(&warnings[0], "details"), "argument")), "--reuse");
}

#[test]
fn cli_rejects_excessive_json_nesting_depth_without_abort() {
    let dir = workdir("ac1-json-depth");
    let def = shigure_fixture("ledger.atoms.json");
    let law = write_tiny_ledger_law(&dir);
    let deep_val = format!("{}0{}", "[".repeat(260), "]".repeat(260));

    let deep_json = dir.join("deep.json");
    std::fs::write(&deep_json, format!(r#"{{"extra":{deep_val}}}"#)).unwrap();

    let r_check = run_binary(
        &dir,
        &[
            "check",
            "--atom-definition",
            def.to_str().unwrap(),
            "--law",
            law.to_str().unwrap(),
            "--archmap",
            deep_json.to_str().unwrap(),
        ],
    );
    assert_stderr_code(&r_check, 65, "syntax");

    let r_ev = run_binary(
        &dir,
        &[
            "evidence",
            "--archmap",
            deep_json.to_str().unwrap(),
            "--atom",
            "v1/a",
        ],
    );
    assert_stderr_code(&r_ev, 65, "syntax");

    let r_fib = run_binary(
        &dir,
        &["law-fibers", "--table", deep_json.to_str().unwrap()],
    );
    assert_stderr_code(&r_fib, 65, "syntax");
}

#[test]
fn cli_shigure_limit_flag_bounds_solver_and_rejects_invalid_limit_args() {
    let dir = workdir("ac1-shigure-limit");
    let def = shigure_fixture("ledger.atoms.json");
    let law = shigure_fixture("ledger.law");
    let map = shigure_fixture("ledger.archmap.json");

    let r_limit = run_binary(
        &dir,
        &[
            "run",
            "--atom-definition",
            def.to_str().unwrap(),
            "--law",
            law.to_str().unwrap(),
            "--archmap",
            map.to_str().unwrap(),
            "--ask",
            "p1m=shigure_solve(LedgerMigration.P1AtomicMarked)",
            "--shigure-limit",
            "max_poly_terms=1",
        ],
    );
    assert_eq!(
        r_limit.code, 2,
        "stdout={}\nstderr={}",
        r_limit.stdout, r_limit.stderr
    );
    assert!(
        r_limit.stderr.is_empty(),
        "unexpected stderr={}",
        r_limit.stderr
    );
    let summary = parse(r_limit.stdout.as_bytes()).unwrap();
    assert_eq!(s(get(&summary, "status")), "partial");
    let answers = arr(get(&summary, "answers"));
    let shig = get(get(&answers[0], "outputs"), "shigure");
    assert_eq!(s(get(shig, "verdict")), "undetermined");
    let reason = get(shig, "silence_reason");
    assert_eq!(s(get(reason, "code")), "resource_limit_exceeded");
    assert_eq!(s(get(reason, "limit_name")), "max_poly_terms");

    // 不正な引数群は全て exit 64 (`usage`)
    let tiny_law = write_tiny_ledger_law(&dir);
    for extra in [
        vec!["--max-file-bytes", "0"],
        vec!["--max-file-bytes", "not-a-number"],
        vec!["--shigure-limit", "unknown_limit=10"],
        vec!["--shigure-limit", "max_bigint_bits=0"],
        vec!["--shigure-limit", "missing_equals"],
        vec!["--shigure-limit", "max_bigint_bits=10"],
    ] {
        let mut args = vec![
            "check",
            "--atom-definition",
            def.to_str().unwrap(),
            "--law",
            tiny_law.to_str().unwrap(),
            "--archmap",
            map.to_str().unwrap(),
        ];
        args.extend(extra);
        let r = run_binary(&dir, &args);
        assert_stderr_code(&r, 64, "usage");
    }

    for reobs_args in [
        vec![
            "reobserve",
            "--max-file-bytes",
            "100",
            "--max-file-bytes",
            "200",
        ],
        vec!["reobserve", "--max-file-bytes", "0"],
        vec!["reobserve", "--max-file-bytes", "not-a-number"],
    ] {
        let r = run_binary(&dir, &reobs_args);
        assert_stderr_code(&r, 64, "usage");
        let receipt = parse(r.stderr.as_bytes()).unwrap();
        let arg = s(get(
            get(&arr(get(&receipt, "issues"))[0], "details"),
            "argument",
        ));
        assert_eq!(arg, "--max-file-bytes", "{reobs_args:?}");
    }

    for help_args in [
        vec!["run", "--help"],
        vec!["reobserve", "--help"],
        vec!["check", "--help"],
        vec!["evidence", "--help"],
        vec!["law-fibers", "--help"],
    ] {
        let out = bin().current_dir(&dir).args(&help_args).output().unwrap();
        assert!(out.status.success(), "{help_args:?}");
        let stdout = String::from_utf8(out.stdout).unwrap();
        assert!(stdout.contains("--max-file-bytes"), "{help_args:?}");
        if help_args[0] == "check" {
            assert!(!stdout.contains("--shigure-limit"), "{help_args:?}");
        }
        if matches!(help_args[0], "run" | "reobserve") {
            assert!(stdout.contains("--shigure-limit"), "{help_args:?}");
        }
    }
}

fn fixture_file(suite: &str, name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures")
        .join(suite)
        .join(name)
}

fn assert_shigure_limit_exit2_and_recover(
    dir: &Path,
    def: &Path,
    law: &Path,
    map: &Path,
    ask: &str,
    limit_key: &str,
    low_val: &str,
    high_val: &str,
    expected_recover_code: i32,
) {
    let low_arg = format!("{limit_key}={low_val}");
    let r_low = run_binary(
        dir,
        &[
            "run",
            "--atom-definition",
            def.to_str().unwrap(),
            "--law",
            law.to_str().unwrap(),
            "--archmap",
            map.to_str().unwrap(),
            "--ask",
            ask,
            "--shigure-limit",
            &low_arg,
        ],
    );
    assert_eq!(
        r_low.code, 2,
        "key={limit_key} ask={ask} stdout={}\nstderr={}",
        r_low.stdout, r_low.stderr
    );
    assert!(
        r_low.stderr.is_empty(),
        "key={limit_key} stderr={}",
        r_low.stderr
    );
    let summary = parse(r_low.stdout.as_bytes()).unwrap();
    assert_eq!(s(get(&summary, "status")), "partial", "key={limit_key}");
    let ans = &arr(get(&summary, "answers"))[0];
    assert_eq!(s(get(ans, "status")), "undetermined", "key={limit_key}");
    let reason = &arr(get(ans, "reasons"))[0];
    assert_eq!(
        s(get(reason, "code")),
        "resource_limit_exceeded",
        "key={limit_key}"
    );
    let shig = get(get(ans, "outputs"), "shigure");
    assert_eq!(s(get(shig, "verdict")), "undetermined", "key={limit_key}");
    let sr = get(shig, "silence_reason");
    assert_eq!(
        s(get(sr, "code")),
        "resource_limit_exceeded",
        "key={limit_key}"
    );
    assert_eq!(s(get(sr, "limit_name")), limit_key, "key={limit_key}");

    let high_arg = format!("{limit_key}={high_val}");
    let r_high = run_binary(
        dir,
        &[
            "run",
            "--atom-definition",
            def.to_str().unwrap(),
            "--law",
            law.to_str().unwrap(),
            "--archmap",
            map.to_str().unwrap(),
            "--ask",
            ask,
            "--shigure-limit",
            &high_arg,
        ],
    );
    assert_eq!(
        r_high.code, expected_recover_code,
        "recover key={limit_key} stdout={}\nstderr={}",
        r_high.stdout, r_high.stderr
    );
    let recover_summary = parse(r_high.stdout.as_bytes()).unwrap();
    assert_eq!(
        s(get(&recover_summary, "status")),
        "complete",
        "recover key={limit_key}"
    );
}

#[test]
fn cli_shigure_limit_all_six_categories_emit_exit2_resource_limit_and_preserve_out_of_scope() {
    let dir = workdir("ac1-shigure-all-6-cats");

    let p2_def = fixture_file("shigure-phase2", "phase2.atoms.json");
    let p2_map = fixture_file("shigure-phase2", "phase2.archmap.json");
    let p3_def = fixture_file("shigure-phase3", "phase3.atoms.json");
    let p3_map = fixture_file("shigure-phase3", "phase3.archmap.json");
    let p4_def = fixture_file("shigure-phase4", "phase4.atoms.json");
    let p4_map = fixture_file("shigure-phase4", "phase4.archmap.json");
    let p5_def = fixture_file("shigure-phase5", "phase5.atoms.json");
    let p5_map = fixture_file("shigure-phase5", "phase5.archmap.json");

    // Category 1 & 2: max_syzygy_pairs, max_image_branches
    assert_shigure_limit_exit2_and_recover(
        &dir,
        &p4_def,
        &fixture_file("shigure-phase4", "lift.law"),
        &p4_map,
        "h3_dep=shigure_lift(LiftAC3.H3Dependent)",
        "max_syzygy_pairs",
        "1",
        "64",
        0,
    );
    assert_shigure_limit_exit2_and_recover(
        &dir,
        &p3_def,
        &fixture_file("shigure-phase3", "chevalley.law"),
        &p3_map,
        "d6=shigure_chevalley(ChevalleySuite.D6Chev)",
        "max_image_branches",
        "1",
        "64",
        1,
    );

    // Category 3: max_enum_points, max_path_candidates
    assert_shigure_limit_exit2_and_recover(
        &dir,
        &p3_def,
        &fixture_file("shigure-phase3", "robustness.law"),
        &p3_map,
        "w4=shigure_robustness(RobustnessSuite.W4Separation)",
        "max_enum_points",
        "1",
        "64",
        1,
    );
    assert_shigure_limit_exit2_and_recover(
        &dir,
        &p2_def,
        &fixture_file("shigure-phase2", "paths.law"),
        &p2_map,
        "p51=shigure_path(LedgerP51Paths)",
        "max_path_candidates",
        "1",
        "64",
        0,
    );

    // Category 4: max_artin_dim (lift & artin — must exit 2, NOT exit 65), max_diagnostic_partitions
    assert_shigure_limit_exit2_and_recover(
        &dir,
        &p4_def,
        &fixture_file("shigure-phase4", "artin.law"),
        &p4_map,
        "h4=shigure_artin(ArtinAC4.H4Artin, snapshot=snap1)",
        "max_artin_dim",
        "2",
        "64",
        1,
    );
    assert_shigure_limit_exit2_and_recover(
        &dir,
        &p4_def,
        &fixture_file("shigure-phase4", "lift.law"),
        &p4_map,
        "h1=shigure_lift(LiftAC3.H1Full, snapshot=snap1)",
        "max_artin_dim",
        "1",
        "64",
        0,
    );
    assert_shigure_limit_exit2_and_recover(
        &dir,
        &p4_def,
        &fixture_file("shigure-phase4", "diagnostics.law"),
        &p4_map,
        "w2=shigure_diagnostics(W2SheafQ)",
        "max_diagnostic_partitions",
        "1",
        "64",
        0,
    );

    // Category 5: max_obs_indices, max_obs_realizations
    assert_shigure_limit_exit2_and_recover(
        &dir,
        &p3_def,
        &fixture_file("shigure-phase3", "observations.law"),
        &p3_map,
        "w4=shigure_observations(ObsSuite.W4Obs)",
        "max_obs_indices",
        "1",
        "16",
        0,
    );
    assert_shigure_limit_exit2_and_recover(
        &dir,
        &p3_def,
        &fixture_file("shigure-phase3", "observations.law"),
        &p3_map,
        "w4=shigure_observations(ObsSuite.W4Obs)",
        "max_obs_realizations",
        "1",
        "16",
        0,
    );

    // Category 6: max_set_partitions, max_revision_completions, max_hitting_set_steps
    assert_shigure_limit_exit2_and_recover(
        &dir,
        &p5_def,
        &fixture_file("shigure-phase5", "occurrence.law"),
        &p5_map,
        "no_coarsest=shigure_occurrence(OccAC3.Ex17_7NoCoarsest)",
        "max_set_partitions",
        "1",
        "64",
        0,
    );
    let rev_lim_law = dir.join("rev_lim.law");
    std::fs::write(
        &rev_lim_law,
        r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading RevLim {
  use vocabulary Phase5Vocab version "1" digest "sha256:d0d6b9efd51420191a25f2c48792cd0957ba3e24d975109154d7024889246b67";
  shigure revision RevCompletions {
    kind = span;
    domain Z;
    origin human_adopted "hum_rev";
    coord x in [0, 1];
    coord y in [0, 1];
    before {}
    after {}
  }
  shigure multisource MultiHitting {
    domain Z;
    origin static_analysis "ms_root";
    coord a in [0, 1];
    coord b in [0, 1];
    coord c in [0, 1];
    source s_ab {
      origin static_analysis "src_ab";
      constraint eq_ab support [a, b] : eq(a, b);
    }
    source s_bc {
      origin runtime_observation "src_bc";
      constraint eq_bc support [b, c] : eq(b, c);
    }
    source s_ac {
      origin human_adopted "src_ac";
      constraint neq_ac support [a, c] : allowed_tuples([a, c], [[0, 1], [1, 0]]);
    }
  }
  shigure multisource MultiSupportLim {
    domain Z;
    origin static_analysis "ms_sup_root";
    coord z0 in [1, 2];
    coord z1 in [1, 2];
    coord z2 in [1, 2];
    coord z3 in [1, 2];
    source s_unsat {
      origin static_analysis "src_unsat";
      constraint sum_pos support [z0, z1, z2, z3] : linear_zero [(1, z0), (1, z1), (1, z2), (1, z3)];
    }
  }
}
"#,
    )
    .unwrap();
    assert_shigure_limit_exit2_and_recover(
        &dir,
        &p5_def,
        &rev_lim_law,
        &p5_map,
        "rev_lim=shigure_revision(RevLim.RevCompletions)",
        "max_revision_completions",
        "1",
        "64",
        0,
    );
    assert_shigure_limit_exit2_and_recover(
        &dir,
        &p5_def,
        &rev_lim_law,
        &p5_map,
        "hs_lim=shigure_multisource(RevLim.MultiHitting)",
        "max_hitting_set_steps",
        "1",
        "1000",
        1,
    );
    assert_shigure_limit_exit2_and_recover(
        &dir,
        &p5_def,
        &rev_lim_law,
        &p5_map,
        "sup_lim=shigure_multisource(RevLim.MultiSupportLim)",
        "max_support_completions",
        "3",
        "64",
        1,
    );

    // 真の理論的 *_out_of_scope は --shigure-limit を十分高くしても維持される
    let r_artin = run_binary(
        &dir,
        &[
            "run",
            "--atom-definition",
            p4_def.to_str().unwrap(),
            "--law",
            fixture_file("shigure-phase4", "silence.law")
                .to_str()
                .unwrap(),
            "--archmap",
            p4_map.to_str().unwrap(),
            "--ask",
            "artin_b=shigure_artin(SilenceAC7.ArtinOrderBound)",
            "--shigure-limit",
            "max_artin_dim=512",
        ],
    );
    assert_eq!(r_artin.code, 2, "stdout={}", r_artin.stdout);
    let s_artin = parse(r_artin.stdout.as_bytes()).unwrap();
    let sr_artin = get(
        get(
            get(&arr(get(&s_artin, "answers"))[0], "outputs"),
            "shigure",
        ),
        "silence_reason",
    );
    assert_eq!(s(get(sr_artin, "code")), "artin_order_out_of_scope");
}
