//! AC6(a): SHIGURE stdout 既定 concise 要約、`--detail full`/`--out` 全量保持、
//! streaming stdout 配送（BrokenPipe 141）、`reobserve --out` 保持、`--reuse` 省メモリ実行の E2E 検証。

use crate::common;
use archsig::run::Outcome;
use archsig_common::canonical::{Json, JsonObject};
use archsig_common::json::{JNode, JValue, parse};
use archsig_input::result::Status;
use common::cli::{arr, bin, get, num, run_binary, s, workdir};
use std::path::{Path, PathBuf};

fn fixture(sub: &str, name: &str) -> PathBuf {
    let base = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures");
    if sub.is_empty() {
        base.join(name)
    } else {
        base.join(sub).join(name)
    }
}

fn has_key(node: &JNode, key: &str) -> bool {
    match &node.value {
        JValue::Obj(entries) => entries.iter().any(|(k, _)| k == key),
        _ => false,
    }
}

fn bool_val(node: &JNode) -> bool {
    match &node.value {
        JValue::Bool(v) => *v,
        other => panic!("expected Bool, got {other:?}"),
    }
}

fn str_list(node: &JNode) -> Vec<String> {
    arr(node).iter().map(|n| s(n).to_owned()).collect()
}

fn find_saved_shigure_node<'a>(saved: &'a JNode, ask_id: &str) -> &'a JNode {
    let ans = arr(get(saved, "answers"))
        .iter()
        .find(|a| s(get(a, "id")) == ask_id)
        .unwrap_or_else(|| panic!("saved answer `{ask_id}` not found"));
    let node_id = s(get(get(get(ans, "outputs"), "shigure"), "node"));
    let node = arr(get(saved, "nodes"))
        .iter()
        .find(|n| s(get(n, "id")) == node_id)
        .unwrap_or_else(|| panic!("saved node `{node_id}` not found"));
    get(node, "value")
}

#[test]
fn ac6a_shigure_default_concise_vs_detail_full_and_saved_result() {
    let dir = workdir("ac6a-concise-default");
    let def = fixture("shigure-ledger", "ledger.atoms.json");
    let law = fixture("shigure-ledger", "ledger.law");
    let map = fixture("shigure-ledger", "ledger.archmap.json");

    let base_asks = [
        "--ask",
        "p1m=shigure_solve(LedgerMigration.P1AtomicMarked)",
        "--ask",
        "obs=shigure_solve(LedgerMigration.ObservedBalanceTask, snapshot=snap1)",
        "--ask",
        "dmudelta=shigure_solve(LedgerMigration.P3SnapshotDMuDelta)",
    ];

    // 1. `--detail` 省略時の SHIGURE stdout は既定 concise で過剰証明・詳細由来を省く
    let mut concise_args = vec![
        "run",
        "--atom-definition",
        def.to_str().unwrap(),
        "--law",
        law.to_str().unwrap(),
        "--archmap",
        map.to_str().unwrap(),
    ];
    concise_args.extend_from_slice(&base_asks);
    let r_concise = run_binary(&dir, &concise_args);
    assert_eq!(
        r_concise.code, 1,
        "stdout={}\nstderr={}",
        r_concise.stdout, r_concise.stderr
    );
    assert!(r_concise.stderr.is_empty(), "stderr={}", r_concise.stderr);
    let summary = parse(r_concise.stdout.as_bytes()).unwrap();
    let answers = arr(get(&summary, "answers"));

    let p1m = get(get(&answers[0], "outputs"), "shigure");
    assert_eq!(s(get(p1m, "verdict")), "established");
    assert!(!has_key(p1m, "residual_ideal"));
    assert!(!has_key(p1m, "provenance"));
    assert!(!has_key(p1m, "applicability"));
    assert!(num(get(p1m, "passed_applicability_count")) > 0);
    let p1m_restored = get(p1m, "restored");
    assert_eq!(s(get(get(p1m_restored, "parameter_assignments"), "a")), "1");
    assert!(!has_key(p1m_restored, "reevaluation"));
    let p1m_omitted = str_list(get(p1m, "omitted_fields"));
    assert!(p1m_omitted.contains(&"provenance".to_owned()));
    assert!(p1m_omitted.contains(&"passed_applicability".to_owned()));
    assert!(p1m_omitted.contains(&"reevaluation".to_owned()));
    assert!(has_key(p1m, "detail_hint"));

    let obs = get(get(&answers[1], "outputs"), "shigure");
    assert!(!has_key(obs, "provenance"));
    assert!(str_list(get(obs, "origin_ids")).contains(&"o_static".to_owned()));

    let dmu = get(get(&answers[2], "outputs"), "shigure");
    assert_eq!(s(get(dmu, "verdict")), "refuted");
    let dmu_wit = get(dmu, "empty_witness");
    assert!(!arr(get(dmu_wit, "generators")).is_empty());
    assert!(!has_key(dmu_wit, "cofactors"));
    assert!(!has_key(dmu_wit, "verified"));
    let dmu_omitted = str_list(get(dmu, "omitted_fields"));
    assert!(dmu_omitted.contains(&"empty_witness.cofactors".to_owned()));
    assert!(dmu_omitted.contains(&"empty_witness.verified".to_owned()));

    // 2. `--out` 付きかつ `--detail` 省略時: stdout は concise、`result.json` は全証明を保持
    let mut saved_args = concise_args.clone();
    saved_args.extend(["--out", "ac6_saved"]);
    let r_saved = run_binary(&dir, &saved_args);
    assert_eq!(r_saved.code, 1, "stderr={}", r_saved.stderr);
    let saved_stdout = parse(r_saved.stdout.as_bytes()).unwrap();
    let saved_stdout_p1m = get(
        get(&arr(get(&saved_stdout, "answers"))[0], "outputs"),
        "shigure",
    );
    assert!(!has_key(saved_stdout_p1m, "residual_ideal"));
    assert!(has_key(saved_stdout_p1m, "omitted_fields"));

    let saved = parse(&std::fs::read(dir.join("ac6_saved/result.json")).unwrap()).unwrap();
    let saved_p1m = find_saved_shigure_node(&saved, "p1m");
    assert!(!arr(get(saved_p1m, "applicability")).is_empty());
    assert!(!arr(get(get(saved_p1m, "provenance"), "clauses")).is_empty());
    assert!(bool_val(get(
        get(get(saved_p1m, "restored"), "reevaluation"),
        "matched"
    )));
    let saved_obs = find_saved_shigure_node(&saved, "obs");
    assert!(!arr(get(get(saved_obs, "provenance"), "origins")).is_empty());
    let saved_dmu = find_saved_shigure_node(&saved, "dmudelta");
    assert!(bool_val(get(get(saved_dmu, "empty_witness"), "verified")));
    assert!(!arr(get(get(saved_dmu, "empty_witness"), "cofactors")).is_empty());

    // 3. `--detail full`: stdout にも全証明データが出力され `omitted_fields` は付かない
    let mut full_args = concise_args;
    full_args.extend(["--detail", "full"]);
    let r_full = run_binary(&dir, &full_args);
    assert_eq!(r_full.code, 1, "stderr={}", r_full.stderr);
    let full_sum = parse(r_full.stdout.as_bytes()).unwrap();
    let full_ans = arr(get(&full_sum, "answers"));
    let full_p1m = get(get(&full_ans[0], "outputs"), "shigure");
    assert!(!has_key(full_p1m, "omitted_fields"));
    assert!(!has_key(full_p1m, "detail_hint"));
    assert!(bool_val(get(
        get(get(full_p1m, "restored"), "reevaluation"),
        "matched"
    )));
    let full_dmu = get(get(&full_ans[2], "outputs"), "shigure");
    assert!(bool_val(get(get(full_dmu, "empty_witness"), "verified")));
    assert!(!arr(get(get(full_dmu, "empty_witness"), "cofactors")).is_empty());
}

#[test]
fn ac6a_concise_caps_long_arrays_and_preserves_reobserve_saved_stages() {
    let dir = workdir("ac6a-cap-and-reobserve");
    let def = fixture("shigure-ledger", "ledger.atoms.json");
    let map = fixture("shigure-ledger", "ledger.archmap.json");

    // 自由パラメータ 10 個（MAX_CONCISE_ARRAY = 8 超過）の上限丸めと `free_parameters_total` 出力を検証
    let cap_law = dir.join("cap10.law");
    std::fs::write(
        &cap_law,
        r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading CapReading {
  use vocabulary LedgerVocab version "1" digest "sha256:cb35ebe9d9af7271972225abdcd0993b4ae6051104a331f094dd45cea9f4daae";
  shigure presentation P0 {
    domain Q;
    sort D;
    phase Active { coord x: D; }
    op step(u: D): Active -> Active { x = x + u; }
    obs read on Active = (x);
  }
  shigure presentation P1 {
    domain Q;
    sort D;
    phase Active { coord x: D; }
    op step(u: D): Active -> Active { x = x + u + (p0 + p1 + p2 + p3 + p4 + p5 + p6 + p7 + p8 + p9) - (p0 + p1 + p2 + p3 + p4 + p5 + p6 + p7 + p8 + p9); }
    obs read on Active = (x);
  }
  shigure comparison Cmp {
    before P0;
    after P1;
    state_map Active -> Active { x = x; }
    translate step -> [step(u)];
  }
  shigure change_spec Spec {
    domain Q;
    param p0: Q;
    param p1: Q;
    param p2: Q;
    param p3: Q;
    param p4: Q;
    param p5: Q;
    param p6: Q;
    param p7: Q;
    param p8: Q;
    param p9: Q;
    editable operation P1.step;
  }
  shigure task CapTask {
    comparison Cmp;
    change_spec Spec;
  }
}
"#,
    )
    .unwrap();
    let r_cap = run_binary(
        &dir,
        &[
            "run",
            "--atom-definition",
            def.to_str().unwrap(),
            "--law",
            cap_law.to_str().unwrap(),
            "--archmap",
            map.to_str().unwrap(),
            "--ask",
            "t=shigure_solve(CapReading.CapTask)",
        ],
    );
    assert_eq!(r_cap.code, 0, "stderr={}", r_cap.stderr);
    let cap_sum = parse(r_cap.stdout.as_bytes()).unwrap();
    let cap_sh = get(get(&arr(get(&cap_sum, "answers"))[0], "outputs"), "shigure");
    let cap_restored = get(cap_sh, "restored");
    assert_eq!(arr(get(cap_restored, "free_parameters")).len(), 8);
    assert_eq!(num(get(cap_restored, "free_parameters_total")), 10);
    assert!(str_list(get(cap_sh, "omitted_fields")).contains(&"free_parameters".to_owned()));

    // `reobserve --out` は default concise stdout でも previous / current の全 nodes・answers を保存する
    let ledger_law = fixture("shigure-ledger", "ledger.law");
    let r_reobs = run_binary(
        &dir,
        &[
            "reobserve",
            "--before-atom-definition",
            def.to_str().unwrap(),
            "--before-law",
            ledger_law.to_str().unwrap(),
            "--before-archmap",
            map.to_str().unwrap(),
            "--before-ask",
            "p1m=shigure_solve(LedgerMigration.P1AtomicMarked)",
            "--atom-definition",
            def.to_str().unwrap(),
            "--law",
            ledger_law.to_str().unwrap(),
            "--archmap",
            map.to_str().unwrap(),
            "--ask",
            "p1m=shigure_solve(LedgerMigration.P1AtomicMarked)",
            "--out",
            "reobs_saved",
        ],
    );
    assert_eq!(r_reobs.code, 0, "stderr={}", r_reobs.stderr);
    let reobs_stdout = parse(r_reobs.stdout.as_bytes()).unwrap();
    for stage_key in ["previous", "current"] {
        let stage = get(&reobs_stdout, stage_key);
        let sh = get(get(&arr(get(stage, "answers"))[0], "outputs"), "shigure");
        assert!(has_key(sh, "omitted_fields"), "{stage_key} stdout concise");
        assert!(!has_key(sh, "provenance"));
    }

    let reobs_doc = parse(&std::fs::read(dir.join("reobs_saved/result.json")).unwrap()).unwrap();
    for stage_key in ["previous", "current"] {
        let stage = get(&reobs_doc, stage_key);
        assert_eq!(arr(get(stage, "answers")).len(), 1);
        assert_eq!(arr(get(stage, "nodes")).len(), 1);
        let node_val = get(&arr(get(stage, "nodes"))[0], "value");
        assert!(!arr(get(node_val, "applicability")).is_empty());
        assert!(bool_val(get(
            get(get(node_val, "restored"), "reevaluation"),
            "matched"
        )));
    }

    // F1 回帰: `reobserve --out`（既定 concise）で異判定対 4 件以上の `shigure_observations` を実行したとき、
    // stdout は 3 件へ切り詰めつつ、`result.json` の previous / current 双方には全 4 件が保存されること。
    let p3_def = fixture("shigure-phase3", "phase3.atoms.json");
    let p3_law = fixture("shigure-phase3", "observations.law");
    let p3_map = fixture("shigure-phase3", "phase3.archmap.json");
    let r_reobs_obs = run_binary(
        &dir,
        &[
            "reobserve",
            "--before-atom-definition",
            p3_def.to_str().unwrap(),
            "--before-law",
            p3_law.to_str().unwrap(),
            "--before-archmap",
            p3_map.to_str().unwrap(),
            "--before-ask",
            "obs=shigure_observations(ObsSuite.W4Obs)",
            "--atom-definition",
            p3_def.to_str().unwrap(),
            "--law",
            p3_law.to_str().unwrap(),
            "--archmap",
            p3_map.to_str().unwrap(),
            "--ask",
            "obs=shigure_observations(ObsSuite.W4Obs)",
            "--out",
            "reobs_obs_saved",
        ],
    );
    assert_eq!(r_reobs_obs.code, 0, "stderr={}", r_reobs_obs.stderr);
    let reobs_obs_stdout = parse(r_reobs_obs.stdout.as_bytes()).unwrap();
    for stage_key in ["previous", "current"] {
        let stage = get(&reobs_obs_stdout, stage_key);
        let sh = get(get(&arr(get(stage, "answers"))[0], "outputs"), "shigure");
        let obs = get(sh, "observations");
        assert_eq!(num(get(obs, "distinguishing_pair_count")), 4);
        assert_eq!(num(get(obs, "distinguishing_pairs_total")), 4);
        assert_eq!(arr(get(obs, "distinguishing_pairs")).len(), 3);
    }
    let reobs_obs_doc =
        parse(&std::fs::read(dir.join("reobs_obs_saved/result.json")).unwrap()).unwrap();
    for stage_key in ["previous", "current"] {
        let stage = get(&reobs_obs_doc, stage_key);
        let node_val = get(&arr(get(stage, "nodes"))[0], "value");
        let obs = get(node_val, "observations");
        assert_eq!(num(get(obs, "distinguishing_pair_count")), 4);
        assert_eq!(
            arr(get(obs, "distinguishing_pairs")).len(),
            4,
            "{stage_key} saved result.json must keep all distinguishing_pairs"
        );
    }
}

#[test]
fn ac6a_write_receipt_parity_and_broken_pipe_streaming() {
    let summary = Json::Obj(JsonObject::from([
        ("format".into(), Json::str("archsig.summary/1")),
        ("status".into(), Json::str("complete")),
        ("exit_code".into(), Json::Nat(0)),
        ("answers".into(), Json::Arr(vec![])),
    ]));
    let cases = [
        Outcome {
            status: Status::Complete,
            exit_code: 0,
            result: Some(PathBuf::from("out/result.json")),
            issues: vec![],
            summary: Some(summary.clone()),
            snippets: vec![],
        },
        Outcome {
            status: Status::Partial,
            exit_code: 2,
            result: None,
            issues: vec![],
            summary: Some(summary),
            snippets: vec![],
        },
        Outcome {
            status: Status::Invalid,
            exit_code: 64,
            result: None,
            issues: vec![Json::obj([
                ("code", Json::str("usage")),
                ("message", Json::str("bad flag")),
            ])],
            summary: None,
            snippets: vec![],
        },
    ];
    for outcome in cases {
        let mut streamed = Vec::new();
        outcome.write_receipt(&mut streamed).unwrap();
        assert_eq!(String::from_utf8(streamed).unwrap(), outcome.receipt());
    }

    #[cfg(unix)]
    {
        use std::os::unix::net::UnixStream;
        use std::process::Stdio;
        let dir = workdir("ac6a-broken-pipe");
        let def = fixture("shigure-ledger", "ledger.atoms.json");
        let law = fixture("shigure-ledger", "ledger.law");
        let map = fixture("shigure-ledger", "ledger.archmap.json");
        let (rx, tx) = UnixStream::pair().unwrap();
        drop(rx);
        let out = bin()
            .current_dir(&dir)
            .args([
                "run",
                "--atom-definition",
                def.to_str().unwrap(),
                "--law",
                law.to_str().unwrap(),
                "--archmap",
                map.to_str().unwrap(),
                "--ask",
                "p1m=shigure_solve(LedgerMigration.P1AtomicMarked)",
            ])
            .stdout(Stdio::from(std::os::fd::OwnedFd::from(tx)))
            .stderr(Stdio::piped())
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(141));
        assert!(out.stderr.is_empty(), "stderr={:?}", out.stderr);
    }
}

#[test]
fn ac6a_reuse_without_out_matches_saved_reuse_answers() {
    let dir = workdir("ac6a-reuse-no-out");
    let def = fixture("", "counter.atoms.json");
    let law = fixture("", "counter.law");
    let map = fixture("", "counter.archmap.json");

    let r_base = run_binary(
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
            "n=evaluate(CountCheck.amount,s=@v/s)",
            "--ask",
            "audit=check(CountAudit.bounded,s=@v/s)",
            "--out",
            "base_out",
        ],
    );
    assert_eq!(r_base.code, 0, "stderr={}", r_base.stderr);

    let r_saved = run_binary(
        &dir,
        &[
            "run",
            "--atom-definition",
            def.to_str().unwrap(),
            "--law",
            law.to_str().unwrap(),
            "--archmap",
            map.to_str().unwrap(),
            "--reuse",
            "base_out",
            "--ask",
            "n=evaluate(CountCheck.amount,s=@v/s)",
            "--ask",
            "audit=check(CountAudit.bounded,s=@v/s)",
            "--out",
            "reuse_saved",
        ],
    );
    assert_eq!(r_saved.code, 0, "stderr={}", r_saved.stderr);

    let r_no_out = run_binary(
        &dir,
        &[
            "run",
            "--atom-definition",
            def.to_str().unwrap(),
            "--law",
            law.to_str().unwrap(),
            "--archmap",
            map.to_str().unwrap(),
            "--reuse",
            "base_out",
            "--ask",
            "n=evaluate(CountCheck.amount,s=@v/s)",
            "--ask",
            "audit=check(CountAudit.bounded,s=@v/s)",
        ],
    );
    assert_eq!(r_no_out.code, 0, "stderr={}", r_no_out.stderr);

    let s_saved = parse(r_saved.stdout.as_bytes()).unwrap();
    let s_no_out = parse(r_no_out.stdout.as_bytes()).unwrap();
    assert!(has_key(&s_saved, "result"));
    assert!(!has_key(&s_no_out, "result"));
    assert_eq!(s(get(&s_saved, "status")), s(get(&s_no_out, "status")));
    assert_eq!(
        arr(get(&s_saved, "answers")).len(),
        arr(get(&s_no_out, "answers")).len()
    );
    let a_saved = &arr(get(&s_saved, "answers"))[0];
    let a_no_out = &arr(get(&s_no_out, "answers"))[0];
    assert_eq!(s(get(a_saved, "status")), s(get(a_no_out, "status")));
    assert_eq!(
        s(get(get(get(a_saved, "outputs"), "value"), "value")),
        s(get(get(get(a_no_out, "outputs"), "value"), "value"))
    );
}

#[test]
fn ac6a_needed_shigure_summary_dependents_match_with_and_without_out() {
    let dir = workdir("ac6a-needed-dependents");
    let def = fixture("shigure-ledger", "ledger.atoms.json");
    let law = fixture("shigure-ledger", "ledger.law");
    let raw_map =
        std::fs::read_to_string(fixture("shigure-ledger", "ledger.archmap.json")).unwrap();
    let stripped = raw_map.replace(
        r#"        {
          "id": "a_bal",
          "subject": "acc1",
          "field": "LedgerVocab.Account.balance",
          "value": ["3", "2"],
          "origin": "o_static"
        },
"#,
        "",
    );
    assert_ne!(stripped, raw_map);
    let missing_map = dir.join("missing_balance.archmap.json");
    std::fs::write(&missing_map, stripped).unwrap();

    let r_no_out = run_binary(
        &dir,
        &[
            "run",
            "--atom-definition",
            def.to_str().unwrap(),
            "--law",
            law.to_str().unwrap(),
            "--archmap",
            missing_map.to_str().unwrap(),
            "--ask",
            "obs=shigure_solve(LedgerMigration.ObservedBalanceTask)",
            "--ask",
            "plan=needed($obs)",
        ],
    );
    assert_eq!(r_no_out.code, 2, "stderr={}", r_no_out.stderr);

    let r_out = run_binary(
        &dir,
        &[
            "run",
            "--atom-definition",
            def.to_str().unwrap(),
            "--law",
            law.to_str().unwrap(),
            "--archmap",
            missing_map.to_str().unwrap(),
            "--ask",
            "obs=shigure_solve(LedgerMigration.ObservedBalanceTask)",
            "--ask",
            "plan=needed($obs)",
            "--out",
            "needed_out",
        ],
    );
    assert_eq!(r_out.code, 2, "stderr={}", r_out.stderr);

    let s_no_out = parse(r_no_out.stdout.as_bytes()).unwrap();
    let s_out = parse(r_out.stdout.as_bytes()).unwrap();
    for (label, sum) in [("no_out", &s_no_out), ("with_out", &s_out)] {
        let plan_ans = &arr(get(sum, "answers"))[1];
        assert_eq!(s(get(plan_ans, "question")), "needed");
        let reqs = arr(get(get(get(plan_ans, "outputs"), "plan"), "requirements"));
        assert!(!reqs.is_empty(), "{label}: expected non-empty requirements");
        let deps = arr(get(&reqs[0], "dependents"));
        assert_eq!(deps.len(), 1, "{label}: expected 1 dependent node ref");
        assert_eq!(s(get(&deps[0], "node")), "n0", "{label}: node id mismatch");
    }
}
