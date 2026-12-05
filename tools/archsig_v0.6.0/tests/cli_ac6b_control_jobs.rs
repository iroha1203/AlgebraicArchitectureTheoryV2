//! AC6(b): `--timeout`（終了コード `124` / `details.reason == "timeout"` / 部分保存）・
//! `--jobs` 決定論的並列実行（`--jobs 1` vs `--jobs 4` バイト一致）・
//! Observed 大規模（301 subject）実行の E2E 検証。

use crate::common;
use archsig::cli::{CliCommand, FibersArgs, parse_cli, with_jobs};
use archsig::run::{Command, FileIo, Signals, execute_command, parse_args};
use archsig_common::canonical::sha256_digest;
use archsig_common::control::{Checkpoint, Control};
use archsig_common::json::{JNode, JValue, parse};
use archsig_input::definition::check_definitions;
use archsig_input::result::{Signal, Status};
use common::cli::{arr, get, run_binary, s, workdir};
use std::cell::Cell;
use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::time::Duration;

fn fixture(sub: &str, name: &str) -> PathBuf {
    let base = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures");
    if sub.is_empty() {
        base.join(name)
    } else {
        base.join(sub).join(name)
    }
}

fn os_args(items: &[&str]) -> Vec<OsString> {
    items.iter().map(OsString::from).collect()
}

#[derive(Default)]
struct NoopSignals;

impl Signals for NoopSignals {
    fn freeze(&mut self) -> Option<Signal> {
        None
    }
}

fn jget_opt<'a>(node: &'a JNode, key: &str) -> Option<&'a JNode> {
    match &node.value {
        JValue::Obj(entries) => entries.iter().find(|(k, _)| k == key).map(|(_, v)| v),
        _ => None,
    }
}

#[test]
fn ac6b_rejects_invalid_and_duplicate_timeout_and_jobs_flags() {
    let dir = workdir("ac6b-invalid-flags");
    let def = fixture("shigure-ledger", "ledger.atoms.json");
    let law = fixture("shigure-ledger", "ledger.law");
    let map = fixture("shigure-ledger", "ledger.archmap.json");
    let base = [
        "check",
        "--atom-definition",
        def.to_str().unwrap(),
        "--law",
        law.to_str().unwrap(),
        "--archmap",
        map.to_str().unwrap(),
    ];

    let timeout_cases: &[&[&str]] = &[
        &["--timeout", "0s"],
        &["--timeout", "10"],
        &["--timeout", "abc"],
        &["--timeout", "6000000000000h"],
        &["--timeout", "20000000000000000s"],
        &["--timeout", "1s", "--timeout", "2s"],
        &["--timeout"],
    ];
    for extra in timeout_cases {
        let mut args = base.to_vec();
        args.extend_from_slice(extra);
        let r = run_binary(&dir, &args);
        assert_eq!(r.code, 64, "timeout case {:?}: stderr={}", extra, r.stderr);
        let receipt = parse(r.stderr.as_bytes()).unwrap();
        assert_eq!(s(get(&receipt, "status")), "invalid");
        let issue = &arr(get(&receipt, "issues"))[0];
        assert_eq!(s(get(issue, "code")), "usage");
        assert_eq!(s(get(get(issue, "details"), "argument")), "--timeout");
    }

    let jobs_cases: &[&[&str]] = &[
        &["--jobs", "0"],
        &["--jobs", "abc"],
        &["--jobs", "1", "--jobs", "2"],
        &["--jobs"],
    ];
    for extra in jobs_cases {
        let mut args = base.to_vec();
        args.extend_from_slice(extra);
        let r = run_binary(&dir, &args);
        assert_eq!(r.code, 64, "jobs case {:?}: stderr={}", extra, r.stderr);
        let receipt = parse(r.stderr.as_bytes()).unwrap();
        assert_eq!(s(get(&receipt, "status")), "invalid");
        let issue = &arr(get(&receipt, "issues"))[0];
        assert_eq!(s(get(issue, "code")), "usage");
        assert_eq!(s(get(get(issue, "details"), "argument")), "--jobs");
    }
}

#[test]
fn ac6b_timeout_interrupts_deterministically_with_exit_124_and_partial_preservation() {
    let def = fixture("shigure-ledger", "ledger.atoms.json");
    let law = fixture("shigure-ledger", "ledger.law");
    let map = fixture("shigure-ledger", "ledger.archmap.json");

    // 1. Control::with_timeout 期限切れは SHIGURE / Observed 双方で exit 124・details.reason == "timeout"
    let shig_cmd = parse_args(&os_args(&[
        "run",
        "--atom-definition",
        def.to_str().unwrap(),
        "--law",
        law.to_str().unwrap(),
        "--archmap",
        map.to_str().unwrap(),
        "--ask",
        "p1m=shigure_solve(LedgerMigration.P1AtomicMarked)",
    ]))
    .unwrap();
    let expired = Control::unlimited().with_timeout(Duration::from_nanos(1));
    std::thread::sleep(Duration::from_millis(2));
    let mut io = FileIo;
    let mut signals = NoopSignals;
    let outcome = with_jobs(1, || {
        execute_command(&shig_cmd, &mut io, &mut signals, &expired)
    })
    .unwrap();
    assert_eq!(outcome.status, Status::Interrupted);
    assert_eq!(outcome.exit_code, 124);
    let receipt = parse(outcome.receipt().as_bytes()).unwrap();
    assert_eq!(s(get(&receipt, "status")), "interrupted");
    assert_eq!(
        s(get(
            get(&arr(get(&receipt, "issues"))[0], "details"),
            "reason"
        )),
        "timeout"
    );

    let obs_def = fixture("", "reservations.atoms.json");
    let obs_law = fixture("", "reservations.law");
    let obs_map = fixture("", "reservations.archmap.json");
    let obs_cmd = parse_args(&os_args(&[
        "check",
        "--atom-definition",
        obs_def.to_str().unwrap(),
        "--law",
        obs_law.to_str().unwrap(),
        "--archmap",
        obs_map.to_str().unwrap(),
    ]))
    .unwrap();
    let obs_out = with_jobs(1, || {
        execute_command(&obs_cmd, &mut io, &mut signals, &expired)
    })
    .unwrap();
    assert_eq!(obs_out.status, Status::Interrupted);
    assert_eq!(obs_out.exit_code, 124);

    // 2. 1問目完了後・2問目着手前の timeout で 1問目の established を部分保持し 2問目を cancelled にする
    let multi_cmd = parse_args(&os_args(&[
        "run",
        "--atom-definition",
        def.to_str().unwrap(),
        "--law",
        law.to_str().unwrap(),
        "--archmap",
        map.to_str().unwrap(),
        "--ask",
        "p1u=shigure_preservation(LedgerMigration.P1AtomicUncond)",
        "--ask",
        "p1m=shigure_solve(LedgerMigration.P1AtomicMarked)",
    ]))
    .unwrap();
    let counted_hits = Rc::new(Cell::new(0usize));
    let counter_probe = counted_hits.clone();
    let measure_control = Control::new(move |point| {
        if point == Checkpoint::Work {
            counter_probe.set(counter_probe.get() + 1);
        }
        None
    });
    let full_out = with_jobs(1, || {
        execute_command(&multi_cmd, &mut io, &mut signals, &measure_control)
    })
    .unwrap();
    assert_eq!(full_out.status, Status::Complete);
    let total_work = counted_hits.get();
    assert!(total_work >= 2);

    let work_hits = Rc::new(Cell::new(0usize));
    let work_counter = work_hits.clone();
    let timeout_on_second = Control::new(move |point| {
        if point == Checkpoint::Work {
            work_counter.set(work_counter.get() + 1);
            if work_counter.get() >= total_work {
                return Some(Signal::Timeout);
            }
        }
        None
    });
    let partial_out = with_jobs(1, || {
        execute_command(&multi_cmd, &mut io, &mut signals, &timeout_on_second)
    })
    .unwrap();
    assert_eq!(partial_out.status, Status::Interrupted);
    assert_eq!(partial_out.exit_code, 124);
    let summary_json = parse(partial_out.summary.as_ref().unwrap().canonical().as_bytes()).unwrap();
    assert_eq!(s(get(&summary_json, "status")), "interrupted");
    let answers = arr(get(&summary_json, "answers"));
    assert_eq!(answers.len(), 2);
    assert_eq!(s(get(&answers[0], "status")), "established");
    assert_eq!(s(get(&answers[1], "status")), "undetermined");
    let r1 = &arr(get(&answers[1], "reasons"))[0];
    assert_eq!(s(get(r1, "code")), "cancelled");
    assert_eq!(s(get(get(r1, "details"), "reason")), "timeout");

    // 3. CLI パーサと実バイナリの `--timeout` 正常受理（`run` と `evidence --all`）
    let parsed = parse_cli(&os_args(&[
        "check",
        "--atom-definition",
        def.to_str().unwrap(),
        "--law",
        law.to_str().unwrap(),
        "--timeout",
        "10s",
        "--jobs",
        "2",
    ]))
    .unwrap();
    assert!(matches!(parsed.command, CliCommand::Check(_)));
    assert_eq!(parsed.options.timeout, Some(Duration::from_secs(10)));
    assert_eq!(parsed.options.jobs, 2);

    // 4. `execute_fibers` も deadline 期限切れで `Interrupted` / exit 124 を返す
    let fdir = workdir("ac6b-fibers-timeout");
    let table_path = fdir.join("table.json");
    std::fs::write(
        &table_path,
        r#"{"scope":"t","sources":["a"],"laws":["l"],"q":{"a":"1"},"v":{"a":{"l":"1"}}}"#,
    )
    .unwrap();
    let fib_err =
        archsig::observe::execute_fibers(&FibersArgs { table: table_path }, 64 * 1024, &expired)
            .err()
            .expect("expired Control must cancel law-fibers");
    assert_eq!(fib_err.status, Status::Interrupted);
    assert_eq!(fib_err.exit_code, 124);
    let fib_receipt = parse(fib_err.receipt().as_bytes()).unwrap();
    assert_eq!(
        s(get(
            get(&arr(get(&fib_receipt, "issues"))[0], "details"),
            "reason"
        )),
        "timeout"
    );
}

#[test]
fn ac6b_jobs_1_vs_jobs_4_byte_for_byte_parity_shigure_and_unified() {
    let dir = workdir("ac6b-jobs-shigure");
    let def = fixture("shigure-ledger", "ledger.atoms.json");
    let law = fixture("shigure-ledger", "ledger.law");
    let map = fixture("shigure-ledger", "ledger.archmap.json");

    // 1. 独立複数問い SHIGURE での --jobs 1 vs --jobs 4 バイト単位完全一致（concise / full + --out）
    for (mode, extra) in [("concise", &[][..]), ("full", &["--detail", "full"][..])] {
        let mut base = vec![
            "run",
            "--atom-definition",
            def.to_str().unwrap(),
            "--law",
            law.to_str().unwrap(),
            "--archmap",
            map.to_str().unwrap(),
            "--ask",
            "p1u=shigure_preservation(LedgerMigration.P1AtomicUncond)",
            "--ask",
            "p1m=shigure_solve(LedgerMigration.P1AtomicMarked)",
            "--ask",
            "uncond=shigure_preservation(LedgerMigration.P3SnapshotUncond)",
            "--ask",
            "dmu=shigure_solve(LedgerMigration.P3SnapshotDMu)",
            "--ask",
            "ddelta=shigure_solve(LedgerMigration.P3SnapshotDDelta)",
            "--ask",
            "dmudelta=shigure_solve(LedgerMigration.P3SnapshotDMuDelta)",
        ];
        base.extend_from_slice(extra);

        let mut args_j1 = base.clone();
        let out_j1 = format!("out_{mode}_j1");
        args_j1.extend_from_slice(&["--jobs", "1", "--timeout", "30s", "--out", &out_j1]);

        let mut args_j4 = base.clone();
        let out_j4 = format!("out_{mode}_j4");
        args_j4.extend_from_slice(&["--jobs", "4", "--timeout", "30s", "--out", &out_j4]);

        let r1 = run_binary(&dir, &args_j1);
        let r4 = run_binary(&dir, &args_j4);
        assert_eq!(r1.code, 1, "stderr={}", r1.stderr);
        assert_eq!(r1.code, r4.code);
        assert!(r1.stderr.is_empty() && r4.stderr.is_empty());

        let sum1 = parse(r1.stdout.as_bytes()).unwrap();
        let sum4 = parse(r4.stdout.as_bytes()).unwrap();
        assert_eq!(s(get(&sum1, "format")), "archsig.summary/1");
        assert_eq!(get(&sum1, "answers"), get(&sum4, "answers"));

        let res1 = std::fs::read_to_string(dir.join(&out_j1).join("result.json")).unwrap();
        let res4 = std::fs::read_to_string(dir.join(&out_j4).join("result.json")).unwrap();
        assert_eq!(res1, res4, "result.json differed between --jobs 1 and 4");
    }

    // --jobs 4 --progress でもワーカースレッドが進捗ログを継承する
    let rp = run_binary(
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
            "p1u=shigure_preservation(LedgerMigration.P1AtomicUncond)",
            "--ask",
            "p1m=shigure_solve(LedgerMigration.P1AtomicMarked)",
            "--jobs",
            "4",
            "--progress",
        ],
    );
    assert_eq!(rp.code, 0, "stderr={}", rp.stderr);
    assert!(
        rp.stderr
            .contains("[archsig] run: executing question `p1u`")
            && rp
                .stderr
                .contains("[archsig] run: executing question `p1m`"),
        "expected parallel worker progress lines in stderr, got:\n{}",
        rp.stderr
    );

    // 2. 混在 + SHIGURE 依存 DAG + needed($shig) の unified run でも --jobs 1 vs --jobs 4 バイト一致
    let u_def = r#"{
      "format": "archsig.atom-definition/1",
      "semantics": "archsig/0.6.0",
      "vocabularies": [{
        "semantics": "archsig/0.6.0",
        "namespace": "Acct",
        "version": "1",
        "dependencies": [],
        "declarations": [{
          "kind": "entity", "name": "Acct.Account", "meaning": "口座",
          "parameters": [],
          "fields": [
            {"name": "checking", "type": "Q", "meaning": "当座"},
            {"name": "savings", "type": "Q", "meaning": "貯蓄"}
          ],
          "alignments": []
        }]
      }]
    }"#;
    let checked = check_definitions(&[("def0", u_def.as_bytes())]).unwrap();
    let vdig = &checked.vocabularies().values().next().unwrap().digest;
    let digest = format!("sha256:{}", vdig.strip_prefix("sha256:").unwrap_or(vdig));
    let u_law = format!(
        r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading AcctR {{
  use vocabulary Acct version "1" digest "{digest}";
  view zero_offset(a: Account): Q = a.checking - a.checking;
  change bump(a: Account, eps: Q) = a with {{ checking = a.checking + eps, savings = a.savings }};
  change swap_move(a: Account, d: Q) = a with {{ checking = a.checking - d, savings = a.savings + d }};
}}"#
    );
    let u_map = format!(
        r#"{{
  "format": "archsig.archmap/2",
  "semantics": "archsig/0.6.0",
  "vocabularies": [{{"namespace": "Acct", "version": "1", "digest": "{digest}"}}],
  "sources": [{{"id": "src1", "uri": "file://a.rs", "revision": "r1", "digest": "sha256:0000000000000000000000000000000000000000000000000000000000000001"}}],
  "origins": [{{"id": "o1", "mode": "observed", "kind": "runtime_observation", "method": "rt", "locations": [{{"source": "src1", "path": "a.rs", "span": [0, 5]}}], "note": "rt"}}],
  "snapshots": [{{"id": "s1", "origin": "o1", "subjects": [{{"id": "acc1", "type": "Acct.Account", "origin": "o1"}}], "atoms": [
    {{"id": "a1", "subject": "acc1", "field": "Acct.Account.checking", "value": ["60", "1"], "origin": "o1"}},
    {{"id": "a2", "subject": "acc1", "field": "Acct.Account.savings", "value": ["40", "1"], "origin": "o1"}}
  ]}}]
}}"#
    );
    let udir = dir.join("unified");
    std::fs::create_dir_all(&udir).unwrap();
    std::fs::write(udir.join("d.json"), u_def).unwrap();
    std::fs::write(udir.join("l.law"), u_law).unwrap();
    std::fs::write(udir.join("m.json"), u_map).unwrap();

    let u_args_base = [
        "run",
        "--atom-definition",
        "d.json",
        "--law",
        "l.law",
        "--archmap",
        "m.json",
        "--ask",
        "o_zero=evaluate(AcctR.zero_offset,a=@s1/acc1)",
        "--ask",
        "s_swap=shigure_preservation(AcctR.swap_move)",
        "--ask",
        "s_obs=shigure_preservation(AcctR.bump,eps=$o_zero)",
        "--ask",
        "s_sol=shigure_solve(AcctR.bump)",
        "--ask",
        "s_dep=shigure_preservation(AcctR.bump,eps=$s_sol.eps)",
        "--ask",
        "n_dep=needed($s_dep)",
    ];
    let mut u1 = u_args_base.to_vec();
    u1.extend_from_slice(&["--jobs", "1"]);
    let mut u4 = u_args_base.to_vec();
    u4.extend_from_slice(&["--jobs", "4"]);
    let ur1 = run_binary(&udir, &u1);
    let ur4 = run_binary(&udir, &u4);
    assert_eq!(ur1.code, 0, "stderr={}", ur1.stderr);
    assert_eq!(ur1.code, ur4.code);
    assert_eq!(ur1.stdout, ur4.stdout);
}

#[test]
fn ac6b_jobs_1_vs_jobs_4_byte_for_byte_parity_evidence_all() {
    let dir = workdir("ac6b-jobs-evidence");
    let repo = dir.join("repo");
    std::fs::create_dir_all(repo.join("src")).unwrap();

    let mut sources = Vec::new();
    let mut origins = Vec::new();
    let mut subjects = Vec::new();
    let mut atoms = Vec::new();
    for i in 0..12usize {
        let rel = format!("src/mod_{i:02}.rs");
        let content = format!("pub fn item_{i}() -> i64 {{ {i} }}\n");
        let digest = sha256_digest(content.as_bytes());
        std::fs::write(repo.join(&rel), content.as_bytes()).unwrap();
        sources.push(format!(
            r#"{{"id":"s{i}","uri":"file://{rel}","revision":"r1","digest":"{digest}"}}"#
        ));
        origins.push(format!(
            r#"{{"id":"o{i}","mode":"observed","kind":"static_analysis","method":"ast","locations":[{{"source":"s{i}","path":"{rel}","span":[0,10]}}],"note":"m{i}"}}"#
        ));
        subjects.push(format!(
            r#"{{"id":"sub_{i}","type":"Mod.Node","origin":"o{i}"}}"#
        ));
        atoms.push(format!(
            r#"{{"id":"at_{i}","subject":"sub_{i}","field":"Mod.Node.val","value":"{i}","origin":"o{i}"}}"#
        ));
    }
    let map = format!(
        r#"{{"format":"archsig.archmap/2","semantics":"archsig/0.6.0","vocabularies":[],"sources":[{}],"origins":[{}],"snapshots":[{{"id":"s1","origin":"o0","subjects":[{}],"atoms":[{}]}}]}}"#,
        sources.join(","),
        origins.join(","),
        subjects.join(","),
        atoms.join(",")
    );
    let map_path = dir.join("ev.archmap.json");
    std::fs::write(&map_path, map).unwrap();

    let r1 = run_binary(
        &dir,
        &[
            "evidence",
            "--archmap",
            map_path.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
            "--all",
            "--jobs",
            "1",
            "--timeout",
            "10s",
        ],
    );
    let r4 = run_binary(
        &dir,
        &[
            "evidence",
            "--archmap",
            map_path.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
            "--all",
            "--jobs",
            "4",
            "--timeout",
            "10s",
        ],
    );
    assert_eq!(r1.code, 0, "stdout={} stderr={}", r1.stdout, r1.stderr);
    assert_eq!(r1.code, r4.code);
    assert_eq!(r1.stdout, r4.stdout);

    std::fs::write(
        repo.join("src/mod_05.rs"),
        b"pub fn item_5() -> i64 { 999 }\n",
    )
    .unwrap();
    let s1 = run_binary(
        &dir,
        &[
            "evidence",
            "--archmap",
            map_path.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
            "--all",
            "--jobs",
            "1",
        ],
    );
    let s4 = run_binary(
        &dir,
        &[
            "evidence",
            "--archmap",
            map_path.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
            "--all",
            "--jobs",
            "4",
        ],
    );
    assert_eq!(s1.code, 1);
    assert_eq!(s1.code, s4.code);
    assert_eq!(s1.stdout, s4.stdout);
}

#[test]
fn ac6b_observed_301_subjects_check_and_run_completes() {
    let dir = workdir("ac6b-observed-301");
    let mut fields_decl = Vec::new();
    let mut rule_terms = Vec::new();
    for f in 0..10usize {
        fields_decl.push(format!(r#"{{"name":"f{f}","type":"Z","meaning":"m{f}"}}"#));
        rule_terms.push(format!("s.f{f}"));
    }
    let def = format!(
        r#"{{"format":"archsig.atom-definition/1","semantics":"archsig/0.6.0","vocabularies":[{{"semantics":"archsig/0.6.0","namespace":"Bench","version":"1","dependencies":[],"declarations":[{{"kind":"entity","name":"Bench.Tag","meaning":"tag","parameters":[],"fields":[],"alignments":[]}},{{"kind":"entity","name":"Bench.Service","meaning":"svc","parameters":[{{"name":"tag","type":["Ref","Bench.Tag"],"meaning":"tag"}}],"fields":[{}],"alignments":[]}}]}}]}}"#,
        fields_decl.join(",")
    );
    let checked = check_definitions(&[("def0", def.as_bytes())]).unwrap();
    let vdig = &checked.vocabularies().values().next().unwrap().digest;
    let digest = format!("sha256:{}", vdig.strip_prefix("sha256:").unwrap_or(vdig));
    let law = format!(
        r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading B {{
  use vocabulary Bench version "1" digest "{digest}";
  law required Rule(s: Service): {} = 100;
}}"#,
        rule_terms.join(" + ")
    );

    let mut subjects = Vec::with_capacity(302);
    let mut atoms = Vec::with_capacity(301 * 11);
    subjects.push(r#"{"id":"tag_0","type":"Bench.Tag","origin":"o1"}"#.to_owned());
    for i in 0..301usize {
        subjects.push(format!(
            r#"{{"id":"sub_{i}","type":"Bench.Service","origin":"o1"}}"#
        ));
        atoms.push(format!(
            r#"{{"id":"a_{i}_tag","subject":"sub_{i}","field":"Bench.Service.tag","value":["s","tag_0"],"origin":"o1"}}"#
        ));
        for f in 0..10usize {
            atoms.push(format!(
                r#"{{"id":"a_{i}_{f}","subject":"sub_{i}","field":"Bench.Service.f{f}","value":"10","origin":"o1"}}"#
            ));
        }
    }
    let map = format!(
        r#"{{"format":"archsig.archmap/2","semantics":"archsig/0.6.0","vocabularies":[{{"namespace":"Bench","version":"1","digest":"{digest}"}}],"sources":[{{"id":"src1","uri":"file://b.rs","revision":"r1","digest":"sha256:0000000000000000000000000000000000000000000000000000000000000001"}}],"origins":[{{"id":"o1","mode":"observed","kind":"runtime_observation","method":"rt","locations":[{{"source":"src1","path":"b.rs","span":[0,1]}}],"note":"rt"}}],"snapshots":[{{"id":"s","origin":"o1","subjects":[{}],"atoms":[{}]}}]}}"#,
        subjects.join(","),
        atoms.join(",")
    );
    std::fs::write(dir.join("def.json"), def).unwrap();
    std::fs::write(dir.join("law.law"), law).unwrap();
    std::fs::write(dir.join("map.json"), map).unwrap();

    let rc = run_binary(
        &dir,
        &[
            "check",
            "--atom-definition",
            "def.json",
            "--law",
            "law.law",
            "--archmap",
            "map.json",
        ],
    );
    assert_eq!(rc.code, 0, "stderr={}", rc.stderr);
    assert_eq!(
        s(get(&parse(rc.stdout.as_bytes()).unwrap(), "status")),
        "complete"
    );

    let rr = run_binary(
        &dir,
        &[
            "run",
            "--atom-definition",
            "def.json",
            "--law",
            "law.law",
            "--archmap",
            "map.json",
            "--ask",
            "q=check(B.Rule,s=@s/sub_0)",
        ],
    );
    assert_eq!(rr.code, 0, "stdout={} stderr={}", rr.stdout, rr.stderr);
    let rjson = parse(rr.stdout.as_bytes()).unwrap();
    assert_eq!(s(get(&rjson, "status")), "complete");
    assert!(jget_opt(&rjson, "issues").is_none());

    // 実バイナリ CLI の `--timeout 1ms` 超過で exit 124・status "interrupted"・reason "timeout" を返す E2E
    let rt = run_binary(
        &dir,
        &[
            "run",
            "--atom-definition",
            "def.json",
            "--law",
            "law.law",
            "--archmap",
            "map.json",
            "--ask",
            "q=check(B.Rule)",
            "--timeout",
            "1ms",
        ],
    );
    assert_eq!(rt.code, 124, "stdout={} stderr={}", rt.stdout, rt.stderr);
    let rerr = parse(rt.stderr.as_bytes()).unwrap();
    assert_eq!(s(get(&rerr, "status")), "interrupted");
    let issue = &arr(get(&rerr, "issues"))[0];
    assert_eq!(s(get(issue, "code")), "cancelled");
    assert_eq!(s(get(get(issue, "details"), "reason")), "timeout");
}

#[test]
fn ac6b_jobs_parallel_shigure_inherits_max_file_bytes() {
    let dir = workdir("ac6b-jobs-max-file-bytes");
    let repo = dir.join("repo");
    std::fs::create_dir_all(repo.join("src")).unwrap();
    // ソースファイルは 16 KiB（入力 JSON/Law は 4 KiB 未満だが `--max-file-bytes 4096` を超える）
    let mut big = String::from("let edge = conflict_edge();\n");
    big.push_str(&"// pad\n".repeat(2400));
    assert!(big.len() > 4096);
    std::fs::write(repo.join("src/big.rs"), big.as_bytes()).unwrap();

    let defs_json = r#"{"format":"archsig.atom-definition/1","semantics":"archsig/0.6.0","vocabularies":[{"semantics":"archsig/0.6.0","namespace":"Repo","version":"1","dependencies":[],"declarations":[{"kind":"entity","name":"Repo.M","meaning":"m","parameters":[],"fields":[{"name":"a","type":"Z","meaning":"a"}],"alignments":[]}]}]}"#;
    let checked = check_definitions(&[("defs.json", defs_json.as_bytes())]).unwrap();
    let vdig = &checked.vocabularies().values().next().unwrap().digest;
    let voc_digest = format!("sha256:{}", vdig.strip_prefix("sha256:").unwrap_or(vdig));
    let src_digest = sha256_digest(big.as_bytes());
    let law_src = format!(
        r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading Tri {{
  use vocabulary Repo version "1" digest "{voc_digest}";
  shigure multisource ThreeWay {{
    domain Z;
    origin static_analysis "obs_static";
    coord a in [0, 1]; coord b in [0, 1]; coord c in [0, 1];
    source s_ab {{ origin static_analysis "obs_static"; constraint e1 support [a, b] : eq(a, b); }}
    source s_bc {{ origin runtime_observation "obs_static"; constraint e2 support [b, c] : eq(b, c); }}
    source s_ac {{ origin llm_candidate "llm_cand"; constraint e3 support [a, c] : allowed_tuples([a, c], [[0, 1], [1, 0]]); }}
    max_steps = 128;
  }}
}}"#
    );
    let map_src = format!(
        r#"{{"format":"archsig.archmap/2","semantics":"archsig/0.6.0","vocabularies":[{{"namespace":"Repo","version":"1","digest":"{voc_digest}"}}],"sources":[{{"id":"src_e","uri":"file://src/big.rs","revision":"r1","digest":"{src_digest}"}}],"origins":[{{"id":"obs_static","mode":"observed","method":"static","kind":"static_analysis","locations":[{{"source":"src_e","path":"src/big.rs","span":[0,10]}}]}},{{"id":"llm_cand","mode":"proposed","method":"llm","kind":"llm_candidate","locations":[{{"source":"src_e","path":"src/big.rs","span":[0,10]}}],"note":"g"}}],"snapshots":[]}}"#
    );
    std::fs::write(dir.join("defs.json"), defs_json).unwrap();
    std::fs::write(dir.join("law.law"), law_src).unwrap();
    std::fs::write(dir.join("map.json"), map_src).unwrap();

    let base = [
        "run",
        "--atom-definition",
        "defs.json",
        "--law",
        "law.law",
        "--archmap",
        "map.json",
        "--root",
        repo.to_str().unwrap(),
        "--max-file-bytes",
        "4096",
        "--ask",
        "ms1=shigure_multisource(Tri.ThreeWay)",
        "--ask",
        "ms2=shigure_multisource(Tri.ThreeWay)",
    ];
    let mut a1 = base.to_vec();
    a1.extend_from_slice(&["--jobs", "1"]);
    let mut a4 = base.to_vec();
    a4.extend_from_slice(&["--jobs", "4"]);
    let r1 = run_binary(&dir, &a1);
    let r4 = run_binary(&dir, &a4);
    assert_eq!(r1.code, 1, "stderr={}", r1.stderr);
    assert_eq!(r1.code, r4.code);
    assert_eq!(
        r1.stdout, r4.stdout,
        "worker threads must inherit --max-file-bytes"
    );
    assert!(!r4.stdout.contains("line_start"));
}

#[test]
fn ac6b_reobserve_shigure_interruption_preserves_previous_stage() {
    let dir = workdir("ac6b-reobserve-interrupt");
    let def = fixture("shigure-ledger", "ledger.atoms.json");
    let law = fixture("shigure-ledger", "ledger.law");
    let map = fixture("shigure-ledger", "ledger.archmap.json");
    let build_cmd = |out_dir: &Path| {
        let CliCommand::Reobserve(reobs_args) = parse_cli(&os_args(&[
            "reobserve",
            "--before-atom-definition",
            def.to_str().unwrap(),
            "--before-law",
            law.to_str().unwrap(),
            "--before-archmap",
            map.to_str().unwrap(),
            "--before-ask",
            "p1m=shigure_solve(LedgerMigration.P1AtomicMarked)",
            "--atom-definition",
            def.to_str().unwrap(),
            "--law",
            law.to_str().unwrap(),
            "--archmap",
            map.to_str().unwrap(),
            "--ask",
            "p1m=shigure_solve(LedgerMigration.P1AtomicMarked)",
            "--out",
            out_dir.to_str().unwrap(),
        ]))
        .unwrap()
        .command
        else {
            panic!("expected Reobserve");
        };
        Command::Reobserve(reobs_args)
    };
    let mut io = FileIo;
    let mut signals = NoopSignals;

    // 1. current 入力段階中断 (`curr = None` 経路)
    let out_input = dir.join("out_input");
    let cmd_input = build_cmd(&out_input);
    let input_hits = Rc::new(Cell::new(0usize));
    let input_counter = input_hits.clone();
    let stop_in_input = Control::new(move |point| {
        if point == Checkpoint::AfterArchMap {
            input_counter.set(input_counter.get() + 1);
            if input_counter.get() >= 2 {
                return Some(Signal::Timeout);
            }
        }
        None
    });
    let res_input = with_jobs(1, || {
        execute_command(&cmd_input, &mut io, &mut signals, &stop_in_input)
    })
    .unwrap();
    assert_eq!(input_hits.get(), 2);
    assert_eq!(res_input.status, Status::Interrupted);
    assert_eq!(res_input.exit_code, 124);
    for doc_bytes in [
        res_input.summary.as_ref().unwrap().canonical().into_bytes(),
        std::fs::read(out_input.join("result.json")).unwrap(),
    ] {
        let doc = parse(&doc_bytes).unwrap();
        assert_eq!(s(get(&doc, "status")), "interrupted");
        assert!(jget_opt(&doc, "current").is_none());
        let prev_ans = &arr(get(get(&doc, "previous"), "answers"))[0];
        assert_eq!(s(get(prev_ans, "status")), "established");
        let issues = arr(get(&doc, "issues"));
        assert_eq!(issues.len(), 1);
        assert_eq!(s(get(&issues[0], "code")), "cancelled");
        assert_eq!(s(get(get(&issues[0], "details"), "reason")), "timeout");
    }

    // 2. current 評価段階中断 (`curr = Some(interrupted)` 経路)
    let out_eval = dir.join("out_eval");
    let cmd_eval = build_cmd(&out_eval);
    let eval_hits = Rc::new(Cell::new(0usize));
    let eval_counter = eval_hits.clone();
    let stop_in_eval = Control::new(move |point| {
        if point == Checkpoint::AfterArchMap {
            eval_counter.set(eval_counter.get() + 1);
            return None;
        }
        (eval_counter.get() >= 2 && point == Checkpoint::Work).then_some(Signal::Timeout)
    });
    let res_eval = with_jobs(1, || {
        execute_command(&cmd_eval, &mut io, &mut signals, &stop_in_eval)
    })
    .unwrap();
    assert!(eval_hits.get() >= 2);
    assert_eq!(res_eval.status, Status::Interrupted);
    assert_eq!(res_eval.exit_code, 124);
    for doc_bytes in [
        res_eval.summary.as_ref().unwrap().canonical().into_bytes(),
        std::fs::read(out_eval.join("result.json")).unwrap(),
    ] {
        let doc = parse(&doc_bytes).unwrap();
        assert_eq!(s(get(&doc, "status")), "interrupted");
        let prev_ans = &arr(get(get(&doc, "previous"), "answers"))[0];
        assert_eq!(s(get(prev_ans, "status")), "established");
        let curr = get(&doc, "current");
        assert_eq!(s(get(curr, "status")), "interrupted");
        let curr_ans = &arr(get(curr, "answers"))[0];
        assert_eq!(s(get(curr_ans, "status")), "undetermined");
        assert!(arr(get(get(&doc, "shigure"), "transitions")).is_empty());
        let issues = arr(get(&doc, "issues"));
        assert_eq!(issues.len(), 1);
        assert_eq!(s(get(&issues[0], "code")), "cancelled");
        assert_eq!(s(get(get(&issues[0], "details"), "reason")), "timeout");
    }
}

#[test]
fn ac6b_mixed_zero_completed_interruption_omits_stdout_summary_and_dedups_cancelled_issue() {
    let dir = workdir("ac6b-mixed-zero-completed-cancel");
    let def_path = dir.join("def.json");
    let law_path = dir.join("law.law");
    let map_path = dir.join("map.json");
    let out_dir = dir.join("out");
    let def = r#"{"format":"archsig.atom-definition/1","semantics":"archsig/0.6.0","vocabularies":[{"semantics":"archsig/0.6.0","namespace":"Bench","version":"1","dependencies":[],"declarations":[{"kind":"entity","name":"Bench.S","meaning":"s","parameters":[],"fields":[{"name":"x","type":"Z","meaning":"x"}],"alignments":[]}]}]}"#;
    let checked = check_definitions(&[("def0", def.as_bytes())]).unwrap();
    let vdig = &checked.vocabularies().values().next().unwrap().digest;
    let digest = format!("sha256:{}", vdig.strip_prefix("sha256:").unwrap_or(vdig));
    let law = format!(
        "law \"archsig.law/2\" semantics \"archsig/0.6.0\";\nreading B {{\n  use vocabulary Bench version \"1\" digest \"{digest}\";\n  law required Rule(s: S): s.x = 1;\n  change Bump(s: S) = s with {{ x = s.x }};\n}}\n"
    );
    let map = format!(
        r#"{{"format":"archsig.archmap/2","semantics":"archsig/0.6.0","vocabularies":[{{"namespace":"Bench","version":"1","digest":"{digest}"}}],"sources":[{{"id":"src1","uri":"file://b.rs","revision":"r1","digest":"sha256:0000000000000000000000000000000000000000000000000000000000000001"}}],"origins":[{{"id":"o1","mode":"observed","kind":"runtime_observation","method":"rt","locations":[{{"source":"src1","path":"b.rs","span":[0,1]}}],"note":"rt"}}],"snapshots":[{{"id":"s","origin":"o1","subjects":[{{"id":"s0","type":"Bench.S","origin":"o1"}}],"atoms":[{{"id":"a0","subject":"s0","field":"Bench.S.x","value":"1","origin":"o1"}}]}}]}}"#
    );
    std::fs::write(&def_path, def).unwrap();
    std::fs::write(&law_path, law).unwrap();
    std::fs::write(&map_path, map).unwrap();

    let mut io = FileIo;
    let mut signals = NoopSignals;
    let CliCommand::Run(run_args) = parse_cli(&os_args(&[
        "run",
        "--atom-definition",
        def_path.to_str().unwrap(),
        "--law",
        law_path.to_str().unwrap(),
        "--archmap",
        map_path.to_str().unwrap(),
        "--ask",
        "obs=check(B.Rule)",
        "--ask",
        "shig=shigure_preservation(B.Bump)",
        "--out",
        out_dir.to_str().unwrap(),
    ]))
    .unwrap()
    .command
    else {
        panic!("expected Run command");
    };
    let cmd = Command::Run(run_args);
    let after_archmap_count = Rc::new(Cell::new(0usize));
    let seen = after_archmap_count.clone();
    let stop_after_inputs = Control::new(move |pt| {
        if pt == Checkpoint::AfterArchMap {
            seen.set(seen.get() + 1);
            return None;
        }
        (seen.get() >= 2 && matches!(pt, Checkpoint::FiniteIteration | Checkpoint::Work))
            .then_some(Signal::Timeout)
    });

    let res = execute_command(&cmd, &mut io, &mut signals, &stop_after_inputs).unwrap();
    assert_eq!(res.status, Status::Interrupted);
    assert_eq!(res.exit_code, 124);
    assert!(
        res.summary.is_none(),
        "0件完了時は stdout summary を返さない"
    );
    assert!(
        res.result.is_none(),
        "0件完了時は部分 result.json を返さない"
    );
    assert!(
        !out_dir.exists(),
        "0件完了時は --out ディレクトリを公開しない"
    );
    assert_eq!(res.issues.len(), 1, "issues={:?}", res.issues);
    let receipt = parse(res.receipt().as_bytes()).unwrap();
    let r_issues = arr(get(&receipt, "issues"));
    assert_eq!(r_issues.len(), 1);
    assert_eq!(s(get(&r_issues[0], "code")), "cancelled");
    assert_eq!(s(get(get(&r_issues[0], "details"), "reason")), "timeout");

    // 2. `shig + needed($shig)` が 0 件完了中断時は `needed` も未実行となり stdout 空・`--out` 非公開
    let out_needed = dir.join("out_needed");
    let CliCommand::Run(needed_args) = parse_cli(&os_args(&[
        "run",
        "--atom-definition",
        def_path.to_str().unwrap(),
        "--law",
        law_path.to_str().unwrap(),
        "--archmap",
        map_path.to_str().unwrap(),
        "--ask",
        "shig=shigure_preservation(B.Bump)",
        "--ask",
        "n=needed($shig)",
        "--out",
        out_needed.to_str().unwrap(),
    ]))
    .unwrap()
    .command
    else {
        panic!("expected Run command");
    };
    let stop_before_shig = Control::new(|pt| (pt == Checkpoint::Work).then_some(Signal::Timeout));
    let res_needed = execute_command(
        &Command::Run(needed_args),
        &mut io,
        &mut signals,
        &stop_before_shig,
    )
    .unwrap();
    assert_eq!(res_needed.status, Status::Interrupted);
    assert_eq!(res_needed.exit_code, 124);
    assert!(res_needed.summary.is_none());
    assert!(res_needed.result.is_none());
    assert!(!out_needed.exists());
    assert_eq!(res_needed.issues.len(), 1);

    // 3. `Control` 無中断かつ評価完了後に `signals.freeze()` が `Some(Signal::Int)` を返す経路でも `cancelled` が重複しない
    struct FreezeSignal(Option<Signal>);
    impl archsig::run::Signals for FreezeSignal {
        fn freeze(&mut self) -> Option<Signal> {
            self.0
        }
    }
    let out_freeze = dir.join("out_freeze");
    let CliCommand::Run(freeze_args) = parse_cli(&os_args(&[
        "run",
        "--atom-definition",
        def_path.to_str().unwrap(),
        "--law",
        law_path.to_str().unwrap(),
        "--archmap",
        map_path.to_str().unwrap(),
        "--ask",
        "shig=shigure_preservation(B.Bump)",
        "--ask",
        "n=needed($shig)",
        "--out",
        out_freeze.to_str().unwrap(),
    ]))
    .unwrap()
    .command
    else {
        panic!("expected Run command");
    };
    let mut freeze_sig = FreezeSignal(Some(Signal::Int));
    let res_freeze = execute_command(
        &Command::Run(freeze_args),
        &mut io,
        &mut freeze_sig,
        &Control::unlimited(),
    )
    .unwrap();
    assert_eq!(res_freeze.status, Status::Interrupted);
    assert_eq!(res_freeze.exit_code, 130);
    assert!(
        res_freeze.summary.is_some(),
        "完了済み回答がある場合は summary を返す"
    );
    assert!(out_freeze.join("result.json").exists());
    assert_eq!(res_freeze.issues.len(), 1, "issues={:?}", res_freeze.issues);
}

#[test]
fn scale_universal_check_reobserve_and_impact_stay_linear_and_jobs_deterministic() {
    let dir = workdir("scale-6829-regression");
    let repo = dir.join("repo");
    std::fs::create_dir_all(repo.join("src")).unwrap();

    let defs_json = r#"{
  "format": "archsig.atom-definition/1",
  "semantics": "archsig/0.6.0",
  "vocabularies": [{
    "semantics": "archsig/0.6.0",
    "namespace": "Scale",
    "version": "1",
    "dependencies": [],
    "declarations": [
      {
        "kind": "entity",
        "name": "Scale.Account",
        "meaning": "Account",
        "parameters": [],
        "fields": [
          {"name": "a", "type": "Z", "meaning": "a"},
          {"name": "b", "type": "Z", "meaning": "b"},
          {"name": "c", "type": "Z", "meaning": "c"},
          {"name": "x", "type": "Z", "meaning": "x"},
          {"name": "y", "type": "Z", "meaning": "y"},
          {"name": "cap", "type": "Z", "meaning": "cap"}
        ],
        "alignments": []
      },
      {
        "kind": "entity",
        "name": "Scale.Tag",
        "meaning": "Independent tag",
        "parameters": [],
        "fields": [
          {"name": "ok", "type": "Bool", "meaning": "ok"}
        ],
        "alignments": []
      }
    ]
  }]
}"#;
    let checked = check_definitions(&[("def0", defs_json.as_bytes())]).unwrap();
    let vdig = &checked.vocabularies()["Scale"].digest;
    let digest = format!("sha256:{}", vdig.strip_prefix("sha256:").unwrap_or(vdig));
    let law_src = format!(
        r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading S {{
  use vocabulary Scale version "1" digest "{digest}";
  law required balanced(a: Account): a.a + a.b = a.c;
  law required capOk(a: Account): a.x * a.y = a.cap;
  law required tagOk(t: Tag): t.ok;
}}
"#
    );

    let count = 250usize;
    let files = 50usize;
    let mut sources_json = Vec::with_capacity(files + 1);
    let mut origins_json = Vec::with_capacity(files + 1);
    for f in 0..files {
        let rel = format!("src/f{f:03}.rs");
        let content = format!("// file {f:03} padding\npub const V: i64 = 10;\n");
        std::fs::write(repo.join(&rel), content.as_bytes()).unwrap();
        let d = sha256_digest(content.as_bytes());
        sources_json.push(format!(
            r#"{{"id":"s_{f}","uri":"file://{rel}","revision":"r1","digest":"{d}"}}"#
        ));
        origins_json.push(format!(
            r#"{{"id":"o_{f}","mode":"observed","kind":"static_analysis","method":"static","locations":[{{"source":"s_{f}","path":"{rel}","span":[0,10]}}]}}"#
        ));
    }
    let tag_rel = "src/tag.rs";
    let tag_content = "// tag\npub const OK: bool = true;\n";
    std::fs::write(repo.join(tag_rel), tag_content.as_bytes()).unwrap();
    let tag_d = sha256_digest(tag_content.as_bytes());
    sources_json.push(format!(
        r#"{{"id":"s_tag","uri":"file://{tag_rel}","revision":"r1","digest":"{tag_d}"}}"#
    ));
    origins_json.push(format!(
        r#"{{"id":"o_tag","mode":"observed","kind":"static_analysis","method":"static","locations":[{{"source":"s_tag","path":"{tag_rel}","span":[0,6]}}]}}"#
    ));

    let build_map = |refute_last: bool| -> String {
        let mut subjects = Vec::with_capacity(count + 1);
        let mut atoms = Vec::with_capacity(count * 6 + 1);
        subjects.push(r#"{"id":"tag0","type":"Scale.Tag","origin":"o_tag"}"#.to_owned());
        atoms.push(
            r#"{"id":"at_tag","subject":"tag0","field":"Scale.Tag.ok","value":true,"origin":"o_tag"}"#
                .to_owned(),
        );
        for i in 0..count {
            let f = i / (count / files);
            let c_val = if refute_last && i == count - 1 {
                "999"
            } else {
                "10"
            };
            subjects.push(format!(
                r#"{{"id":"acc_{i:04}","type":"Scale.Account","origin":"o_{f}"}}"#
            ));
            for (fname, val) in [
                ("a", "4"),
                ("b", "6"),
                ("c", c_val),
                ("x", "3"),
                ("y", "5"),
                ("cap", "15"),
            ] {
                atoms.push(format!(
                    r#"{{"id":"at_{i}_{fname}","subject":"acc_{i:04}","field":"Scale.Account.{fname}","value":"{val}","origin":"o_{f}"}}"#
                ));
            }
        }
        format!(
            r#"{{"format":"archsig.archmap/2","semantics":"archsig/0.6.0","vocabularies":[{{"namespace":"Scale","version":"1","digest":"{digest}"}}],"sources":[{}],"origins":[{}],"snapshots":[{{"id":"v1","origin":"o_0","subjects":[{}],"atoms":[{}]}}]}}"#,
            sources_json.join(","),
            origins_json.join(","),
            subjects.join(","),
            atoms.join(",")
        )
    };

    std::fs::write(dir.join("def.json"), defs_json).unwrap();
    std::fs::write(dir.join("law.law"), &law_src).unwrap();
    std::fs::write(dir.join("ok.json"), build_map(false)).unwrap();
    std::fs::write(dir.join("refuted.json"), build_map(true)).unwrap();

    // 1. `run` established + refuted, and `--jobs 1` vs `--jobs 4` byte-for-byte parity
    let run_j1 = run_binary(
        &dir,
        &[
            "run",
            "--atom-definition",
            "def.json",
            "--law",
            "law.law",
            "--archmap",
            "ok.json",
            "--jobs",
            "1",
            "--ask",
            "q_bal=check(S.balanced)",
            "--ask",
            "q_cap=check(S.capOk)",
            "--ask",
            "q_tag=check(S.tagOk)",
        ],
    );
    let run_j4 = run_binary(
        &dir,
        &[
            "run",
            "--atom-definition",
            "def.json",
            "--law",
            "law.law",
            "--archmap",
            "ok.json",
            "--jobs",
            "4",
            "--ask",
            "q_bal=check(S.balanced)",
            "--ask",
            "q_cap=check(S.capOk)",
            "--ask",
            "q_tag=check(S.tagOk)",
        ],
    );
    assert_eq!(run_j1.code, 0, "stderr: {}", run_j1.stderr);
    assert_eq!(run_j4.code, 0, "stderr: {}", run_j4.stderr);
    assert_eq!(
        sha256_digest(run_j1.stdout.as_bytes()),
        sha256_digest(run_j4.stdout.as_bytes())
    );

    let ref_j1 = run_binary(
        &dir,
        &[
            "run",
            "--atom-definition",
            "def.json",
            "--law",
            "law.law",
            "--archmap",
            "refuted.json",
            "--jobs",
            "1",
            "--ask",
            "q_bal=check(S.balanced)",
            "--ask",
            "q_cap=check(S.capOk)",
        ],
    );
    assert_eq!(ref_j1.code, 1, "stderr: {}", ref_j1.stderr);
    let ref_doc = parse(ref_j1.stdout.as_bytes()).unwrap();
    let ref_answers = arr(get(&ref_doc, "answers"));
    assert_eq!(s(get(&ref_answers[0], "status")), "refuted");
    assert_eq!(s(get(&ref_answers[1], "status")), "established");

    // 2. `reobserve` with `--jobs 1` vs `--jobs 4` parity
    let reobs_j1 = run_binary(
        &dir,
        &[
            "reobserve",
            "--before-archmap",
            "ok.json",
            "--before-ask",
            "q_bal=check(S.balanced)",
            "--before-ask",
            "q_cap=check(S.capOk)",
            "--atom-definition",
            "def.json",
            "--law",
            "law.law",
            "--archmap",
            "refuted.json",
            "--ask",
            "q_bal=check(S.balanced)",
            "--ask",
            "q_cap=check(S.capOk)",
            "--jobs",
            "1",
        ],
    );
    let reobs_j4 = run_binary(
        &dir,
        &[
            "reobserve",
            "--before-archmap",
            "ok.json",
            "--before-ask",
            "q_bal=check(S.balanced)",
            "--before-ask",
            "q_cap=check(S.capOk)",
            "--atom-definition",
            "def.json",
            "--law",
            "law.law",
            "--archmap",
            "refuted.json",
            "--ask",
            "q_bal=check(S.balanced)",
            "--ask",
            "q_cap=check(S.capOk)",
            "--jobs",
            "4",
        ],
    );
    assert_eq!(reobs_j1.code, 1, "stderr: {}", reobs_j1.stderr);
    assert_eq!(reobs_j4.code, 1, "stderr: {}", reobs_j4.stderr);
    assert_eq!(
        sha256_digest(reobs_j1.stdout.as_bytes()),
        sha256_digest(reobs_j4.stdout.as_bytes())
    );

    // 3. `impact` on 1-file 1-byte change: linear reasons + zero false negatives + jobs parity
    std::fs::write(
        repo.join("src/f000.rs"),
        "// file 000 padding\npub const V: i64 = 11;\n",
    )
    .unwrap();
    let imp_j1 = run_binary(
        &dir,
        &[
            "impact",
            "--atom-definition",
            "def.json",
            "--law",
            "law.law",
            "--archmap",
            "ok.json",
            "--root",
            "repo",
            "--jobs",
            "1",
            "--ask",
            "q_bal=check(S.balanced)",
            "--ask",
            "q_cap=check(S.capOk)",
            "--ask",
            "q_tag=check(S.tagOk)",
        ],
    );
    let imp_j4 = run_binary(
        &dir,
        &[
            "impact",
            "--atom-definition",
            "def.json",
            "--law",
            "law.law",
            "--archmap",
            "ok.json",
            "--root",
            "repo",
            "--jobs",
            "4",
            "--ask",
            "q_bal=check(S.balanced)",
            "--ask",
            "q_cap=check(S.capOk)",
            "--ask",
            "q_tag=check(S.tagOk)",
        ],
    );
    assert_eq!(imp_j1.code, 0, "stderr: {}", imp_j1.stderr);
    assert_eq!(imp_j4.code, 0, "stderr: {}", imp_j4.stderr);
    assert_eq!(
        sha256_digest(imp_j1.stdout.as_bytes()),
        sha256_digest(imp_j4.stdout.as_bytes())
    );
    let imp_doc = parse(imp_j1.stdout.as_bytes()).unwrap();
    let aff = get(&imp_doc, "affected");
    let aff_atoms = arr(get(aff, "atoms"));
    assert!(!aff_atoms.is_empty());
    let max_reasons = aff_atoms
        .iter()
        .map(|a| arr(get(a, "reasons")).len())
        .max()
        .unwrap_or(0);
    assert!(
        max_reasons <= 4,
        "expected linear bounded reasons per atom, got max {max_reasons}"
    );
    let aff_laws: Vec<&str> = arr(get(aff, "laws"))
        .iter()
        .map(|l| s(get(l, "name")))
        .collect();
    assert!(aff_laws.contains(&"S.balanced"), "{aff_laws:?}");
    assert!(aff_laws.contains(&"S.capOk"), "{aff_laws:?}");
    let unaff_laws: Vec<&str> = arr(get(get(&imp_doc, "unaffected"), "laws"))
        .iter()
        .map(|l| s(get(l, "name")))
        .collect();
    assert_eq!(unaff_laws, vec!["S.tagOk"]);
    let aff_q: Vec<&str> = arr(get(aff, "questions"))
        .iter()
        .map(|q| s(get(q, "id")))
        .collect();
    let unaff_q: Vec<&str> = arr(get(get(&imp_doc, "unaffected"), "questions"))
        .iter()
        .map(|q| s(get(q, "id")))
        .collect();
    assert_eq!(aff_q, vec!["q_bal", "q_cap"]);
    assert_eq!(unaff_q, vec!["q_tag"]);
}
