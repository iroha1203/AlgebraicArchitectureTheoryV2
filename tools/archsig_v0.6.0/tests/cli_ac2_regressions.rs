//! Issue #6691 回帰テスト: SHIGURE reobserve 終了コード・混在 run issues 重複排除・自動 lowering `rat(n,d)`。

use crate::common;
use archsig_common::json::{JNode, JValue, parse};
use archsig_input::definition::check_definitions;
use common::cli::*;
use std::path::Path;
use std::process::Stdio;

const ACCT_DEF: &str = r#"{
  "format": "archsig.atom-definition/1",
  "semantics": "archsig/0.6.0",
  "vocabularies": [{
    "semantics": "archsig/0.6.0",
    "namespace": "Ledger",
    "version": "1",
    "dependencies": [],
    "declarations": [{
      "kind": "entity", "name": "Ledger.Account", "meaning": "勘定口座",
      "parameters": [],
      "fields": [
        {"name": "checking", "type": "Q", "meaning": "当座残高"},
        {"name": "savings", "type": "Q", "meaning": "貯蓄残高"}
      ],
      "alignments": []
    }]
  }]
}"#;

fn acct_digest() -> String {
    let checked = check_definitions(&[("def0", ACCT_DEF.as_bytes())]).unwrap();
    checked
        .vocabularies()
        .values()
        .next()
        .map(|v| {
            format!(
                "sha256:{}",
                v.digest.strip_prefix("sha256:").unwrap_or(&v.digest)
            )
        })
        .unwrap()
}

fn run_cli(dir: &Path, args: &[&str]) -> (i32, String, String) {
    let out = bin()
        .current_dir(dir)
        .args(args)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .output()
        .unwrap();
    (
        out.status.code().unwrap_or(-1),
        String::from_utf8(out.stdout).unwrap(),
        String::from_utf8(out.stderr).unwrap(),
    )
}

fn answer_ids(doc: &JNode) -> Vec<String> {
    arr(get(doc, "answers"))
        .iter()
        .map(|a| str_val(get(a, "id")).to_owned())
        .collect()
}

fn answer_by_id<'a>(doc: &'a JNode, id: &str) -> &'a JNode {
    arr(get(doc, "answers"))
        .iter()
        .find(|a| str_val(get(a, "id")) == id)
        .unwrap_or_else(|| panic!("missing answer `{id}`"))
}

fn account_map(digest: &str, checking: &str, savings: Option<&str>) -> String {
    let savings_atom = savings
        .map(|s| {
            format!(
                r#",
      {{"id": "a2", "subject": "acc1", "field": "Ledger.Account.savings", "value": ["{s}", "1"], "origin": "o_rt"}}"#
            )
        })
        .unwrap_or_default();
    format!(
        r#"{{
  "format": "archsig.archmap/2",
  "semantics": "archsig/0.6.0",
  "vocabularies": [{{"namespace": "Ledger", "version": "1", "digest": "{digest}"}}],
  "sources": [{{"id": "src1", "uri": "file://ledger.rs", "revision": "r1", "digest": "sha256:0000000000000000000000000000000000000000000000000000000000000001"}}],
  "origins": [{{"id": "o_rt", "mode": "observed", "kind": "runtime_observation", "method": "rt", "locations": [{{"source": "src1", "path": "src/ledger.rs", "span": [0, 10]}}], "note": "rt"}}],
  "snapshots": [{{
    "id": "s1", "origin": "o_rt",
    "subjects": [{{"id": "acc1", "type": "Ledger.Account", "origin": "o_rt"}}],
    "atoms": [
      {{"id": "a1", "subject": "acc1", "field": "Ledger.Account.checking", "value": ["{checking}", "1"], "origin": "o_rt"}}{savings_atom}
    ]
  }}]
}}"#
    )
}

#[test]
fn reobserve_shigure_exit_code_follows_current_stage() {
    let dir = workdir("ac2-reobs-shigure-exit");
    let digest = acct_digest();
    let law = format!(
        r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading RevAcct {{
  use vocabulary Ledger version "1" digest "{digest}";
  law required sum_rule(a: Account): a.checking + a.savings = 100;
  law required diff_rule(a: Account): a.checking - a.savings = 20;
  change bad_bump(a: Account) = a with {{
    checking = a.checking + 1,
    savings = a.savings
  }};
  change keep_sum(a: Account, delta: Q) = a with {{
    checking = a.checking - delta,
    savings = a.savings + delta
  }};
}}
"#
    );
    let law_only_sum = format!(
        r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading SumAcct {{
  use vocabulary Ledger version "1" digest "{digest}";
  law required sum_rule(a: Account): a.checking + a.savings = 100;
  change bad_bump(a: Account) = a with {{
    checking = a.checking + 1,
    savings = a.savings
  }};
  change keep_sum(a: Account, delta: Q) = a with {{
    checking = a.checking - delta,
    savings = a.savings + delta
  }};
}}
"#
    );
    std::fs::write(dir.join("def.json"), ACCT_DEF).unwrap();
    std::fs::write(dir.join("law.law"), &law).unwrap();
    std::fs::write(dir.join("law_sum.law"), &law_only_sum).unwrap();
    std::fs::write(
        dir.join("map_missing.archmap.json"),
        account_map(&digest, "60", None),
    )
    .unwrap();
    std::fs::write(
        dir.join("map_ok.archmap.json"),
        account_map(&digest, "60", Some("40")),
    )
    .unwrap();

    // 1. previous=partial (exit 2) -> current=complete (exit 0) => overall exit 0, status="complete"
    let (code_resolved, stdout_resolved, stderr_resolved) = run_cli(
        &dir,
        &[
            "reobserve",
            "--before-atom-definition",
            "def.json",
            "--before-law",
            "law.law",
            "--before-archmap",
            "map_missing.archmap.json",
            "--before-ask",
            "r=shigure_revision(RevAcct,snapshot=s1,bind.Account=@s1/acc1)",
            "--atom-definition",
            "def.json",
            "--law",
            "law.law",
            "--archmap",
            "map_ok.archmap.json",
            "--ask",
            "r=shigure_revision(RevAcct,snapshot=s1,bind.Account=@s1/acc1)",
        ],
    );
    assert_eq!(
        code_resolved, 0,
        "partial->complete reobserve must exit 0: {stderr_resolved}\n{stdout_resolved}"
    );
    let sum_resolved = parse(stdout_resolved.as_bytes()).unwrap();
    assert_eq!(str_val(get(&sum_resolved, "status")), "complete");
    assert_eq!(nat_val(get(&sum_resolved, "exit_code")), 0);
    assert_eq!(
        str_val(get(get(&sum_resolved, "previous"), "status")),
        "partial"
    );
    assert_eq!(nat_val(get(get(&sum_resolved, "previous"), "exit_code")), 2);
    assert_eq!(
        str_val(get(get(&sum_resolved, "current"), "status")),
        "complete"
    );
    assert_eq!(nat_val(get(get(&sum_resolved, "current"), "exit_code")), 0);
    let tr = &arr(get(get(&sum_resolved, "shigure"), "transitions"))[0];
    assert_eq!(str_val(get(tr, "previous_status")), "undetermined");
    assert_eq!(str_val(get(tr, "current_status")), "established");
    assert!(bool_val_j(get(tr, "changed")));

    // 2. previous=refuted (exit 1) -> current=established (exit 0) => overall exit 0, status="complete"
    let (code_fixed, stdout_fixed, stderr_fixed) = run_cli(
        &dir,
        &[
            "reobserve",
            "--before-atom-definition",
            "def.json",
            "--before-law",
            "law_sum.law",
            "--before-archmap",
            "map_ok.archmap.json",
            "--before-ask",
            "p=shigure_preservation(SumAcct.bad_bump)",
            "--atom-definition",
            "def.json",
            "--law",
            "law_sum.law",
            "--archmap",
            "map_ok.archmap.json",
            "--ask",
            "p=shigure_preservation(SumAcct.keep_sum)",
        ],
    );
    assert_eq!(
        code_fixed, 0,
        "refuted->established reobserve must exit 0: {stderr_fixed}\n{stdout_fixed}"
    );
    let sum_fixed = parse(stdout_fixed.as_bytes()).unwrap();
    assert_eq!(str_val(get(&sum_fixed, "status")), "complete");
    assert_eq!(nat_val(get(&sum_fixed, "exit_code")), 0);
    assert_eq!(nat_val(get(get(&sum_fixed, "previous"), "exit_code")), 1);
    assert_eq!(nat_val(get(get(&sum_fixed, "current"), "exit_code")), 0);
    let tr_fixed = &arr(get(get(&sum_fixed, "shigure"), "transitions"))[0];
    assert_eq!(str_val(get(tr_fixed, "previous_status")), "refuted");
    assert_eq!(str_val(get(tr_fixed, "current_status")), "established");

    // 3. previous=established (exit 0) -> current=partial (exit 2) => overall exit 2, status="partial"
    let (code_regressed_partial, stdout_reg_p, stderr_reg_p) = run_cli(
        &dir,
        &[
            "reobserve",
            "--before-atom-definition",
            "def.json",
            "--before-law",
            "law.law",
            "--before-archmap",
            "map_ok.archmap.json",
            "--before-ask",
            "r=shigure_revision(RevAcct,snapshot=s1,bind.Account=@s1/acc1)",
            "--atom-definition",
            "def.json",
            "--law",
            "law.law",
            "--archmap",
            "map_missing.archmap.json",
            "--ask",
            "r=shigure_revision(RevAcct,snapshot=s1,bind.Account=@s1/acc1)",
        ],
    );
    assert_eq!(
        code_regressed_partial, 2,
        "complete->partial reobserve must exit 2: {stderr_reg_p}\n{stdout_reg_p}"
    );
    let sum_reg_p = parse(stdout_reg_p.as_bytes()).unwrap();
    assert_eq!(str_val(get(&sum_reg_p, "status")), "partial");
    assert_eq!(nat_val(get(&sum_reg_p, "exit_code")), 2);

    // 4. previous=established (exit 0) -> current=refuted (exit 1) => overall exit 1, status="complete"
    let (code_regressed_refuted, stdout_reg_r, stderr_reg_r) = run_cli(
        &dir,
        &[
            "reobserve",
            "--before-atom-definition",
            "def.json",
            "--before-law",
            "law_sum.law",
            "--before-archmap",
            "map_ok.archmap.json",
            "--before-ask",
            "p=shigure_preservation(SumAcct.keep_sum)",
            "--atom-definition",
            "def.json",
            "--law",
            "law_sum.law",
            "--archmap",
            "map_ok.archmap.json",
            "--ask",
            "p=shigure_preservation(SumAcct.bad_bump)",
        ],
    );
    assert_eq!(
        code_regressed_refuted, 1,
        "established->refuted reobserve must exit 1: {stderr_reg_r}\n{stdout_reg_r}"
    );
    let sum_reg_r = parse(stdout_reg_r.as_bytes()).unwrap();
    assert_eq!(str_val(get(&sum_reg_r, "status")), "complete");
    assert_eq!(nat_val(get(&sum_reg_r, "exit_code")), 1);
}

#[test]
fn mixed_run_deduplicates_top_level_missing_observation_issues() {
    let dir = workdir("ac2-mixed-dedup-issues");
    let def = r#"{
  "format": "archsig.atom-definition/1",
  "semantics": "archsig/0.6.0",
  "vocabularies": [{
    "semantics": "archsig/0.6.0",
    "namespace": "MixedDedup",
    "version": "1",
    "dependencies": [],
    "declarations": [{
      "kind": "entity", "name": "MixedDedup.Config", "meaning": "設定",
      "parameters": [],
      "fields": [
        {"name": "defaultStd", "type": "Bool", "meaning": "標準機能既定値"},
        {"name": "limit", "type": "Q", "meaning": "上限"}
      ],
      "alignments": []
    }]
  }]
}"#;
    let checked = check_definitions(&[("def0", def.as_bytes())]).unwrap();
    let vdig = &checked.vocabularies().values().next().unwrap().digest;
    let digest = format!("sha256:{}", vdig.strip_prefix("sha256:").unwrap_or(vdig));
    let law = format!(
        r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading Dedup {{
  use vocabulary MixedDedup version "1" digest "{digest}";
  law optional std_flag(c: Config): forall p: Bool. forall q: Bool. (c.defaultStd = true or (p and not p) or (q and not q));
  law required fixed_limit(c: Config): c.limit = 10;
  change keep_limit(c: Config) = c with {{
    limit = c.limit
  }};
}}
"#
    );
    let map = format!(
        r#"{{
  "format": "archsig.archmap/2",
  "semantics": "archsig/0.6.0",
  "vocabularies": [{{"namespace": "MixedDedup", "version": "1", "digest": "{digest}"}}],
  "sources": [{{"id": "src1", "uri": "file://cfg.rs", "revision": "r1", "digest": "sha256:0000000000000000000000000000000000000000000000000000000000000001"}}],
  "origins": [{{"id": "o_rt", "mode": "observed", "kind": "runtime_observation", "method": "rt", "locations": [{{"source": "src1", "path": "src/cfg.rs", "span": [0, 10]}}], "note": "rt"}}],
  "snapshots": [{{
    "id": "s1", "origin": "o_rt",
    "subjects": [{{"id": "cfg1", "type": "MixedDedup.Config", "origin": "o_rt"}}],
    "atoms": [
      {{"id": "a1", "subject": "cfg1", "field": "MixedDedup.Config.limit", "value": ["10", "1"], "origin": "o_rt"}}
    ]
  }}]
}}"#
    );
    std::fs::write(dir.join("def.json"), def).unwrap();
    std::fs::write(dir.join("law.law"), &law).unwrap();
    std::fs::write(dir.join("map.archmap.json"), &map).unwrap();

    let (code, stdout, stderr) = run_cli(
        &dir,
        &[
            "run",
            "--atom-definition",
            "def.json",
            "--law",
            "law.law",
            "--archmap",
            "map.archmap.json",
            "--ask",
            "q_std=check(Dedup.std_flag,c=@s1/cfg1)",
            "--ask",
            "q_need=needed($q_std)",
            "--ask",
            "s_keep=shigure_preservation(Dedup.keep_limit)",
            "--out",
            "dedup_out",
        ],
    );
    assert_eq!(code, 2, "expected partial (exit 2): {stderr}\n{stdout}");
    let sum = parse(stdout.as_bytes()).unwrap();
    assert_eq!(answer_ids(&sum), vec!["q_std", "q_need", "s_keep"]);
    assert_eq!(
        str_val(get(answer_by_id(&sum, "q_std"), "status")),
        "undetermined"
    );
    assert_eq!(
        str_val(get(answer_by_id(&sum, "q_need"), "status")),
        "established"
    );
    assert_eq!(
        str_val(get(answer_by_id(&sum, "s_keep"), "status")),
        "established"
    );

    let sum_issues = arr(get(&sum, "issues"));
    let missing_issues: Vec<_> = sum_issues
        .iter()
        .filter(|i| str_val(get(i, "code")) == "missing_observation")
        .collect();
    assert_eq!(
        missing_issues.len(),
        1,
        "summary top-level issues[] must deduplicate identical missing_observation entries: {sum_issues:?}"
    );

    let saved = parse(&std::fs::read(dir.join("dedup_out/result.json")).unwrap()).unwrap();
    let saved_issues = arr(get(&saved, "issues"));
    let saved_missing: Vec<_> = saved_issues
        .iter()
        .filter(|i| str_val(get(i, "code")) == "missing_observation")
        .collect();
    assert_eq!(
        saved_missing.len(),
        1,
        "saved result.json top-level issues[] must deduplicate identical missing_observation entries: {saved_issues:?}"
    );

    // Mixed reobserve resolving the missing observation clears top-level issues and exits 0
    let map_resolved = format!(
        r#"{{
  "format": "archsig.archmap/2",
  "semantics": "archsig/0.6.0",
  "vocabularies": [{{"namespace": "MixedDedup", "version": "1", "digest": "{digest}"}}],
  "sources": [{{"id": "src1", "uri": "file://cfg.rs", "revision": "r1", "digest": "sha256:0000000000000000000000000000000000000000000000000000000000000001"}}],
  "origins": [{{"id": "o_rt", "mode": "observed", "kind": "runtime_observation", "method": "rt", "locations": [{{"source": "src1", "path": "src/cfg.rs", "span": [0, 10]}}], "note": "rt"}}],
  "snapshots": [{{
    "id": "s1", "origin": "o_rt",
    "subjects": [{{"id": "cfg1", "type": "MixedDedup.Config", "origin": "o_rt"}}],
    "atoms": [
      {{"id": "a1", "subject": "cfg1", "field": "MixedDedup.Config.limit", "value": ["10", "1"], "origin": "o_rt"}},
      {{"id": "a2", "subject": "cfg1", "field": "MixedDedup.Config.defaultStd", "value": true, "origin": "o_rt"}}
    ]
  }}]
}}"#
    );
    std::fs::write(dir.join("map_resolved.archmap.json"), &map_resolved).unwrap();
    let (reobs_code, reobs_out, reobs_err) = run_cli(
        &dir,
        &[
            "reobserve",
            "--before-atom-definition",
            "def.json",
            "--before-law",
            "law.law",
            "--before-archmap",
            "map.archmap.json",
            "--before-ask",
            "q_std=check(Dedup.std_flag,c=@s1/cfg1)",
            "--before-ask",
            "s_keep=shigure_preservation(Dedup.keep_limit)",
            "--atom-definition",
            "def.json",
            "--law",
            "law.law",
            "--archmap",
            "map_resolved.archmap.json",
            "--ask",
            "q_std=check(Dedup.std_flag,c=@s1/cfg1)",
            "--ask",
            "s_keep=shigure_preservation(Dedup.keep_limit)",
        ],
    );
    assert_eq!(
        reobs_code, 0,
        "mixed reobserve partial->complete must exit 0: {reobs_err}\n{reobs_out}"
    );
    let reobs_sum = parse(reobs_out.as_bytes()).unwrap();
    assert_eq!(str_val(get(&reobs_sum, "status")), "complete");
    assert!(arr(get(&reobs_sum, "issues")).is_empty());
}

#[test]
fn normal_reading_rat_constant_lowers_to_shigure_queries() {
    let dir = workdir("ac2-reading-rat");
    let digest = acct_digest();
    let law = format!(
        r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading RatBridge {{
  use vocabulary Ledger version "1" digest "{digest}";
  law required unit_sum(a: Account): a.checking + a.savings = rat(1, 1);
  change keep_unit(a: Account, delta: Q) = a with {{
    checking = a.checking - delta,
    savings = a.savings + delta
  }};
  change shift_checking(a: Account, eps: Q) = a with {{
    checking = a.checking + eps - rat(1, 2),
    savings = a.savings
  }};
  change interact_rat(a: Account, p: Q, q: Q) = a with {{
    checking = a.checking + rat(1, 2) * p * q,
    savings = a.savings
  }};
}}
"#
    );
    let map = format!(
        r#"{{
  "format": "archsig.archmap/2",
  "semantics": "archsig/0.6.0",
  "vocabularies": [{{"namespace": "Ledger", "version": "1", "digest": "{digest}"}}],
  "sources": [{{"id": "src1", "uri": "file://ledger.rs", "revision": "r1", "digest": "sha256:0000000000000000000000000000000000000000000000000000000000000001"}}],
  "origins": [{{"id": "o_rt", "mode": "observed", "kind": "runtime_observation", "method": "rt", "locations": [{{"source": "src1", "path": "src/ledger.rs", "span": [0, 10]}}], "note": "rt"}}],
  "snapshots": [{{
    "id": "s1", "origin": "o_rt",
    "subjects": [{{"id": "acc1", "type": "Ledger.Account", "origin": "o_rt"}}],
    "atoms": [
      {{"id": "a1", "subject": "acc1", "field": "Ledger.Account.checking", "value": ["1", "2"], "origin": "o_rt"}},
      {{"id": "a2", "subject": "acc1", "field": "Ledger.Account.savings", "value": ["1", "2"], "origin": "o_rt"}}
    ]
  }}]
}}"#
    );
    std::fs::write(dir.join("def.json"), ACCT_DEF).unwrap();
    std::fs::write(dir.join("law.law"), &law).unwrap();
    std::fs::write(dir.join("map.archmap.json"), &map).unwrap();

    let (chk_code, _, chk_stderr) = run_cli(
        &dir,
        &[
            "check",
            "--atom-definition",
            "def.json",
            "--law",
            "law.law",
            "--archmap",
            "map.archmap.json",
        ],
    );
    assert_eq!(chk_code, 0, "archsig check failed: {chk_stderr}");

    let (code, stdout, stderr) = run_cli(
        &dir,
        &[
            "run",
            "--atom-definition",
            "def.json",
            "--law",
            "law.law",
            "--archmap",
            "map.archmap.json",
            "--ask",
            "pres=shigure_preservation(RatBridge.keep_unit)",
            "--ask",
            "sol=shigure_solve(RatBridge.shift_checking)",
            "--ask",
            "inter=shigure_interaction(RatBridge.interact_rat)",
        ],
    );
    assert_eq!(code, 0, "rat(n,d) lowering failed: {stderr}\n{stdout}");
    let sum = parse(stdout.as_bytes()).unwrap();
    for id in ["pres", "sol", "inter"] {
        assert_eq!(
            str_val(get(answer_by_id(&sum, id), "status")),
            "established",
            "answer `{id}` should be established"
        );
    }
}

fn bool_val_j(node: &JNode) -> bool {
    match &node.value {
        JValue::Bool(b) => *b,
        other => panic!("expected bool, got {other:?}"),
    }
}

fn nat_val(node: &JNode) -> u64 {
    match &node.value {
        JValue::Num(n) => n.parse::<u64>().unwrap(),
        other => panic!("expected num, got {other:?}"),
    }
}

fn str_val(node: &JNode) -> &str {
    match &node.value {
        JValue::Str(s) => s.as_str(),
        other => panic!("expected string, got {other:?}"),
    }
}
