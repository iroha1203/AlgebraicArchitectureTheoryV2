//! AC2: Observed 系と SHIGURE 系の統合実行（混在・相互参照・`@snapshot/subject.field`・自動 bridge・`needed($shigure_id)`・`reobserve`）E2E。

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
    "declarations": [
      {
        "kind": "entity", "name": "Ledger.Account", "meaning": "勘定口座",
        "parameters": [],
        "fields": [
          {"name": "checking", "type": "Q", "meaning": "当座残高"},
          {"name": "savings", "type": "Q", "meaning": "貯蓄残高"}
        ],
        "alignments": []
      },
      {
        "kind": "entity", "name": "Ledger.AcctZ", "meaning": "整数勘定口座",
        "parameters": [],
        "fields": [
          {"name": "checking", "type": "Z", "meaning": "整数当座残高"},
          {"name": "savings", "type": "Z", "meaning": "整数貯蓄残高"}
        ],
        "alignments": []
      }
    ]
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

fn write_inputs(dir: &Path, law: &str, archmap: &str) {
    std::fs::write(dir.join("def.json"), ACCT_DEF).unwrap();
    std::fs::write(dir.join("law.law"), law).unwrap();
    std::fs::write(dir.join("map.archmap.json"), archmap).unwrap();
}

fn standard_map(digest: &str, checking: &str, savings: &str) -> String {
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
      {{"id": "a1", "subject": "acc1", "field": "Ledger.Account.checking", "value": ["{checking}", "1"], "origin": "o_rt"}},
      {{"id": "a2", "subject": "acc1", "field": "Ledger.Account.savings", "value": ["{savings}", "1"], "origin": "o_rt"}}
    ]
  }}]
}}"#
    )
}

#[test]
fn ac2_mixed_execution_cross_deps_architecture_and_cycles() {
    let dir = workdir("ac2-mixed-and-deps");
    let digest = acct_digest();
    let law = format!(
        r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading AcctBridge {{
  use vocabulary Ledger version "1" digest "{digest}";
  view zero_offset(a: Account): Q = a.checking - a.checking;
  view total_balance(a: Account): Q = a.checking + a.savings;
  law required reserve_sum(a: Account): a.checking + a.savings = 100;
  change move_to_savings(a: Account, delta: Q) = a with {{
    checking = a.checking - delta,
    savings = a.savings + delta
  }};
  change bump_checking(a: Account, eps: Q) = a with {{
    checking = a.checking + eps,
    savings = a.savings
  }};
}}
reading ZRepair {{
  use vocabulary Ledger version "1" digest "{digest}";
  law required z_sum(a: AcctZ): a.checking + a.savings = 100;
  change edit_z_checking(a: AcctZ, new_c: Z) = a with {{
    checking = new_c,
    savings = a.savings
  }};

  shigure presentation GroundCheck {{
    domain Z;
    sort S;
    phase Active {{
      coord c: S observed AcctZ.checking;
      coord s: S observed AcctZ.savings;
      law semantic trivial_inv: c - c = 0;
    }}
    obs tot on Active = (100);
  }}
  shigure presentation GroundCheckAfter {{
    domain Z;
    sort S;
    phase Active {{
      coord c: S observed AcctZ.checking;
      coord s: S observed AcctZ.savings;
    }}
    obs tot on Active = (c + s);
  }}
  shigure comparison GroundCmp {{
    before GroundCheck;
    after GroundCheckAfter;
    state_map Active -> Active {{ c = c; s = s; }}
  }}
  shigure change_spec GroundSpec {{
    domain Z;
    fixed semantic_law GroundCheck.Active.trivial_inv;
    editable state_comparison Active;
  }}
  shigure eval_condition GroundEval {{
    point_domain Z_points;
  }}
  shigure task GroundTask {{
    comparison GroundCmp;
    change_spec GroundSpec;
    eval_condition GroundEval;
  }}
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
    "subjects": [
      {{"id": "acc1", "type": "Ledger.Account", "origin": "o_rt"}},
      {{"id": "z_bad", "type": "Ledger.AcctZ", "origin": "o_rt"}}
    ],
    "atoms": [
      {{"id": "a1", "subject": "acc1", "field": "Ledger.Account.checking", "value": ["60", "1"], "origin": "o_rt"}},
      {{"id": "a2", "subject": "acc1", "field": "Ledger.Account.savings", "value": ["40", "1"], "origin": "o_rt"}},
      {{"id": "z1", "subject": "z_bad", "field": "Ledger.AcctZ.checking", "value": "10", "origin": "o_rt"}},
      {{"id": "z2", "subject": "z_bad", "field": "Ledger.AcctZ.savings", "value": "40", "origin": "o_rt"}}
    ]
  }}]
}}"#
    );
    write_inputs(&dir, &law, &map);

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
            "o_zero=evaluate(AcctBridge.zero_offset,a=@s1/acc1)",
            "--ask",
            "s_move=shigure_preservation(AcctBridge.move_to_savings)",
            "--ask",
            "o_arch=repair(ZRepair.z_sum,using=ZRepair.edit_z_checking,on=@s1/z_bad)",
            "--ask",
            "s_ground=shigure_solve(ZRepair.GroundTask,architecture=$o_arch)",
            "--ask",
            "s_from_obs=shigure_preservation(AcctBridge.bump_checking,eps=$o_zero)",
            "--ask",
            "s_sol=shigure_solve(AcctBridge.bump_checking)",
            "--ask",
            "s_from_shig=shigure_preservation(AcctBridge.bump_checking,eps=$s_sol.eps)",
            "--out",
            "unified_out",
        ],
    );
    assert_eq!(code, 0, "mixed unified run failed: {stderr}\n{stdout}");
    let sum = parse(stdout.as_bytes()).unwrap();
    assert_eq!(str_val(get(&sum, "format")), "archsig.summary/1");
    assert_eq!(
        answer_ids(&sum),
        vec![
            "o_zero",
            "s_move",
            "o_arch",
            "s_ground",
            "s_from_obs",
            "s_sol",
            "s_from_shig"
        ],
        "mixed answers must preserve exact CLI --ask order"
    );
    for id in [
        "o_zero",
        "s_move",
        "o_arch",
        "s_ground",
        "s_from_obs",
        "s_sol",
        "s_from_shig",
    ] {
        assert_eq!(
            str_val(get(answer_by_id(&sum, id), "status")),
            "established",
            "answer `{id}` should be established"
        );
    }
    let saved = parse(&std::fs::read(dir.join("unified_out/result.json")).unwrap()).unwrap();
    assert_eq!(answer_ids(&saved), answer_ids(&sum));
    let mut node_ids = Vec::new();
    for node in arr(get(&saved, "nodes")) {
        node_ids.push(str_val(get(node, "id")).to_owned());
    }
    for (idx, nid) in node_ids.iter().enumerate() {
        assert_eq!(
            nid,
            &format!("n{idx}"),
            "node ids must be sequential without collision"
        );
    }

    // Without architecture=$o_arch, GroundTask sees checking=10, savings=40 -> Refuted (exit 1)
    let (code_no_arch, stdout_no_arch, stderr_no_arch) = run_cli(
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
            "s_ground=shigure_solve(ZRepair.GroundTask)",
        ],
    );
    assert_eq!(
        code_no_arch, 1,
        "expected Refuted without architecture override: {stderr_no_arch}"
    );
    let sum_no_arch = parse(stdout_no_arch.as_bytes()).unwrap();
    assert_eq!(
        str_val(get(answer_by_id(&sum_no_arch, "s_ground"), "status")),
        "refuted"
    );

    // Cycle across requests -> exit 64 with code: "cycle"
    let (code_cyc, stdout_cyc, stderr_cyc) = run_cli(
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
            "a=shigure_preservation(AcctBridge.bump_checking,eps=$b)",
            "--ask",
            "b=shigure_preservation(AcctBridge.bump_checking,eps=$a)",
        ],
    );
    assert_eq!(code_cyc, 64);
    let cyc_raw = if stderr_cyc.trim().is_empty() {
        stdout_cyc
    } else {
        stderr_cyc
    };
    let cyc_doc = parse(cyc_raw.as_bytes()).unwrap();
    assert_eq!(
        str_val(get(&arr(get(&cyc_doc, "issues"))[0], "code")),
        "cycle"
    );
}

#[test]
fn ac2_multisubject_disambiguation_by_snapshot_subject_and_cli_bind() {
    let dir = workdir("ac2-multisubject");
    let digest = acct_digest();
    let map = format!(
        r#"{{
  "format": "archsig.archmap/2",
  "semantics": "archsig/0.6.0",
  "vocabularies": [{{"namespace": "Ledger", "version": "1", "digest": "{digest}"}}],
  "sources": [{{"id": "src1", "uri": "file://ledger.rs", "revision": "r1", "digest": "sha256:0000000000000000000000000000000000000000000000000000000000000001"}}],
  "origins": [{{"id": "o_rt", "mode": "observed", "kind": "runtime_observation", "method": "rt", "locations": [{{"source": "src1", "path": "src/ledger.rs", "span": [0, 10]}}], "note": "rt"}}],
  "snapshots": [{{
    "id": "s1", "origin": "o_rt",
    "subjects": [
      {{"id": "acc1", "type": "Ledger.Account", "origin": "o_rt"}},
      {{"id": "acc2", "type": "Ledger.Account", "origin": "o_rt"}}
    ],
    "atoms": [
      {{"id": "a1", "subject": "acc1", "field": "Ledger.Account.checking", "value": ["60", "1"], "origin": "o_rt"}},
      {{"id": "a2", "subject": "acc1", "field": "Ledger.Account.savings", "value": ["40", "1"], "origin": "o_rt"}},
      {{"id": "a3", "subject": "acc2", "field": "Ledger.Account.checking", "value": ["75", "1"], "origin": "o_rt"}},
      {{"id": "a4", "subject": "acc2", "field": "Ledger.Account.savings", "value": ["25", "1"], "origin": "o_rt"}}
    ]
  }}]
}}"#
    );
    let law_ambig = format!(
        r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading Multi {{
  use vocabulary Ledger version "1" digest "{digest}";
  shigure presentation P {{
    domain Q;
    sort S;
    phase Active {{
      coord c: S observed Account.checking;
      coord s: S observed Account.savings;
      law semantic trivial_inv: c - c = 0;
    }}
    obs tot on Active = (c + s);
  }}
  shigure presentation PAfter {{
    domain Q;
    sort S;
    phase Active {{
      coord c: S observed Account.checking;
      coord s: S observed Account.savings;
    }}
    obs tot on Active = (c + s);
  }}
  shigure comparison C {{ before P; after PAfter; state_map Active -> Active {{ c = c; s = s; }} }}
  shigure change_spec Sp {{
    domain Q;
    fixed semantic_law P.Active.trivial_inv;
    editable state_comparison Active;
  }}
  shigure task T {{ comparison C; change_spec Sp; }}
}}
"#
    );
    write_inputs(&dir, &law_ambig, &map);

    // 1. Ambiguous unqualified observed Account.checking lists both @s1/acc1 and @s1/acc2
    let (code_amb, stdout_amb, stderr_amb) = run_cli(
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
            "t=shigure_preservation(Multi.T)",
        ],
    );
    assert_eq!(code_amb, 65, "stderr={stderr_amb}\nstdout={stdout_amb}");
    let combined_amb = format!("{stdout_amb}{stderr_amb}");
    assert!(combined_amb.contains("@s1/acc1"), "{combined_amb}");
    assert!(combined_amb.contains("@s1/acc2"), "{combined_amb}");

    // 2. CLI bind.Account=@s1/acc2 disambiguates cleanly
    let (code_bind, stdout_bind, stderr_bind) = run_cli(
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
            "t=shigure_preservation(Multi.T,bind.Account=@s1/acc2)",
        ],
    );
    assert_eq!(code_bind, 0, "{stderr_bind}\n{stdout_bind}");

    // 3. Law-level `@s1/acc1.field` disambiguates without CLI bind
    let law_explicit = format!(
        r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading MultiExplicit {{
  use vocabulary Ledger version "1" digest "{digest}";
  shigure presentation P {{
    domain Q;
    sort S;
    phase Active {{
      coord c: S observed @s1/acc1.checking;
      coord s: S observed @s1/acc1.savings;
      law semantic trivial_inv: c - c = 0;
    }}
    obs tot on Active = (c + s);
  }}
  shigure presentation PAfter {{
    domain Q;
    sort S;
    phase Active {{
      coord c: S observed @s1/acc1.checking;
      coord s: S observed @s1/acc1.savings;
    }}
    obs tot on Active = (c + s);
  }}
  shigure comparison C {{ before P; after PAfter; state_map Active -> Active {{ c = c; s = s; }} }}
  shigure change_spec Sp {{
    domain Q;
    fixed semantic_law P.Active.trivial_inv;
    editable state_comparison Active;
  }}
  shigure task T {{ comparison C; change_spec Sp; }}
}}
"#
    );
    std::fs::write(dir.join("law_explicit.law"), law_explicit).unwrap();
    let (code_exp, stdout_exp, stderr_exp) = run_cli(
        &dir,
        &[
            "run",
            "--atom-definition",
            "def.json",
            "--law",
            "law_explicit.law",
            "--archmap",
            "map.archmap.json",
            "--ask",
            "t=shigure_preservation(MultiExplicit.T)",
        ],
    );
    assert_eq!(code_exp, 0, "{stderr_exp}\n{stdout_exp}");
}

#[test]
fn ac2_reading_bridge_unsupported_needed_and_reobserve() {
    let dir = workdir("ac2-bridge-needed-reobs");
    let digest = acct_digest();

    // Pure reading Law with zero shigure blocks + unsupported non-polynomial reading
    let law_v1 = format!(
        r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading Acct {{
  use vocabulary Ledger version "1" digest "{digest}";
  law required sum_rule(a: Account): a.checking + a.savings = 100;
  law required diff_rule(a: Account): a.checking - a.savings = 20;
  change bad_bump(a: Account) = a with {{
    checking = a.checking + 1,
    savings = a.savings
  }};
}}
reading Guarded {{
  use vocabulary Ledger version "1" digest "{digest}";
  law required nonneg(a: Account): a.checking >= 0;
  change bump(a: Account, k: Q) when k != 0 = a with {{
    checking = a.checking + k
  }};
}}
"#
    );
    // ArchMap with missing savings slot -> revision becomes undetermined + needed($s) reports ObservationPlan
    let map_missing = format!(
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
      {{"id": "a1", "subject": "acc1", "field": "Ledger.Account.checking", "value": ["60", "1"], "origin": "o_rt"}}
    ]
  }}]
}}"#
    );
    std::fs::write(dir.join("def.json"), ACCT_DEF).unwrap();
    std::fs::write(dir.join("law_v1.law"), &law_v1).unwrap();
    std::fs::write(dir.join("map_missing.archmap.json"), &map_missing).unwrap();

    // 1. Auto bridge: bad_bump -> refuted, Guarded.bump -> undetermined (no approximation!),
    //    rev -> undetermined (unobserved_dependency), p -> ObservationPlan via needed($rev)
    let (code_miss, stdout_miss, stderr_miss) = run_cli(
        &dir,
        &[
            "run",
            "--atom-definition",
            "def.json",
            "--law",
            "law_v1.law",
            "--archmap",
            "map_missing.archmap.json",
            "--ask",
            "g=shigure_preservation(Guarded.bump)",
            "--ask",
            "r=shigure_revision(Acct)",
            "--ask",
            "p=needed($r)",
        ],
    );
    assert_eq!(code_miss, 2, "{stderr_miss}\n{stdout_miss}");
    let sum_miss = parse(stdout_miss.as_bytes()).unwrap();
    assert_eq!(
        str_val(get(answer_by_id(&sum_miss, "g"), "status")),
        "undetermined"
    );
    assert_eq!(
        str_val(get(answer_by_id(&sum_miss, "r"), "status")),
        "undetermined"
    );
    let plan_ans = answer_by_id(&sum_miss, "p");
    assert_eq!(str_val(get(plan_ans, "status")), "established");
    let plan = get(get(plan_ans, "outputs"), "plan");
    assert_eq!(str_val(get(plan, "request")), "r");
    let reqs = arr(get(plan, "requirements"));
    assert!(!reqs.is_empty(), "needed($r) must report missing slots");
    assert!(
        reqs.iter()
            .any(|item| str_val(get(item, "field")).contains("savings")),
        "missing savings slot must appear in ObservationPlan: {reqs:?}"
    );

    // 2. reobserve: unchanged linear operator A with updated ArchMap -> reused_snf: true
    let map_before = standard_map(&digest, "60", "40");
    let map_after = standard_map(&digest, "70", "30");
    std::fs::write(dir.join("map_before.archmap.json"), &map_before).unwrap();
    std::fs::write(dir.join("map_after.archmap.json"), &map_after).unwrap();

    let (code_reobs, stdout_reobs, stderr_reobs) = run_cli(
        &dir,
        &[
            "reobserve",
            "--before-atom-definition",
            "def.json",
            "--before-law",
            "law_v1.law",
            "--before-archmap",
            "map_before.archmap.json",
            "--before-ask",
            "chk=shigure_preservation(Acct.bad_bump)",
            "--atom-definition",
            "def.json",
            "--law",
            "law_v1.law",
            "--archmap",
            "map_after.archmap.json",
            "--ask",
            "chk=shigure_preservation(Acct.bad_bump)",
            "--out",
            "reobs_out",
        ],
    );
    assert!(
        code_reobs == 0 || code_reobs == 1,
        "reobserve failed ({code_reobs}): {stderr_reobs}\n{stdout_reobs}"
    );
    let reobs_sum = parse(stdout_reobs.as_bytes()).unwrap();
    assert_eq!(
        str_val(get(&reobs_sum, "format")),
        "archsig.reobservation.summary/1"
    );
    let shig_report = get(&reobs_sum, "shigure");
    let deltas = arr(get(shig_report, "delta_slots"));
    assert!(!deltas.is_empty(), "delta_slots must record changed atoms");
    let snf_list = arr(get(shig_report, "snf_reuse"));
    assert_eq!(snf_list.len(), 1);
    assert!(bool_val_j(get(&snf_list[0], "reused_snf")));
    assert!(bool_val_j(get(&snf_list[0], "umv_verified")));

    let reobs_saved = parse(&std::fs::read(dir.join("reobs_out/result.json")).unwrap()).unwrap();
    assert_eq!(
        str_val(get(&reobs_saved, "format")),
        "archsig.reobservation/1"
    );

    // 3. reobserve: changed linear operator A (checking + 2*savings) -> reused_snf: false
    let law_v2 = format!(
        r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading Acct {{
  use vocabulary Ledger version "1" digest "{digest}";
  law required sum_rule(a: Account): a.checking + 2 * a.savings = 140;
  law required diff_rule(a: Account): a.checking - a.savings = 20;
  change bad_bump(a: Account) = a with {{
    checking = a.checking + 1,
    savings = a.savings
  }};
}}
"#
    );
    std::fs::write(dir.join("law_v2.law"), &law_v2).unwrap();
    let (code_chg, stdout_chg, stderr_chg) = run_cli(
        &dir,
        &[
            "reobserve",
            "--before-atom-definition",
            "def.json",
            "--before-law",
            "law_v1.law",
            "--before-archmap",
            "map_before.archmap.json",
            "--before-ask",
            "chk=shigure_preservation(Acct.bad_bump)",
            "--atom-definition",
            "def.json",
            "--law",
            "law_v2.law",
            "--archmap",
            "map_after.archmap.json",
            "--ask",
            "chk=shigure_preservation(Acct.bad_bump)",
        ],
    );
    assert!(
        code_chg == 0 || code_chg == 1,
        "reobserve changed-A failed ({code_chg}): {stderr_chg}\n{stdout_chg}"
    );
    let chg_sum = parse(stdout_chg.as_bytes()).unwrap();
    let snf_chg = arr(get(get(&chg_sum, "shigure"), "snf_reuse"));
    assert_eq!(snf_chg.len(), 1);
    assert!(
        !bool_val_j(get(&snf_chg[0], "reused_snf")),
        "operator change must set reused_snf=false"
    );
}

fn bool_val_j(node: &JNode) -> bool {
    match &node.value {
        JValue::Bool(b) => *b,
        other => panic!("expected bool, got {other:?}"),
    }
}

fn str_val(node: &JNode) -> &str {
    match &node.value {
        JValue::Str(s) => s.as_str(),
        other => panic!("expected string, got {other:?}"),
    }
}
