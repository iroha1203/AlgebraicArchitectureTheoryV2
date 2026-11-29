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
  view zero_const_z(a: AcctZ): Q = 0;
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
    // Minor #3 & #1 (Round 3): saved requests retain explicit args sorted by name
    let saved_reqs = arr(get(&saved, "requests"));
    for req in saved_reqs {
        let names: Vec<&str> = arr(get(req, "arguments"))
            .iter()
            .map(|arg| str_val(get(arg, "name")))
            .collect();
        let mut sorted = names.clone();
        sorted.sort_unstable();
        assert_eq!(names, sorted, "arguments must be sorted by name: {names:?}");
    }
    let req_ground = saved_reqs
        .iter()
        .find(|r| str_val(get(r, "id")) == "s_ground")
        .unwrap();
    assert!(
        arr(get(req_ground, "arguments")).iter().any(|arg| {
            str_val(get(arg, "name")) == "architecture"
                && str_val(get(get(arg, "value"), "kind")) == "answer"
                && str_val(get(get(arg, "value"), "id")) == "o_arch"
                && arr(get(get(arg, "value"), "path")).is_empty()
        }),
        "s_ground must preserve architecture=$o_arch in requests[].arguments"
    );
    let req_from_shig = saved_reqs
        .iter()
        .find(|r| str_val(get(r, "id")) == "s_from_shig")
        .unwrap();
    assert!(
        arr(get(req_from_shig, "arguments")).iter().any(|arg| {
            str_val(get(arg, "name")) == "eps"
                && str_val(get(get(arg, "value"), "kind")) == "answer"
                && str_val(get(get(arg, "value"), "id")) == "s_sol"
                && arr(get(get(arg, "value"), "path"))
                    .first()
                    .is_some_and(|p| str_val(p) == "eps")
        }),
        "s_from_shig must preserve eps=$s_sol.eps in requests[].arguments"
    );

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

    // Major #3: scalar binding on parameter `eps` must keep Account state coordinates Symbolic
    let map_z_only = format!(
        r#"{{
  "format": "archsig.archmap/2",
  "semantics": "archsig/0.6.0",
  "vocabularies": [{{"namespace": "Ledger", "version": "1", "digest": "{digest}"}}],
  "sources": [{{"id": "src1", "uri": "file://ledger.rs", "revision": "r1", "digest": "sha256:0000000000000000000000000000000000000000000000000000000000000001"}}],
  "origins": [{{"id": "o_rt", "mode": "observed", "kind": "runtime_observation", "method": "rt", "locations": [{{"source": "src1", "path": "src/ledger.rs", "span": [0, 10]}}], "note": "rt"}}],
  "snapshots": [{{
    "id": "s1", "origin": "o_rt",
    "subjects": [{{"id": "z_bad", "type": "Ledger.AcctZ", "origin": "o_rt"}}],
    "atoms": []
  }}]
}}"#
    );
    std::fs::write(dir.join("map_z_only.archmap.json"), &map_z_only).unwrap();
    let (code_sym, stdout_sym, stderr_sym) = run_cli(
        &dir,
        &[
            "run",
            "--atom-definition",
            "def.json",
            "--law",
            "law.law",
            "--archmap",
            "map_z_only.archmap.json",
            "--ask",
            "o_const=evaluate(ZRepair.zero_const_z,a=@s1/z_bad)",
            "--ask",
            "s_sym=shigure_preservation(AcctBridge.bump_checking,eps=$o_const)",
        ],
    );
    assert_eq!(
        code_sym, 0,
        "symbolic state with scalar binding failed: {stderr_sym}\n{stdout_sym}"
    );
    let sum_sym = parse(stdout_sym.as_bytes()).unwrap();
    assert_eq!(
        str_val(get(answer_by_id(&sum_sym, "s_sym"), "status")),
        "established"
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
    obs tot on Active = (c);
  }}
  shigure presentation PAfter {{
    domain Q;
    sort S;
    phase Active {{
      coord c: S observed Account.checking;
      coord s: S observed Account.savings;
    }}
    obs tot on Active = (75);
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

    // 2. CLI bind.Account=@s1/acc2 (c=75) establishes; bind.Account=@s1/acc1 (c=60) refutes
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
    let sum_bind = parse(stdout_bind.as_bytes()).unwrap();
    assert_eq!(
        str_val(get(answer_by_id(&sum_bind, "t"), "status")),
        "established"
    );

    let (code_bind1, stdout_bind1, stderr_bind1) = run_cli(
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
            "t=shigure_preservation(Multi.T,bind.Account=@s1/acc1)",
        ],
    );
    assert_eq!(code_bind1, 1, "{stderr_bind1}\n{stdout_bind1}");
    let sum_bind1 = parse(stdout_bind1.as_bytes()).unwrap();
    assert_eq!(
        str_val(get(answer_by_id(&sum_bind1, "t"), "status")),
        "refuted"
    );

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
    obs tot on Active = (c);
  }}
  shigure presentation PAfter {{
    domain Q;
    sort S;
    phase Active {{
      coord c: S observed @s1/acc1.checking;
      coord s: S observed @s1/acc1.savings;
    }}
    obs tot on Active = (60);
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
  change move_to_savings(a: Account, delta: Q) = a with {{
    checking = a.checking - delta,
    savings = a.savings + delta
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
            "p=needed($r)",
            "--ask",
            "g=shigure_preservation(Guarded.bump)",
            "--ask",
            "r=shigure_revision(Acct)",
            "--ask",
            "pg=needed($g)",
            "--out",
            "miss_out",
        ],
    );
    assert_eq!(code_miss, 2, "{stderr_miss}\n{stdout_miss}");
    let sum_miss = parse(stdout_miss.as_bytes()).unwrap();
    assert_eq!(answer_ids(&sum_miss), vec!["p", "g", "r", "pg"]);
    let ans_g = answer_by_id(&sum_miss, "g");
    assert_eq!(str_val(get(ans_g, "status")), "undetermined");
    assert_eq!(
        str_val(get(
            get(get(get(ans_g, "outputs"), "shigure"), "silence_reason"),
            "code"
        )),
        "applicability_condition_not_met"
    );
    let ans_r = answer_by_id(&sum_miss, "r");
    assert_eq!(str_val(get(ans_r, "status")), "undetermined");
    assert_eq!(
        str_val(get(
            get(get(get(ans_r, "outputs"), "shigure"), "silence_reason"),
            "code"
        )),
        "unobserved_dependency"
    );

    let miss_saved = parse(&std::fs::read(dir.join("miss_out/result.json")).unwrap()).unwrap();
    let r_saved_ans = answer_by_id(&miss_saved, "r");
    let p_saved_ans = answer_by_id(&miss_saved, "p");
    let p_scope = get(p_saved_ans, "scope");
    let r_scope = get(r_saved_ans, "scope");
    assert_eq!(str_val(get(p_scope, "domain")), "shigure_presentation");
    for field in ["readings", "snapshots", "modes"] {
        let pv: Vec<&str> = arr(get(p_scope, field)).iter().map(str_val).collect();
        let rv: Vec<&str> = arr(get(r_scope, field)).iter().map(str_val).collect();
        assert_eq!(pv, rv, "scope.{field} must match target answer `r`");
    }
    let r_saved_node = str_val(get(get(get(r_saved_ans, "outputs"), "shigure"), "node"));
    let p_saved_node = str_val(get(get(get(p_saved_ans, "outputs"), "plan"), "node"));
    let r_idx: usize = r_saved_node.strip_prefix('n').unwrap().parse().unwrap();
    let p_idx: usize = p_saved_node.strip_prefix('n').unwrap().parse().unwrap();
    assert!(
        r_idx < p_idx,
        "backward ref `p=needed($r)` before `r` must still order nodes topologically ({r_saved_node} < {p_saved_node})"
    );
    let p_saved_req = arr(get(&miss_saved, "requests"))
        .iter()
        .find(|req| str_val(get(req, "id")) == "p")
        .expect("saved request `p` must exist");
    let p_head = get(p_saved_req, "head");
    assert_eq!(str_val(get(p_head, "kind")), "answer");
    assert_eq!(str_val(get(p_head, "id")), "r");
    assert!(arr(get(p_head, "path")).is_empty());

    let plan_ans = answer_by_id(&sum_miss, "p");
    assert_eq!(str_val(get(plan_ans, "status")), "established");
    let plan = get(get(plan_ans, "outputs"), "plan");
    assert_eq!(str_val(get(plan, "request")), "r");
    assert!(arr(get(plan, "blockers")).is_empty());
    let reqs = arr(get(plan, "requirements"));
    assert!(!reqs.is_empty(), "needed($r) must report missing slots");
    let savings_req = reqs
        .iter()
        .find(|item| str_val(get(get(item, "field"), "field")).contains("savings"))
        .unwrap_or_else(|| panic!("missing savings slot must appear in ObservationPlan: {reqs:?}"));
    let field_ptr = get(savings_req, "field");
    assert_eq!(str_val(get(field_ptr, "snapshot")), "s1");
    assert_eq!(str_val(get(field_ptr, "subject")), "acc1");
    assert_eq!(str_val(get(field_ptr, "field")), "Ledger.Account.savings");
    let deps = arr(get(savings_req, "dependents"));
    assert_eq!(deps.len(), 1);
    assert_eq!(str_val(get(&deps[0], "node")), r_saved_node);

    // Major #1: needed($g) exposes SilenceReason blocker via IssueCode "unsupported_algorithm"
    let pg_ans = answer_by_id(&sum_miss, "pg");
    assert_eq!(str_val(get(pg_ans, "status")), "established");
    let pg_plan = get(get(pg_ans, "outputs"), "plan");
    assert!(arr(get(pg_plan, "requirements")).is_empty());
    let pg_blockers = arr(get(pg_plan, "blockers"));
    assert_eq!(pg_blockers.len(), 1);
    assert_eq!(
        str_val(get(&pg_blockers[0], "code")),
        "unsupported_algorithm"
    );
    assert_eq!(str_val(get(&pg_blockers[0], "request")), "g");
    assert_eq!(
        str_val(get(get(&pg_blockers[0], "details"), "code")),
        "applicability_condition_not_met"
    );

    // Major #2: empty ArchMap (snapshots: []) must still yield unobserved_dependency (exit 2), never 0-fill
    let map_empty = format!(
        r#"{{
  "format": "archsig.archmap/2",
  "semantics": "archsig/0.6.0",
  "vocabularies": [{{"namespace": "Ledger", "version": "1", "digest": "{digest}"}}],
  "sources": [],
  "origins": [],
  "snapshots": []
}}"#
    );
    std::fs::write(dir.join("map_empty.archmap.json"), &map_empty).unwrap();
    let (code_emp, stdout_emp, stderr_emp) = run_cli(
        &dir,
        &[
            "run",
            "--atom-definition",
            "def.json",
            "--law",
            "law_v1.law",
            "--archmap",
            "map_empty.archmap.json",
            "--ask",
            "r=shigure_revision(Acct)",
            "--ask",
            "pe=needed($r)",
        ],
    );
    assert_eq!(code_emp, 2, "{stderr_emp}\n{stdout_emp}");
    let sum_emp = parse(stdout_emp.as_bytes()).unwrap();
    let ans_emp_r = answer_by_id(&sum_emp, "r");
    assert_eq!(str_val(get(ans_emp_r, "status")), "undetermined");
    assert_eq!(
        str_val(get(
            get(get(get(ans_emp_r, "outputs"), "shigure"), "silence_reason"),
            "code"
        )),
        "unobserved_dependency"
    );
    // Empty ArchMap has no concrete snapshot/subject -> needed($r) reports blockers, no fake FactPointer
    let pe_plan = get(get(answer_by_id(&sum_emp, "pe"), "outputs"), "plan");
    assert!(arr(get(pe_plan, "requirements")).is_empty());
    let pe_blockers = arr(get(pe_plan, "blockers"));
    assert!(!pe_blockers.is_empty());
    assert_eq!(str_val(get(&pe_blockers[0], "code")), "unobserved");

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
            "--before-ask",
            "mv=shigure_preservation(Acct.move_to_savings)",
            "--atom-definition",
            "def.json",
            "--law",
            "law_v1.law",
            "--archmap",
            "map_after.archmap.json",
            "--ask",
            "chk=shigure_preservation(Acct.bad_bump)",
            "--ask",
            "mv=shigure_preservation(Acct.move_to_savings)",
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
    assert_eq!(snf_list.len(), 2);
    for item in snf_list {
        assert!(bool_val_j(get(item, "reused_snf")));
        assert!(bool_val_j(get(item, "umv_verified")));
        assert!(bool_val_j(get(item, "reeval_verified")));
    }

    let reobs_saved = parse(&std::fs::read(dir.join("reobs_out/result.json")).unwrap()).unwrap();
    assert_eq!(
        str_val(get(&reobs_saved, "format")),
        "archsig.reobservation/1"
    );

    // Minor #1: reobserve with --alignment and SHIGURE ask rejects cleanly with exit 64
    std::fs::write(dir.join("align.json"), "{}").unwrap();
    let (code_align, _, _) = run_cli(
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
            "--alignment",
            "align.json",
        ],
    );
    assert_eq!(code_align, 64);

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
  change move_to_savings(a: Account, delta: Q) = a with {{
    checking = a.checking - delta,
    savings = a.savings + delta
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
            "--before-ask",
            "mv=shigure_preservation(Acct.move_to_savings)",
            "--atom-definition",
            "def.json",
            "--law",
            "law_v2.law",
            "--archmap",
            "map_after.archmap.json",
            "--ask",
            "chk=shigure_preservation(Acct.bad_bump)",
            "--ask",
            "mv=shigure_preservation(Acct.move_to_savings)",
        ],
    );
    assert!(
        code_chg == 0 || code_chg == 1,
        "reobserve changed-A failed ({code_chg}): {stderr_chg}\n{stdout_chg}"
    );
    let chg_sum = parse(stdout_chg.as_bytes()).unwrap();
    let snf_chg = arr(get(get(&chg_sum, "shigure"), "snf_reuse"));
    assert_eq!(snf_chg.len(), 2);
    for item in snf_chg {
        assert!(
            !bool_val_j(get(item, "reused_snf")),
            "operator change must set reused_snf=false: {item:?}"
        );
    }
}

#[test]
fn ac2_normal_reading_automatic_lowering_supports_shigure_interaction() {
    let dir = workdir("ac2-reading-interaction");
    let digest = acct_digest();
    let law = format!(
        "law \"archsig.law/2\" semantics \"archsig/0.6.0\";\nreading AcctInteract {{\n  use vocabulary Ledger version \"1\" digest \"{digest}\";\n  law required fixed_reserve(a: Account): a.checking + a.savings = 100;\n  change cross_bump(a: Account, p: Q, q: Q) = a with {{ checking = a.checking + p * q, savings = a.savings }};\n}}\n"
    );
    write_inputs(&dir, &law, &standard_map(&digest, "60", "40"));
    let args = [
        "run",
        "--atom-definition",
        "def.json",
        "--law",
        "law.law",
        "--archmap",
        "map.archmap.json",
        "--ask",
        "inter=shigure_interaction(AcctInteract.cross_bump)",
    ];
    let (code, stdout, stderr) = run_cli(&dir, &args);
    assert_eq!(code, 0, "stderr: {stderr}\nstdout: {stdout}");
    let sum = parse(stdout.as_bytes()).unwrap();
    let ans = answer_by_id(&sum, "inter");
    assert_eq!(str_val(get(ans, "status")), "established");
    let shig = get(get(ans, "outputs"), "shigure");
    assert_eq!(str_val(get(shig, "point_domain")), "universal_ring");
    let inter = get(shig, "interaction");
    let params: Vec<&str> = arr(get(inter, "parameters")).iter().map(str_val).collect();
    assert_eq!(params, vec!["p", "q"]);
    let failing = arr(get(inter, "minimal_failing_subsets"));
    assert_eq!(failing.len(), 1);
    assert_eq!(
        arr(&failing[0]).iter().map(str_val).collect::<Vec<_>>(),
        vec!["p", "q"]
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
