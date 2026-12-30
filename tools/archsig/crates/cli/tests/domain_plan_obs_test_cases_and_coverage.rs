//! `plan-obs --test-cases` / `--coverage`（境界値・同値分割・ガード・`--from-diff`・`--from-tla`・基本監査回帰）領域 E2E テスト。

use crate::common::evidence::{jarr, jbool, jget, jnat, jstr, load_evidence_json as load_evidence};
use crate::common::{TRes, TempWs, cli, parse_env};
use archsig_ir::{DomainFindingCode, FindingCode, Verdict, parse_wire_json};
use std::collections::BTreeSet;
use std::fs;

/// AC6(1) B7 & B8: 境界値・同値分割・ガード分岐・最小単独違反ネガティブ・遷移列・`-H` Markdown 表・
/// `--no-cache` 決定性・fail-closed 未観測／無界述語テスト。
#[test]
fn ac6_1_b7_b8_test_cases_boundary_enum_guard_minimal_negative_and_markdown() -> TRes {
    let ws = TempWs::new("ac6_b7_b8_test_cases")?;
    ws.write(
        "src/account.rs",
        "pub struct Account { pub balance: i64, pub credit_limit: i64, pub active: bool }\n",
    )?;
    let schema = r#"
schema AccountS version 1 {
  data Tier "subscription tier" {
    Basic "basic";
    Pro "pro";
    Enterprise "enterprise";
  }
  entity Account "customer account" {
    balance: Z "current balance";
    credit_limit: Z "credit limit";
    tier: Tier "subscription tier";
    active: Bool "account active flag";
  }
}
"#;
    let law = r#"
law AccountLaw using AccountS {
  invariant required non_negative_balance(a: Account) {
    a.balance >= 0
  }
  invariant required within_limit(a: Account) {
    a.balance <= a.credit_limit
  }
  invariant required enterprise_must_be_active(a: Account) {
    a.tier == Tier.Enterprise implies a.active
  }
  operation withdraw(a: Account) when a.balance >= 10 and a.active {
    a.balance' = a.balance - 10;
  }
  operation upgrade(a: Account) when a.tier == Tier.Basic {
    a.tier' = Tier.Pro;
  }
}
"#;
    let map = r#"
archmap AccountMap using AccountS {
  origin o_acc observed via static_analysis @ "src/account.rs:1-1";
  snapshot v1 by o_acc {
    subject acc1: Account {
      balance = 50;
      credit_limit = 100;
      tier = Tier.Basic;
      active = true;
    }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;

    // 1. JSON 出力＋決定性検査（--no-cache 2 回実行でバイト一致）
    let out1 = cli(
        &ws,
        &["plan-obs", "--test-cases", "--snapshot", "v1", "--no-cache"],
    );
    assert_eq!(
        out1.exit_code, 0,
        "stderr={} stdout={}",
        out1.stderr, out1.stdout
    );
    let out2 = cli(
        &ws,
        &["plan-obs", "--test-cases", "--snapshot", "v1", "--no-cache"],
    );
    assert_eq!(
        out2.exit_code, 0,
        "stderr={} stdout={}",
        out2.stderr, out2.stdout
    );
    assert_eq!(
        out1.stdout, out2.stdout,
        "--no-cache must produce byte-exact deterministic output"
    );

    let env = parse_env(&out1)?;
    assert_eq!(env.verdict, Verdict::Established);
    let ev = load_evidence(&ws, &env);
    let cert = jget(jget(&ev, "certificates").unwrap(), "test_cases")
        .expect("missing test_cases certificate");
    assert_eq!(
        jbool(jget(cert, "evaluator_verified_all").unwrap()),
        Some(true)
    );

    let cases = jarr(jget(cert, "cases").unwrap()).expect("cases array");
    assert!(
        cases.len() >= 8,
        "expected rich boundary/enum/guard/minimal_negative/sequence suite, got {}",
        cases.len()
    );

    let categories: BTreeSet<&str> = cases
        .iter()
        .filter_map(|c| jget(c, "category").and_then(jstr))
        .collect();
    assert!(
        categories.contains("boundary_on_point"),
        "missing boundary_on_point: {categories:?}"
    );
    assert!(
        categories.contains("boundary_off_point"),
        "missing boundary_off_point: {categories:?}"
    );
    assert!(
        categories.contains("enum_partition"),
        "missing enum_partition: {categories:?}"
    );
    assert!(
        categories.contains("minimal_negative"),
        "missing minimal_negative: {categories:?}"
    );
    assert!(
        categories.contains("guard_pass"),
        "missing guard_pass: {categories:?}"
    );
    assert!(
        categories.contains("guard_reject"),
        "missing guard_reject: {categories:?}"
    );
    assert!(
        categories.contains("transition_sequence"),
        "missing transition_sequence: {categories:?}"
    );

    // 全ケースが evaluator_verified == true かつ source_anchors を保持
    for c in cases {
        assert_eq!(jbool(jget(c, "evaluator_verified").unwrap()), Some(true));
        let anchors = jarr(jget(c, "source_anchors").unwrap()).unwrap();
        assert!(
            anchors
                .iter()
                .any(|a| jstr(a) == Some("src/account.rs:1-1")),
            "expected source anchor on test case: {c:?}"
        );
    }

    // `enum_partition` が Tier の全 3 コンストラクタを網羅
    let enum_whens: String = cases
        .iter()
        .filter(|c| jget(c, "category").and_then(jstr) == Some("enum_partition"))
        .filter_map(|c| jget(c, "when").and_then(jstr))
        .collect::<Vec<_>>()
        .join(" | ");
    for ctor in ["Tier.Basic", "Tier.Pro", "Tier.Enterprise"] {
        assert!(
            enum_whens.contains(ctor),
            "enum_partition missing `{ctor}`: {enum_whens}"
        );
    }

    // `minimal_negative` が全 3 つの invariant required それぞれをちょうど 1 つだけ単独違反していること
    let mut exclusive_targets = BTreeSet::new();
    for c in cases
        .iter()
        .filter(|c| jget(c, "category").and_then(jstr) == Some("minimal_negative"))
    {
        let law_decl = jget(c, "law_decl").and_then(jstr).unwrap();
        let then_obj = jget(c, "then").unwrap();
        assert_eq!(
            jget(then_obj, "expected_verdict").and_then(jstr),
            Some("refuted")
        );
        let viols = jarr(jget(then_obj, "violated_invariants").unwrap()).unwrap();
        assert_eq!(
            viols.len(),
            1,
            "minimal_negative for `{law_decl}` must violate exactly 1 invariant, got {viols:?}"
        );
        assert_eq!(jstr(&viols[0]), Some(law_decl));
        exclusive_targets.insert(law_decl.to_owned());
    }
    assert!(
        exclusive_targets.contains("AccountLaw.non_negative_balance")
            && exclusive_targets.contains("AccountLaw.within_limit")
            && exclusive_targets.contains("AccountLaw.enterprise_must_be_active"),
        "expected minimal_negative for all 3 invariants, got {exclusive_targets:?}"
    );

    // 2. `-H` Markdown Given/When/Then テーブル出力
    let out_h = cli(
        &ws,
        &[
            "-H",
            "plan-obs",
            "--test-cases",
            "--snapshot",
            "v1",
            "--no-cache",
        ],
    );
    assert_eq!(
        out_h.exit_code, 0,
        "stderr={} stdout={}",
        out_h.stderr, out_h.stdout
    );
    assert!(
        out_h
            .stdout
            .contains("| ID | Category | Law | Given | When | Then | Observed Slots | Anchors |"),
        "human output missing Markdown Given/When/Then table header:\n{}",
        out_h.stdout
    );
    assert!(
        out_h.stdout.contains("TC-01"),
        "human output missing TC-01 row"
    );

    // 3. 未知 `--law-module` は exit 64 で拒否
    let out_bad_mod = cli(
        &ws,
        &[
            "plan-obs",
            "--test-cases",
            "--snapshot",
            "v1",
            "--law-module",
            "NoSuchLaw",
        ],
    );
    assert_eq!(
        out_bad_mod.exit_code, 64,
        "expected exit 64 for unknown --law-module: {}",
        out_bad_mod.stdout
    );

    // 4. 未観測スロットのみの Law は仮生成せず fail-closed Undetermined (exit 2)
    let ws_unobs = TempWs::new("ac6_b7_unobs")?;
    ws_unobs.write("src/account.rs", "pub struct Account;\n")?;
    ws_unobs.setup_ws(
        schema,
        r#"
law UnobsLaw using AccountS {
  invariant required within_limit(a: Account) {
    a.balance <= a.credit_limit
  }
}
"#,
        r#"
archmap UnobsMap using AccountS {
  origin o_acc observed via static_analysis @ "src/account.rs:1-1";
  snapshot v1 by o_acc {
    subject acc1: Account {
      tier = Tier.Basic;
    }
  }
}
"#,
    )?;
    let out_u = cli(
        &ws_unobs,
        &["plan-obs", "--test-cases", "--snapshot", "v1", "--no-cache"],
    );
    assert_eq!(
        out_u.exit_code, 2,
        "unobserved Law must fail-closed with exit 2: {}",
        out_u.stdout
    );
    let env_u = parse_env(&out_u)?;
    assert_eq!(env_u.verdict, Verdict::Undetermined);
    assert!(!env_u.missing_slots.is_empty());

    // 5. 無界／境界抽出不能な述語（例: 非線形乗算比較）は仮生成せず fail-closed Undetermined (exit 2)
    let ws_nl = TempWs::new("ac6_b7_nonlinear")?;
    ws_nl.write("src/account.rs", "pub struct Account;\n")?;
    ws_nl.setup_ws(
        schema,
        r#"
law NonLinearLaw using AccountS {
  invariant required prod_bound(a: Account) {
    a.balance * a.credit_limit >= 100
  }
}
"#,
        map,
    )?;
    let out_nl = cli(
        &ws_nl,
        &["plan-obs", "--test-cases", "--snapshot", "v1", "--no-cache"],
    );
    assert_eq!(
        out_nl.exit_code, 2,
        "nonlinear comparison with 0 derived cases must fail-closed exit 2: {}",
        out_nl.stdout
    );
    let env_nl = parse_env(&out_nl)?;
    assert_eq!(env_nl.verdict, Verdict::Undetermined);

    Ok(())
}

/// AC6(2) B9: `plan-obs --coverage` が未観測／ファイバー未分離を検出し、最小費用追加観測を推薦し、
/// その観測を追加すると exit 0 (`Established`) に収束すること。
#[test]
fn ac6_2_b9_coverage_diagnosis_and_min_cost_recommendation() -> TRes {
    let ws = TempWs::new("ac6_b9_coverage")?;
    ws.write(
        "src/order.rs",
        "pub struct Order { pub amount: i64, pub discount: i64 }\n",
    )?;
    let schema = r#"
schema OrderS version 1 {
  entity Order "order state" {
    amount: Z "order amount";
    discount: Z "order discount";
    audit_code: Z "expensive audit code";
  }
}
"#;
    let law = r#"
law OrderLaw using OrderS {
  invariant required amount_non_neg(o: Order) {
    o.amount >= 0
  }
  operation apply_refund(o: Order) when o.amount >= 10 {
    o.amount' = o.amount - 10;
  }
  view v_discount(o: Order): Z observe_cost 1 = o.discount;
  view v_amount(o: Order): Z observe_cost 1 = o.amount;
  expose coarse_obs(o: Order) {
    reads o.discount;
  }
  expose fine_obs(o: Order) {
    reads o.amount;
  }
}
"#;
    let map = r#"
archmap OrderMap using OrderS {
  origin o_ord observed via static_analysis @ "src/order.rs:1-1";
  origin p proposed via llm_candidate note "fault hypothesis";
  snapshot v1 by o_ord {
    subject ord1: Order {
      amount = 20;
      discount = 5;
      audit_code = 1;
    }
  }
  interpretation fault_hyp on v1 {
    branch healthy by p {
      ord1.amount = 20;
      ord1.discount = 5;
    }
    branch negative_bug by p {
      ord1.amount = -5;
      ord1.discount = 5;
    }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;

    // 1. 粗い観測 `coarse_obs` のみでは `amount` 変化が識別不能 -> exit 1 (`Refuted`) + 最小費用追加観測推薦
    let out_gap = cli(
        &ws,
        &[
            "plan-obs",
            "--coverage",
            "--snapshot",
            "v1",
            "--expose",
            "OrderLaw.coarse_obs",
            "--no-cache",
        ],
    );
    assert_eq!(
        out_gap.exit_code, 1,
        "expected exit 1 for unseparated coverage gaps: stdout={} stderr={}",
        out_gap.stdout, out_gap.stderr
    );
    let env_gap = parse_env(&out_gap)?;
    assert_eq!(env_gap.verdict, Verdict::Refuted);
    assert!(
        env_gap.findings.iter().any(|f| {
            f.code == FindingCode::Domain(DomainFindingCode::CoverageGap)
                && jget(&f.detail, "gap_kind").and_then(jstr) == Some("fiber_unseparated")
        }),
        "expected CoverageGap fiber_unseparated finding: {:?}",
        env_gap.findings
    );
    let gap_dims: BTreeSet<&str> = env_gap
        .findings
        .iter()
        .filter(|f| f.code == FindingCode::Domain(DomainFindingCode::CoverageGap))
        .filter_map(|f| jget(&f.detail, "dimension").and_then(jstr))
        .collect();
    assert!(
        gap_dims.contains("invariant"),
        "missing invariant gap: {gap_dims:?}"
    );
    assert!(
        gap_dims.contains("operation_guard"),
        "missing operation_guard gap: {gap_dims:?}"
    );
    assert!(
        gap_dims.contains("fault_hypothesis"),
        "missing fault_hypothesis gap: {gap_dims:?}"
    );

    assert!(
        !env_gap.candidates.is_empty(),
        "expected minimum-cost coverage_recommendation candidate"
    );
    assert_eq!(env_gap.candidates[0].kind, "coverage_recommendation");
    let rec_cond = jget(&env_gap.candidates[0].payload, "condition")
        .and_then(jstr)
        .expect("recommended condition string");
    assert!(
        rec_cond.contains("v_amount") || rec_cond.contains("fine_obs") || rec_cond == "ord1.amount",
        "expected recommendation to observe amount, got `{rec_cond}`"
    );

    // 2. 推薦された fine_obs を追加すると全次元が covered になり exit 0 (`Established`)
    let out_cov = cli(
        &ws,
        &[
            "plan-obs",
            "--coverage",
            "--snapshot",
            "v1",
            "--expose",
            "OrderLaw.coarse_obs",
            "--expose",
            "OrderLaw.fine_obs",
            "--no-cache",
        ],
    );
    assert_eq!(
        out_cov.exit_code, 0,
        "expected exit 0 after adding recommended expose: stdout={} stderr={}",
        out_cov.stdout, out_cov.stderr
    );
    let env_cov = parse_env(&out_cov)?;
    assert_eq!(env_cov.verdict, Verdict::Established);
    let ev_cov = load_evidence(&ws, &env_cov);
    let cert_cov = jget(jget(&ev_cov, "certificates").unwrap(), "coverage_diagnosis").unwrap();
    assert_eq!(jnat(jget(cert_cov, "gap_count").unwrap()), Some(0));
    assert_eq!(jnat(jget(cert_cov, "covered_count").unwrap()), Some(3));

    // 3. 異常系: `--change` を `--goal repair` 以外で指定 -> exit 64
    let out_bad_ch = cli(
        &ws,
        &[
            "plan-obs",
            "--coverage",
            "--snapshot",
            "v1",
            "--goal",
            "detect",
            "--change",
            "NonExistent",
        ],
    );
    assert_eq!(out_bad_ch.exit_code, 64);

    // 4. 異常系: 未観測スロットがある場合は fail-closed Undetermined (exit 2)
    let ws_miss = TempWs::new("ac6_b9_missing")?;
    ws_miss.write("src/order.rs", "pub struct Order;\n")?;
    ws_miss.setup_ws(
        schema,
        law,
        r#"
archmap MissMap using OrderS {
  origin o_ord observed via static_analysis @ "src/order.rs:1-1";
  snapshot v1 by o_ord {
    subject ord1: Order {
      discount = 5;
      audit_code = 1;
    }
  }
}
"#,
    )?;
    let out_m = cli(
        &ws_miss,
        &["plan-obs", "--coverage", "--snapshot", "v1", "--no-cache"],
    );
    assert_eq!(
        out_m.exit_code, 2,
        "unobserved coverage must exit 2: {}",
        out_m.stdout
    );
    let env_m = parse_env(&out_m)?;
    assert_eq!(env_m.verdict, Verdict::Undetermined);

    Ok(())
}

/// AC6(3) B10 & B8: `diff --impact` -> `plan-obs --test-cases --from-diff <h>` のスコープ限定・
/// `unmodeled_changed_path` 警告伝播・陳腐化検査、および `tla ingest` ->
/// `plan-obs --test-cases --from-tla <h>` の反例回帰シナリオ変換・Evaluator 独立検算。
#[test]
fn ac6_3_b10_b8_from_diff_and_from_tla_end_to_end() -> TRes {
    // --- Part A: diff --impact -> plan-obs --test-cases --from-diff ---
    let ws = TempWs::new("ac6_b10_from_diff")?;
    ws.write("src/a.rs", "pub struct ItemA { pub qty: i64 }\n")?;
    ws.write("src/b.rs", "pub struct ItemB { pub limit: i64 }\n")?;
    ws.write("src/untracked.rs", "pub fn helper() {}\n")?;
    let schema = r#"
schema DualS version 1 {
  entity ItemA "module A item" {
    qty: Z "quantity";
  }
  entity ItemB "module B item" {
    limit: Z "limit";
  }
}
"#;
    let law_a = r#"
law ModA using DualS {
  invariant required qty_non_neg(a: ItemA) {
    a.qty >= 0
  }
}
"#;
    let law_b = r#"
law ModB using DualS {
  invariant required limit_pos(b: ItemB) {
    b.limit >= 1
  }
}
"#;
    let map = r#"
archmap DualMap using DualS {
  origin o_a observed via static_analysis @ "src/a.rs:1-1";
  origin o_b observed via static_analysis @ "src/b.rs:1-1";
  snapshot v1 by o_a {
    subject a1: ItemA {
      qty = 5;
    }
    subject b1: ItemB by o_b {
      limit = 10;
    }
  }
}
"#;
    ws.write("schemas/s.atoms", schema)?;
    ws.write("laws/mod_a.law", law_a)?;
    ws.write("laws/mod_b.law", law_b)?;
    ws.write("maps/m.archmap", map)?;
    ws.write(
        "archsig.workspace",
        r#"workspace DualWs {
  root ".";
  schemas ["schemas/s.atoms"];
  laws ["laws/mod_a.law", "laws/mod_b.law"];
  maps ["maps/m.archmap"];
}
"#,
    )?;

    let out_diff = cli(
        &ws,
        &[
            "diff",
            "--impact",
            "--changed",
            "src/a.rs",
            "--changed",
            "src/untracked.rs",
        ],
    );
    assert_eq!(
        out_diff.exit_code, 0,
        "stderr={} stdout={}",
        out_diff.stderr, out_diff.stdout
    );
    let env_diff = parse_env(&out_diff)?;
    let diff_handle = env_diff.handle.clone().expect("diff handle");
    assert!(
        env_diff.findings.iter().any(|f| {
            f.code == FindingCode::Domain(DomainFindingCode::UnmodeledChangedPath)
                && jget(&f.detail, "path").and_then(jstr) == Some("src/untracked.rs")
        }),
        "diff --impact must emit unmodeled_changed_path warning: {:?}",
        env_diff.findings
    );
    let ev_diff = load_evidence(&ws, &env_diff);
    let cone = jget(jget(&ev_diff, "certificates").unwrap(), "invalidation_cone").unwrap();
    let matched = jarr(jget(cone, "matched_anchors").unwrap()).unwrap();
    let unmodeled = jarr(jget(cone, "unmodeled_paths").unwrap()).unwrap();
    assert!(matched.iter().any(|x| jstr(x) == Some("src/a.rs")));
    assert!(
        unmodeled
            .iter()
            .any(|x| jstr(x) == Some("src/untracked.rs"))
    );
    assert!(
        env_diff.next_actions.iter().any(|a| match a {
            archsig_ir::NextAction::RunCommand { command, .. } => {
                command.contains("plan-obs --test-cases --from-diff")
                    && command.contains(&diff_handle)
            }
            _ => false,
        }),
        "diff --impact next_actions missing plan-obs --test-cases --from-diff: {:?}",
        env_diff.next_actions
    );

    // `--from-diff` で ModA のみに限定され、ModB のケースが混入しないこと
    let out_tc = cli(
        &ws,
        &[
            "plan-obs",
            "--test-cases",
            "--from-diff",
            &diff_handle,
            "--snapshot",
            "v1",
            "--no-cache",
        ],
    );
    assert_eq!(
        out_tc.exit_code, 0,
        "stderr={} stdout={}",
        out_tc.stderr, out_tc.stdout
    );
    let env_tc = parse_env(&out_tc)?;
    assert_eq!(env_tc.verdict, Verdict::Established);
    assert!(
        env_tc.findings.iter().any(|f| {
            f.code == FindingCode::Domain(DomainFindingCode::UnmodeledChangedPath)
                && jget(&f.detail, "path").and_then(jstr) == Some("src/untracked.rs")
        }),
        "--from-diff must carry over unmodeled_changed_path warning"
    );
    let ev_tc = load_evidence(&ws, &env_tc);
    let cases_tc = jarr(
        jget(
            jget(jget(&ev_tc, "certificates").unwrap(), "test_cases").unwrap(),
            "cases",
        )
        .unwrap(),
    )
    .unwrap();
    assert!(!cases_tc.is_empty());
    for c in cases_tc {
        let decl = jget(c, "law_decl").and_then(jstr).unwrap();
        assert!(
            decl.starts_with("ModA."),
            "--from-diff leaked non-impacted declaration `{decl}`"
        );
    }

    // 種別不一致ハンドル（verify ハンドル）を `--from-diff` に渡すと exit 64
    let out_ver = cli(&ws, &["verify", "--snapshot", "v1"]);
    assert_eq!(out_ver.exit_code, 0);
    let ver_handle = parse_env(&out_ver)?.handle.expect("verify handle");
    let out_wrong = cli(
        &ws,
        &[
            "plan-obs",
            "--test-cases",
            "--from-diff",
            &ver_handle,
            "--snapshot",
            "v1",
        ],
    );
    assert_eq!(
        out_wrong.exit_code, 64,
        "wrong handle kind for --from-diff must exit 64: {}",
        out_wrong.stdout
    );
    // `#idx` 付き `--from-diff` は共通ゲートで exit 64 (`invalid_diff_handle`) として拒否される
    let out_with_idx = cli(
        &ws,
        &[
            "plan-obs",
            "--test-cases",
            "--from-diff",
            &format!("{diff_handle}#0"),
            "--snapshot",
            "v1",
        ],
    );
    assert_eq!(
        out_with_idx.exit_code, 64,
        "--from-diff with #idx must exit 64: {}",
        out_with_idx.stdout
    );
    assert!(
        out_with_idx.stdout.contains("invalid_diff_handle"),
        "expected invalid_diff_handle, got: {}",
        out_with_idx.stdout
    );

    // m2: `--target` と `--law-module` の矛盾は exit 64 (`conflicting_flags`)
    let out_tc_mod_conflict = cli(
        &ws,
        &[
            "plan-obs",
            "--test-cases",
            "--snapshot",
            "v1",
            "--target",
            "ModA.qty_non_neg",
            "--law-module",
            "ModB",
        ],
    );
    assert_eq!(out_tc_mod_conflict.exit_code, 64);
    let out_cov_mod_conflict = cli(
        &ws,
        &[
            "plan-obs",
            "--coverage",
            "--snapshot",
            "v1",
            "--target",
            "ModA.qty_non_neg",
            "--law-module",
            "ModB",
        ],
    );
    assert_eq!(out_cov_mod_conflict.exit_code, 64);

    // ワークスペース変更後の陳腐化ハンドルは exit 65
    ws.write("maps/m.archmap", &map.replace("qty = 5;", "qty = 6;"))?;
    let out_stale = cli(
        &ws,
        &[
            "plan-obs",
            "--test-cases",
            "--from-diff",
            &diff_handle,
            "--snapshot",
            "v1",
        ],
    );
    assert_eq!(
        out_stale.exit_code, 65,
        "stale --from-diff handle must exit 65: {}",
        out_stale.stdout
    );

    // --- Part B: tla ingest -> plan-obs --test-cases --from-tla ---
    let ws_tla = TempWs::new("ac6_b8_from_tla")?;
    ws_tla.write("src/counter.rs", "pub struct Counter { pub count: i64 }\n")?;
    let tla_schema = r#"
schema CounterS version 1 {
  entity Counter "bounded counter" {
    count: Z "current count";
  }
}
"#;
    let tla_law = r#"
law CounterLaw using CounterS {
  invariant required within_cap(c: Counter) {
    c.count <= 1
  }
  operation inc(c: Counter) when c.count >= 0 {
    c.count' = c.count + 1;
  }
}
"#;
    let tla_map = r#"
archmap CounterMap using CounterS {
  origin o_cnt observed via static_analysis @ "src/counter.rs:1-1";
  snapshot v1 by o_cnt {
    subject c1: Counter {
      count = 0;
    }
  }
}
"#;
    ws_tla.setup_ws(tla_schema, tla_law, tla_map)?;
    let out_exp = cli(
        &ws_tla,
        &[
            "tla",
            "export",
            "--law-module",
            "CounterLaw",
            "--snapshot",
            "v1",
            "--subject",
            "c1",
            "--bound",
            "count=0..3",
            "--out",
            ".archsig/tla/run1",
            "--create-parents",
        ],
    );
    assert_eq!(
        out_exp.exit_code, 0,
        "tla export failed: stderr={} stdout={}",
        out_exp.stderr, out_exp.stdout
    );

    // 3 ステップの TLC2 反例ログを作成して `tla ingest`
    let mapping_bytes = fs::read(ws_tla.root.join(".archsig/tla/run1/tla-mapping.json"))?;
    let mapping_json = parse_wire_json(&mapping_bytes)?;
    let vars_arr = jarr(jget(&mapping_json, "variables").unwrap()).unwrap();
    let tla_var = jget(&vars_arr[0], "tla_var").and_then(jstr).unwrap();
    let invs_arr = jarr(jget(&mapping_json, "invariants").unwrap()).unwrap();
    let tla_inv = jget(&invs_arr[0], "tla_invariant").and_then(jstr).unwrap();

    let tla_module = jget(&mapping_json, "module").and_then(jstr).unwrap();
    let tlc_log = format!(
        r#"TLC2 Version 2.18 of Day Month 20??
Running breadth-first search Model-Checking with fp 1
Parsing file /tmp/{tla_module}.tla
Error: Invariant {tla_inv} is violated.
Error: The behavior up to this point is:
State 1: <Initial predicate>
{tla_var} = 0

State 2: <Op_inc line 15, col 1 to line 17, col 20 of module {tla_module}>
{tla_var} = 1

State 3: <Op_inc line 15, col 1 to line 17, col 20 of module {tla_module}>
{tla_var} = 2

3 states generated, 3 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 3.
Finished in 00s at (2026-12-26 09:00:00)
"#
    );
    ws_tla.write(".archsig/tla/run1/tlc.log", &tlc_log)?;

    let out_ing = cli(
        &ws_tla,
        &[
            "tla",
            "ingest",
            "--mapping",
            ".archsig/tla/run1/tla-mapping.json",
            "--tlc-log",
            ".archsig/tla/run1/tlc.log",
            "--snapshot",
            "ce_run1",
        ],
    );
    assert_eq!(
        out_ing.exit_code, 1,
        "tla ingest counterexample should exit 1: stdout={} stderr={}",
        out_ing.stdout, out_ing.stderr
    );
    let env_ing = parse_env(&out_ing)?;
    let tla_handle = env_ing.handle.clone().expect("tla ingest handle");
    let ev_ing = load_evidence(&ws_tla, &env_ing);
    let tla_cert = jget(jget(&ev_ing, "certificates").unwrap(), "tla_ingest").unwrap();
    let trace_steps = jarr(jget(tla_cert, "trace_steps").unwrap()).expect("trace_steps persisted");
    assert_eq!(trace_steps.len(), 3, "expected 3 TLC trace steps");

    let out_from_tla = cli(
        &ws_tla,
        &[
            "plan-obs",
            "--test-cases",
            "--from-tla",
            &tla_handle,
            "--no-cache",
        ],
    );
    assert_eq!(
        out_from_tla.exit_code, 0,
        "plan-obs --test-cases --from-tla failed: stdout={} stderr={}",
        out_from_tla.stdout, out_from_tla.stderr
    );
    let env_ft = parse_env(&out_from_tla)?;
    assert_eq!(env_ft.verdict, Verdict::Established);
    let ev_ft = load_evidence(&ws_tla, &env_ft);
    let ft_cert = jget(jget(&ev_ft, "certificates").unwrap(), "test_cases").unwrap();
    assert_eq!(
        jbool(jget(ft_cert, "evaluator_verified_all").unwrap()),
        Some(true)
    );
    let ft_cases = jarr(jget(ft_cert, "cases").unwrap()).unwrap();
    assert_eq!(ft_cases.len(), 1);
    assert_eq!(
        jget(&ft_cases[0], "category").and_then(jstr),
        Some("tla_counterexample_regression")
    );
    assert_eq!(
        jbool(jget(&ft_cases[0], "evaluator_verified").unwrap()),
        Some(true)
    );
    let when_str = jget(&ft_cases[0], "when").and_then(jstr).unwrap();
    assert!(
        when_str.contains("Step 2") && when_str.contains("Step 3"),
        "expected multi-step trace in `when`, got `{when_str}`"
    );

    // 誤ハンドル種別（verify ハンドル）を `--from-tla` に渡すと exit 64
    let out_v2 = cli(&ws_tla, &["verify", "--snapshot", "v1"]);
    assert_eq!(out_v2.exit_code, 0);
    let v2_handle = parse_env(&out_v2)?.handle.expect("verify handle");
    let out_bad_tla = cli(
        &ws_tla,
        &["plan-obs", "--test-cases", "--from-tla", &v2_handle],
    );
    assert_eq!(
        out_bad_tla.exit_code, 64,
        "wrong handle kind for --from-tla must exit 64: {}",
        out_bad_tla.stdout
    );

    // M4: `--from-tla` と `--snapshot` / `--law-module` の併用は exit 64 (`conflicting_flags`)
    let out_conflict = cli(
        &ws_tla,
        &[
            "plan-obs",
            "--test-cases",
            "--from-tla",
            &tla_handle,
            "--law-module",
            "NoSuchLaw",
            "--snapshot",
            "no_such_snap",
        ],
    );
    assert_eq!(
        out_conflict.exit_code, 64,
        "M4: --from-tla combined with --law-module/--snapshot must exit 64: {}",
        out_conflict.stdout
    );

    Ok(())
}

/// R1 敵対的監査の回帰テスト（M1・M2・M3・M5・m2）。
#[test]
fn r1_audit_regressions_m1_m2_m3_m5_and_minors() -> TRes {
    // --- M2: 操作の事後違反ケース（transition_sequence）が正常な事前状態を fail 具体例へ混入させない ---
    let ws_m2 = TempWs::new("r1_m2_coverage_static")?;
    ws_m2.write("src/acc.rs", "pub struct Account { pub balance: i64 }\n")?;
    ws_m2.setup_ws(
        r#"
schema AccS version 1 {
  entity Account "account" {
    balance: Z "balance";
  }
}
"#,
        r#"
law AccL using AccS {
  invariant required cap(a: Account) {
    a.balance <= 0
  }
  operation inc(a: Account) {
    a.balance' = a.balance + 1;
  }
}
"#,
        r#"
archmap AccM using AccS {
  origin o observed via static_analysis @ "src/acc.rs:1-1";
  snapshot v1 by o {
    subject acc1: Account {
      balance = 0;
    }
  }
}
"#,
    )?;
    let out_m2 = cli(
        &ws_m2,
        &[
            "plan-obs",
            "--coverage",
            "--snapshot",
            "v1",
            "--expose",
            "acc1.balance",
            "--no-cache",
        ],
    );
    assert_eq!(
        out_m2.exit_code, 0,
        "M2: full observation on acc1.balance must be Established (exit 0), not false Refuted: {}",
        out_m2.stdout
    );
    assert_eq!(parse_env(&out_m2)?.verdict, Verdict::Established);

    // --- M3a: 非線形不変条件のみ（fiber_unseparated == 0）は偽 Refuted (exit 1) ではなく Undetermined (exit 2) ---
    let ws_m3a = TempWs::new("r1_m3a_nonlinear_cov")?;
    ws_m3a.write("src/acc.rs", "pub struct Account;\n")?;
    ws_m3a.setup_ws(
        r#"
schema NlS version 1 {
  entity Pair "pair" {
    x: Z "x";
    y: Z "y";
  }
}
"#,
        r#"
law NlL using NlS {
  invariant required prod_ok(p: Pair) {
    p.x * p.y >= 10
  }
}
"#,
        r#"
archmap NlM using NlS {
  origin o observed via static_analysis @ "src/acc.rs:1-1";
  snapshot v1 by o {
    subject p1: Pair { x = 5; y = 5; }
  }
}
"#,
    )?;
    let out_m3a = cli(
        &ws_m3a,
        &["plan-obs", "--coverage", "--snapshot", "v1", "--no-cache"],
    );
    assert_eq!(
        out_m3a.exit_code, 2,
        "M3a: untested_boundary without fiber_unseparated must exit 2 (Undetermined): {}",
        out_m3a.stdout
    );
    assert_eq!(parse_env(&out_m3a)?.verdict, Verdict::Undetermined);

    // --- M3b: ガードなし操作のみのモジュール（items.is_empty()）は exit 70 ではなく exit 2 (Undetermined) ---
    let ws_m3b = TempWs::new("r1_m3b_op_only_cov")?;
    ws_m3b.write("src/acc.rs", "pub struct Box;\n")?;
    ws_m3b.setup_ws(
        r#"
schema OpS version 1 {
  entity Box "box" { x: Z "x"; }
}
"#,
        r#"
law OpOnly using OpS {
  operation bump(b: Box) { b.x' = b.x + 1; }
}
"#,
        r#"
archmap OpM using OpS {
  origin o observed via static_analysis @ "src/acc.rs:1-1";
  snapshot v1 by o {
    subject b1: Box { x = 0; }
  }
}
"#,
    )?;
    let out_m3b = cli(
        &ws_m3b,
        &[
            "plan-obs",
            "--coverage",
            "--snapshot",
            "v1",
            "--law-module",
            "OpOnly",
            "--no-cache",
        ],
    );
    assert_eq!(
        out_m3b.exit_code, 2,
        "M3b: empty coverage items must exit 2 (Undetermined), never exit 70: {}",
        out_m3b.stdout
    );
    assert_eq!(parse_env(&out_m3b)?.verdict, Verdict::Undetermined);

    // --- M5: 負係数線形比較 `100 - a.balance >= 0` で off-point (101) と minimal_negative が正しく生成される ---
    let ws_m5 = TempWs::new("r1_m5_neg_coeff")?;
    ws_m5.write("src/acc.rs", "pub struct Account;\n")?;
    ws_m5.setup_ws(
        r#"
schema NegS version 1 {
  entity Account "account" {
    balance: Z "balance";
  }
}
"#,
        r#"
law NegL using NegS {
  invariant required cap(a: Account) {
    100 - a.balance >= 0
  }
}
"#,
        r#"
archmap NegM using NegS {
  origin o observed via static_analysis @ "src/acc.rs:1-1";
  snapshot v1 by o {
    subject acc1: Account { balance = 50; }
  }
}
"#,
    )?;
    let out_m5 = cli(
        &ws_m5,
        &["plan-obs", "--test-cases", "--snapshot", "v1", "--no-cache"],
    );
    assert_eq!(
        out_m5.exit_code, 0,
        "stderr={} stdout={}",
        out_m5.stderr, out_m5.stdout
    );
    let env_m5 = parse_env(&out_m5)?;
    let ev_m5 = load_evidence(&ws_m5, &env_m5);
    let cases_m5 = jarr(
        jget(
            jget(jget(&ev_m5, "certificates").unwrap(), "test_cases").unwrap(),
            "cases",
        )
        .unwrap(),
    )
    .unwrap();
    let has_off_101 = cases_m5.iter().any(|c| {
        jget(c, "category").and_then(jstr) == Some("boundary_off_point")
            && jget(c, "when").and_then(jstr) == Some("set acc1.balance = 101")
            && jget(jget(c, "then").unwrap(), "expected_verdict").and_then(jstr) == Some("refuted")
    });
    assert!(
        has_off_101,
        "M5: expected boundary_off_point at acc1.balance = 101 (refuted), got: {cases_m5:?}"
    );
    let has_min_neg = cases_m5
        .iter()
        .any(|c| jget(c, "category").and_then(jstr) == Some("minimal_negative"));
    assert!(
        has_min_neg,
        "M5: expected minimal_negative for 100 - a.balance >= 0"
    );

    // --- M1: `--from-tla` で `bound_exceeded` と未再現 `deadlock_found` は fail-closed Undetermined (exit 2) ---
    let ws_m1 = TempWs::new("r1_m1_tla_fail_closed")?;
    ws_m1.write("src/c.rs", "pub struct Counter;\n")?;
    ws_m1.setup_ws(
        r#"
schema CntS version 1 {
  entity Counter "counter" {
    count: Z "count";
  }
}
"#,
        r#"
law CntL using CntS {
  invariant required non_neg(c: Counter) {
    c.count >= 0
  }
  operation advance(c: Counter) when c.count < 2 {
    c.count' = c.count + 1;
  }
}
"#,
        r#"
archmap CntM using CntS {
  origin o observed via static_analysis @ "src/c.rs:1-1";
  snapshot v1 by o {
    subject c1: Counter { count = 0; }
  }
}
"#,
    )?;
    let out_exp = cli(
        &ws_m1,
        &[
            "tla",
            "export",
            "--law-module",
            "CntL",
            "--snapshot",
            "v1",
            "--subject",
            "c1",
            "--bound",
            "count=0..2",
            "--out",
            ".archsig/tla/r1",
            "--create-parents",
        ],
    );
    assert_eq!(out_exp.exit_code, 0, "tla export: {}", out_exp.stdout);
    let mbytes = fs::read(ws_m1.root.join(".archsig/tla/r1/tla-mapping.json"))?;
    let mjson = parse_wire_json(&mbytes)?;
    let tvar = jget(
        &jarr(jget(&mjson, "variables").unwrap()).unwrap()[0],
        "tla_var",
    )
    .and_then(jstr)
    .unwrap();
    let tmod = jget(&mjson, "module").and_then(jstr).unwrap();

    // 1. TypeOK bound_exceeded -> tla ingest exit 2 -> --from-tla MUST exit 2 (Undetermined)
    let log_be = format!(
        r#"TLC2 Version 2.18 of Day Month 20??
Running breadth-first search Model-Checking with fp 1
Parsing file /tmp/{tmod}.tla
Error: Invariant TypeOK is violated.
Error: The behavior up to this point is:
State 1: <Initial predicate>
{tvar} = 0

State 2: <Op_advance line 10, col 1 to line 12, col 10 of module {tmod}>
{tvar} = 3

2 states generated, 2 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 2.
Finished in 00s at (2026-12-26 09:00:00)
"#
    );
    ws_m1.write(".archsig/tla/r1/be.log", &log_be)?;
    let ing_be = cli(
        &ws_m1,
        &[
            "tla",
            "ingest",
            "--mapping",
            ".archsig/tla/r1/tla-mapping.json",
            "--tlc-log",
            ".archsig/tla/r1/be.log",
            "--snapshot",
            "ce_be",
        ],
    );
    assert_eq!(
        ing_be.exit_code, 2,
        "bound_exceeded ingest: {}",
        ing_be.stdout
    );
    let h_be = parse_env(&ing_be)?.handle.expect("bound_exceeded handle");
    let out_be = cli(
        &ws_m1,
        &[
            "plan-obs",
            "--test-cases",
            "--from-tla",
            &h_be,
            "--no-cache",
        ],
    );
    assert_eq!(
        out_be.exit_code, 2,
        "M1: bound_exceeded --from-tla must fail-closed exit 2: {}",
        out_be.stdout
    );
    assert_eq!(parse_env(&out_be)?.verdict, Verdict::Undetermined);

    // 2. deadlock_found on state where guard IS false (`count = 2`, `step` requires `count < 2`) -> verified Established (exit 0)
    let log_dl_ok = format!(
        r#"TLC2 Version 2.18 of Day Month 20??
Running breadth-first search Model-Checking with fp 1
Parsing file /tmp/{tmod}.tla
Error: Deadlock reached.
Error: The behavior up to this point is:
State 1: <Initial predicate>
{tvar} = 0

State 2: <Op_advance line 10, col 1 to line 12, col 10 of module {tmod}>
{tvar} = 2

2 states generated, 2 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 2.
Finished in 00s at (2026-12-26 09:00:00)
"#
    );
    ws_m1.write(".archsig/tla/r1/dl_ok.log", &log_dl_ok)?;
    let ing_dl_ok = cli(
        &ws_m1,
        &[
            "tla",
            "ingest",
            "--mapping",
            ".archsig/tla/r1/tla-mapping.json",
            "--tlc-log",
            ".archsig/tla/r1/dl_ok.log",
            "--snapshot",
            "ce_dl_ok",
        ],
    );
    assert_eq!(
        ing_dl_ok.exit_code, 1,
        "deadlock ingest: {}",
        ing_dl_ok.stdout
    );
    let h_dl_ok = parse_env(&ing_dl_ok)?.handle.expect("dl_ok handle");
    let out_dl_ok = cli(
        &ws_m1,
        &[
            "plan-obs",
            "--test-cases",
            "--from-tla",
            &h_dl_ok,
            "--no-cache",
        ],
    );
    assert_eq!(
        out_dl_ok.exit_code, 0,
        "M1: independently verified deadlock must succeed (exit 0): {}",
        out_dl_ok.stdout
    );

    // 3. deadlock_found on state where guard is STILL true (`count = 1`, `step` is still enabled!) -> fail-closed Undetermined (exit 2)
    let log_dl_false = format!(
        r#"TLC2 Version 2.18 of Day Month 20??
Running breadth-first search Model-Checking with fp 1
Parsing file /tmp/{tmod}.tla
Error: Deadlock reached.
Error: The behavior up to this point is:
State 1: <Initial predicate>
{tvar} = 0

State 2: <Op_advance line 10, col 1 to line 12, col 10 of module {tmod}>
{tvar} = 1

2 states generated, 2 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 2.
Finished in 00s at (2026-12-26 09:00:00)
"#
    );
    ws_m1.write(".archsig/tla/r1/dl_false.log", &log_dl_false)?;
    let ing_dl_false = cli(
        &ws_m1,
        &[
            "tla",
            "ingest",
            "--mapping",
            ".archsig/tla/r1/tla-mapping.json",
            "--tlc-log",
            ".archsig/tla/r1/dl_false.log",
            "--snapshot",
            "ce_dl_false",
        ],
    );
    assert_eq!(ing_dl_false.exit_code, 1);
    let h_dl_false = parse_env(&ing_dl_false)?.handle.expect("dl_false handle");
    let out_dl_false = cli(
        &ws_m1,
        &[
            "plan-obs",
            "--test-cases",
            "--from-tla",
            &h_dl_false,
            "--no-cache",
        ],
    );
    assert_eq!(
        out_dl_false.exit_code, 2,
        "M1: unverified deadlock (enabled op remains) must fail-closed exit 2: {}",
        out_dl_false.stdout
    );
    assert_eq!(parse_env(&out_dl_false)?.verdict, Verdict::Undetermined);

    // --- m2: `--target` と `--law-module` の整合ケース ---
    let out_m2_conflict = cli(
        &ws_m1,
        &[
            "plan-obs",
            "--test-cases",
            "--snapshot",
            "v1",
            "--target",
            "CntL.non_neg",
            "--law-module",
            "CntL",
            "--no-cache",
        ],
    );
    assert_eq!(out_m2_conflict.exit_code, 0);

    Ok(())
}

/// R2 敵対的監査の回帰テスト（M1: 継承スナップショット別主体違反での偽 Established 防止、
/// M2: スカラー引数操作を含むデッドロック検証の fail-closed、
/// M3: 別不変条件の既存違反下での単一不変条件 pass/fail 分離と fiber_unseparated 検出）。
#[test]
fn r2_audit_regressions_m1_m2_m3() -> TRes {
    // --- R2 M1: `v1` に既存違反主体 `c2` があっても、`c1_ce` 自身が違反していなければ --from-tla は fail-closed exit 2 ---
    let ws_m1 = TempWs::new("r2_m1_inherited_subject")?;
    ws_m1.write("src/c.rs", "pub struct Counter;\n")?;
    ws_m1.setup_ws(
        r#"
schema CntS version 1 {
  entity Counter "counter" {
    count: Z "count";
  }
}
"#,
        r#"
law CntL using CntS {
  invariant required within_cap(c: Counter) {
    c.count <= 1
  }
  operation inc(c: Counter) when c.count >= 0 {
    c.count' = c.count + 1;
  }
}
"#,
        r#"
archmap CntM using CntS {
  origin o observed via static_analysis @ "src/c.rs:1-1";
  snapshot v1 by o {
    subject c1: Counter { count = 0; }
    subject c2: Counter { count = 5; }
  }
}
"#,
    )?;
    let out_exp = cli(
        &ws_m1,
        &[
            "tla",
            "export",
            "--law-module",
            "CntL",
            "--snapshot",
            "v1",
            "--subject",
            "c1",
            "--bound",
            "count=0..3",
            "--out",
            ".archsig/tla/r2m1",
            "--create-parents",
        ],
    );
    assert_eq!(out_exp.exit_code, 0, "tla export: {}", out_exp.stdout);
    let mbytes = fs::read(ws_m1.root.join(".archsig/tla/r2m1/tla-mapping.json"))?;
    let mjson = parse_wire_json(&mbytes)?;
    let tvar = jget(
        &jarr(jget(&mjson, "variables").unwrap()).unwrap()[0],
        "tla_var",
    )
    .and_then(jstr)
    .unwrap();
    let tinv = jget(
        &jarr(jget(&mjson, "invariants").unwrap()).unwrap()[0],
        "tla_invariant",
    )
    .and_then(jstr)
    .unwrap();
    let tmod = jget(&mjson, "module").and_then(jstr).unwrap();

    // `c1_ce.count = 0`（`within_cap` を破っていない）を TLC 反例として ingest
    let log_fake = format!(
        r#"TLC2 Version 2.18 of Day Month 20??
Running breadth-first search Model-Checking with fp 1
Parsing file /tmp/{tmod}.tla
Error: Invariant {tinv} is violated.
Error: The behavior up to this point is:
State 1: <Initial predicate>
{tvar} = 0

2 states generated, 1 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 1.
Finished in 00s at (2026-12-26 09:00:00)
"#
    );
    ws_m1.write(".archsig/tla/r2m1/fake.log", &log_fake)?;
    let ing_fake = cli(
        &ws_m1,
        &[
            "tla",
            "ingest",
            "--mapping",
            ".archsig/tla/r2m1/tla-mapping.json",
            "--tlc-log",
            ".archsig/tla/r2m1/fake.log",
            "--snapshot",
            "ce_fake",
        ],
    );
    assert_eq!(ing_fake.exit_code, 1, "ingest: {}", ing_fake.stdout);
    let h_fake = parse_env(&ing_fake)?.handle.expect("handle");
    let out_m1 = cli(
        &ws_m1,
        &[
            "plan-obs",
            "--test-cases",
            "--from-tla",
            &h_fake,
            "--no-cache",
        ],
    );
    assert_eq!(
        out_m1.exit_code, 2,
        "R2 M1: unrelated inherited subject c2 violation must not verify c1_ce: {}",
        out_m1.stdout
    );
    assert_eq!(parse_env(&out_m1)?.verdict, Verdict::Undetermined);

    // --- R2 M2: スカラー引数操作があるエンティティでの deadlock_found は黙殺せず fail-closed exit 2 ---
    let ws_m2 = TempWs::new("r2_m2_scalar_op_deadlock")?;
    ws_m2.write("src/c.rs", "pub struct Counter;\n")?;
    ws_m2.setup_ws(
        r#"
schema CntS version 1 {
  entity Counter "counter" {
    count: Z "count";
  }
}
"#,
        r#"
law CntL using CntS {
  invariant required non_neg(c: Counter) {
    c.count >= 0
  }
  operation reset(c: Counter) when c.count < 0 {
    c.count' = 0;
  }
  operation add(c: Counter, delta: Z) when c.count + delta <= 5 {
    c.count' = c.count + delta;
  }
}
"#,
        r#"
archmap CntM using CntS {
  origin o observed via static_analysis @ "src/c.rs:1-1";
  snapshot v1 by o {
    subject c1: Counter { count = 1; }
  }
}
"#,
    )?;
    let out_exp2 = cli(
        &ws_m2,
        &[
            "tla",
            "export",
            "--law-module",
            "CntL",
            "--snapshot",
            "v1",
            "--subject",
            "c1",
            "--bound",
            "count=0..5",
            "--param",
            "add.delta=1..2",
            "--out",
            ".archsig/tla/r2m2",
            "--create-parents",
        ],
    );
    assert_eq!(out_exp2.exit_code, 0, "tla export: {}", out_exp2.stdout);
    let mbytes2 = fs::read(ws_m2.root.join(".archsig/tla/r2m2/tla-mapping.json"))?;
    let mjson2 = parse_wire_json(&mbytes2)?;
    let tvar2 = jget(
        &jarr(jget(&mjson2, "variables").unwrap()).unwrap()[0],
        "tla_var",
    )
    .and_then(jstr)
    .unwrap();
    let tmod2 = jget(&mjson2, "module").and_then(jstr).unwrap();
    let log_dl2 = format!(
        r#"TLC2 Version 2.18 of Day Month 20??
Running breadth-first search Model-Checking with fp 1
Parsing file /tmp/{tmod2}.tla
Error: Deadlock reached.
Error: The behavior up to this point is:
State 1: <Initial predicate>
{tvar2} = 1

1 states generated, 1 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 1.
Finished in 00s at (2026-12-26 09:00:00)
"#
    );
    ws_m2.write(".archsig/tla/r2m2/dl.log", &log_dl2)?;
    let ing_dl2 = cli(
        &ws_m2,
        &[
            "tla",
            "ingest",
            "--mapping",
            ".archsig/tla/r2m2/tla-mapping.json",
            "--tlc-log",
            ".archsig/tla/r2m2/dl.log",
            "--snapshot",
            "ce_dl2",
        ],
    );
    assert_eq!(ing_dl2.exit_code, 1, "ingest: {}", ing_dl2.stdout);
    let h_dl2 = parse_env(&ing_dl2)?.handle.expect("handle");
    let out_m2 = cli(
        &ws_m2,
        &[
            "plan-obs",
            "--test-cases",
            "--from-tla",
            &h_dl2,
            "--no-cache",
        ],
    );
    assert_eq!(
        out_m2.exit_code, 2,
        "R2 M2: scalar-parameterized operation must not be silently skipped during deadlock verification: {}",
        out_m2.stdout
    );
    assert_eq!(parse_env(&out_m2)?.verdict, Verdict::Undetermined);

    // --- R2 M3: 別エンティティの不変条件違反がスナップショット上にあっても、対象不変条件の fiber_unseparated を正しく検出 ---
    let ws_m3 = TempWs::new("r2_m3_cov_existing_other_violation")?;
    ws_m3.write("src/dom.rs", "pub struct Dom;\n")?;
    ws_m3.setup_ws(
        r#"
schema DualDom version 1 {
  entity Account "account" {
    balance: Z "balance";
    tag: Z "coarse tag";
  }
  entity Order "order" {
    amount: Z "amount";
  }
}
"#,
        r#"
law DualDomL using DualDom {
  invariant required acc_non_neg(a: Account) {
    a.balance >= 0
  }
  invariant required ord_non_neg(o: Order) {
    o.amount >= 0
  }
  expose coarse_tag(a: Account) {
    reads a.tag;
  }
}
"#,
        r#"
archmap DualDomM using DualDom {
  origin o observed via static_analysis @ "src/dom.rs:1-1";
  snapshot v1 by o {
    subject acc1: Account { balance = 50; tag = 1; }
    subject ord1: Order { amount = -5; }
  }
}
"#,
    )?;
    let out_m3 = cli(
        &ws_m3,
        &[
            "plan-obs",
            "--coverage",
            "--snapshot",
            "v1",
            "--expose",
            "DualDomL.coarse_tag",
            "--no-cache",
        ],
    );
    assert_eq!(
        out_m3.exit_code, 1,
        "R2 M3: existing violation on Order must not mask Account fiber_unseparated: {}",
        out_m3.stdout
    );
    let env_m3 = parse_env(&out_m3)?;
    assert_eq!(env_m3.verdict, Verdict::Refuted);
    assert!(
        env_m3.findings.iter().any(|f| {
            f.code == FindingCode::Domain(DomainFindingCode::CoverageGap)
                && jget(&f.detail, "target").and_then(jstr) == Some("DualDomL.acc_non_neg")
                && jget(&f.detail, "gap_kind").and_then(jstr) == Some("fiber_unseparated")
        }),
        "R2 M3: expected fiber_unseparated on DualDomL.acc_non_neg: {:?}",
        env_m3.findings
    );

    Ok(())
}

/// R3 敵対的監査の回帰テスト（M1: `let`/`match` 束縛、M2: 同一エンティティ複数 subject 分離）。
#[test]
fn r3_audit_regressions_m1_m2() -> TRes {
    // --- R3 M1a: `let` 束縛を含む不変条件でクラッシュせず具体境界点（100 / 101）を導出 ---
    let ws_let = TempWs::new("r3_m1a_let_binding")?;
    ws_let.write("src/acc.rs", "pub struct Account;\n")?;
    ws_let.setup_ws(
        r#"
schema LetS version 1 {
  entity Account "account" {
    balance: Z "balance";
    credit_limit: Z "credit limit";
    tag: Z "coarse tag";
  }
}
"#,
        r#"
law LetL using LetS {
  invariant required cap(a: Account) {
    let lim = a.credit_limit in a.balance <= lim
  }
  expose coarse(a: Account) {
    reads a.tag;
  }
}
"#,
        r#"
archmap LetM using LetS {
  origin o observed via static_analysis @ "src/acc.rs:1-1";
  snapshot v1 by o {
    subject acc1: Account { balance = 50; credit_limit = 100; tag = 1; }
  }
}
"#,
    )?;
    let out_let_tc = cli(
        &ws_let,
        &["plan-obs", "--test-cases", "--snapshot", "v1", "--no-cache"],
    );
    assert_eq!(
        out_let_tc.exit_code, 0,
        "R3 M1a: let-bound invariant must not crash with exit 65: stdout={} stderr={}",
        out_let_tc.stdout, out_let_tc.stderr
    );
    let env_let_tc = parse_env(&out_let_tc)?;
    assert_eq!(env_let_tc.verdict, Verdict::Established);
    let ev_let = load_evidence(&ws_let, &env_let_tc);
    let let_cases = jarr(
        jget(
            jget(jget(&ev_let, "certificates").unwrap(), "test_cases").unwrap(),
            "cases",
        )
        .unwrap(),
    )
    .unwrap();
    assert!(
        let_cases.iter().any(|c| {
            jget(c, "when").and_then(jstr) == Some("set acc1.balance = 100")
                && jget(c, "then")
                    .and_then(|t| jget(t, "expected_verdict"))
                    .and_then(jstr)
                    == Some("established")
        }),
        "R3 M1a: expected on-point acc1.balance = 100 (established), got: {let_cases:?}"
    );
    assert!(
        let_cases.iter().any(|c| {
            jget(c, "when").and_then(jstr) == Some("set acc1.balance = 101")
                && jget(c, "then")
                    .and_then(|t| jget(t, "expected_verdict"))
                    .and_then(jstr)
                    == Some("refuted")
        }),
        "R3 M1a: expected off-point acc1.balance = 101 (refuted), got: {let_cases:?}"
    );

    let out_let_cov = cli(
        &ws_let,
        &[
            "plan-obs",
            "--coverage",
            "--snapshot",
            "v1",
            "--expose",
            "LetL.coarse",
            "--no-cache",
        ],
    );
    assert_eq!(
        out_let_cov.exit_code, 1,
        "R3 M1a: --coverage on let-bound invariant must detect fiber_unseparated (exit 1): {}",
        out_let_cov.stdout
    );

    // --- R3 M1b: パターン束縛を持つ `match` アームでクラッシュせず fail-closed (exit 2) ---
    let ws_match = TempWs::new("r3_m1b_match_binding")?;
    ws_match.write("src/acc.rs", "pub struct Account;\n")?;
    ws_match.setup_ws(
        r#"
schema MatchS version 1 {
  entity Account "account" {
    balance: Z "balance";
    opt_limit: Option<Z> "optional limit";
    tag: Z "coarse tag";
  }
}
"#,
        r#"
law MatchL using MatchS {
  invariant required opt_cap(a: Account) {
    match a.opt_limit {
      some(lim) => a.balance <= lim;
      none => true;
    }
  }
  expose coarse(a: Account) {
    reads a.tag;
  }
}
"#,
        r#"
archmap MatchM using MatchS {
  origin o observed via static_analysis @ "src/acc.rs:1-1";
  snapshot v1 by o {
    subject acc1: Account { balance = 50; opt_limit = some(100); tag = 1; }
  }
}
"#,
    )?;
    let out_match_tc = cli(
        &ws_match,
        &["plan-obs", "--test-cases", "--snapshot", "v1", "--no-cache"],
    );
    assert_eq!(
        out_match_tc.exit_code, 2,
        "R3 M1b: match pattern binding must fail closed as Undetermined (exit 2), not exit 65: stdout={} stderr={}",
        out_match_tc.stdout, out_match_tc.stderr
    );
    assert_eq!(parse_env(&out_match_tc)?.verdict, Verdict::Undetermined);

    let out_match_cov = cli(
        &ws_match,
        &[
            "plan-obs",
            "--coverage",
            "--snapshot",
            "v1",
            "--expose",
            "MatchL.coarse",
            "--no-cache",
        ],
    );
    assert_eq!(
        out_match_cov.exit_code, 2,
        "R3 M1b: --coverage on pattern-bound match must fail closed as Undetermined (exit 2), not exit 65: {}",
        out_match_cov.stdout
    );

    // --- R3 M2: 同一エンティティの別 subject (`acc2`) が違反中でも `acc1` の境界・最小ネガティブ・coverage が汚染されない ---
    let ws_same = TempWs::new("r3_m2_same_entity_other_subject")?;
    ws_same.write("src/acc.rs", "pub struct Account;\n")?;
    ws_same.setup_ws(
        r#"
schema SameEntS version 1 {
  entity Account "account" {
    balance: Z "balance";
    tag: Z "coarse tag";
  }
}
"#,
        r#"
law SameEntL using SameEntS {
  invariant required non_neg(a: Account) {
    a.balance >= 0
  }
  expose coarse_tag(a: Account) {
    reads a.tag;
  }
}
"#,
        r#"
archmap SameEntM using SameEntS {
  origin o observed via static_analysis @ "src/acc.rs:1-1";
  snapshot v1 by o {
    subject acc1: Account { balance = 50; tag = 1; }
    subject acc2: Account { balance = -5; tag = 2; }
  }
}
"#,
    )?;
    let out_same_tc = cli(
        &ws_same,
        &["plan-obs", "--test-cases", "--snapshot", "v1", "--no-cache"],
    );
    assert_eq!(
        out_same_tc.exit_code, 0,
        "R3 M2: test-cases failed: {}",
        out_same_tc.stdout
    );
    let env_same_tc = parse_env(&out_same_tc)?;
    let ev_same_tc = load_evidence(&ws_same, &env_same_tc);
    let same_cases = jarr(
        jget(
            jget(jget(&ev_same_tc, "certificates").unwrap(), "test_cases").unwrap(),
            "cases",
        )
        .unwrap(),
    )
    .unwrap();
    assert!(
        same_cases.iter().any(|c| {
            jget(c, "category").and_then(jstr) == Some("boundary_on_point")
                && jget(c, "when").and_then(jstr) == Some("set acc1.balance = 0")
                && jget(c, "then")
                    .and_then(|t| jget(t, "expected_verdict"))
                    .and_then(jstr)
                    == Some("established")
        }),
        "R3 M2: acc1.balance = 0 must be established regardless of acc2 violation: {same_cases:?}"
    );
    assert!(
        same_cases.iter().any(|c| {
            jget(c, "category").and_then(jstr) == Some("minimal_negative")
                && jget(c, "when").and_then(jstr) == Some("mutate acc1.balance = -1")
                && jget(c, "then")
                    .and_then(|t| jget(t, "expected_verdict"))
                    .and_then(jstr)
                    == Some("refuted")
        }),
        "R3 M2: minimal_negative must isolate acc1.balance = -1 (not 0): {same_cases:?}"
    );

    let out_same_cov = cli(
        &ws_same,
        &[
            "plan-obs",
            "--coverage",
            "--snapshot",
            "v1",
            "--expose",
            "SameEntL.coarse_tag",
            "--no-cache",
        ],
    );
    assert_eq!(
        out_same_cov.exit_code, 1,
        "R3 M2: --coverage must detect fiber_unseparated (exit 1), not untested_boundary (exit 2): {}",
        out_same_cov.stdout
    );
    let env_same_cov = parse_env(&out_same_cov)?;
    assert_eq!(env_same_cov.verdict, Verdict::Refuted);
    assert!(
        env_same_cov.findings.iter().any(|f| {
            f.code == FindingCode::Domain(DomainFindingCode::CoverageGap)
                && jget(&f.detail, "target").and_then(jstr) == Some("SameEntL.non_neg")
                && jget(&f.detail, "gap_kind").and_then(jstr) == Some("fiber_unseparated")
        }),
        "R3 M2: expected fiber_unseparated on SameEntL.non_neg: {:?}",
        env_same_cov.findings
    );

    Ok(())
}

/// R4 敵対的監査の回帰テスト（M1: Case A 自己参照/非線形 RHS・線形自己参照・`let` 束縛陳腐化、Minor 3）。
#[test]
fn r4_audit_regressions_m1_and_minors() -> TRes {
    // --- R4 M1 再現例 1: 非線形自己参照 `i.x == i.x * i.x` は偽境界を生成せず fail-closed (exit 2) ---
    let ws_quad = TempWs::new("r4_m1_nonlinear_self_ref")?;
    ws_quad.write("src/item.rs", "pub struct Item;\n")?;
    ws_quad.setup_ws(
        r#"
schema QuadS version 1 {
  entity Item "item" {
    x: Z "value";
  }
}
"#,
        r#"
law QuadL using QuadS {
  invariant required quad(i: Item) {
    i.x == i.x * i.x
  }
}
"#,
        r#"
archmap QuadM using QuadS {
  origin o observed via static_analysis @ "src/item.rs:1-1";
  snapshot v1 by o {
    subject i1: Item { x = 3; }
  }
}
"#,
    )?;
    let out_quad = cli(
        &ws_quad,
        &["plan-obs", "--test-cases", "--snapshot", "v1", "--no-cache"],
    );
    assert_eq!(
        out_quad.exit_code, 2,
        "R4 M1 repro 1: nonlinear `i.x == i.x * i.x` must fail closed as Undetermined (exit 2): {}",
        out_quad.stdout
    );
    assert_eq!(parse_env(&out_quad)?.verdict, Verdict::Undetermined);

    // --- R4 M1 再現例 2: 線形自己参照 `i.x <= 10 - i.x` は真の境界 x=5 / x=6 を導出し coverage も fiber_unseparated ---
    let ws_half = TempWs::new("r4_m1_affine_self_ref")?;
    ws_half.write("src/item.rs", "pub struct Item;\n")?;
    ws_half.setup_ws(
        r#"
schema HalfS version 1 {
  entity Item "item" {
    x: Z "value";
    tag: Z "coarse tag";
  }
}
"#,
        r#"
law HalfL using HalfS {
  invariant required half(i: Item) {
    i.x <= 10 - i.x
  }
  expose coarse(i: Item) {
    reads i.tag;
  }
}
"#,
        r#"
archmap HalfM using HalfS {
  origin o observed via static_analysis @ "src/item.rs:1-1";
  snapshot v1 by o {
    subject i1: Item { x = 2; tag = 1; }
  }
}
"#,
    )?;
    let out_half_tc = cli(
        &ws_half,
        &["plan-obs", "--test-cases", "--snapshot", "v1", "--no-cache"],
    );
    assert_eq!(
        out_half_tc.exit_code, 0,
        "R4 M1 repro 2: affine self-reference `i.x <= 10 - i.x` should succeed: {}",
        out_half_tc.stdout
    );
    let env_half_tc = parse_env(&out_half_tc)?;
    let ev_half = load_evidence(&ws_half, &env_half_tc);
    let half_cert = jget(jget(&ev_half, "certificates").unwrap(), "test_cases").unwrap();
    assert_eq!(
        jarr(jget(half_cert, "omitted_cases").unwrap())
            .unwrap()
            .len(),
        0,
        "R4 M1 repro 2: expected 0 omitted_cases for affine `i.x <= 10 - i.x`"
    );
    let half_cases = jarr(jget(half_cert, "cases").unwrap()).unwrap();
    assert!(
        half_cases.iter().any(|c| {
            jget(c, "category").and_then(jstr) == Some("boundary_on_point")
                && jget(c, "when").and_then(jstr) == Some("set i1.x = 5")
                && jget(c, "then")
                    .and_then(|t| jget(t, "expected_verdict"))
                    .and_then(jstr)
                    == Some("established")
        }),
        "R4 M1 repro 2: expected on-point i1.x = 5 (established), got: {half_cases:?}"
    );
    assert!(
        half_cases.iter().any(|c| {
            jget(c, "category").and_then(jstr) == Some("boundary_off_point")
                && jget(c, "when").and_then(jstr) == Some("set i1.x = 6")
                && jget(c, "then")
                    .and_then(|t| jget(t, "expected_verdict"))
                    .and_then(jstr)
                    == Some("refuted")
        }),
        "R4 M1 repro 2: expected off-point i1.x = 6 (refuted), got: {half_cases:?}"
    );

    let out_half_cov = cli(
        &ws_half,
        &[
            "plan-obs",
            "--coverage",
            "--snapshot",
            "v1",
            "--expose",
            "HalfL.coarse",
            "--no-cache",
        ],
    );
    assert_eq!(
        out_half_cov.exit_code, 1,
        "R4 M1 repro 2: --coverage must detect fiber_unseparated (exit 1): {}",
        out_half_cov.stdout
    );
    let env_half_cov = parse_env(&out_half_cov)?;
    assert!(
        env_half_cov.findings.iter().any(|f| {
            f.code == FindingCode::Domain(DomainFindingCode::CoverageGap)
                && jget(&f.detail, "target").and_then(jstr) == Some("HalfL.half")
                && jget(&f.detail, "gap_kind").and_then(jstr) == Some("fiber_unseparated")
        }),
        "R4 M1 repro 2: expected fiber_unseparated on HalfL.half: {:?}",
        env_half_cov.findings
    );

    // --- R4 M1 再現例 3: 同一フィールド依存の `let` 束縛は陳腐化値で偽境界を生成せず fail-closed (exit 2) ---
    let ws_let_self = TempWs::new("r4_m1_let_self_dep")?;
    ws_let_self.write("src/item.rs", "pub struct Item;\n")?;
    ws_let_self.setup_ws(
        r#"
schema LetSelfS version 1 {
  entity Item "item" {
    x: Z "value";
  }
}
"#,
        r#"
law LetSelfL using LetSelfS {
  invariant required let_self_b(i: Item) {
    let b = i.x in i.x + b <= 10
  }
  invariant required let_self_a(i: Item) {
    let b = i.x in i.x <= 10 - b
  }
}
"#,
        r#"
archmap LetSelfM using LetSelfS {
  origin o observed via static_analysis @ "src/item.rs:1-1";
  snapshot v1 by o {
    subject i1: Item { x = 2; }
  }
}
"#,
    )?;
    let out_ls = cli(
        &ws_let_self,
        &["plan-obs", "--test-cases", "--snapshot", "v1", "--no-cache"],
    );
    assert_eq!(
        out_ls.exit_code, 2,
        "R4 M1 repro 3: stale let-bound self-dependency must fail closed (exit 2), not emit fabricated x=8: {}",
        out_ls.stdout
    );
    assert_eq!(parse_env(&out_ls)?.verdict, Verdict::Undetermined);

    // --- R4 Minor 3: `--coverage --change Unknown`（`--goal repair` なし）は `conflicting_flags` (exit 64) ---
    let out_m3_flag = cli(
        &ws_half,
        &[
            "plan-obs",
            "--coverage",
            "--snapshot",
            "v1",
            "--expose",
            "HalfL.coarse",
            "--change",
            "NoSuchChange",
        ],
    );
    assert_eq!(out_m3_flag.exit_code, 64);
    let env_m3_flag = parse_env(&out_m3_flag)?;
    assert!(
        env_m3_flag
            .issues
            .iter()
            .any(|i| i.code == "conflicting_flags"),
        "R4 Minor 3: expected conflicting_flags before unknown_change, got: {:?}",
        env_m3_flag.issues
    );

    Ok(())
}

#[test]
fn coverage_finite_when_guard_exit0_undetermined_cert_and_primary_subject_tc_ids() -> TRes {
    // 1. #8629 & #8630: finite enum x Bool when-guarded invariant + multi-subject guarded operation
    // where lexicographically first subject (`a_closed`) makes `when` false and second (`b_open`) makes `when` true.
    let ws = TempWs::new("cov_when_guard_and_tc_ids")?;
    ws.write("src/ep.rs", "pub struct Endpoint;\n")?;
    ws.setup_ws(
        r#"
schema GuardS version 1 {
  data Mode "mode" {
    Public "public";
    Internal "internal";
  }
  entity Endpoint "endpoint" {
    mode: Mode "endpoint mode";
    requires_auth: Bool "requires auth";
    has_audit: Bool "audit logging enabled";
    locked: Bool "locked flag";
  }
}
"#,
        r#"
law GuardL using GuardS {
  view is_public(m: Mode): Bool = match m {
    Mode.Public => true;
    Mode.Internal => false;
  };
  expose pub_ep(e: Endpoint) {
    reads e.mode;
    reads e.requires_auth;
    reads e.has_audit;
    reads e.locked;
  }
  expose obs_auth_only(e: Endpoint) {
    reads e.requires_auth;
    reads e.has_audit;
    reads e.locked;
  }
  expose obs_mode_only(e: Endpoint) {
    reads e.mode;
    reads e.has_audit;
    reads e.locked;
  }
  invariant required public_needs_auth(e: Endpoint) when e.mode == Mode.Public {
    e.requires_auth == true
  }
  invariant required view_guarded_audit(e: Endpoint) when is_public(e.mode) {
    e.has_audit == true
  }
  operation unlock_ep(e: Endpoint) when e.locked == true {
    e.locked' = false;
  }
}
"#,
        r#"
archmap GuardM using GuardS {
  origin o observed via static_analysis @ "src/ep.rs:1-1";
  snapshot v1 by o {
    subject a_closed: Endpoint {
      mode = Mode.Internal;
      requires_auth = false;
      has_audit = false;
      locked = false;
    }
    subject b_open: Endpoint {
      mode = Mode.Public;
      requires_auth = true;
      has_audit = true;
      locked = true;
    }
  }
}
"#,
    )?;
    assert_eq!(cli(&ws, &["lock"]).exit_code, 0);

    // #8630 + Major #3: --test-cases must select guard-satisfying subject `b_open` (not `a_closed`)
    // for both guard_pass AND minimal_negative derivation.
    let tc_out = cli(
        &ws,
        &["plan-obs", "--test-cases", "--snapshot", "v1", "--no-cache"],
    );
    assert_eq!(
        tc_out.exit_code, 0,
        "test-cases failed: stdout={} stderr={}",
        tc_out.stdout, tc_out.stderr
    );
    let tc_env = parse_env(&tc_out)?;
    let tc_ev = load_evidence(&ws, &tc_env);
    let tc_cert = jget(jget(&tc_ev, "certificates").unwrap(), "test_cases").unwrap();
    let tc_cases = jarr(jget(tc_cert, "cases").unwrap()).unwrap();
    let tc_ids: std::collections::BTreeSet<String> = tc_cases
        .iter()
        .filter_map(|c| jget(c, "id").and_then(jstr).map(str::to_owned))
        .collect();
    assert!(
        tc_cases.iter().any(|c| {
            jget(c, "category").and_then(jstr) == Some("guard_pass")
                && jget(c, "law_decl").and_then(jstr) == Some("GuardL.unlock_ep")
        }),
        "#8630 expected guard_pass for GuardL.unlock_ep on b_open: {tc_cases:?}"
    );
    assert!(
        tc_cases.iter().any(|c| {
            jget(c, "category").and_then(jstr) == Some("minimal_negative")
                && jget(c, "law_decl").and_then(jstr) == Some("GuardL.public_needs_auth")
        }),
        "Major #3 expected minimal_negative for GuardL.public_needs_auth on b_open: {tc_cases:?}"
    );
    let omitted = jarr(jget(tc_cert, "omitted_cases").unwrap()).unwrap();
    assert!(
        !omitted
            .iter()
            .any(|o| jget(o, "reason").and_then(jstr) == Some("guard_branch_not_reached")),
        "#8630 must not omit guard_branch_not_reached when b_open satisfies guard: {omitted:?}"
    );

    // #8629: --coverage with full expose must exit 0 (Established)
    let cov_out = cli(
        &ws,
        &[
            "plan-obs",
            "--coverage",
            "--snapshot",
            "v1",
            "--expose",
            "GuardL.pub_ep",
            "--no-cache",
        ],
    );
    assert_eq!(
        cov_out.exit_code, 0,
        "#8629 finite when-guarded invariant with full expose must exit 0: stdout={}",
        cov_out.stdout
    );
    assert_eq!(parse_env(&cov_out)?.verdict, Verdict::Established);

    // Major #1 Counterexample 1: omitting `when`-guard field (`e.mode`) from `--expose` MUST be caught
    // as `fiber_unseparated` (exit 1), NEVER falsely exit 0!
    let cov_no_mode = cli(
        &ws,
        &[
            "plan-obs",
            "--coverage",
            "--snapshot",
            "v1",
            "--expose",
            "GuardL.obs_auth_only",
            "--no-cache",
        ],
    );
    assert_eq!(
        cov_no_mode.exit_code, 1,
        "Major #1: omitting when-guard field e.mode must fail as fiber_unseparated (exit 1): {}",
        cov_no_mode.stdout
    );
    let cov_no_mode_env = parse_env(&cov_no_mode)?;
    assert_eq!(cov_no_mode_env.verdict, Verdict::Refuted);

    // Major #4 / #8630 (non-vacuous): omitting `e.requires_auth` triggers `fiber_unseparated` citing
    // concrete `TC-XX` witness IDs in `items[].detail`; every cited `TC-XX` MUST exist in `tc_ids`!
    let cov_no_auth = cli(
        &ws,
        &[
            "plan-obs",
            "--coverage",
            "--snapshot",
            "v1",
            "--expose",
            "GuardL.obs_mode_only",
            "--no-cache",
        ],
    );
    assert_eq!(
        cov_no_auth.exit_code, 1,
        "expected fiber_unseparated when requires_auth is unobserved: {}",
        cov_no_auth.stdout
    );
    let cov_no_auth_env = parse_env(&cov_no_auth)?;
    let cov_no_auth_ev = load_evidence(&ws, &cov_no_auth_env);
    let cov_diag = jget(
        jget(&cov_no_auth_ev, "certificates").unwrap(),
        "coverage_diagnosis",
    )
    .expect("coverage_diagnosis certificate");
    let items = jarr(jget(cov_diag, "items").unwrap()).unwrap();
    let mut cited_tc_ids: Vec<String> = Vec::new();
    for item in items {
        if let Some(detail) = jget(item, "detail").and_then(jstr) {
            for seg in detail.split('`') {
                if seg.starts_with("TC-") {
                    cited_tc_ids.push(seg.to_owned());
                }
            }
        }
    }
    assert!(
        !cited_tc_ids.is_empty(),
        "Major #4 non-vacuity: expected at least one TC-XX witness cited in fiber_unseparated details, got items={items:?}"
    );
    for w in &cited_tc_ids {
        assert!(
            tc_ids.contains(w),
            "#8630 coverage witness `{w}` must exist in --test-cases IDs {tc_ids:?}"
        );
    }

    // Major #1 Counterexample 2: body field under a `when` guard whose single-field perturbation
    // never flips pass/fail MUST remain fail-closed exit 2 (`untested_boundary`), NOT false exit 0!
    let ws_body = TempWs::new("cov_when_body_field_fail_closed")?;
    ws_body.write("src/acc.rs", "pub struct Account;\n")?;
    ws_body.setup_ws(
        r#"
schema AccS version 1 {
  data Role "role" { Guest "guest"; Admin "admin"; }
  data Tier "tier" { Free "free"; Pro "pro"; }
  entity Account "account" {
    active: Bool "active";
    role: Role "role";
    tier: Tier "tier";
    balance: Z "balance";
  }
}
"#,
        r#"
law AccL using AccS {
  expose obs_no_tier(a: Account) {
    reads a.active;
    reads a.role;
    reads a.balance;
  }
  invariant required admin_pro(a: Account) when a.active {
    a.balance >= 0 and (a.role == Role.Admin implies a.tier == Tier.Pro)
  }
}
"#,
        r#"
archmap AccM using AccS {
  origin o observed via static_analysis @ "src/acc.rs:1-1";
  snapshot v1 by o {
    subject a1: Account {
      active = true;
      role = Role.Guest;
      tier = Tier.Free;
      balance = 10;
    }
  }
}
"#,
    )?;
    let cov_body = cli(
        &ws_body,
        &[
            "plan-obs",
            "--coverage",
            "--snapshot",
            "v1",
            "--expose",
            "AccL.obs_no_tier",
            "--no-cache",
        ],
    );
    assert_eq!(
        cov_body.exit_code, 2,
        "Major #1 CE2: unperturbed body field a.tier under when guard must stay fail-closed exit 2: {}",
        cov_body.stdout
    );
    assert_eq!(parse_env(&cov_body)?.verdict, Verdict::Undetermined);

    // Major #2 Counterexample: operation with `e.a and (e.b or e.c)` exposing only `e.a` MUST NOT
    // suppress `guard_partial_field_coverage` (must stay fail-closed exit 2, NOT false exit 0)!
    let ws_op = TempWs::new("cov_op_partial_guard_fail_closed")?;
    ws_op.write("src/op.rs", "pub struct Gate;\n")?;
    ws_op.setup_ws(
        r#"
schema GateS version 1 {
  entity Gate "gate" {
    a: Bool "a";
    b: Bool "b";
    c: Bool "c";
  }
}
"#,
        r#"
law GateL using GateS {
  expose obs_a(g: Gate) { reads g.a; }
  operation trip(g: Gate) when g.a and (g.b or g.c) {
    g.a' = false;
  }
}
"#,
        r#"
archmap GateM using GateS {
  origin o observed via static_analysis @ "src/op.rs:1-1";
  snapshot v1 by o {
    subject g1: Gate { a = true; b = true; c = true; }
  }
}
"#,
    )?;
    let cov_op = cli(
        &ws_op,
        &[
            "plan-obs",
            "--coverage",
            "--snapshot",
            "v1",
            "--expose",
            "GateL.obs_a",
            "--no-cache",
        ],
    );
    assert_eq!(
        cov_op.exit_code, 2,
        "Major #2: guard_partial_field_coverage must stay fail-closed exit 2: {}",
        cov_op.stdout
    );
    assert_eq!(parse_env(&cov_op)?.verdict, Verdict::Undetermined);

    // Round 2 Major #1 Counterexample: disjunctive `when x.a or x.b` on `e1 { a = true; b = true; limit = 20 }`
    // exposing only `x.limit` MUST remain fail-closed exit 2 (`untested_boundary`), NOT false exit 0!
    let ws_disj = TempWs::new("cov_disj_when_guard_fail_closed")?;
    ws_disj.write("src/disj.rs", "pub struct Rule;\n")?;
    ws_disj.setup_ws(
        r#"
schema DisjS version 1 {
  entity Rule "rule" {
    a: Bool "flag a";
    b: Bool "flag b";
    limit: Z "limit";
  }
}
"#,
        r#"
law DisjL using DisjS {
  expose obs_limit(r: Rule) { reads r.limit; }
  invariant required min_limit(r: Rule) when r.a or r.b {
    r.limit >= 10
  }
}
"#,
        r#"
archmap DisjM using DisjS {
  origin o observed via static_analysis @ "src/disj.rs:1-1";
  snapshot v1 by o {
    subject r1: Rule { a = true; b = true; limit = 20; }
  }
}
"#,
    )?;
    let cov_disj = cli(
        &ws_disj,
        &[
            "plan-obs",
            "--coverage",
            "--snapshot",
            "v1",
            "--expose",
            "DisjL.obs_limit",
            "--no-cache",
        ],
    );
    assert_eq!(
        cov_disj.exit_code, 2,
        "Round 2 Major #1: disjunctive when-guard with unobserved a/b must stay fail-closed exit 2: {}",
        cov_disj.stdout
    );
    assert_eq!(parse_env(&cov_disj)?.verdict, Verdict::Undetermined);

    // #8629 part 2: true exit 2 (Undetermined, unobserved slot) MUST preserve non-empty coverage_diagnosis
    let ws_miss = TempWs::new("cov_undetermined_keeps_cert")?;
    ws_miss.write("src/ep.rs", "pub struct Endpoint;\n")?;
    ws_miss.setup_ws(
        r#"
schema MissS version 1 {
  entity Ep "ep" {
    x: Z "x";
  }
}
"#,
        r#"
law MissL using MissS {
  expose pub_ep(e: Ep) { reads e.x; }
  invariant required pos_x(e: Ep) { e.x >= 0 }
}
"#,
        r#"
archmap MissM using MissS {
  origin o observed via static_analysis @ "src/ep.rs:1-1";
  snapshot v1 by o {
    subject e1: Ep { }
  }
}
"#,
    )?;
    let cov_miss = cli(
        &ws_miss,
        &[
            "plan-obs",
            "--coverage",
            "--snapshot",
            "v1",
            "--expose",
            "MissL.pub_ep",
            "--no-cache",
        ],
    );
    assert_eq!(cov_miss.exit_code, 2, "stdout={}", cov_miss.stdout);
    let cov_miss_env = parse_env(&cov_miss)?;
    assert_eq!(cov_miss_env.verdict, Verdict::Undetermined);
    let cov_miss_ev = load_evidence(&ws_miss, &cov_miss_env);
    let miss_diag = jget(
        jget(&cov_miss_ev, "certificates").unwrap(),
        "coverage_diagnosis",
    );
    assert!(
        miss_diag.is_some(),
        "#8629 undetermined coverage must retain non-empty certificates.coverage_diagnosis: {cov_miss_ev:?}"
    );
    Ok(())
}
