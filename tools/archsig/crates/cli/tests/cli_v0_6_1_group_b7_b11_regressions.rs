//! v0.6.1 Group B7–B11（AC6）回帰テスト。
//!
//! - AC6(1) B7・B8: `plan-obs --test-cases` による `invariant required` 境界値（on/off point）、
//!   `data` enum 全コンストラクタ同値分割、`operation` `when` ガード通過／拒否、
//!   各不変条件をちょうど 1 つだけ破る `minimal_negative`、最小遷移列 `transition_sequence`、
//!   通常 Evaluator 独立検算、`--human` Markdown Given/When/Then 表、
//!   `--no-cache` バイト一致決定性、未観測／無界述語での fail-closed `Undetermined` (exit 2)。
//! - AC6(2) B9: `plan-obs --coverage` による `invariant` / `operation_guard` / `fault_hypothesis`
//!   の未観測・ファイバー未分離検出、最小費用追加観測候補の推薦、推奨観測の追加による exit 0 収束。
//! - AC6(3) B10・B8: `diff --impact` の `matched_anchors` / `unmodeled_paths` /
//!   `unmodeled_changed_path` 警告 / `next_actions`、`plan-obs --test-cases --from-diff <h>`
//!   の影響スコープ限定と陳腐化・種別検査、`tla ingest` の `trace_steps[]` 保存と
//!   `plan-obs --test-cases --from-tla <h>` の反例回帰シナリオ変換・Evaluator 独立検算。

use crate::common::{TRes, TempWs, cli, parse_env};
use archsig_ir::{DomainFindingCode, FindingCode, Verdict, WireJson, parse_wire_json};
use std::collections::BTreeSet;
use std::fs;

fn load_evidence(ws: &TempWs, env: &archsig_ir::ResponseEnvelope) -> WireJson {
    let ev_rel = env
        .evidence_ref
        .as_deref()
        .expect("expected evidence_ref on envelope");
    let raw = fs::read(ws.root.join(ev_rel)).expect("read evidence doc");
    parse_wire_json(&raw).expect("parse evidence json")
}

fn jget<'a>(v: &'a WireJson, key: &str) -> Option<&'a WireJson> {
    match v {
        WireJson::Obj(m) => m.get(key),
        _ => None,
    }
}

fn jstr(v: &WireJson) -> Option<&str> {
    match v {
        WireJson::Str(s) => Some(s.as_str()),
        _ => None,
    }
}

fn jbool(v: &WireJson) -> Option<bool> {
    match v {
        WireJson::Bool(b) => Some(*b),
        _ => None,
    }
}

fn jnat(v: &WireJson) -> Option<u64> {
    match v {
        WireJson::Nat(n) => Some(*n),
        WireJson::Int(i) if *i >= 0 => Some(*i as u64),
        _ => None,
    }
}

fn jarr(v: &WireJson) -> Option<&[WireJson]> {
    match v {
        WireJson::Arr(xs) => Some(xs.as_slice()),
        _ => None,
    }
}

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

    Ok(())
}
