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

/// R5 敵対的監査の回帰テスト（M1: `--from-diff`/`--target` 時のオラクル不変条件分離、M2: `Ref<T>` 間接参照自己エイリアス、Minor 3: 行範囲付き `--changed`）。
#[test]
fn r5_audit_regressions_m1_m2() -> TRes {
    // --- R5 M1: `--from-diff` / `--target` で未選択の必須不変条件違反が隠蔽されない ---
    let ws_m1 = TempWs::new("r5_m1_oracle_separation")?;
    ws_m1.write("src/status.rs", "pub fn status() -> i64 { 1 }\n")?;
    ws_m1.write("src/balance.rs", "pub fn balance() -> i64 { 5 }\n")?;
    ws_m1.setup_ws(
        r#"
schema BankS version 1 {
  entity Account "account" {
    status: Z "status";
    balance: Z "balance";
  }
}
"#,
        r#"
law BankL using BankS {
  invariant required non_neg(a: Account) {
    a.balance >= 0
  }
  invariant required status_ok(a: Account) {
    a.status >= 0
  }
  operation drain(a: Account) when a.status == 1 {
    a.balance' = a.balance - 10;
  }
}
"#,
        r#"
archmap BankM using BankS {
  origin o_status observed via static_analysis @ "src/status.rs:1-1";
  origin o_balance observed via static_analysis @ "src/balance.rs:1-1";
  snapshot v1 by o_balance {
    subject acc1: Account {
      status = 1 by o_status;
      balance = 5 by o_balance;
    }
  }
}
"#,
    )?;

    let out_diff = cli(&ws_m1, &["diff", "--impact", "--changed", "src/status.rs"]);
    assert_eq!(out_diff.exit_code, 0, "diff: {}", out_diff.stdout);
    let diff_handle = parse_env(&out_diff)?.handle.expect("diff handle");

    let out_from_diff = cli(
        &ws_m1,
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
        out_from_diff.exit_code, 0,
        "R5 M1 --from-diff failed: {}",
        out_from_diff.stdout
    );
    let ev_fd = load_evidence(&ws_m1, &parse_env(&out_from_diff)?);
    let fd_cases = jarr(
        jget(
            jget(jget(&ev_fd, "certificates").unwrap(), "test_cases").unwrap(),
            "cases",
        )
        .unwrap(),
    )
    .unwrap();
    assert!(
        fd_cases.iter().any(|c| {
            jget(c, "category").and_then(jstr) == Some("guard_pass")
                && jget(c, "law_decl").and_then(jstr) == Some("BankL.drain")
                && jget(c, "then")
                    .and_then(|t| jget(t, "expected_verdict"))
                    .and_then(jstr)
                    == Some("refuted")
                && jget(c, "then")
                    .and_then(|t| jget(t, "violated_invariants"))
                    .and_then(jarr)
                    .is_some_and(|vs| vs.iter().any(|v| jstr(v) == Some("BankL.non_neg")))
        }),
        "R5 M1: --from-diff must still evaluate BankL.non_neg oracle on BankL.drain post-state: {fd_cases:?}"
    );

    let out_tgt = cli(
        &ws_m1,
        &[
            "plan-obs",
            "--test-cases",
            "--target",
            "BankL.status_ok",
            "--snapshot",
            "v1",
            "--no-cache",
        ],
    );
    assert_eq!(out_tgt.exit_code, 0, "R5 M1 --target: {}", out_tgt.stdout);
    let ev_tgt = load_evidence(&ws_m1, &parse_env(&out_tgt)?);
    let tgt_cases = jarr(
        jget(
            jget(jget(&ev_tgt, "certificates").unwrap(), "test_cases").unwrap(),
            "cases",
        )
        .unwrap(),
    )
    .unwrap();
    assert!(
        tgt_cases.iter().any(|c| {
            jget(c, "category").and_then(jstr) == Some("guard_pass")
                && jget(c, "law_decl").and_then(jstr) == Some("BankL.drain")
                && jget(c, "then")
                    .and_then(|t| jget(t, "expected_verdict"))
                    .and_then(jstr)
                    == Some("refuted")
        }),
        "R5 M1: --target must still evaluate BankL.non_neg oracle on BankL.drain post-state: {tgt_cases:?}"
    );

    // --- R5 Minor 3: 行範囲付き `--changed` が別行範囲のみ存在するファイルで誤って matched 扱いされない ---
    let out_range = cli(
        &ws_m1,
        &["diff", "--impact", "--changed", "src/status.rs:90-100"],
    );
    assert_eq!(out_range.exit_code, 0, "diff range: {}", out_range.stdout);
    let env_range = parse_env(&out_range)?;
    assert!(
        env_range.findings.iter().any(|f| {
            f.code == FindingCode::Domain(DomainFindingCode::UnmodeledChangedPath)
                && jget(&f.detail, "path").and_then(jstr) == Some("src/status.rs:90-100")
        }),
        "R5 Minor 3: disjoint line-range anchor must emit unmodeled_changed_path: {:?}",
        env_range.findings
    );

    // --- R5 M2: `Ref<Node>` 経由の間接 `FieldAccess` 自己参照（`n.next.x` / `let nxt = n.next in nxt.x`）は fail-closed (exit 2) ---
    let ws_m2 = TempWs::new("r5_m2_ref_indirect_self_alias")?;
    ws_m2.write("src/node.rs", "pub struct Node;\n")?;
    ws_m2.setup_ws(
        r#"
schema NodeS version 1 {
  entity Node "node" {
    x: Z "value";
    next: Ref<Node> "next node";
  }
}
"#,
        r#"
law NodeL using NodeS {
  invariant required self_quad(n: Node) {
    n.x == n.next.x * n.next.x
  }
  invariant required self_let(n: Node) {
    let nxt = n.next in n.x <= 10 - nxt.x
  }
}
"#,
        r#"
archmap NodeM using NodeS {
  origin o observed via static_analysis @ "src/node.rs:1-1";
  snapshot v1 by o {
    subject n1: Node {
      x = 3;
      next = @v1/n1;
    }
  }
}
"#,
    )?;
    let out_m2 = cli(
        &ws_m2,
        &["plan-obs", "--test-cases", "--snapshot", "v1", "--no-cache"],
    );
    assert_eq!(
        out_m2.exit_code, 2,
        "R5 M2: indirect Ref<Node> self-aliasing must fail closed as Undetermined (exit 2): {}",
        out_m2.stdout
    );
    assert_eq!(parse_env(&out_m2)?.verdict, Verdict::Undetermined);

    Ok(())
}

/// R6 敵対的監査の回帰テスト（M1: `--coverage --law-module` の越境観測リーク遮断、M2: `interpretation` 不在時の `--goal` 非 detect 黙殺禁止）。
#[test]
fn r6_audit_regressions_m1_m2() -> TRes {
    // --- R6 M1: `--coverage --law-module BeforeLaw` で `AfterLaw.fine` が混入せず `fiber_unseparated` (exit 1) を検出 ---
    let ws_m1 = TempWs::new("r6_m1_coverage_law_module_isolation")?;
    ws_m1.write("src/acc.rs", "pub struct Account;\n")?;
    ws_m1.write(
        "schemas/s.atoms",
        r#"
schema AccS version 1 {
  entity Account "account" {
    balance: Z "balance";
    tag: Z "coarse tag";
  }
}
"#,
    )?;
    ws_m1.write(
        "laws/before.law",
        r#"
law BeforeLaw using AccS {
  invariant required non_neg(a: Account) {
    a.balance >= 0
  }
  expose coarse(a: Account) {
    reads a.tag;
  }
}
"#,
    )?;
    ws_m1.write(
        "laws/after.law",
        r#"
law AfterLaw using AccS {
  invariant required non_neg(a: Account) {
    a.balance >= 0
  }
  expose fine(a: Account) {
    reads a.balance;
  }
}
"#,
    )?;
    ws_m1.write(
        "maps/m.archmap",
        r#"
archmap AccM using AccS {
  origin o observed via static_analysis @ "src/acc.rs:1-1";
  snapshot v1 by o {
    subject acc1: Account { balance = 50; tag = 1; }
  }
}
"#,
    )?;
    ws_m1.write(
        "archsig.workspace",
        r#"workspace ModIsoWs {
  root ".";
  schemas ["schemas/s.atoms"];
  laws ["laws/before.law", "laws/after.law"];
  maps ["maps/m.archmap"];
}
"#,
    )?;

    let out_m1 = cli(
        &ws_m1,
        &[
            "plan-obs",
            "--coverage",
            "--law-module",
            "BeforeLaw",
            "--snapshot",
            "v1",
            "--no-cache",
        ],
    );
    assert_eq!(
        out_m1.exit_code, 1,
        "R6 M1: AfterLaw.fine must not leak into BeforeLaw coverage (expected exit 1): {}",
        out_m1.stdout
    );
    let env_m1 = parse_env(&out_m1)?;
    assert_eq!(env_m1.verdict, Verdict::Refuted);
    assert!(
        !env_m1
            .candidates
            .iter()
            .any(|c| c.label.contains("AfterLaw")),
        "R6 M1: AfterLaw expose must not leak into BeforeLaw recommendations: {:?}",
        env_m1.candidates
    );

    // --- R6 M2: `interpretation` 不在時に `--coverage --goal identify|repair` が黙殺されず fail-closed (exit 2) ---
    let ws_m2 = TempWs::new("r6_m2_coverage_goal_without_interp")?;
    ws_m2.write("src/acc.rs", "pub struct Account;\n")?;
    ws_m2.setup_ws(
        r#"
schema GoalS version 1 {
  entity Account "account" {
    balance: Z "balance";
  }
}
"#,
        r#"
law GoalL using GoalS {
  invariant required non_neg(a: Account) {
    a.balance >= 0
  }
  invariant required capped(a: Account) {
    a.balance <= 100
  }
  view is_ok(a: Account): Bool = a.balance >= 0 and a.balance <= 100;
  change adjust_bal(a: Account) {
    allow a.balance = 50 cost 1;
  }
}
"#,
        r#"
archmap GoalM using GoalS {
  origin o observed via static_analysis @ "src/acc.rs:1-1";
  snapshot v1 by o {
    subject acc1: Account { balance = 50; }
  }
}
"#,
    )?;

    let out_id = cli(
        &ws_m2,
        &[
            "plan-obs",
            "--coverage",
            "--snapshot",
            "v1",
            "--expose",
            "GoalL.is_ok",
            "--goal",
            "identify",
            "--no-cache",
        ],
    );
    assert_eq!(
        out_id.exit_code, 2,
        "R6 M2: --goal identify without interpretation must fail closed (exit 2), not exit 0: {}",
        out_id.stdout
    );
    assert_eq!(parse_env(&out_id)?.verdict, Verdict::Undetermined);

    let out_rep = cli(
        &ws_m2,
        &[
            "plan-obs",
            "--coverage",
            "--snapshot",
            "v1",
            "--expose",
            "GoalL.is_ok",
            "--goal",
            "repair",
            "--change",
            "GoalL.adjust_bal",
            "--no-cache",
        ],
    );
    assert_eq!(
        out_rep.exit_code, 2,
        "R6 M2: --goal repair without interpretation must fail closed (exit 2), not exit 0: {}",
        out_rep.stdout
    );
    assert_eq!(parse_env(&out_rep)?.verdict, Verdict::Undetermined);

    Ok(())
}

/// R7 敵対的監査の回帰テスト（Major 1: `--target` 明示 `optional` 不変条件のオラクル包含、Major 2: 複数エンティティ不変条件のオラクル包含）。
#[test]
fn r7_audit_regressions_m1_m2() -> TRes {
    // --- R7 Major 1: `--target` に `invariant optional` を指定しても違反境界が偽 `established` にならず、coverage も `fiber_unseparated` ---
    let ws_m1 = TempWs::new("r7_m1_optional_target_oracle")?;
    ws_m1.write("src/a.rs", "pub struct Account;\n")?;
    ws_m1.setup_ws(
        r#"
schema OptS version 1 {
  entity Account "account" {
    balance: Z "balance";
    tag: Z "coarse tag";
  }
}
"#,
        r#"
law OptL using OptS {
  invariant required non_neg(a: Account) {
    a.balance >= 0
  }
  invariant optional soft_cap(a: Account) {
    a.balance <= 100
  }
  expose coarse(a: Account) {
    reads a.tag;
  }
}
"#,
        r#"
archmap OptM using OptS {
  origin o observed via static_analysis @ "src/a.rs:1-1";
  snapshot v1 by o {
    subject acc1: Account { balance = 50; tag = 1; }
  }
}
"#,
    )?;

    let out_opt_tc = cli(
        &ws_m1,
        &[
            "plan-obs",
            "--test-cases",
            "--target",
            "OptL.soft_cap",
            "--snapshot",
            "v1",
            "--no-cache",
        ],
    );
    assert_eq!(out_opt_tc.exit_code, 0, "opt tc: {}", out_opt_tc.stdout);
    let ev_opt = load_evidence(&ws_m1, &parse_env(&out_opt_tc)?);
    let opt_cases = jarr(
        jget(
            jget(jget(&ev_opt, "certificates").unwrap(), "test_cases").unwrap(),
            "cases",
        )
        .unwrap(),
    )
    .unwrap();
    assert!(
        opt_cases.iter().any(|c| {
            jget(c, "category").and_then(jstr) == Some("boundary_off_point")
                && jget(c, "when").and_then(jstr) == Some("set acc1.balance = 101")
                && jget(c, "then")
                    .and_then(|t| jget(t, "expected_verdict"))
                    .and_then(jstr)
                    == Some("refuted")
                && jget(c, "then")
                    .and_then(|t| jget(t, "violated_invariants"))
                    .and_then(jarr)
                    .is_some_and(|vs| vs.iter().any(|v| jstr(v) == Some("OptL.soft_cap")))
        }),
        "R7 M1: off-point acc1.balance = 101 must be refuted for OptL.soft_cap: {opt_cases:?}"
    );
    assert!(
        opt_cases.iter().any(|c| {
            jget(c, "category").and_then(jstr) == Some("minimal_negative")
                && jget(c, "law_decl").and_then(jstr) == Some("OptL.soft_cap")
                && jget(c, "then")
                    .and_then(|t| jget(t, "expected_verdict"))
                    .and_then(jstr)
                    == Some("refuted")
        }),
        "R7 M1: minimal_negative must succeed for targeted optional invariant OptL.soft_cap: {opt_cases:?}"
    );

    let out_opt_cov = cli(
        &ws_m1,
        &[
            "plan-obs",
            "--coverage",
            "--target",
            "OptL.soft_cap",
            "--snapshot",
            "v1",
            "--expose",
            "OptL.coarse",
            "--no-cache",
        ],
    );
    assert_eq!(
        out_opt_cov.exit_code, 1,
        "R7 M1: --coverage --target OptL.soft_cap must detect fiber_unseparated (exit 1): {}",
        out_opt_cov.stdout
    );

    // --- R7 Major 2: 複数エンティティ `invariant required` (`within_reserve`) がオラクルから脱落しない ---
    let ws_m2 = TempWs::new("r7_m2_multi_entity_oracle")?;
    ws_m2.write("src/bank.rs", "pub struct Bank;\n")?;
    ws_m2.setup_ws(
        r#"
schema BankS version 1 {
  entity Account "account" {
    balance: Z "balance";
  }
  entity Bank "bank" {
    reserve: Z "reserve";
  }
}
"#,
        r#"
law BankLaw using BankS {
  invariant required cap(a: Account) {
    a.balance <= 200
  }
  invariant required within_reserve(a: Account, b: Bank) {
    a.balance <= b.reserve
  }
  operation deposit(a: Account) {
    a.balance' = a.balance + 100;
  }
}
"#,
        r#"
archmap BankM using BankS {
  origin o observed via static_analysis @ "src/bank.rs:1-1";
  snapshot v1 by o {
    subject acc1: Account { balance = 50; }
    subject bank1: Bank { reserve = 100; }
  }
}
"#,
    )?;

    let out_bank = cli(
        &ws_m2,
        &["plan-obs", "--test-cases", "--snapshot", "v1", "--no-cache"],
    );
    assert_eq!(out_bank.exit_code, 0, "bank tc: {}", out_bank.stdout);
    let ev_bank = load_evidence(&ws_m2, &parse_env(&out_bank)?);
    let bank_cases = jarr(
        jget(
            jget(jget(&ev_bank, "certificates").unwrap(), "test_cases").unwrap(),
            "cases",
        )
        .unwrap(),
    )
    .unwrap();
    assert!(
        bank_cases.iter().any(|c| {
            jget(c, "category").and_then(jstr) == Some("boundary_on_point")
                && jget(c, "when").and_then(jstr) == Some("set acc1.balance = 200")
                && jget(c, "then")
                    .and_then(|t| jget(t, "expected_verdict"))
                    .and_then(jstr)
                    == Some("refuted")
                && jget(c, "then")
                    .and_then(|t| jget(t, "violated_invariants"))
                    .and_then(jarr)
                    .is_some_and(|vs| vs.iter().any(|v| jstr(v) == Some("BankLaw.within_reserve")))
        }),
        "R7 M2: acc1.balance = 200 must report BankLaw.within_reserve violation: {bank_cases:?}"
    );
    assert!(
        bank_cases.iter().any(|c| {
            jget(c, "category").and_then(jstr) == Some("transition_sequence")
                && jget(c, "law_decl").and_then(jstr) == Some("BankLaw.deposit")
                && jget(c, "then")
                    .and_then(|t| jget(t, "expected_verdict"))
                    .and_then(jstr)
                    == Some("refuted")
                && jget(c, "then")
                    .and_then(|t| jget(t, "violated_invariants"))
                    .and_then(jarr)
                    .is_some_and(|vs| vs.iter().any(|v| jstr(v) == Some("BankLaw.within_reserve")))
        }),
        "R7 M2: deposit post-state (150 > 100) must report BankLaw.within_reserve violation: {bank_cases:?}"
    );
    assert!(
        !bank_cases.iter().any(|c| {
            jget(c, "category").and_then(jstr) == Some("minimal_negative")
                && jget(c, "law_decl").and_then(jstr) == Some("BankLaw.cap")
        }),
        "R7 M2: BankLaw.cap (201) also violates within_reserve, so minimal_negative must not falsely claim exclusive violation: {bank_cases:?}"
    );

    Ok(())
}

/// R8 敵対的監査の回帰テスト（M1: `Ref<T>` 越境不変条件の `--coverage` における参照先主体観測の保持・推薦）。
#[test]
fn r8_audit_regressions_m1() -> TRes {
    let ws = TempWs::new("r8_m1_ref_cross_entity_coverage")?;
    ws.write("src/shop.rs", "pub struct Shop;\n")?;
    ws.setup_ws(
        r#"
schema ShopS version 1 {
  entity Account "account" {
    balance: Z "balance";
  }
  entity Order "order" {
    acct: Ref<Account> "account ref";
    amount: Z "order amount";
  }
}
"#,
        r#"
law ShopL using ShopS {
  invariant required acct_nonneg(a: Account) {
    a.balance >= 0
  }
  invariant required order_covered(o: Order) {
    o.amount <= o.acct.balance
  }
}
"#,
        r#"
archmap ShopM using ShopS {
  origin o observed via static_analysis @ "src/shop.rs:1-1";
  snapshot v1 by o {
    subject acc1: Account { balance = 10; }
    subject ord1: Order { acct = @v1/acc1; amount = 10; }
  }
}
"#,
    )?;

    // 再現 1: 両スロット明示観測時は偽 Refuted にならず Established (exit 0)
    let out_full = cli(
        &ws,
        &[
            "plan-obs",
            "--coverage",
            "--snapshot",
            "v1",
            "--expose",
            "ord1.amount",
            "--expose",
            "acc1.balance",
            "--no-cache",
        ],
    );
    assert_eq!(
        out_full.exit_code, 0,
        "R8 M1 repro 1: exposing both ord1.amount and acc1.balance must cover order_covered (exit 0): {}",
        out_full.stdout
    );
    assert_eq!(parse_env(&out_full)?.verdict, Verdict::Established);

    // 再現 2: ord1.amount のみ観測時は Refuted (exit 1) かつ acc1.balance を最小追加観測として推薦
    let out_part = cli(
        &ws,
        &[
            "plan-obs",
            "--coverage",
            "--snapshot",
            "v1",
            "--expose",
            "ord1.amount",
            "--no-cache",
        ],
    );
    assert_eq!(
        out_part.exit_code, 1,
        "R8 M1 repro 2: exposing only ord1.amount must detect fiber_unseparated (exit 1): {}",
        out_part.stdout
    );
    let env_part = parse_env(&out_part)?;
    assert_eq!(env_part.verdict, Verdict::Refuted);
    assert!(
        env_part
            .candidates
            .iter()
            .any(|c| c.label.contains("acc1.balance")),
        "R8 M1 repro 2: must recommend acc1.balance for ShopL.order_covered: {:?}",
        env_part.candidates
    );

    Ok(())
}

/// R9 敵対的監査の回帰テスト（M1: 右辺フィールド比較の境界抽出、M2: 多条件 `when` ガードの全スロット展開、
/// M3A: 余裕付き 1-hop `Ref<T>` 越境不変条件の `--coverage` 検出、M3B: 複数 subject 対称検査、
/// Minor 1: `in` 演算子の fail-closed 化）。
#[test]
fn r9_audit_regressions_m1_m2_m3() -> TRes {
    // --- R9 M1: `o.amount <= o.limit` および `o.amount <= o.limit - o.fee` ---
    {
        let ws = TempWs::new("r9_m1_rhs_field_boundaries")?;
        ws.write("src/ord.rs", "pub struct Order;\n")?;
        ws.setup_ws(
            r#"
schema OrdS version 1 {
  entity Order "order" {
    amount: Z "amount";
    limit: Z "limit";
    fee: Z "fee";
  }
}
"#,
            r#"
law OrdL using OrdS {
  invariant required within_limit(o: Order) {
    o.amount <= o.limit
  }
  invariant required within_net_limit(o: Order) {
    o.amount <= o.limit - o.fee
  }
}
"#,
            r#"
archmap OrdM using OrdS {
  origin o observed via static_analysis @ "src/ord.rs:1-1";
  snapshot v1 by o {
    subject o1: Order { amount = 5; limit = 10; fee = 2; }
  }
}
"#,
        )?;

        let out_m1_a = cli(
            &ws,
            &[
                "plan-obs",
                "--coverage",
                "--snapshot",
                "v1",
                "--target",
                "OrdL.within_limit",
                "--expose",
                "o1.amount",
                "--no-cache",
            ],
        );
        assert_eq!(
            out_m1_a.exit_code, 1,
            "R9 M1: o.amount <= o.limit with only o1.amount must be Refuted (exit 1): {}",
            out_m1_a.stdout
        );
        let env_m1_a = parse_env(&out_m1_a)?;
        assert_eq!(env_m1_a.verdict, Verdict::Refuted);
        assert!(
            env_m1_a
                .candidates
                .iter()
                .any(|c| c.label.contains("o1.limit")),
            "R9 M1: must recommend o1.limit: {:?}",
            env_m1_a.candidates
        );

        let out_m1_ok = cli(
            &ws,
            &[
                "plan-obs",
                "--coverage",
                "--snapshot",
                "v1",
                "--target",
                "OrdL.within_limit",
                "--expose",
                "o1.amount",
                "--expose",
                "o1.limit",
                "--no-cache",
            ],
        );
        assert_eq!(
            out_m1_ok.exit_code, 0,
            "R9 M1: o.amount <= o.limit with both amount and limit must be Established: {}",
            out_m1_ok.stdout
        );

        let out_m1_b = cli(
            &ws,
            &[
                "plan-obs",
                "--coverage",
                "--snapshot",
                "v1",
                "--target",
                "OrdL.within_net_limit",
                "--expose",
                "o1.amount",
                "--expose",
                "o1.limit",
                "--no-cache",
            ],
        );
        assert_eq!(
            out_m1_b.exit_code, 1,
            "R9 M1: o.amount <= o.limit - o.fee missing o1.fee must be Refuted (exit 1): {}",
            out_m1_b.stdout
        );
        let env_m1_b = parse_env(&out_m1_b)?;
        assert!(
            env_m1_b
                .candidates
                .iter()
                .any(|c| c.label.contains("o1.fee")),
            "R9 M1: must recommend o1.fee: {:?}",
            env_m1_b.candidates
        );

        let out_m1_b_ok = cli(
            &ws,
            &[
                "plan-obs",
                "--coverage",
                "--snapshot",
                "v1",
                "--target",
                "OrdL.within_net_limit",
                "--expose",
                "o1.amount",
                "--expose",
                "o1.limit",
                "--expose",
                "o1.fee",
                "--no-cache",
            ],
        );
        assert_eq!(
            out_m1_b_ok.exit_code, 0,
            "R9 M1: all three fields exposed must cover within_net_limit: {}",
            out_m1_b_ok.stdout
        );
    }

    // --- R9 M2: 多条件 `when` ガード `when o.amount >= 1 and o.stock >= 1` ---
    {
        let ws = TempWs::new("r9_m2_multi_cond_guard")?;
        ws.write("src/ship.rs", "pub struct Order;\n")?;
        ws.setup_ws(
            r#"
schema ShipS version 1 {
  entity Order "order" {
    amount: Z "amount";
    stock: Z "stock";
  }
}
"#,
            r#"
law ShipL using ShipS {
  operation ship(o: Order)
    when o.amount >= 1 and o.stock >= 1 {
    o.stock' = o.stock - 1;
  }
}
"#,
            r#"
archmap ShipM using ShipS {
  origin o observed via static_analysis @ "src/ship.rs:1-1";
  snapshot v1 by o {
    subject o1: Order { amount = 5; stock = 5; }
  }
}
"#,
        )?;

        let out_amt = cli(
            &ws,
            &[
                "plan-obs",
                "--coverage",
                "--snapshot",
                "v1",
                "--expose",
                "o1.amount",
                "--no-cache",
            ],
        );
        assert_eq!(
            out_amt.exit_code, 1,
            "R9 M2: exposing only o1.amount must detect unseparated guard on o1.stock (exit 1): {}",
            out_amt.stdout
        );
        assert!(
            parse_env(&out_amt)?
                .candidates
                .iter()
                .any(|c| c.label.contains("o1.stock")),
            "R9 M2: must recommend o1.stock"
        );

        let out_stk = cli(
            &ws,
            &[
                "plan-obs",
                "--coverage",
                "--snapshot",
                "v1",
                "--expose",
                "o1.stock",
                "--no-cache",
            ],
        );
        assert_eq!(
            out_stk.exit_code, 1,
            "R9 M2: exposing only o1.stock must detect unseparated guard on o1.amount (exit 1): {}",
            out_stk.stdout
        );
        assert!(
            parse_env(&out_stk)?
                .candidates
                .iter()
                .any(|c| c.label.contains("o1.amount")),
            "R9 M2: must recommend o1.amount"
        );

        let out_both = cli(
            &ws,
            &[
                "plan-obs",
                "--coverage",
                "--snapshot",
                "v1",
                "--expose",
                "o1.amount",
                "--expose",
                "o1.stock",
                "--no-cache",
            ],
        );
        assert_eq!(
            out_both.exit_code, 0,
            "R9 M2: exposing both guard slots must be Established: {}",
            out_both.stdout
        );
    }

    // --- R9 M3A: 余裕付き 1-hop `Ref<T>` 越境不変条件 (`ord1.amount = 5, acc1.balance = 10`) ---
    {
        let ws = TempWs::new("r9_m3a_ref_slack_coverage")?;
        ws.write("src/shop.rs", "pub struct Shop;\n")?;
        ws.setup_ws(
            r#"
schema ShopS version 1 {
  entity Account "account" {
    balance: Z "balance";
  }
  entity Order "order" {
    acct: Ref<Account> "account ref";
    amount: Z "order amount";
  }
}
"#,
            r#"
law ShopL using ShopS {
  invariant required order_covered(o: Order) {
    o.amount <= o.acct.balance
  }
}
"#,
            r#"
archmap ShopM using ShopS {
  origin o observed via static_analysis @ "src/shop.rs:1-1";
  snapshot v1 by o {
    subject acc1: Account { balance = 10; }
    subject ord1: Order { acct = @v1/acc1; amount = 5; }
  }
}
"#,
        )?;

        let out_only_amt = cli(
            &ws,
            &[
                "plan-obs",
                "--coverage",
                "--snapshot",
                "v1",
                "--expose",
                "ord1.amount",
                "--no-cache",
            ],
        );
        assert_eq!(
            out_only_amt.exit_code, 1,
            "R9 M3A: slack Ref<T> invariant with only ord1.amount must be Refuted (exit 1): {}",
            out_only_amt.stdout
        );
        assert!(
            parse_env(&out_only_amt)?
                .candidates
                .iter()
                .any(|c| c.label.contains("acc1.balance")),
            "R9 M3A: must recommend acc1.balance"
        );

        let out_both = cli(
            &ws,
            &[
                "plan-obs",
                "--coverage",
                "--snapshot",
                "v1",
                "--expose",
                "ord1.amount",
                "--expose",
                "acc1.balance",
                "--no-cache",
            ],
        );
        assert_eq!(
            out_both.exit_code, 0,
            "R9 M3A: exposing both ord1.amount and acc1.balance must cover order_covered: {}",
            out_both.stdout
        );
    }

    // --- R9 M3B: 複数 subject (`a1`, `a2`) の対称カバレッジ検証 ---
    {
        let ws = TempWs::new("r9_m3b_multi_subject_coverage")?;
        ws.write("src/acc.rs", "pub struct Account;\n")?;
        ws.setup_ws(
            r#"
schema AccS version 1 {
  entity Account "account" {
    balance: Z "balance";
  }
}
"#,
            r#"
law AccL using AccS {
  invariant required nonneg(a: Account) {
    a.balance >= 0
  }
}
"#,
            r#"
archmap AccM using AccS {
  origin o observed via static_analysis @ "src/acc.rs:1-1";
  snapshot v1 by o {
    subject a1: Account { balance = 10; }
    subject a2: Account { balance = 20; }
  }
}
"#,
        )?;

        let out_a1 = cli(
            &ws,
            &[
                "plan-obs",
                "--coverage",
                "--snapshot",
                "v1",
                "--expose",
                "a1.balance",
                "--no-cache",
            ],
        );
        assert_eq!(
            out_a1.exit_code, 1,
            "R9 M3B: exposing only a1.balance must detect uncovered a2.balance (exit 1): {}",
            out_a1.stdout
        );
        assert!(
            parse_env(&out_a1)?
                .candidates
                .iter()
                .any(|c| c.label.contains("a2.balance")),
            "R9 M3B: must recommend a2.balance"
        );

        let out_a2 = cli(
            &ws,
            &[
                "plan-obs",
                "--coverage",
                "--snapshot",
                "v1",
                "--expose",
                "a2.balance",
                "--no-cache",
            ],
        );
        assert_eq!(
            out_a2.exit_code, 1,
            "R9 M3B: exposing only a2.balance must detect uncovered a1.balance (exit 1): {}",
            out_a2.stdout
        );
        assert!(
            parse_env(&out_a2)?
                .candidates
                .iter()
                .any(|c| c.label.contains("a1.balance")),
            "R9 M3B: must recommend a1.balance"
        );

        let out_both = cli(
            &ws,
            &[
                "plan-obs",
                "--coverage",
                "--snapshot",
                "v1",
                "--expose",
                "a1.balance",
                "--expose",
                "a2.balance",
                "--no-cache",
            ],
        );
        assert_eq!(
            out_both.exit_code, 0,
            "R9 M3B: exposing both a1.balance and a2.balance must be Established: {}",
            out_both.stdout
        );
    }

    // --- R9 Minor 1: `in` 演算子の fail-closed 化 ---
    {
        let ws = TempWs::new("r9_minor1_in_op_fail_closed")?;
        ws.write("src/item.rs", "pub struct Item;\n")?;
        ws.setup_ws(
            r#"
schema ItemS version 1 {
  entity Item "item" {
    code: Z "code";
  }
}
"#,
            r#"
law ItemL using ItemS {
  invariant required allowed_code(i: Item) {
    i.code in [1, 2, 3]
  }
}
"#,
            r#"
archmap ItemM using ItemS {
  origin o observed via static_analysis @ "src/item.rs:1-1";
  snapshot v1 by o {
    subject i1: Item { code = 1; }
  }
}
"#,
        )?;

        let out_tc = cli(
            &ws,
            &["plan-obs", "--test-cases", "--snapshot", "v1", "--no-cache"],
        );
        assert_eq!(
            out_tc.exit_code, 2,
            "R9 Minor 1: `in` predicate without extractable boundaries must fail closed (exit 2): {}",
            out_tc.stdout
        );
        let out_cov = cli(
            &ws,
            &[
                "plan-obs",
                "--coverage",
                "--snapshot",
                "v1",
                "--expose",
                "i1.code",
                "--no-cache",
            ],
        );
        assert_eq!(
            out_cov.exit_code, 2,
            "R9 Minor 1: coverage over `in` predicate must fail closed Undetermined (exit 2): {}",
            out_cov.stdout
        );
    }

    Ok(())
}

/// R10 敵対的監査の回帰テスト（M1: 部分未抽出不変条件の fail-closed、M2: ガード `had_unbounded` 省略記録と fail-closed、
/// M3: 連言/選言サポートフィールドの両側変動要求、M4: 1-hop `Ref<T>` 変更時の `minimal_negative` / `guard_pass` 越境オラクル）。
#[test]
fn r10_audit_regressions_m1_m2_m3_m4() -> TRes {
    // --- R10 M1: `i.x >= 0 and i.x * i.x <= 100` に対する `--coverage --expose ItemL.is_non_neg` ---
    {
        let ws = TempWs::new("r10_m1_partial_nonlinear_inv_cov")?;
        ws.write("src/item.rs", "pub struct Item;\n")?;
        ws.setup_ws(
            r#"
schema ItemS version 1 {
  entity Item "item" {
    x: Z "x";
  }
}
"#,
            r#"
law ItemL using ItemS {
  view is_non_neg(i: Item): Bool = i.x >= 0;
  invariant required bounded_square(i: Item) {
    i.x >= 0 and i.x * i.x <= 100
  }
}
"#,
            r#"
archmap ItemM using ItemS {
  origin o observed via static_analysis @ "src/item.rs:1-1";
  snapshot v1 by o {
    subject item1: Item { x = 2; }
  }
}
"#,
        )?;

        let out = cli(
            &ws,
            &[
                "plan-obs",
                "--coverage",
                "--snapshot",
                "v1",
                "--expose",
                "ItemL.is_non_neg",
                "--no-cache",
            ],
        );
        assert_eq!(
            out.exit_code, 2,
            "R10 M1: partially nonlinear invariant must fail closed Undetermined (exit 2): {}",
            out.stdout
        );
        assert_eq!(parse_env(&out)?.verdict, Verdict::Undetermined);
    }

    // --- R10 M2: ガード `when i.x >= 0 and i.y * i.y <= 100` ---
    {
        let ws = TempWs::new("r10_m2_partial_nonlinear_guard")?;
        ws.write("src/item.rs", "pub struct Item;\n")?;
        ws.setup_ws(
            r#"
schema ItemS version 1 {
  entity Item "item" {
    x: Z "x";
    y: Z "y";
  }
}
"#,
            r#"
law ItemL using ItemS {
  expose obs_x(i: Item) {
    reads i.x;
  }
  operation advance_item(i: Item)
    when i.x >= 0 and i.y * i.y <= 100 {
    i.x' = i.x + 1;
  }
}
"#,
            r#"
archmap ItemM using ItemS {
  origin o observed via static_analysis @ "src/item.rs:1-1";
  snapshot v1 by o {
    subject item1: Item { x = 5; y = 2; }
  }
}
"#,
        )?;

        let out_tc = cli(
            &ws,
            &["plan-obs", "--test-cases", "--snapshot", "v1", "--no-cache"],
        );
        assert_eq!(out_tc.exit_code, 0, "R10 M2 test-cases: {}", out_tc.stdout);
        let ev_tc = load_evidence(&ws, &parse_env(&out_tc)?);
        let omitted = jget(&ev_tc, "certificates")
            .and_then(|c| jget(c, "test_cases"))
            .and_then(|p| jget(p, "omitted_cases"))
            .and_then(jarr)
            .unwrap_or(&[]);
        assert!(
            omitted.iter().any(|o| {
                jget(o, "law_decl").and_then(jstr) == Some("ItemL.advance_item")
                    && jget(o, "reason_code").and_then(jstr)
                        == Some("partial_unbounded_or_nonlinear_predicate")
            }),
            "R10 M2: omitted_cases must record nonlinear sub-guard omission: {omitted:?}"
        );

        let out_cov = cli(
            &ws,
            &[
                "plan-obs",
                "--coverage",
                "--snapshot",
                "v1",
                "--expose",
                "ItemL.obs_x",
                "--no-cache",
            ],
        );
        assert_eq!(
            out_cov.exit_code, 2,
            "R10 M2: coverage over partially nonlinear guard must fail closed Undetermined (exit 2): {}",
            out_cov.stdout
        );
        assert_eq!(parse_env(&out_cov)?.verdict, Verdict::Undetermined);
    }

    // --- R10 M3 Pattern A & B: 選言・連言の片側変動のみのサポートフィールド ---
    {
        let ws_a = TempWs::new("r10_m3_disjunction_one_sided")?;
        ws_a.write("src/ord.rs", "pub struct Order;\n")?;
        ws_a.setup_ws(
            r#"
schema OrdS version 1 {
  entity Order "order" {
    a: Z "a";
    b: Z "b";
  }
}
"#,
            r#"
law OrdL using OrdS {
  expose obs_b(o: Order) {
    reads o.b;
  }
  invariant required either_non_neg(o: Order) {
    o.a >= 0 or o.b >= 0
  }
}
"#,
            r#"
archmap OrdM using OrdS {
  origin o observed via static_analysis @ "src/ord.rs:1-1";
  snapshot v1 by o {
    subject ord1: Order { a = -5; b = 10; }
  }
}
"#,
        )?;

        let out_a = cli(
            &ws_a,
            &[
                "plan-obs",
                "--coverage",
                "--snapshot",
                "v1",
                "--expose",
                "OrdL.obs_b",
                "--no-cache",
            ],
        );
        assert_eq!(
            out_a.exit_code, 2,
            "R10 M3 Pattern A: disjunction with one-sided field perturbation must fail closed (exit 2): {}",
            out_a.stdout
        );

        let ws_b = TempWs::new("r10_m3_conjunction_one_sided")?;
        ws_b.write("src/ord.rs", "pub struct Order;\n")?;
        ws_b.setup_ws(
            r#"
schema OrdS version 1 {
  entity Order "order" {
    amount: Z "amount";
    limit: Z "limit";
  }
}
"#,
            r#"
law OrdL using OrdS {
  expose obs_amount(o: Order) {
    reads o.amount;
  }
  invariant required both_non_neg(o: Order) {
    o.amount >= 0 and o.limit >= 10
  }
}
"#,
            r#"
archmap OrdM using OrdS {
  origin o observed via static_analysis @ "src/ord.rs:1-1";
  snapshot v1 by o {
    subject ord1: Order { amount = -5; limit = 20; }
  }
}
"#,
        )?;

        let out_b = cli(
            &ws_b,
            &[
                "plan-obs",
                "--coverage",
                "--snapshot",
                "v1",
                "--expose",
                "OrdL.obs_amount",
                "--no-cache",
            ],
        );
        assert_eq!(
            out_b.exit_code, 2,
            "R10 M3 Pattern B: conjunction with one-sided field perturbation must fail closed (exit 2): {}",
            out_b.stdout
        );
    }

    // --- R10 M4: 1-hop `Ref<T>` 変更時の `minimal_negative` および `guard_pass` 越境オラクル ---
    {
        let ws = TempWs::new("r10_m4_ref_oracle_neg_and_guard")?;
        ws.write("src/shop.rs", "pub struct Shop;\n")?;
        ws.setup_ws(
            r#"
schema ShopS version 1 {
  entity Account "account" {
    balance: Z "balance";
  }
  entity Order "order" {
    amount: Z "amount";
    acct: Ref<Account> "account ref";
  }
}
"#,
            r#"
law ShopL using ShopS {
  invariant required acct_non_neg(a: Account) {
    a.balance >= 0
  }
  invariant required order_acct_pos(o: Order) {
    o.acct.balance >= 0
  }
  invariant required order_within(o: Order) {
    o.amount <= o.acct.balance
  }
  operation safe_dec(o: Order)
    when o.amount <= o.acct.balance {
    o.amount' = o.amount - 1;
  }
}
"#,
            r#"
archmap ShopM using ShopS {
  origin o observed via static_analysis @ "src/shop.rs:1-1";
  snapshot v1 by o {
    subject acct1: Account { balance = 0; }
    subject ord1: Order { amount = -2; acct = @v1/acct1; }
  }
}
"#,
        )?;

        let out = cli(
            &ws,
            &["plan-obs", "--test-cases", "--snapshot", "v1", "--no-cache"],
        );
        assert_eq!(out.exit_code, 0, "R10 M4 test-cases: {}", out.stdout);
        let ev = load_evidence(&ws, &parse_env(&out)?);
        let cases = jget(&ev, "certificates")
            .and_then(|c| jget(c, "test_cases"))
            .and_then(|p| jget(p, "cases"))
            .and_then(jarr)
            .unwrap_or(&[]);

        // order_acct_pos (o.acct.balance >= 0) の単独違反は acct_non_neg と同時違反になるため minimal_negative 出力禁止
        assert!(
            !cases.iter().any(|c| {
                jget(c, "category").and_then(jstr) == Some("minimal_negative")
                    && jget(c, "law_decl").and_then(jstr) == Some("ShopL.order_acct_pos")
            }),
            "R10 M4: order_acct_pos must not claim exclusive minimal_negative when acct_non_neg is also violated: {cases:?}"
        );

        // safe_dec の guard_pass で acct1.balance = -2 が適用されたケースは acct_non_neg 違反 (refuted) を報告しなければならない
        let bad_guard_pass = cases.iter().find(|c| {
            jget(c, "category").and_then(jstr) == Some("guard_pass")
                && jget(c, "law_decl").and_then(jstr) == Some("ShopL.safe_dec")
                && jget(c, "when")
                    .and_then(jstr)
                    .is_some_and(|w| w.contains("acct1.balance = -2"))
        });
        let gp = bad_guard_pass.unwrap_or_else(|| {
            panic!("R10 M4: expected guard_pass case with acct1.balance = -2: {cases:?}")
        });
        let expected = jget(gp, "then")
            .and_then(|t| jget(t, "expected_verdict"))
            .and_then(jstr);
        let violated = jget(gp, "then")
            .and_then(|t| jget(t, "violated_invariants"))
            .and_then(jarr)
            .unwrap_or(&[]);
        assert_eq!(
            expected,
            Some("refuted"),
            "R10 M4: guard_pass with acct1.balance = -2 must be refuted: {gp:?}"
        );
        assert!(
            violated
                .iter()
                .any(|v| jstr(v) == Some("ShopL.acct_non_neg")),
            "R10 M4: guard_pass with acct1.balance = -2 must report ShopL.acct_non_neg: {gp:?}"
        );
    }

    Ok(())
}

/// R11 敵対的監査の回帰テスト（M1: ガード付き操作における 3 値以上 enum 同値類・同一スロット両側範囲境界の
/// 早期打ち切り禁止と `--coverage` ファイバー未分離検出）。
#[test]
fn r11_audit_regression_m1() -> TRes {
    // --- Repro 1: 3 コンストラクタ `data` enum の `when` ガード ---
    {
        let ws = TempWs::new("r11_m1_enum_guard_all_ctors")?;
        ws.write("src/ord.rs", "pub struct Order;\n")?;
        ws.setup_ws(
            r#"
schema OrdS version 1 {
  data Status "status" {
    Pending "pending";
    Active "active";
    Closed "closed";
  }
  entity Order "order" {
    status: Status "status";
  }
}
"#,
            r#"
law OrdL using OrdS {
  view is_pending(o: Order): Bool = o.status == Status.Pending;
  operation ship(o: Order)
    when o.status == Status.Active {
    o.status' = Status.Closed;
  }
}
"#,
            r#"
archmap OrdM using OrdS {
  origin o observed via static_analysis @ "src/ord.rs:1-1";
  snapshot v1 by o {
    subject o1: Order { status = Status.Active; }
  }
}
"#,
        )?;

        let out_tc = cli(
            &ws,
            &["plan-obs", "--test-cases", "--snapshot", "v1", "--no-cache"],
        );
        assert_eq!(
            out_tc.exit_code, 0,
            "R11 M1 enum test-cases: {}",
            out_tc.stdout
        );
        let ev = load_evidence(&ws, &parse_env(&out_tc)?);
        let cases = jget(&ev, "certificates")
            .and_then(|c| jget(c, "test_cases"))
            .and_then(|p| jget(p, "cases"))
            .and_then(jarr)
            .unwrap_or(&[]);
        assert!(
            cases.iter().any(|c| {
                jget(c, "category").and_then(jstr) == Some("guard_reject")
                    && jget(c, "when")
                        .and_then(jstr)
                        .is_some_and(|w| w.contains("Closed"))
            }),
            "R11 M1 repro 1: guard_reject must include Status.Closed (not truncated after Pending): {cases:?}"
        );

        let out_cov = cli(
            &ws,
            &[
                "plan-obs",
                "--coverage",
                "--snapshot",
                "v1",
                "--expose",
                "OrdL.is_pending",
                "--no-cache",
            ],
        );
        assert_eq!(
            out_cov.exit_code, 1,
            "R11 M1 repro 1: is_pending cannot separate Active vs Closed, must be Refuted (exit 1): {}",
            out_cov.stdout
        );
        let env_cov = parse_env(&out_cov)?;
        assert_eq!(env_cov.verdict, Verdict::Refuted);
        assert!(
            env_cov
                .candidates
                .iter()
                .any(|c| c.label.contains("o1.status")),
            "R11 M1 repro 1: must recommend o1.status: {:?}",
            env_cov.candidates
        );
    }

    // --- Repro 2: 同一スロット上の両側範囲 `when` ガード (`0 <= balance <= 10`) ---
    {
        let ws = TempWs::new("r11_m1_range_guard_both_bounds")?;
        ws.write("src/acc.rs", "pub struct Account;\n")?;
        ws.setup_ws(
            r#"
schema AccS version 1 {
  entity Account "account" {
    balance: Z "balance";
  }
}
"#,
            r#"
law AccL using AccS {
  view is_nonneg(a: Account): Bool = a.balance >= 0;
  operation transfer(a: Account)
    when a.balance >= 0 and a.balance <= 10 {
    a.balance' = a.balance + 1;
  }
}
"#,
            r#"
archmap AccM using AccS {
  origin o observed via static_analysis @ "src/acc.rs:1-1";
  snapshot v1 by o {
    subject a1: Account { balance = 5; }
  }
}
"#,
        )?;

        let out_tc = cli(
            &ws,
            &["plan-obs", "--test-cases", "--snapshot", "v1", "--no-cache"],
        );
        assert_eq!(
            out_tc.exit_code, 0,
            "R11 M1 range test-cases: {}",
            out_tc.stdout
        );
        let ev = load_evidence(&ws, &parse_env(&out_tc)?);
        let cases = jget(&ev, "certificates")
            .and_then(|c| jget(c, "test_cases"))
            .and_then(|p| jget(p, "cases"))
            .and_then(jarr)
            .unwrap_or(&[]);
        assert!(
            cases.iter().any(|c| {
                jget(c, "category").and_then(jstr) == Some("guard_reject")
                    && jget(c, "when")
                        .and_then(jstr)
                        .is_some_and(|w| w.contains("a1.balance = 11"))
            }),
            "R11 M1 repro 2: guard_reject must include upper off-point a1.balance = 11: {cases:?}"
        );

        let out_cov = cli(
            &ws,
            &[
                "plan-obs",
                "--coverage",
                "--snapshot",
                "v1",
                "--expose",
                "AccL.is_nonneg",
                "--no-cache",
            ],
        );
        assert_eq!(
            out_cov.exit_code, 1,
            "R11 M1 repro 2: is_nonneg cannot separate balance=5 vs balance=11, must be Refuted (exit 1): {}",
            out_cov.stdout
        );
        let env_cov = parse_env(&out_cov)?;
        assert_eq!(env_cov.verdict, Verdict::Refuted);
        assert!(
            env_cov
                .candidates
                .iter()
                .any(|c| c.label.contains("a1.balance")),
            "R11 M1 repro 2: must recommend a1.balance: {:?}",
            env_cov.candidates
        );
    }

    Ok(())
}

/// R12 敵対的監査の回帰テスト（M1: 自己参照 `Ref<Self>` を持つ不変条件における別主体違反の
/// オラクル検証（境界値・`minimal_negative`・1-hop 3 ノード・操作事後状態 `guard_pass`））。
#[test]
fn r12_audit_regression_m1() -> TRes {
    // --- ケース A & C: 自己参照 `Node.parent: Ref<Node>` + `pos` + `within_parent` + `drop` ---
    {
        let ws = TempWs::new("r12_m1_self_ref_tree_oracle")?;
        ws.write("src/tree.rs", "pub struct Node;\n")?;
        ws.setup_ws(
            r#"
schema Tree version 1 {
  entity Node "n" {
    parent: Ref<Node> "p";
    val: Z "v";
  }
}
"#,
            r#"
law TreeLaw using Tree {
  invariant required pos(n: Node) {
    n.val >= 0
  }
  invariant required within_parent(n: Node) {
    n.val <= n.parent.val
  }
  operation drop_val(n: Node)
    when n.val >= 20 {
    n.val' = n.val - 20;
  }
}
"#,
            r#"
archmap TreeMap using Tree {
  origin src observed via static_analysis @ "src/tree.rs:1-1";
  snapshot v1 by src {
    subject n1: Node { parent = @v1/n1; val = 100; }
    subject n2: Node { parent = @v1/n1; val = 90; }
  }
}
"#,
        )?;

        let out = cli(
            &ws,
            &["plan-obs", "--test-cases", "--snapshot", "v1", "--no-cache"],
        );
        assert_eq!(out.exit_code, 0, "R12 M1 A/C test-cases: {}", out.stdout);
        let ev = load_evidence(&ws, &parse_env(&out)?);
        let cases = jget(&ev, "certificates")
            .and_then(|c| jget(c, "test_cases"))
            .and_then(|p| jget(p, "cases"))
            .and_then(jarr)
            .unwrap_or(&[]);

        // Case A1: set n1.val = 0 must report TreeLaw.within_parent violation on n2 (90 <= 0 is false)
        let n1_zero = cases
            .iter()
            .find(|c| {
                jget(c, "law_decl").and_then(jstr) == Some("TreeLaw.pos")
                    && jget(c, "when").and_then(jstr) == Some("set n1.val = 0")
            })
            .unwrap_or_else(|| panic!("expected set n1.val = 0 case: {cases:?}"));
        assert_eq!(
            jget(n1_zero, "then")
                .and_then(|t| jget(t, "expected_verdict"))
                .and_then(jstr),
            Some("refuted"),
            "R12 M1 Case A: set n1.val = 0 violates within_parent on n2: {n1_zero:?}"
        );
        assert!(
            jget(n1_zero, "then")
                .and_then(|t| jget(t, "violated_invariants"))
                .and_then(jarr)
                .is_some_and(|vs| vs.iter().any(|v| jstr(v) == Some("TreeLaw.within_parent"))),
            "R12 M1 Case A: set n1.val = 0 must cite TreeLaw.within_parent: {n1_zero:?}"
        );

        // Case A2: minimal_negative for TreeLaw.pos must NOT be emitted (n1.val = -1 also violates within_parent on n2)
        assert!(
            !cases.iter().any(|c| {
                jget(c, "category").and_then(jstr) == Some("minimal_negative")
                    && jget(c, "law_decl").and_then(jstr) == Some("TreeLaw.pos")
            }),
            "R12 M1 Case A: TreeLaw.pos must not emit fake exclusive minimal_negative: {cases:?}"
        );

        // Case C: drop_val(n1) guard_pass at n1.val = 20 -> post n1.val = 0 violates within_parent on n2
        let drop_pass = cases
            .iter()
            .find(|c| {
                jget(c, "category").and_then(jstr) == Some("guard_pass")
                    && jget(c, "law_decl").and_then(jstr) == Some("TreeLaw.drop_val")
            })
            .unwrap_or_else(|| panic!("expected drop_val guard_pass case: {cases:?}"));
        assert_eq!(
            jget(drop_pass, "then")
                .and_then(|t| jget(t, "expected_verdict"))
                .and_then(jstr),
            Some("refuted"),
            "R12 M1 Case C: drop_val(n1) post-state violates within_parent on n2: {drop_pass:?}"
        );
        assert!(
            jget(drop_pass, "then")
                .and_then(|t| jget(t, "violated_invariants"))
                .and_then(jarr)
                .is_some_and(|vs| vs.iter().any(|v| jstr(v) == Some("TreeLaw.within_parent"))),
            "R12 M1 Case C: drop_val must report TreeLaw.within_parent violation: {drop_pass:?}"
        );
    }

    // --- ケース B: 3 ノード 1-hop `Ref<Node>` 変更 (`set n2.val = 50` が `n3` を破る) ---
    {
        let ws = TempWs::new("r12_m1_three_node_self_ref")?;
        ws.write("src/tree.rs", "pub struct Node;\n")?;
        ws.setup_ws(
            r#"
schema Tree version 1 {
  entity Node "n" {
    parent: Ref<Node> "p";
    val: Z "v";
  }
}
"#,
            r#"
law TreeLaw using Tree {
  invariant required within_parent(n: Node) {
    n.val <= n.parent.val
  }
}
"#,
            r#"
archmap TreeMap using Tree {
  origin src observed via static_analysis @ "src/tree.rs:1-1";
  snapshot v1 by src {
    subject n1: Node { parent = @v1/n2; val = 50; }
    subject n2: Node { parent = @v1/n2; val = 100; }
    subject n3: Node { parent = @v1/n2; val = 90; }
  }
}
"#,
        )?;

        let out = cli(
            &ws,
            &["plan-obs", "--test-cases", "--snapshot", "v1", "--no-cache"],
        );
        assert_eq!(out.exit_code, 0, "R12 M1 B test-cases: {}", out.stdout);
        let ev = load_evidence(&ws, &parse_env(&out)?);
        let cases = jget(&ev, "certificates")
            .and_then(|c| jget(c, "test_cases"))
            .and_then(|p| jget(p, "cases"))
            .and_then(jarr)
            .unwrap_or(&[]);

        let n2_fifty = cases
            .iter()
            .find(|c| jget(c, "when").and_then(jstr) == Some("set n2.val = 50"))
            .unwrap_or_else(|| panic!("expected set n2.val = 50 case: {cases:?}"));
        assert_eq!(
            jget(n2_fifty, "then")
                .and_then(|t| jget(t, "expected_verdict"))
                .and_then(jstr),
            Some("refuted"),
            "R12 M1 Case B: set n2.val = 50 violates within_parent on n3 (90 <= 50 is false): {n2_fifty:?}"
        );
    }

    Ok(())
}

/// R13 敵対的監査の回帰テスト（M1A/M1B: `plan-obs --coverage` の単一主体オラクル統一による
/// 完全観測時の偽 Refuted / 偽 Undetermined 解消、M2A/M2B: 一部主体または未参照主体の欠測時に
/// 確定済み `fiber_unseparated` 反例を隠蔽しない並存保証）。
#[test]
fn r13_audit_regressions_m1_m2() -> TRes {
    // --- R13 M1A: 既存違反主体 o2 共存下での完全観測 Established (exit 0) ---
    {
        let ws = TempWs::new("r13_m1a_ref_oracle_full_obs")?;
        ws.write("src/m.rs", "pub struct M;\n")?;
        ws.setup_ws(
            r#"
schema S version 1 {
  entity Account "a" { balance: Z "b"; }
  entity Order "o" { acct: Ref<Account> "r"; amount: Z "amt"; }
}
"#,
            r#"
law L using S {
  invariant required cover(o: Order) { o.amount <= o.acct.balance }
  expose obs_o(o: Order) { reads o.amount; }
  expose obs_a(a: Account) { reads a.balance; }
}
"#,
            r#"
archmap M using S {
  origin src observed via static_analysis @ "src/m.rs:1-1";
  snapshot v1 by src {
    subject a1: Account { balance = 100; }
    subject a2: Account { balance = 100; }
    subject o1: Order { acct = @v1/a1; amount = 100; }
    subject o2: Order { acct = @v1/a2; amount = 200; }
  }
}
"#,
        )?;

        let out = cli(
            &ws,
            &[
                "plan-obs",
                "--coverage",
                "--snapshot",
                "v1",
                "--expose",
                "L.obs_o",
                "--expose",
                "L.obs_a",
                "--no-cache",
            ],
        );
        assert_eq!(
            out.exit_code, 0,
            "R13 M1A: full observation with sibling violation o2 must be Established (exit 0): {}",
            out.stdout
        );
        assert_eq!(parse_env(&out)?.verdict, Verdict::Established);
    }

    // --- R13 M1B: 共有参照 a1 上の 2 健全主体 o1/o2 に対する完全観測 Established (exit 0) ---
    {
        let ws = TempWs::new("r13_m1b_shared_ref_healthy_full_obs")?;
        ws.write("src/m.rs", "pub struct M;\n")?;
        ws.setup_ws(
            r#"
schema S version 1 {
  entity Account "a" { balance: Z "b"; }
  entity Order "o" { acct: Ref<Account> "r"; amount: Z "amt"; }
}
"#,
            r#"
law L using S {
  invariant required cover(o: Order) { o.amount <= o.acct.balance }
  expose obs_o(o: Order) { reads o.amount; }
  expose obs_a(a: Account) { reads a.balance; }
}
"#,
            r#"
archmap M using S {
  origin src observed via static_analysis @ "src/m.rs:1-1";
  snapshot v1 by src {
    subject a1: Account { balance = 100; }
    subject o1: Order { acct = @v1/a1; amount = 50; }
    subject o2: Order { acct = @v1/a1; amount = 80; }
  }
}
"#,
        )?;

        let out = cli(
            &ws,
            &[
                "plan-obs",
                "--coverage",
                "--snapshot",
                "v1",
                "--expose",
                "L.obs_o",
                "--expose",
                "L.obs_a",
                "--no-cache",
            ],
        );
        assert_eq!(
            out.exit_code, 0,
            "R13 M1B: shared Ref<Account> healthy snapshot with full observation must be Established (exit 0): {}",
            out.stdout
        );
        assert_eq!(parse_env(&out)?.verdict, Verdict::Established);
    }

    // --- R13 M2A: 別主体 a2 の欠測が a1 の確定 fiber_unseparated を隠蔽せず missing_slots と並存 ---
    {
        let ws = TempWs::new("r13_m2a_partial_missing_non_hiding")?;
        ws.write("src/m.rs", "pub struct M;\n")?;
        ws.setup_ws(
            r#"
schema S version 1 {
  entity Account "a" { balance: Z "b"; tag: Z "t"; }
}
"#,
            r#"
law L using S {
  invariant required pos(a: Account) { a.balance >= 0 }
  expose obs_tag(a: Account) { reads a.tag; }
}
"#,
            r#"
archmap M using S {
  origin src observed via static_analysis @ "src/m.rs:1-1";
  snapshot v1 by src {
    subject a1: Account { balance = 10; tag = 1; }
    subject a2: Account { balance = missing; tag = 2; }
  }
}
"#,
        )?;

        let out = cli(
            &ws,
            &[
                "plan-obs",
                "--coverage",
                "--snapshot",
                "v1",
                "--expose",
                "L.obs_tag",
                "--no-cache",
            ],
        );
        assert_eq!(
            out.exit_code, 1,
            "R13 M2A: missing a2.balance must not hide confirmed fiber_unseparated on a1 (exit 1): {}",
            out.stdout
        );
        let env = parse_env(&out)?;
        assert_eq!(env.verdict, Verdict::Refuted);
        assert!(
            env.candidates
                .iter()
                .any(|c| c.label.contains("a1.balance")),
            "R13 M2A: must recommend a1.balance: {:?}",
            env.candidates
        );
        assert!(
            env.missing_slots
                .iter()
                .any(|m| m.subject == "a2" && m.field == "balance"),
            "R13 M2A: must also report missing slot a2.balance alongside Refuted: {:?}",
            env.missing_slots
        );
    }

    // --- R13 M2B: 未参照主体 a_unused の欠測が o1 上の Ref<Account> カバレッジ判定を妨げない ---
    {
        let ws = TempWs::new("r13_m2b_unreferenced_missing_subject")?;
        ws.write("src/m.rs", "pub struct M;\n")?;
        ws.setup_ws(
            r#"
schema S version 1 {
  entity Account "a" { balance: Z "b"; }
  entity Order "o" { acct: Ref<Account> "r"; amount: Z "amt"; }
}
"#,
            r#"
law L using S {
  invariant required cover(o: Order) { o.amount <= o.acct.balance }
  expose obs_o(o: Order) { reads o.amount; }
  expose obs_a(a: Account) { reads a.balance; }
}
"#,
            r#"
archmap M using S {
  origin src observed via static_analysis @ "src/m.rs:1-1";
  snapshot v1 by src {
    subject a1: Account { balance = 100; }
    subject a_unused: Account { balance = missing; }
    subject o1: Order { acct = @v1/a1; amount = 50; }
  }
}
"#,
        )?;

        let out_part = cli(
            &ws,
            &[
                "plan-obs",
                "--coverage",
                "--snapshot",
                "v1",
                "--expose",
                "L.obs_o",
                "--no-cache",
            ],
        );
        assert_eq!(
            out_part.exit_code, 1,
            "R13 M2B: unreferenced a_unused.balance must not hide fiber_unseparated on o1 (exit 1): {}",
            out_part.stdout
        );
        let env_part = parse_env(&out_part)?;
        assert!(
            env_part
                .candidates
                .iter()
                .any(|c| c.label.contains("a1.balance") || c.label.contains("L.obs_a:a1")),
            "R13 M2B: must recommend a1.balance or L.obs_a:a1: {:?}",
            env_part.candidates
        );

        let out_full = cli(
            &ws,
            &[
                "plan-obs",
                "--coverage",
                "--snapshot",
                "v1",
                "--expose",
                "L.obs_o",
                "--expose",
                "L.obs_a",
                "--no-cache",
            ],
        );
        assert_eq!(
            out_full.exit_code, 0,
            "R13 M2B: unreferenced a_unused.balance must not block Established when o1 and a1 are fully observed: {}",
            out_full.stdout
        );
    }

    Ok(())
}

/// R14 敵対的監査の回帰テスト（M1: 基底欠測時の同一主体上 `fiber_unseparated` 非隠蔽［次元 1・2］、
/// M2: 候補プール内の評価不能 view が確定反例を潰さない耐性、M3: 次元 3 の一部ブランチ欠測時の確定反例非隠蔽、
/// M4: `Ref` 経由の別エンティティ `expose` 保持による正当観測の `Established` 判定）。
#[test]
fn r14_audit_regressions_m1_m2_m3_m4() -> TRes {
    // --- R14 M1: 基底スナップショット欠測下での同一主体上 fiber_unseparated 非隠蔽（次元 1 & 次元 2） ---
    {
        let ws = TempWs::new("r14_m1_base_missing_same_subject_non_hiding")?;
        ws.write("src/acc.rs", "pub struct Account;\n")?;
        ws.setup_ws(
            r#"
schema S version 1 {
  entity Account "a" {
    balance: Z "b";
    tag: Z "t";
  }
}
"#,
            r#"
law L using S {
  invariant required non_neg(a: Account) { a.balance >= 0 }
  expose tag_only(a: Account) { reads a.tag; }
  operation withdraw(a: Account) when a.balance >= 10 {
    a.balance' = a.balance - 10;
  }
}
"#,
            r#"
archmap M using S {
  origin src observed via static_analysis @ "src/acc.rs:1-1";
  snapshot v1 by src {
    subject a1: Account { balance = missing; tag = 1; }
  }
}
"#,
        )?;

        let out = cli(
            &ws,
            &[
                "plan-obs",
                "--coverage",
                "--snapshot",
                "v1",
                "--expose",
                "L.tag_only",
                "--no-cache",
            ],
        );
        assert_eq!(
            out.exit_code, 1,
            "R14 M1: missing base balance must not hide confirmed fiber_unseparated on a1 (exit 1): {}",
            out.stdout
        );
        let env = parse_env(&out)?;
        assert_eq!(env.verdict, Verdict::Refuted);
        assert!(
            env.candidates
                .iter()
                .any(|c| c.label.contains("a1.balance")),
            "R14 M1: must recommend a1.balance: {:?}",
            env.candidates
        );
        assert!(
            env.missing_slots
                .iter()
                .any(|m| m.subject == "a1" && m.field == "balance"),
            "R14 M1: must also report missing slot a1.balance alongside Refuted: {:?}",
            env.missing_slots
        );
        let dims: BTreeSet<&str> = env
            .findings
            .iter()
            .filter_map(|f| jget(&f.detail, "dimension").and_then(jstr))
            .collect();
        assert!(
            dims.contains("invariant") && dims.contains("operation_guard"),
            "R14 M1: both invariant and operation_guard must detect fiber_unseparated: {:?}",
            env.findings
        );
    }

    // --- R14 M2: 候補プール内の評価不能 view (`a.items[a.balance]`) が確定反例を中断・隠蔽しない ---
    {
        let ws = TempWs::new("r14_m2_unevaluable_pool_view_skip")?;
        ws.write("src/acc.rs", "pub struct Account;\n")?;
        ws.setup_ws(
            r#"
schema S version 1 {
  entity Account "a" {
    balance: Z "b";
    tag: Z "t";
    items: List<Z> "items";
  }
}
"#,
            r#"
law L using S {
  invariant required non_neg(a: Account) { a.balance >= 0 }
  expose tag_only(a: Account) { reads a.tag; }
  view probe_item(a: Account): Z observe_cost 1 = a.items[a.balance];
}
"#,
            r#"
archmap M using S {
  origin src observed via static_analysis @ "src/acc.rs:1-1";
  snapshot v1 by src {
    subject z1: Account { balance = 0; tag = 1; items = [42]; }
  }
}
"#,
        )?;

        let out = cli(
            &ws,
            &[
                "plan-obs",
                "--coverage",
                "--snapshot",
                "v1",
                "--expose",
                "L.tag_only",
                "--no-cache",
            ],
        );
        assert_eq!(
            out.exit_code, 1,
            "R14 M2: unevaluable pool view must be skipped without hiding Refuted (exit 1): {}",
            out.stdout
        );
        let env = parse_env(&out)?;
        assert_eq!(env.verdict, Verdict::Refuted);
        assert!(
            env.candidates
                .iter()
                .any(|c| c.label.contains("z1.balance")),
            "R14 M2: must fall back to z1.balance recommendation: {:?}",
            env.candidates
        );
    }

    // --- R14 M3: 次元 3 (`fault_hypothesis`) の一部ブランチ欠測時に確定反例対を隠蔽しない ---
    {
        let ws = TempWs::new("r14_m3_interp_partial_missing_non_hiding")?;
        ws.write("src/acc.rs", "pub struct Account;\n")?;
        ws.setup_ws(
            r#"
schema S version 1 {
  entity Account "a" {
    balance: Z "b";
    tag: Z "t";
  }
}
"#,
            r#"
law L using S {
  invariant required non_neg(a: Account) { a.balance >= 0 }
  expose tag_only(a: Account) { reads a.tag; }
}
"#,
            r#"
archmap M using S {
  origin src observed via static_analysis @ "src/acc.rs:1-1";
  snapshot v1 by src {
    subject a1: Account { balance = 10; tag = missing; }
  }
  interpretation faults on v1 {
    branch ok by src {
      a1.balance = 10;
      a1.tag = 1;
    }
    branch bug by src {
      a1.balance = -5;
      a1.tag = 1;
    }
    branch unknown by src {
      a1.balance = 20;
    }
  }
}
"#,
        )?;

        let out = cli(
            &ws,
            &[
                "plan-obs",
                "--coverage",
                "--interpretation",
                "faults",
                "--expose",
                "L.tag_only",
                "--target",
                "L.non_neg",
                "--no-cache",
            ],
        );
        assert_eq!(
            out.exit_code, 1,
            "R14 M3: missing tag on branch `unknown` must not hide confirmed ok vs bug fiber_unseparated (exit 1): {}",
            out.stdout
        );
        let env = parse_env(&out)?;
        assert_eq!(env.verdict, Verdict::Refuted);
        assert!(
            env.findings.iter().any(|f| {
                jget(&f.detail, "dimension").and_then(jstr) == Some("fault_hypothesis")
                    && jget(&f.detail, "gap_kind").and_then(jstr) == Some("fiber_unseparated")
            }),
            "R14 M3: fault_hypothesis must report fiber_unseparated: {:?}",
            env.findings
        );
        assert!(
            env.missing_slots
                .iter()
                .any(|m| m.subject == "a1" && m.field == "tag"),
            "R14 M3: missing slot a1.tag from branch `unknown` must coexist: {:?}",
            env.missing_slots
        );
    }

    // --- R14 M4: `Ref` 経由の別エンティティ `expose` (`OrderAccBal`) で `Account.non_neg` が Established ---
    {
        let ws = TempWs::new("r14_m4_cross_entity_ref_expose_kept")?;
        ws.write("src/shop.rs", "pub struct Shop;\n")?;
        ws.setup_ws(
            r#"
schema S version 1 {
  entity Account "a" { balance: Z "b"; }
  entity Order "o" { acc: Ref<Account> "r"; amount: Z "amt"; }
}
"#,
            r#"
law L using S {
  invariant required non_neg(a: Account) { a.balance >= 0 }
  expose order_acc_bal(o: Order) { reads o.acc.balance; }
}
"#,
            r#"
archmap M using S {
  origin src observed via static_analysis @ "src/shop.rs:1-1";
  snapshot v1 by src {
    subject a1: Account { balance = 10; }
    subject o1: Order { acc = @v1/a1; amount = 5; }
  }
}
"#,
        )?;

        let out = cli(
            &ws,
            &[
                "plan-obs",
                "--coverage",
                "--snapshot",
                "v1",
                "--expose",
                "L.order_acc_bal",
                "--target",
                "L.non_neg",
                "--no-cache",
            ],
        );
        assert_eq!(
            out.exit_code, 0,
            "R14 M4: cross-entity Ref expose L.order_acc_bal must separate a1.balance and yield Established (exit 0): {}",
            out.stdout
        );
        assert_eq!(parse_env(&out)?.verdict, Verdict::Established);
    }

    Ok(())
}

/// R15 敵対的監査の回帰テスト（M1: `--coverage --law-module --goal repair` の他モジュール不変条件隔離、
/// M2: `owned<T>(owner)` 親子関係を経由する越境 `view` 観測の保持）。
#[test]
fn r15_audit_regressions_m1_m2() -> TRes {
    // --- R15 M1: `--law-module LawA --goal repair --change LawA.fix_a` で `LawB.must_be_zero` が混入しない ---
    {
        let ws = TempWs::new("r15_m1_law_module_repair_isolation")?;
        ws.write("src/acc.rs", "pub struct Acc;\n")?;
        ws.setup_ws(
            r#"
schema S version 1 {
  entity Acc "acc" {
    x: Z "x";
  }
}
"#,
            r#"
law LawA using S {
  operation noop(a: Acc) when a.x >= 0 {
    a.x' = a.x;
  }
  change fix_a(a: Acc) {
    allow a.x = 0 cost 1;
    allow a.x = 1 cost 1;
    goal a.x' == 1;
  }
  expose obs_a(a: Acc) {
    reads a.x;
  }
}
"#,
            r#"
archmap M using S {
  origin src observed via static_analysis @ "src/acc.rs:1-1";
  snapshot v1 by src {
    subject a1: Acc { x = 0; }
  }
  interpretation faults on v1 {
    branch b0 by src { a1.x = 0; }
    branch b1 by src { a1.x = 1; }
  }
}
"#,
        )?;
        ws.write(
            "laws/law_b.law",
            r#"
law LawB using S {
  invariant required must_be_zero(a: Acc) {
    a.x == 0
  }
}
"#,
        )?;

        let out = cli(
            &ws,
            &[
                "plan-obs",
                "--coverage",
                "--snapshot",
                "v1",
                "--law-module",
                "LawA",
                "--interpretation",
                "faults",
                "--goal",
                "repair",
                "--change",
                "LawA.fix_a",
                "--no-cache",
            ],
        );
        assert_eq!(
            out.exit_code, 0,
            "R15 M1: --law-module LawA --goal repair must isolate LawB.must_be_zero and yield Established (exit 0): {}",
            out.stdout
        );
        assert_eq!(parse_env(&out)?.verdict, Verdict::Established);
    }

    // --- R15 M2: `owned<Mod>(s)` 越境 view `sys_weight_sum` が `Mod.mod_non_neg` を完全分離 ---
    {
        let ws = TempWs::new("r15_m2_owned_cross_entity_view")?;
        ws.write("src/sys.rs", "pub struct Sys;\n")?;
        ws.setup_ws(
            r#"
schema S version 1 {
  entity Sys "sys" {
    tag: Z "tag";
  }
  entity Mod owned by s: Sys "mod" {
    w: Z "weight";
  }
}
"#,
            r#"
law L using S {
  view sys_weight_sum(s: Sys): Z = sum([m.w | m in owned<Mod>(s)]);
  invariant required mod_non_neg(m: Mod) {
    m.w >= 0
  }
}
"#,
            r#"
archmap M using S {
  origin src observed via static_analysis @ "src/sys.rs:1-1";
  snapshot v1 by src {
    subject s1: Sys { tag = 1; }
    subject m1: Mod owned by s1 { w = 5; }
  }
}
"#,
        )?;

        let out = cli(
            &ws,
            &[
                "plan-obs",
                "--coverage",
                "--snapshot",
                "v1",
                "--expose",
                "L.sys_weight_sum",
                "--no-cache",
            ],
        );
        assert_eq!(
            out.exit_code, 0,
            "R15 M2: owned<Mod>(s) cross-entity view must separate mod_non_neg and yield Established (exit 0): {}",
            out.stdout
        );
        assert_eq!(parse_env(&out)?.verdict, Verdict::Established);
    }

    Ok(())
}

#[test]
fn r16_audit_regression_m1_and_minor2() -> Result<(), Box<dyn std::error::Error>> {
    // --- R16 M1: 型全称量化子 (`forall a: Account`) を含む別エンティティ上 expose/view が分離を保持 ---
    {
        let ws = TempWs::new("r16_m1_type_quant_cross_entity_obs")?;
        ws.write("src/mon.rs", "pub struct Monitor;\n")?;
        ws.setup_ws(
            r#"
schema S version 1 {
  entity Monitor "mon" { tag: Z "tag"; }
  entity Account "acc" { balance: Z "b"; }
}
"#,
            r#"
law L using S {
  view all_non_neg(m: Monitor): Bool = forall a: Account . a.balance >= 0;
  expose mon_obs(m: Monitor) { reads all_non_neg(m); }
  invariant required non_neg(a: Account) { a.balance >= 0 }
}
"#,
            r#"
archmap M using S {
  origin src observed via static_analysis @ "src/mon.rs:1-1";
  snapshot v1 by src {
    subject m1: Monitor { tag = 1; }
    subject a1: Account { balance = 10; }
  }
}
"#,
        )?;

        let out_expose = cli(
            &ws,
            &[
                "plan-obs",
                "--coverage",
                "--snapshot",
                "v1",
                "--expose",
                "L.mon_obs",
                "--no-cache",
            ],
        );
        assert_eq!(
            out_expose.exit_code, 0,
            "R16 M1: type-quantified cross-entity --expose L.mon_obs must separate non_neg and yield Established (exit 0): {}",
            out_expose.stdout
        );
        assert_eq!(parse_env(&out_expose)?.verdict, Verdict::Established);

        let out_view = cli(
            &ws,
            &[
                "plan-obs",
                "--coverage",
                "--snapshot",
                "v1",
                "--expose",
                "L.all_non_neg",
                "--no-cache",
            ],
        );
        assert_eq!(
            out_view.exit_code, 0,
            "R16 M1: type-quantified cross-entity --expose L.all_non_neg must separate non_neg and yield Established (exit 0): {}",
            out_view.stdout
        );
        assert_eq!(parse_env(&out_view)?.verdict, Verdict::Established);
    }

    // --- R16 Minor 2: `--from-diff` なしで optional 不変条件のみのモジュールは Undetermined (exit 2) ---
    {
        let ws = TempWs::new("r16_minor2_optional_only_module_test_cases")?;
        ws.write("src/opt.rs", "pub struct Boxed;\n")?;
        ws.setup_ws(
            r#"
schema S version 1 {
  entity Boxed "b" { x: Z "x"; }
}
"#,
            r#"
law OptOnly using S {
  invariant optional opt_pos(b: Boxed) { b.x >= 0 }
}
"#,
            r#"
archmap M using S {
  origin src observed via static_analysis @ "src/opt.rs:1-1";
  snapshot v1 by src {
    subject b1: Boxed { x = 1; }
  }
}
"#,
        )?;

        let out = cli(
            &ws,
            &[
                "plan-obs",
                "--test-cases",
                "--snapshot",
                "v1",
                "--law-module",
                "OptOnly",
                "--no-cache",
            ],
        );
        assert_eq!(
            out.exit_code, 2,
            "R16 Minor 2: module with only optional invariants (0 targets without --from-diff) must return Undetermined (exit 2): {}",
            out.stdout
        );
        assert_eq!(parse_env(&out)?.verdict, Verdict::Undetermined);
    }

    Ok(())
}
