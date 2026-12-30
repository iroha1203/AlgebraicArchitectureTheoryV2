//! `plan-obs --test-cases` / `--coverage` の越境 `Ref<T>`・`owned<T>`・`--law-module`・ファイバーオラクル境界回帰テスト。

use crate::common::evidence::{jarr, jget, jstr, load_evidence_json as load_evidence};
use crate::common::{TRes, TempWs, cli, parse_env};
use archsig_ir::{DomainFindingCode, FindingCode, Verdict};
use std::collections::BTreeSet;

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
