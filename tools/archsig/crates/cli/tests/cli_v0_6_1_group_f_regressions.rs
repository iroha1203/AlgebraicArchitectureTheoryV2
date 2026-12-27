//! ArchSig v0.6.1 Group F（AC12）TLA+（TLC）疎結合双方向連携の CLI 統合・回帰テスト。
//!
//! - F1: `match`/`let`/`rem`/`Option<T>` の純粋 Rust TLA+ 出力・反例還流・独立 `verify` 再検証、
//!   および未対応構文（`Option<Q>` / `Option<Option<Z>>` / `forall`）の exit 69 fail-closed。
//! - F2: 複数エンティティ（`Order` × `Inventory`）・同一エンティティ複数主体（`--subject w1 --subject w2`）
//!   インターリービング出力、自己エイリアス回避、主体修飾 `--bound`、複数 `<subj>_ce` 還流と
//!   `verify` / `plan-obs --test-cases --from-tla` 直結、未観測フィールドの exit 65 fail-closed。
//! - F3/F4: DSL 非汚染の `--op`・`--state-constraint`・`--eventually`＋`--fairness` 射影、
//!   全 5 区分（`bounded_pass`/`exact_finite_pass`・安全性反例・デッドロック・活性違反 lasso・`TypeOK` 超過）
//!   の厳密分離、`trace_steps[]`（`archsig_operation` + `diff`）、`-H` タイムライン・超過変数表示、
//!   および `next_actions[]` の `plan-obs --test-cases --from-tla` 実実行。
//! - F5: 不足 `--bound`/`--param` 一括案内、`--from-mapping` 引き継ぎ・上書き、
//!   およびトップレベル 16 コマンド不変条件。

use crate::common::{TRes, TempWs};
use archsig_ir::{EvidenceDoc, FindingCode, IrResult, NextAction, Verdict, WireJsonExt};

fn cli(ws: &TempWs, args: &[&str]) -> (i32, String, String) {
    let out = crate::common::cli(ws, args);
    (i32::from(out.exit_code), out.stdout, out.stderr)
}

fn parse_env(stdout: &str) -> TRes<archsig_ir::ResponseEnvelope> {
    let line = stdout.trim_end_matches('\n');
    Ok(archsig_ir::ResponseEnvelope::from_json_bytes(
        line.as_bytes(),
    )?)
}

fn load_evidence(ws: &TempWs, handle: &str) -> IrResult<EvidenceDoc> {
    archsig_ir::store::load_evidence(&ws.root.join(".archsig"), handle)
}

fn require_handle(env: &archsig_ir::ResponseEnvelope) -> String {
    env.handle
        .clone()
        .expect("expected persistent handle on compute response")
}

// =========================================================================
// F1: match / let / rem / Option<T> 写像・反例還流・fail-closed
// =========================================================================

#[test]
fn group_f_f1_match_let_rem_option_export_ingest_and_verify() -> TRes {
    let ws = TempWs::new("f1_expr_option")?;
    let schema = r#"
schema Billing version 1 {
  data Tier "billing tier" {
    Basic "basic";
    Pro "pro";
  }
  entity Account "account" {
    tier: Tier "tier";
    credits: Z "credits";
    bonus: Option<Z> "optional bonus";
    flag: Option<Bool> "optional flag";
    backup_tier: Option<Tier> "optional backup tier";
  }
}
"#;
    let law = r#"
law BillingLaw using Billing {
  view effective_bonus(a: Account): Z =
    match a.bonus {
      none => 0;
      some(b) => let rem_val = rem(b, 5) in rem_val + 2;
    };

  view tier_cap(a: Account): Z =
    match a.tier {
      Billing.Tier.Basic => 10;
      _ => 20;
    };

  operation add_bonus(a: Account, amt: Z) when amt >= 1 {
    a.credits' = a.credits + amt;
    a.bonus' = some(amt);
    a.flag' = some(true);
    a.backup_tier' = some(Billing.Tier.Pro);
  }

  operation clear_bonus(a: Account) {
    a.bonus' = none;
    a.flag' = none;
    a.backup_tier' = none;
  }

  invariant required within_cap(a: Account) {
    a.credits + effective_bonus(a) <= tier_cap(a)
  }
}
"#;
    let map = r#"
archmap MBilling using Billing {
  origin o1 observed via static_analysis @ "src/lib.rs:1-1";
  snapshot s0 by o1 {
    subject acc1: Account {
      tier = Billing.Tier.Basic;
      credits = 7;
      bonus = none;
      flag = some(false);
      backup_tier = none;
    }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;
    ws.write("src/lib.rs", "fn main() {}\n")?;

    let (code, stdout, stderr) = cli(
        &ws,
        &[
            "tla",
            "export",
            "--law-module",
            "BillingLaw",
            "--snapshot",
            "s0",
            "--subject",
            "acc1",
            "--bound",
            "credits=0..20",
            "--bound",
            "bonus=0..10",
            "--param",
            "add_bonus.amt=1..5",
            "--out",
            "out_f1",
            "--create-parents",
        ],
    );
    assert_eq!(code, 0, "export failed: stderr={stderr}, stdout={stdout}");
    let env = parse_env(&stdout)?;
    assert_eq!(env.verdict, Verdict::Established);

    let mapping_path = ws.root.join("out_f1/tla-mapping.json");
    let mapping_text = std::fs::read_to_string(&mapping_path)?;
    let mapping_json = archsig_ir::parse_wire_json(mapping_text.as_bytes())?;
    let mobj = mapping_json.as_obj("mapping")?;
    let module_name = mobj["module"].as_str("module")?;
    let tla_text = std::fs::read_to_string(ws.root.join(format!("out_f1/{module_name}.tla")))?;

    assert!(
        tla_text.contains("CASE"),
        "expected CASE in TLA:\n{tla_text}"
    );
    assert!(
        tla_text.contains("OTHER"),
        "expected OTHER fallback arm in TLA:\n{tla_text}"
    );
    assert!(
        tla_text.contains("LET "),
        "expected LET in TLA:\n{tla_text}"
    );
    assert!(tla_text.contains(" IN "), "expected IN in TLA:\n{tla_text}");
    assert!(
        tla_text.contains(" % "),
        "expected Euclidean rem (%) in TLA:\n{tla_text}"
    );
    assert!(
        tla_text.contains(r#"[tag |-> "None"]"#)
            && tla_text.contains(r#"[tag |-> "Some", val |-> "#),
        "expected Option<T> record encoding in TLA:\n{tla_text}"
    );

    // 変数名・アクション名・不変条件名を mapping から取得して TLC 反例ログを構築
    let vars = mobj["variables"].as_arr("variables")?;
    let mut var_by_field = std::collections::BTreeMap::new();
    for v in vars {
        let vo = v.as_obj("var")?;
        var_by_field.insert(
            vo["short_field"].as_str("sf")?.to_owned(),
            vo["tla_var"].as_str("tv")?.to_owned(),
        );
    }
    let invs = mobj["invariants"].as_arr("invariants")?;
    let inv_tla = invs[0].as_obj("inv")?["tla_invariant"].as_str("tla_invariant")?;
    let acts = mobj["actions"].as_arr("actions")?;
    let add_act = acts
        .iter()
        .find_map(|a| {
            let ao = a.as_obj("act").ok()?;
            if ao["archsig_operation"]
                .as_str("op")
                .ok()?
                .ends_with(".add_bonus")
            {
                Some(ao["tla_action"].as_str("ta").ok()?.to_owned())
            } else {
                None
            }
        })
        .expect("missing add_bonus action");

    let tlc_log = format!(
        r#"TLC2 Version 2.18 of Day Month 20??
Running breadth-first search Model-Checking with fp 1 and seed 1 with 1 worker
Parsing file {module_name}.tla
Semantic processing of module {module_name}
Starting...
Error: Invariant {inv_tla} is violated.
Error: The behavior up to this point is:
State 1: <Initial predicate>
/\ {v_tier} = "Basic"
/\ {v_credits} = 7
/\ {v_bonus} = [tag |-> "None"]
/\ {v_flag} = [tag |-> "Some", val |-> FALSE]
/\ {v_backup} = [tag |-> "None"]

State 2: <{add_act} line 20, col 1 to line 26, col 1 of module {module_name}>
/\ {v_tier} = "Basic"
/\ {v_credits} = 10
/\ {v_bonus} = [tag |-> "Some", val |-> 3]
/\ {v_flag} = [tag |-> "Some", val |-> TRUE]
/\ {v_backup} = [tag |-> "Some", val |-> "Pro"]

5 states generated, 4 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 2.
Finished in 00s at (2026-12-27 00:00:00)
"#,
        v_tier = var_by_field["tier"],
        v_credits = var_by_field["credits"],
        v_bonus = var_by_field["bonus"],
        v_flag = var_by_field["flag"],
        v_backup = var_by_field["backup_tier"],
    );
    ws.write("out_f1/tlc_ce.log", &tlc_log)?;

    let (ic, istdout, istderr) = cli(
        &ws,
        &[
            "tla",
            "ingest",
            "--mapping",
            "out_f1/tla-mapping.json",
            "--tlc-log",
            "out_f1/tlc_ce.log",
            "--snapshot",
            "tla_ce_f1",
        ],
    );
    assert_eq!(
        ic, 1,
        "ingest should return exit 1 (Refuted): stderr={istderr}, stdout={istdout}"
    );
    let ienv = parse_env(&istdout)?;
    assert_eq!(ienv.verdict, Verdict::Refuted);

    let map_after = std::fs::read_to_string(ws.root.join("maps/m.archmap"))?;
    assert!(
        map_after.contains("bonus = some(3)"),
        "expected Option<Z> roundtrip in map:\n{map_after}"
    );
    assert!(
        map_after.contains("flag = some(true)"),
        "expected Option<Bool> roundtrip in map:\n{map_after}"
    );
    assert!(
        map_after.contains("backup_tier = some(Billing.Tier.Pro)"),
        "expected Option<Enum> roundtrip in map:\n{map_after}"
    );

    // 独立した通常 verify で元の Law による反証が再現されること
    let (vc, vstdout, vstderr) = cli(&ws, &["verify", "--snapshot", "tla_ce_f1"]);
    assert_eq!(
        vc, 1,
        "verify should independently refute tla_ce_f1: stderr={vstderr}, stdout={vstdout}"
    );
    let venv = parse_env(&vstdout)?;
    assert_eq!(venv.verdict, Verdict::Refuted);
    Ok(())
}

#[test]
fn group_f_f1_unsupported_option_q_and_nested_option_fail_closed_69() -> TRes {
    for (tag, field_ty, field_val) in [
        ("f1_opt_q", "Option<Q>", "some(1/2)"),
        ("f1_opt_nested", "Option<Option<Z>>", "some(some(1))"),
    ] {
        let ws = TempWs::new(tag)?;
        let schema = format!(
            r#"
schema S version 1 {{
  entity E "e" {{
    x: Z "x";
    bad: {field_ty} "unsupported";
  }}
}}
"#
        );
        let law = r#"
law L using S {
  operation inc(e: E) { e.x' = e.x + 1; }
  invariant required ok(e: E) { e.x >= 0 }
}
"#;
        let map = format!(
            r#"
archmap M using S {{
  origin o1 observed via static_analysis @ "src/lib.rs:1-1";
  snapshot s0 by o1 {{
    subject e1: E {{
      x = 0;
      bad = {field_val};
    }}
  }}
}}
"#
        );
        ws.setup_ws(&schema, law, &map)?;
        let (code, _stdout, stderr) = cli(
            &ws,
            &[
                "tla",
                "export",
                "--law-module",
                "L",
                "--snapshot",
                "s0",
                "--subject",
                "e1",
                "--bound",
                "x=0..5",
                "--out",
                "out_bad",
                "--create-parents",
            ],
        );
        assert_eq!(
            code, 69,
            "{tag}: expected exit 69 (UnsupportedFragment), stderr={stderr}"
        );
    }
    Ok(())
}

// =========================================================================
// F2: 複数エンティティ・複数主体インターリービングと自己エイリアス回避
// =========================================================================

#[test]
fn group_f_f2_multi_entity_order_inventory_roundtrip_and_plan_obs() -> TRes {
    let ws = TempWs::new("f2_order_inventory")?;
    let schema = r#"
schema Shop version 1 {
  entity Order "order" {
    qty: Z "ordered quantity";
    confirmed: Bool "confirmed";
  }
  entity Inventory "inventory" {
    stock: Z "available stock";
  }
}
"#;
    let law = r#"
law ShopLaw using Shop {
  operation confirm(o: Order, inv: Inventory) when not o.confirmed {
    o.confirmed' = true;
    inv.stock' = inv.stock - o.qty;
  }
  invariant required stock_non_negative(o: Order, inv: Inventory) {
    not o.confirmed or inv.stock >= 0
  }
}
"#;
    let map = r#"
archmap MShop using Shop {
  origin o1 observed via static_analysis @ "src/lib.rs:1-1";
  snapshot s0 by o1 {
    subject ord1: Order { qty = 5; confirmed = false; }
    subject inv1: Inventory { stock = 3; }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;
    ws.write("src/lib.rs", "fn main() {}\n")?;

    let (code, stdout, stderr) = cli(
        &ws,
        &[
            "tla",
            "export",
            "--law-module",
            "ShopLaw",
            "--snapshot",
            "s0",
            "--subject",
            "ord1",
            "--subject",
            "inv1",
            "--bound",
            "ord1.qty=0..10",
            "--bound",
            "inv1.stock=-5..10",
            "--out",
            "out_f2",
            "--create-parents",
        ],
    );
    assert_eq!(
        code, 0,
        "multi-entity export failed: stderr={stderr}, stdout={stdout}"
    );
    let mapping_text = std::fs::read_to_string(ws.root.join("out_f2/tla-mapping.json"))?;
    let mapping_json = archsig_ir::parse_wire_json(mapping_text.as_bytes())?;
    let mobj = mapping_json.as_obj("mapping")?;
    let module_name = mobj["module"].as_str("module")?;
    assert_eq!(mobj["subjects"].as_arr("subjects")?.len(), 2);

    let mut var_by_slot = std::collections::BTreeMap::new();
    for v in mobj["variables"].as_arr("variables")? {
        let vo = v.as_obj("var")?;
        let key = format!(
            "{}.{}",
            vo["subject"].as_str("s")?,
            vo["short_field"].as_str("f")?
        );
        var_by_slot.insert(key, vo["tla_var"].as_str("tv")?.to_owned());
    }
    let inv_tla =
        mobj["invariants"].as_arr("invs")?[0].as_obj("inv")?["tla_invariant"].as_str("tn")?;
    let act_tla = mobj["actions"].as_arr("acts")?[0].as_obj("act")?["tla_action"].as_str("ta")?;

    let tlc_log = format!(
        r#"TLC2 Version 2.18 of Day Month 20??
Running breadth-first search Model-Checking with fp 1 and seed 1 with 1 worker
Parsing file {module_name}.tla
Semantic processing of module {module_name}
Starting...
Error: Invariant {inv_tla} is violated.
Error: The behavior up to this point is:
State 1: <Initial predicate>
/\ {v_qty} = 5
/\ {v_conf} = FALSE
/\ {v_stock} = 3

State 2: <{act_tla} line 18, col 1 to line 22, col 1 of module {module_name}>
/\ {v_qty} = 5
/\ {v_conf} = TRUE
/\ {v_stock} = -2

3 states generated, 2 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 2.
Finished in 00s at (2026-12-27 00:00:00)
"#,
        v_qty = var_by_slot["ord1.qty"],
        v_conf = var_by_slot["ord1.confirmed"],
        v_stock = var_by_slot["inv1.stock"],
    );
    ws.write("out_f2/tlc_ce.log", &tlc_log)?;

    let (ic, istdout, istderr) = cli(
        &ws,
        &[
            "tla",
            "ingest",
            "--mapping",
            "out_f2/tla-mapping.json",
            "--tlc-log",
            "out_f2/tlc_ce.log",
            "--snapshot",
            "tla_shop_ce",
        ],
    );
    assert_eq!(
        ic, 1,
        "expected Refuted: stderr={istderr}, stdout={istdout}"
    );
    let ienv = parse_env(&istdout)?;
    let handle = require_handle(&ienv);
    let iev = load_evidence(&ws, &handle)?;
    let cert = iev.certificates["tla_ingest"].as_obj("tla_ingest")?;
    assert_eq!(cert["counterexample_subjects"].as_arr("ce_subs")?.len(), 2);

    // 元の Law で独立 verify して反証が再現されること
    let (vc, vstdout, vstderr) = cli(&ws, &["verify", "--snapshot", "tla_shop_ce"]);
    assert_eq!(
        vc, 1,
        "verify should refute multi-entity CE: stderr={vstderr}, stdout={vstdout}"
    );

    // next_actions[] に含まれる plan-obs --test-cases --from-tla <handle> が実実行できること
    let (pc, pstdout, pstderr) = cli(&ws, &["plan-obs", "--test-cases", "--from-tla", &handle]);
    assert_eq!(
        pc, 0,
        "plan-obs --test-cases --from-tla on multi-entity handle failed: stderr={pstderr}, stdout={pstdout}"
    );
    let penv = parse_env(&pstdout)?;
    assert_eq!(penv.verdict, Verdict::Established);
    Ok(())
}

#[test]
fn group_f_f2_same_entity_multi_subject_avoids_self_alias_and_missing_field_fails_65() -> TRes {
    let ws = TempWs::new("f2_wallets")?;
    let schema = r#"
schema Bank version 1 {
  entity Wallet "wallet" {
    bal: Z "balance";
  }
}
"#;
    let law = r#"
law BankLaw using Bank {
  operation transfer(src: Wallet, dst: Wallet, amt: Z) when src.bal >= amt {
    src.bal' = src.bal - amt;
    dst.bal' = dst.bal + amt;
  }
  invariant required non_neg(w: Wallet) { w.bal >= 0 }
}
"#;
    let map = r#"
archmap MBank using Bank {
  origin o1 observed via static_analysis @ "src/lib.rs:1-1";
  snapshot s0 by o1 {
    subject w1: Wallet { bal = 5; }
    subject w2: Wallet { bal = 2; }
  }
  snapshot s_miss by o1 {
    subject w1: Wallet { bal = 5; }
    subject w2: Wallet { bal = missing; }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;
    ws.write("src/lib.rs", "fn main() {}\n")?;

    let (code, stdout, stderr) = cli(
        &ws,
        &[
            "tla",
            "export",
            "--law-module",
            "BankLaw",
            "--snapshot",
            "s0",
            "--subject",
            "w1",
            "--subject",
            "w2",
            "--bound",
            "w1.bal=0..10",
            "--bound",
            "w2.bal=0..10",
            "--param",
            "transfer.amt=1..2",
            "--out",
            "out_wallets",
            "--create-parents",
        ],
    );
    assert_eq!(
        code, 0,
        "multi-subject export failed: stderr={stderr}, stdout={stdout}"
    );
    let mapping_text = std::fs::read_to_string(ws.root.join("out_wallets/tla-mapping.json"))?;
    let mobj = archsig_ir::parse_wire_json(mapping_text.as_bytes())?;
    let acts = mobj.as_obj("m")?["actions"].as_arr("actions")?;
    // (w1, w2) と (w2, w1) の 2 アクションのみ（自己エイリアス (w1, w1) / (w2, w2) は除外される）
    assert_eq!(
        acts.len(),
        2,
        "expected 2 non-aliasing transfer actions, got {acts:?}"
    );

    // 未観測フィールドを含む s_miss は exit 65 で fail-closed
    let (mc, _mstdout, mstderr) = cli(
        &ws,
        &[
            "tla",
            "export",
            "--law-module",
            "BankLaw",
            "--snapshot",
            "s_miss",
            "--subject",
            "w1",
            "--subject",
            "w2",
            "--bound",
            "w1.bal=0..10",
            "--bound",
            "w2.bal=0..10",
            "--param",
            "transfer.amt=1..2",
            "--out",
            "out_wallets_miss",
            "--create-parents",
        ],
    );
    assert_eq!(
        mc, 65,
        "expected exit 65 on unobserved field: stderr={mstderr}"
    );
    Ok(())
}

// =========================================================================
// F3/F4: --op / --state-constraint / --eventually / --fairness & 全 5 区分還流
// =========================================================================

#[test]
fn group_f_f3_f4_projection_flags_and_all_five_tlc_outcomes() -> TRes {
    let ws = TempWs::new("f3_f4_five_outcomes")?;
    let schema = r#"
schema Job version 1 {
  entity Worker "worker" {
    ticks: Z "tick counter";
    done: Bool "completed";
  }
}
"#;
    let law = r#"
law JobLaw using Job {
  view in_window(w: Worker): Bool = w.ticks <= 5;
  view reached_done(w: Worker): Bool = w.done;
  view tick_num(w: Worker): Z = w.ticks;

  operation advance(w: Worker) when not w.done {
    w.ticks' = w.ticks + 1;
  }
  operation finish(w: Worker) when not w.done and w.ticks >= 2 {
    w.done' = true;
  }
  invariant required ticks_within_limit(w: Worker) {
    w.ticks <= 3
  }
  change reset_ticks(w: Worker, nt: Z) {
    allow w.ticks = nt cost 1;
  }
}
"#;
    let map = r#"
archmap MJob using Job {
  origin o1 observed via static_analysis @ "src/lib.rs:1-1";
  snapshot s0 by o1 {
    subject w1: Worker { ticks = 0; done = false; }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;
    ws.write("src/lib.rs", "fn main() {}\n")?;

    // 負例: --fairness 単独（--eventually なし）は exit 64
    let (fc, _, fstderr) = cli(
        &ws,
        &[
            "tla",
            "export",
            "--law-module",
            "JobLaw",
            "--snapshot",
            "s0",
            "--subject",
            "w1",
            "--bound",
            "ticks=0..5",
            "--fairness",
            "weak",
            "--out",
            "out_bad_fair",
            "--create-parents",
        ],
    );
    assert_eq!(
        fc, 64,
        "expected exit 64 for --fairness without --eventually: {fstderr}"
    );

    // 負例: 非 Bool view を --eventually に渡すと exit 69
    let (nb_c, _, nb_err) = cli(
        &ws,
        &[
            "tla",
            "export",
            "--law-module",
            "JobLaw",
            "--snapshot",
            "s0",
            "--subject",
            "w1",
            "--bound",
            "ticks=0..5",
            "--eventually",
            "tick_num",
            "--out",
            "out_bad_ev",
            "--create-parents",
        ],
    );
    assert_eq!(
        nb_c, 69,
        "expected exit 69 for non-Bool --eventually view: {nb_err}"
    );

    // 1. --op + --state-constraint + --eventually + --fairness strong エクスポート
    let (ec, estdout, estderr) = cli(
        &ws,
        &[
            "tla",
            "export",
            "--law-module",
            "JobLaw",
            "--snapshot",
            "s0",
            "--subject",
            "w1",
            "--bound",
            "ticks=0..3",
            "--op",
            "advance",
            "--state-constraint",
            "in_window",
            "--eventually",
            "reached_done",
            "--fairness",
            "strong",
            "--out",
            "out_proj",
            "--create-parents",
        ],
    );
    assert_eq!(
        ec, 0,
        "projected export failed: stderr={estderr}, stdout={estdout}"
    );
    let mapping_text = std::fs::read_to_string(ws.root.join("out_proj/tla-mapping.json"))?;
    let mobj = archsig_ir::parse_wire_json(mapping_text.as_bytes())?;
    let mo = mobj.as_obj("m")?;
    let module_name = mo["module"].as_str("module")?;
    let tla_text = std::fs::read_to_string(ws.root.join(format!("out_proj/{module_name}.tla")))?;
    let cfg_text = std::fs::read_to_string(ws.root.join(format!("out_proj/{module_name}.cfg")))?;

    assert!(
        tla_text.contains("SF_vars(Next)"),
        "expected SF_vars(Next):\n{tla_text}"
    );
    assert!(
        tla_text.contains("StateConstraint_"),
        "expected StateConstraint_:\n{tla_text}"
    );
    assert!(
        tla_text.contains("Prop_") && tla_text.contains("<>("),
        "expected Prop_ == <>(...):\n{tla_text}"
    );
    assert!(
        cfg_text.contains("SPECIFICATION Spec"),
        "expected SPECIFICATION Spec:\n{cfg_text}"
    );
    assert!(
        cfg_text.contains("CONSTRAINT StateConstraint_"),
        "expected CONSTRAINT:\n{cfg_text}"
    );
    assert!(
        cfg_text.contains("PROPERTY Prop_"),
        "expected PROPERTY:\n{cfg_text}"
    );
    assert!(
        !cfg_text.contains("INIT Init"),
        "SPECIFICATION mode must not emit INIT:\n{cfg_text}"
    );
    assert_eq!(
        mo["actions"].as_arr("actions")?.len(),
        1,
        "--op advance must filter to 1 action"
    );

    let mut var_by_field = std::collections::BTreeMap::new();
    for v in mo["variables"].as_arr("variables")? {
        let vo = v.as_obj("v")?;
        var_by_field.insert(
            vo["short_field"].as_str("sf")?.to_owned(),
            vo["tla_var"].as_str("tv")?.to_owned(),
        );
    }
    let inv_tla =
        mo["invariants"].as_arr("invs")?[0].as_obj("inv")?["tla_invariant"].as_str("tn")?;
    let prop_tla =
        mo["properties"].as_arr("props")?[0].as_obj("prop")?["tla_property"].as_str("pn")?;
    let act_tla = mo["actions"].as_arr("acts")?[0].as_obj("act")?["tla_action"].as_str("ta")?;
    let v_step = &var_by_field["ticks"];
    let v_done = &var_by_field["done"];

    // 区分 (A): bounded_pass
    let log_pass = format!(
        r#"TLC2 Version 2.18 of Day Month 20??
Parsing file {module_name}.tla
Semantic processing of module {module_name}
Model checking completed. No error has been found.
4 states generated, 4 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 4.
Finished in 00s at (2026-12-27 00:00:00)
"#
    );
    ws.write("out_proj/pass.log", &log_pass)?;
    let (c_pass, out_pass, err_pass) = cli(
        &ws,
        &[
            "tla",
            "ingest",
            "--mapping",
            "out_proj/tla-mapping.json",
            "--tlc-log",
            "out_proj/pass.log",
            "--snapshot",
            "snap_pass",
        ],
    );
    assert_eq!(c_pass, 0, "bounded_pass ingest failed: {err_pass}");
    let env_pass = parse_env(&out_pass)?;
    assert_eq!(env_pass.verdict, Verdict::Established);
    assert!(env_pass.proof_scope.as_ref().unwrap().bounded);

    // 区分 (B): safety counterexample_found + trace_steps[] diff + -H Timeline
    let log_safety = format!(
        r#"TLC2 Version 2.18 of Day Month 20??
Parsing file {module_name}.tla
Semantic processing of module {module_name}
Error: Invariant {inv_tla} is violated.
Error: The behavior up to this point is:
State 1: <Initial predicate>
/\ {v_step} = 0
/\ {v_done} = FALSE

State 2: <{act_tla} line 18, col 1 to line 22, col 1 of module {module_name}>
/\ {v_step} = 4
/\ {v_done} = FALSE

5 states generated, 5 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 2.
Finished in 00s at (2026-12-27 00:00:00)
"#
    );
    ws.write("out_proj/safety.log", &log_safety)?;
    let (c_safe, out_safe, err_safe) = cli(
        &ws,
        &[
            "tla",
            "ingest",
            "--mapping",
            "out_proj/tla-mapping.json",
            "--tlc-log",
            "out_proj/safety.log",
            "--snapshot",
            "snap_safety",
        ],
    );
    assert_eq!(c_safe, 1, "safety CE should exit 1: {err_safe}");
    let env_safe = parse_env(&out_safe)?;
    assert_eq!(env_safe.verdict, Verdict::Refuted);
    let safe_h = require_handle(&env_safe);
    let safe_ev = load_evidence(&ws, &safe_h)?;
    let safe_cert = safe_ev.certificates["tla_ingest"].as_obj("cert")?;
    let steps = safe_cert["trace_steps"].as_arr("trace_steps")?;
    assert_eq!(steps.len(), 2);
    let st2 = steps[1].as_obj("st2")?;
    assert_eq!(st2["archsig_operation"].as_str("op")?, "JobLaw.advance");
    let diff2 = st2["diff"].as_obj("diff")?;
    assert_eq!(diff2["w1.ticks"].as_obj("d")?["from"].as_str("f")?, "0");
    assert_eq!(diff2["w1.ticks"].as_obj("d")?["to"].as_str("t")?, "4");
    assert!(
        env_safe
            .next_actions
            .iter()
            .any(|a| matches!(a, NextAction::RunCommand { command, .. } if command.contains("plan-obs --test-cases --from-tla")))
    );
    assert!(
        env_safe
            .next_actions
            .iter()
            .any(|a| matches!(a, NextAction::RunCommand { command, .. } if command.contains("archsig solve --snapshot snap_safety --change reset_ticks")))
    );

    // 区分 (C): deadlock_found
    let log_deadlock = format!(
        r#"TLC2 Version 2.18 of Day Month 20??
Parsing file {module_name}.tla
Semantic processing of module {module_name}
Error: Deadlock reached.
Error: The behavior up to this point is:
State 1: <Initial predicate>
/\ {v_step} = 0
/\ {v_done} = FALSE

State 2: <{act_tla} line 18, col 1 to line 22, col 1 of module {module_name}>
/\ {v_step} = 1
/\ {v_done} = TRUE

3 states generated, 3 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 2.
Finished in 00s at (2026-12-27 00:00:00)
"#
    );
    ws.write("out_proj/deadlock.log", &log_deadlock)?;
    let (c_dl, out_dl, err_dl) = cli(
        &ws,
        &[
            "tla",
            "ingest",
            "--mapping",
            "out_proj/tla-mapping.json",
            "--tlc-log",
            "out_proj/deadlock.log",
            "--snapshot",
            "snap_deadlock",
        ],
    );
    assert_eq!(c_dl, 1, "deadlock should exit 1: {err_dl}");
    let env_dl = parse_env(&out_dl)?;
    assert_eq!(
        env_dl.findings[0].code,
        FindingCode::Domain(archsig_ir::DomainFindingCode::TlaDeadlockReached)
    );

    // 区分 (D): liveness_violated (lasso Back to state 2) + -H Timeline + plan-obs --from-tla
    let log_live = format!(
        r#"TLC2 Version 2.18 of Day Month 20??
Parsing file {module_name}.tla
Semantic processing of module {module_name}
Error: Temporal properties were violated.
Error: Property {prop_tla} is violated.
Error: The following behavior constitutes a counter-example:
State 1: <Initial predicate>
/\ {v_step} = 0
/\ {v_done} = FALSE

State 2: <{act_tla} line 18, col 1 to line 22, col 1 of module {module_name}>
/\ {v_step} = 1
/\ {v_done} = FALSE

Back to state 2: <{act_tla} line 18, col 1 to line 22, col 1 of module {module_name}>
6 states generated, 4 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 3.
Finished in 00s at (2026-12-27 00:00:00)
"#
    );
    ws.write("out_proj/liveness.log", &log_live)?;
    let (c_live_h, out_live_h, err_live_h) = cli(
        &ws,
        &[
            "-H",
            "tla",
            "ingest",
            "--mapping",
            "out_proj/tla-mapping.json",
            "--tlc-log",
            "out_proj/liveness.log",
            "--snapshot",
            "snap_live_h",
        ],
    );
    assert_eq!(c_live_h, 1, "liveness -H should exit 1: {err_live_h}");
    assert!(
        out_live_h.contains("Timeline (2 step(s))"),
        "expected -H Timeline output:\n{out_live_h}"
    );
    assert!(
        out_live_h.contains("lasso loop back to State 2"),
        "expected lasso loop marker in -H output:\n{out_live_h}"
    );
    assert!(
        out_live_h.contains("w1.ticks: 0 -> 1"),
        "expected step diff in -H Timeline:\n{out_live_h}"
    );

    let (c_live, out_live, err_live) = cli(
        &ws,
        &[
            "tla",
            "ingest",
            "--mapping",
            "out_proj/tla-mapping.json",
            "--tlc-log",
            "out_proj/liveness.log",
            "--snapshot",
            "snap_live",
        ],
    );
    assert_eq!(c_live, 1, "liveness JSON should exit 1: {err_live}");
    let env_live = parse_env(&out_live)?;
    assert_eq!(
        env_live.findings[0].code,
        FindingCode::Domain(archsig_ir::DomainFindingCode::TlaLivenessViolated)
    );
    let live_h = require_handle(&env_live);
    let live_ev = load_evidence(&ws, &live_h)?;
    let live_cert = live_ev.certificates["tla_ingest"].as_obj("cert")?;
    assert_eq!(
        live_cert["correspondence_kind"].as_str("ck")?,
        "liveness_counterexample"
    );
    assert_eq!(live_cert["tlc_verdict"].as_str("tv")?, "liveness_violated");
    assert_eq!(
        live_cert["violated_view"].as_str("vv")?,
        "JobLaw.reached_done"
    );
    assert_eq!(live_cert["lasso_loop_start"].as_u64("ls")?, 2);

    // 活性反例ハンドルから plan-obs --test-cases --from-tla が通常 Evaluator 検証つきで生成できること
    let (pl_c, pl_out, pl_err) = cli(&ws, &["plan-obs", "--test-cases", "--from-tla", &live_h]);
    assert_eq!(
        pl_c, 0,
        "plan-obs --test-cases --from-tla on liveness handle failed: stderr={pl_err}, stdout={pl_out}"
    );
    let pl_env = parse_env(&pl_out)?;
    assert_eq!(pl_env.verdict, Verdict::Established);

    // 区分 (E): bound_exceeded (TypeOK 超過) -> exit 2, exceeded_variables[], widened export コマンド
    let log_bound = format!(
        r#"TLC2 Version 2.18 of Day Month 20??
Parsing file {module_name}.tla
Semantic processing of module {module_name}
Error: Invariant TypeOK is violated.
Error: The behavior up to this point is:
State 1: <Initial predicate>
/\ {v_step} = 0
/\ {v_done} = FALSE

State 2: <{act_tla} line 18, col 1 to line 22, col 1 of module {module_name}>
/\ {v_step} = 4
/\ {v_done} = FALSE

4 states generated, 4 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 2.
Finished in 00s at (2026-12-27 00:00:00)
"#
    );
    ws.write("out_proj/bound.log", &log_bound)?;
    let (c_bnd_h, out_bnd_h, err_bnd_h) = cli(
        &ws,
        &[
            "-H",
            "tla",
            "ingest",
            "--mapping",
            "out_proj/tla-mapping.json",
            "--tlc-log",
            "out_proj/bound.log",
            "--snapshot",
            "snap_bound_h",
        ],
    );
    assert_eq!(c_bnd_h, 2, "bound_exceeded -H should exit 2: {err_bnd_h}");
    assert!(
        out_bnd_h.contains("Exceeded bounds (1):"),
        "expected Exceeded bounds section in -H:\n{out_bnd_h}"
    );

    let (c_bnd, out_bnd, err_bnd) = cli(
        &ws,
        &[
            "tla",
            "ingest",
            "--mapping",
            "out_proj/tla-mapping.json",
            "--tlc-log",
            "out_proj/bound.log",
            "--snapshot",
            "snap_bound",
        ],
    );
    assert_eq!(c_bnd, 2, "bound_exceeded JSON should exit 2: {err_bnd}");
    let env_bnd = parse_env(&out_bnd)?;
    assert_eq!(env_bnd.verdict, Verdict::Undetermined);
    let bnd_ev = load_evidence(&ws, &require_handle(&env_bnd))?;
    let bnd_cert = bnd_ev.certificates["tla_ingest"].as_obj("cert")?;
    let ex_vars = bnd_cert["exceeded_variables"].as_arr("ex")?;
    assert_eq!(ex_vars.len(), 1);
    assert_eq!(
        ex_vars[0].as_obj("e0")?["short_field"].as_str("sf")?,
        "ticks"
    );
    assert_eq!(
        ex_vars[0].as_obj("e0")?["observed_value"].as_str("ov")?,
        "4"
    );
    let widened_cmd = env_bnd
        .next_actions
        .iter()
        .find_map(|a| match a {
            NextAction::RunTla { command, .. } => Some(command.as_str()),
            _ => None,
        })
        .expect("missing widened RunTla command");
    assert!(
        widened_cmd.contains("--bound ticks=0..9"),
        "widened bound missing: {widened_cmd}"
    );
    assert!(
        widened_cmd.contains("--op advance"),
        "preserved --op missing: {widened_cmd}"
    );
    assert!(
        widened_cmd.contains("--state-constraint JobLaw.in_window"),
        "preserved --state-constraint missing: {widened_cmd}"
    );
    assert!(
        widened_cmd.contains("--eventually JobLaw.reached_done"),
        "preserved --eventually missing: {widened_cmd}"
    );
    assert!(
        widened_cmd.contains("--fairness strong"),
        "preserved --fairness missing: {widened_cmd}"
    );

    // 負例: properties 未宣言の mapping に対して liveness ログを ingest すると exit 65 で fail-closed
    let (ec_safe_only, _, err_so) = cli(
        &ws,
        &[
            "tla",
            "export",
            "--law-module",
            "JobLaw",
            "--snapshot",
            "s0",
            "--subject",
            "w1",
            "--bound",
            "ticks=0..3",
            "--out",
            "out_safety_only",
            "--create-parents",
        ],
    );
    assert_eq!(ec_safe_only, 0, "safety-only export failed: {err_so}");
    let so_map = archsig_ir::parse_wire_json(&std::fs::read(
        ws.root.join("out_safety_only/tla-mapping.json"),
    )?)?;
    let so_mod = so_map.as_obj("m")?["module"].as_str("module")?;
    let bad_live_log = log_live.replace(module_name, so_mod);
    ws.write("out_safety_only/bad_live.log", &bad_live_log)?;
    let (bad_c, _, bad_err) = cli(
        &ws,
        &[
            "tla",
            "ingest",
            "--mapping",
            "out_safety_only/tla-mapping.json",
            "--tlc-log",
            "out_safety_only/bad_live.log",
            "--snapshot",
            "snap_bad_live",
        ],
    );
    assert_eq!(
        bad_c, 65,
        "liveness log against safety-only mapping must fail closed with exit 65: {bad_err}"
    );

    // exact_finite_domain (Bool のみ -> bounded=false) も厳密分離されること
    let ws_exact = TempWs::new("f3_exact_finite")?;
    let ex_schema = r#"
schema Toggle version 1 {
  entity Switch "switch" { on: Bool "is on"; }
}
"#;
    let ex_law = r#"
law ToggleLaw using Toggle {
  operation flip(s: Switch) { s.on' = not s.on; }
  invariant required always_bool(s: Switch) { s.on or not s.on }
}
"#;
    let ex_map = r#"
archmap MToggle using Toggle {
  origin o1 observed via static_analysis @ "src/lib.rs:1-1";
  snapshot s0 by o1 { subject sw: Switch { on = false; } }
}
"#;
    ws_exact.setup_ws(ex_schema, ex_law, ex_map)?;
    ws_exact.write("src/lib.rs", "fn main() {}\n")?;
    let (exc, _, exerr) = cli(
        &ws_exact,
        &[
            "tla",
            "export",
            "--law-module",
            "ToggleLaw",
            "--snapshot",
            "s0",
            "--subject",
            "sw",
            "--out",
            "out_ex",
            "--create-parents",
        ],
    );
    assert_eq!(exc, 0, "exact finite export failed: {exerr}");
    let ex_m = archsig_ir::parse_wire_json(&std::fs::read(
        ws_exact.root.join("out_ex/tla-mapping.json"),
    )?)?;
    let ex_mod = ex_m.as_obj("m")?["module"].as_str("module")?;
    assert_eq!(
        ex_m.as_obj("m")?["correspondence_kind"].as_str("ck")?,
        "exact_finite_domain"
    );
    ws_exact.write(
        "out_ex/exact_pass.log",
        &format!(
            "TLC2 Version 2.18 of Day Month 20??\nParsing file {ex_mod}.tla\nSemantic processing of module {ex_mod}\nModel checking completed. No error has been found.\n2 states generated, 2 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 2.\nFinished in 00s at (2026-12-27 00:00:00)\n"
        ),
    )?;
    let (ex_ic, ex_out, ex_ierr) = cli(
        &ws_exact,
        &[
            "tla",
            "ingest",
            "--mapping",
            "out_ex/tla-mapping.json",
            "--tlc-log",
            "out_ex/exact_pass.log",
            "--snapshot",
            "snap_exact",
        ],
    );
    assert_eq!(ex_ic, 0, "exact pass ingest failed: {ex_ierr}");
    let ex_env = parse_env(&ex_out)?;
    assert_eq!(ex_env.verdict, Verdict::Established);
    assert!(!ex_env.proof_scope.as_ref().unwrap().bounded);
    Ok(())
}

// =========================================================================
// F5: 不足 --bound/--param 一括案内・--from-mapping 引き継ぎ・16 コマンド不変条件
// =========================================================================

#[test]
fn group_f_f5_batch_missing_bounds_from_mapping_and_16_commands() -> TRes {
    let ws = TempWs::new("f5_ux_from_mapping")?;
    let schema = r#"
schema Quota version 1 {
  entity Bucket "bucket" {
    used: Z "used tokens";
    limit: Z "limit tokens";
  }
}
"#;
    let law = r#"
law QuotaLaw using Quota {
  view valid_state(b: Bucket): Bool = b.used >= 0;
  operation consume(b: Bucket, delta: Z) when b.used + delta <= b.limit {
    b.used' = b.used + delta;
  }
  invariant required within_limit(b: Bucket) { b.used <= b.limit }
}
"#;
    let map = r#"
archmap MQuota using Quota {
  origin o1 observed via static_analysis @ "src/lib.rs:1-1";
  snapshot s0 by o1 {
    subject bk: Bucket { used = 2; limit = 10; }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;
    ws.write("src/lib.rs", "fn main() {}\n")?;

    // 1. 不足 --bound 2 件 + --param 1 件を 1 回のエラーで一括報告すること
    let (bc, bstdout, bstderr) = cli(
        &ws,
        &[
            "tla",
            "export",
            "--law-module",
            "QuotaLaw",
            "--snapshot",
            "s0",
            "--subject",
            "bk",
            "--out",
            "out_batch_err",
            "--create-parents",
        ],
    );
    assert_eq!(bc, 65, "expected exit 65 for missing bounds+params");
    let combined = format!("{bstdout}\n{bstderr}");
    assert!(
        combined.contains("--bound used="),
        "expected used bound suggestion in single batch error:\n{combined}"
    );
    assert!(
        combined.contains("--bound limit="),
        "expected limit bound suggestion in single batch error:\n{combined}"
    );
    assert!(
        combined.contains("--param consume.delta="),
        "expected param suggestion in single batch error:\n{combined}"
    );

    // 2. 初回エクスポート（--op / --state-constraint / --no-check-deadlock / --bound / --param）
    let (c1, _, e1) = cli(
        &ws,
        &[
            "tla",
            "export",
            "--law-module",
            "QuotaLaw",
            "--snapshot",
            "s0",
            "--subject",
            "bk",
            "--bound",
            "used=0..10",
            "--bound",
            "limit=0..10",
            "--param",
            "consume.delta=1..3",
            "--op",
            "consume",
            "--state-constraint",
            "valid_state",
            "--no-check-deadlock",
            "--out",
            "out_v1",
            "--create-parents",
        ],
    );
    assert_eq!(c1, 0, "v1 export failed: {e1}");

    // 3. --from-mapping で引き継ぎつつ used の上限だけ上書き再生成できること
    let (c2, _, e2) = cli(
        &ws,
        &[
            "tla",
            "export",
            "--from-mapping",
            "out_v1/tla-mapping.json",
            "--bound",
            "used=0..25",
            "--out",
            "out_v2",
            "--create-parents",
        ],
    );
    assert_eq!(c2, 0, "--from-mapping export failed: {e2}");
    let m2_text = std::fs::read_to_string(ws.root.join("out_v2/tla-mapping.json"))?;
    let m2 = archsig_ir::parse_wire_json(m2_text.as_bytes())?;
    let m2o = m2.as_obj("m2")?;
    assert_eq!(m2o["law_module"].as_str("lm")?, "QuotaLaw");
    assert_eq!(m2o["snapshot"].as_str("sn")?, "s0");
    assert!(!m2o["check_deadlock"].as_bool("cd")?);
    assert_eq!(m2o["selected_ops"].as_arr("so")?.len(), 1);
    assert_eq!(m2o["state_constraints"].as_arr("sc")?.len(), 1);
    let mut bounds_v2 = std::collections::BTreeMap::new();
    for v in m2o["variables"].as_arr("vars")? {
        let vo = v.as_obj("v")?;
        let bo = vo["bound"].as_obj("b")?;
        bounds_v2.insert(
            vo["short_field"].as_str("sf")?.to_owned(),
            (
                bo["min"].as_str("min")?.to_owned(),
                bo["max"].as_str("max")?.to_owned(),
            ),
        );
    }
    assert_eq!(bounds_v2["used"], ("0".to_owned(), "25".to_owned()));
    assert_eq!(bounds_v2["limit"], ("0".to_owned(), "10".to_owned()));
    assert!(
        m2o["param_bounds"]
            .as_obj("pb")?
            .contains_key("consume.delta")
    );

    // 4. トップレベル CLI サブコマンド数が厳密に 16 のままであること
    let (hc, hstdout, hstderr) = cli(&ws, &["help"]);
    assert_eq!(hc, 0, "help failed: {hstderr}");
    let henv = parse_env(&hstdout)?;
    let cmds = henv.findings[0].detail.as_obj("help")?["commands"].as_arr("commands")?;
    assert_eq!(
        cmds.len(),
        16,
        "top-level CLI commands must remain strictly 16"
    );
    Ok(())
}

// =========================================================================
// R1 監査回帰テスト（Major-1〜5 + Minor-1/2/4）
// =========================================================================

#[test]
fn group_f_r1_audit_regressions_majors_1_to_5() -> TRes {
    // --- Major-1: --from-mapping と TypeOK 超過提案が source_handle (--on) を保持する ---
    {
        let ws = TempWs::new("f_r1_m1_source_handle")?;
        let schema = r#"
schema S1 version 1 {
  entity Counter "counter" {
    val: Z "value";
  }
}
"#;
        let law = r#"
law L1 using S1 {
  operation inc(c: Counter) { c.val' = c.val + 1; }
  invariant required ge_two(c: Counter) { c.val >= 2 and c.val <= 4 }
  change repair_val(c: Counter, nv: Z) { allow c.val = nv cost 1; }
}
"#;
        let map = r#"
archmap M1 using S1 {
  origin o1 observed via static_analysis @ "src/lib.rs:1-1";
  snapshot s0 by o1 { subject c1: Counter { val = 0; } }
}
"#;
        ws.setup_ws(schema, law, map)?;
        ws.write("src/lib.rs", "fn main() {}\n")?;

        let (sc, sout, serr) = cli(
            &ws,
            &["solve", "--snapshot", "s0", "--change", "repair_val"],
        );
        assert_eq!(sc, 0, "solve failed: {serr}");
        let senv = parse_env(&sout)?;
        let shandle = format!("{}#0", require_handle(&senv));

        let (e1, _, err1) = cli(
            &ws,
            &[
                "tla",
                "export",
                "--law-module",
                "L1",
                "--on",
                &shandle,
                "--bound",
                "val=0..5",
                "--out",
                "run1",
                "--create-parents",
            ],
        );
        assert_eq!(e1, 0, "export --on failed: {err1}");

        // --from-mapping で境界を広げても source_handle (--on) と修復済み初期値 (val >= 2) が保持されること
        let (e2, _, err2) = cli(
            &ws,
            &[
                "tla",
                "export",
                "--from-mapping",
                "run1/tla-mapping.json",
                "--bound",
                "val=0..10",
                "--out",
                "run2",
                "--create-parents",
            ],
        );
        assert_eq!(e2, 0, "--from-mapping on --on handle failed: {err2}");
        let m2 =
            archsig_ir::parse_wire_json(&std::fs::read(ws.root.join("run2/tla-mapping.json"))?)?;
        let m2o = m2.as_obj("m2")?;
        assert_eq!(m2o["source_handle"].as_str("sh")?, shandle);
        let init_val: i64 = m2o["variables"].as_arr("vars")?[0].as_obj("v0")?["init_tla"]
            .as_str("init")?
            .parse()?;
        assert!(
            init_val >= 2,
            "expected repaired init value >= 2, got {init_val}"
        );

        // BoundExceeded の next_actions も --on <shandle> を維持すること
        let m1 =
            archsig_ir::parse_wire_json(&std::fs::read(ws.root.join("run1/tla-mapping.json"))?)?;
        let m1o = m1.as_obj("m1")?;
        let mod1 = m1o["module"].as_str("mod")?;
        let v_val = m1o["variables"].as_arr("vars")?[0].as_obj("v0")?["tla_var"].as_str("tv")?;
        let act1 = m1o["actions"].as_arr("acts")?[0].as_obj("a0")?["tla_action"].as_str("ta")?;
        ws.write(
            "run1/bound.log",
            &format!(
                "TLC2 Version 2.18\nParsing file {mod1}.tla\nError: Invariant TypeOK is violated.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\n/\\ {v_val} = {init_val}\n\nState 2: <{act1} line 10, col 1 to line 12, col 1 of module {mod1}>\n/\\ {v_val} = 6\n\n2 states generated, 2 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 2.\nFinished in 00s at (2026-12-27 00:00:00)\n"
            ),
        )?;
        let (ic, iout, ierr) = cli(
            &ws,
            &[
                "tla",
                "ingest",
                "--mapping",
                "run1/tla-mapping.json",
                "--tlc-log",
                "run1/bound.log",
                "--snapshot",
                "tla_bnd_on",
            ],
        );
        assert_eq!(ic, 2, "expected exit 2 (Undetermined): {ierr}");
        let ienv = parse_env(&iout)?;
        let widened_cmd = ienv
            .next_actions
            .iter()
            .find_map(|a| match a {
                NextAction::RunTla { command, .. } => Some(command.as_str()),
                _ => None,
            })
            .expect("missing widened RunTla command");
        assert!(
            widened_cmd.contains(&format!("--on {shandle}")),
            "widened command must preserve --on handle: {widened_cmd}"
        );
        assert!(
            !widened_cmd.contains("--snapshot s0"),
            "widened command must not revert to --snapshot s0: {widened_cmd}"
        );

        // Minor-2: TypeOK 違反なのに全変数が宣言境界内にある矛盾ログは exit 65 で fail-closed
        ws.write(
            "run1/bogus_typeok.log",
            &format!(
                "TLC2 Version 2.18\nParsing file {mod1}.tla\nError: Invariant TypeOK is violated.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\n/\\ {v_val} = 2\n\n2 states generated, 2 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 1.\nFinished in 00s at (2026-12-27 00:00:00)\n"
            ),
        )?;
        let (bc, _, berr) = cli(
            &ws,
            &[
                "tla",
                "ingest",
                "--mapping",
                "run1/tla-mapping.json",
                "--tlc-log",
                "run1/bogus_typeok.log",
                "--snapshot",
                "tla_bogus_bnd",
            ],
        );
        assert_eq!(
            bc, 65,
            "TypeOK violation with no variable outside bounds must fail closed with exit 65: {berr}"
        );
    }

    // --- Major-2: 複数主体 deadlock_found の独立検証が全主体を検査し非デッドロックを拒否する ---
    {
        let ws = TempWs::new("f_r1_m2_multi_deadlock")?;
        let schema = r#"
schema S2 version 1 {
  entity Worker "worker" {
    done: Bool "done";
  }
}
"#;
        let law = r#"
law L2 using S2 {
  operation finish(w: Worker) when not w.done { w.done' = true; }
  invariant required always_bool(w: Worker) { w.done or not w.done }
}
"#;
        let map = r#"
archmap M2 using S2 {
  origin o1 observed via static_analysis @ "src/lib.rs:1-1";
  snapshot s0 by o1 {
    subject w1: Worker { done = false; }
    subject w2: Worker { done = false; }
  }
}
"#;
        ws.setup_ws(schema, law, map)?;
        ws.write("src/lib.rs", "fn main() {}\n")?;
        let (ec, _, eerr) = cli(
            &ws,
            &[
                "tla",
                "export",
                "--law-module",
                "L2",
                "--snapshot",
                "s0",
                "--subject",
                "w1",
                "--subject",
                "w2",
                "--out",
                "out_dl",
                "--create-parents",
            ],
        );
        assert_eq!(ec, 0, "export failed: {eerr}");
        let m =
            archsig_ir::parse_wire_json(&std::fs::read(ws.root.join("out_dl/tla-mapping.json"))?)?;
        let mo = m.as_obj("m")?;
        let mod_name = mo["module"].as_str("mod")?;
        let mut vmap = std::collections::BTreeMap::new();
        for v in mo["variables"].as_arr("vars")? {
            let vo = v.as_obj("v")?;
            vmap.insert(
                vo["subject"].as_str("s")?.to_owned(),
                vo["tla_var"].as_str("tv")?.to_owned(),
            );
        }
        // w1 は done=TRUE（無効）だが w2 は done=FALSE（有効＝非デッドロック）
        ws.write(
            "out_dl/fake_dl.log",
            &format!(
                "TLC2 Version 2.18\nParsing file {mod_name}.tla\nError: Deadlock reached.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\n/\\ {} = TRUE\n/\\ {} = FALSE\n\n2 states generated, 2 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 1.\nFinished in 00s at (2026-12-27 00:00:00)\n",
                vmap["w1"], vmap["w2"]
            ),
        )?;
        let (ic, iout, ierr) = cli(
            &ws,
            &[
                "tla",
                "ingest",
                "--mapping",
                "out_dl/tla-mapping.json",
                "--tlc-log",
                "out_dl/fake_dl.log",
                "--snapshot",
                "snap_fake_dl",
            ],
        );
        assert_eq!(ic, 1, "ingest deadlock failed: {ierr}");
        let dl_h = require_handle(&parse_env(&iout)?);
        let (pc, pout, perr) = cli(&ws, &["plan-obs", "--test-cases", "--from-tla", &dl_h]);
        assert_eq!(
            pc, 2,
            "non-deadlock second subject w2_ce must fail closed (Undetermined, exit 2): stderr={perr}, stdout={pout}"
        );
        assert_eq!(parse_env(&pout)?.verdict, Verdict::Undetermined);
    }

    // --- Major-3 & Minor-4: 共有更新ペアのみ自己エイリアス除外 + エンティティ比較 w1 != w2 ---
    {
        let ws = TempWs::new("f_r1_m3_pair_alias")?;
        let schema = r#"
schema S3 version 1 {
  entity Wallet "wallet" { bal: Z "balance"; }
  entity Audit "audit" { enabled: Bool "enabled"; }
}
"#;
        let law = r#"
law L3 using S3 {
  operation transfer_audited(src: Wallet, dst: Wallet, a1: Audit, a2: Audit)
    when src != dst and a1.enabled and a2.enabled and src.bal >= 1
  {
    src.bal' = src.bal - 1;
    dst.bal' = dst.bal + 1;
  }
  invariant required non_neg(w: Wallet) { w.bal >= 0 }
}
"#;
        let map = r#"
archmap M3 using S3 {
  origin o1 observed via static_analysis @ "src/lib.rs:1-1";
  snapshot s0 by o1 {
    subject w1: Wallet { bal = 5; }
    subject w2: Wallet { bal = 2; }
    subject aud1: Audit { enabled = true; }
  }
}
"#;
        ws.setup_ws(schema, law, map)?;
        ws.write("src/lib.rs", "fn main() {}\n")?;
        let (ec, estdout, eerr) = cli(
            &ws,
            &[
                "tla",
                "export",
                "--law-module",
                "L3",
                "--snapshot",
                "s0",
                "--subject",
                "w1",
                "--subject",
                "w2",
                "--subject",
                "aud1",
                "--bound",
                "w1.bal=0..10",
                "--bound",
                "w2.bal=0..10",
                "--out",
                "out_m3",
                "--create-parents",
            ],
        );
        assert_eq!(
            ec, 0,
            "shared-mutation pair-only filtering + single Audit subject must succeed: stderr={eerr}, stdout={estdout}"
        );
        let m =
            archsig_ir::parse_wire_json(&std::fs::read(ws.root.join("out_m3/tla-mapping.json"))?)?;
        let mo = m.as_obj("m")?;
        assert_eq!(
            mo["actions"].as_arr("acts")?.len(),
            2,
            "expected (w1,w2,aud1,aud1) and (w2,w1,aud1,aud1)"
        );
        let assumps: Vec<&str> = mo["assumptions"]
            .as_arr("assumps")?
            .iter()
            .filter_map(|v| v.as_str("a").ok())
            .collect();
        assert!(
            assumps.contains(&"non_aliasing_shared_mutation:L3.transfer_audited"),
            "expected non_aliasing_shared_mutation assumption: {assumps:?}"
        );
    }

    // --- Major-4 & Minor-1: 細工 mapping（selected_ops / param_bounds / fairness）と非 lasso 活性ログの exit 65 拒否 ---
    {
        let ws = TempWs::new("f_r1_m4_tamper")?;
        let schema = r#"
schema S4 version 1 {
  entity Job "job" {
    x: Z "x";
    done: Bool "done";
  }
}
"#;
        let law = r#"
law L4 using S4 {
  view reached(j: Job): Bool = j.done;
  operation inc(j: Job, d: Z) when not j.done { j.x' = j.x + d; }
  invariant required le5(j: Job) { j.x <= 5 }
}
"#;
        let map = r#"
archmap M4 using S4 {
  origin o1 observed via static_analysis @ "src/lib.rs:1-1";
  snapshot s0 by o1 { subject j1: Job { x = 0; done = false; } }
}
"#;
        ws.setup_ws(schema, law, map)?;
        ws.write("src/lib.rs", "fn main() {}\n")?;
        let (ec, _, eerr) = cli(
            &ws,
            &[
                "tla",
                "export",
                "--law-module",
                "L4",
                "--snapshot",
                "s0",
                "--subject",
                "j1",
                "--bound",
                "x=0..5",
                "--param",
                "inc.d=1..2",
                "--op",
                "inc",
                "--eventually",
                "reached",
                "--fairness",
                "weak",
                "--out",
                "out_m4",
                "--create-parents",
            ],
        );
        assert_eq!(ec, 0, "export failed: {eerr}");
        let orig_map = std::fs::read_to_string(ws.root.join("out_m4/tla-mapping.json"))?;
        let mo = archsig_ir::parse_wire_json(orig_map.as_bytes())?;
        let mod_name = mo.as_obj("m")?["module"].as_str("mod")?;
        let prop_tla = mo.as_obj("m")?["properties"].as_arr("p")?[0].as_obj("p0")?["tla_property"]
            .as_str("tp")?;
        let v_x = mo.as_obj("m")?["variables"]
            .as_arr("vs")?
            .iter()
            .find_map(|v| {
                let vo = v.as_obj("v").ok()?;
                (vo["short_field"].as_str("sf").ok()? == "x")
                    .then(|| vo["tla_var"].as_str("tv").ok().map(str::to_owned))
                    .flatten()
            })
            .unwrap();
        let v_done = mo.as_obj("m")?["variables"]
            .as_arr("vs")?
            .iter()
            .find_map(|v| {
                let vo = v.as_obj("v").ok()?;
                (vo["short_field"].as_str("sf").ok()? == "done")
                    .then(|| vo["tla_var"].as_str("tv").ok().map(str::to_owned))
                    .flatten()
            })
            .unwrap();
        let pass_log = format!(
            "TLC2 Version 2.18\nParsing file {mod_name}.tla\nModel checking completed. No error has been found.\n2 states generated, 2 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 1.\nFinished in 00s at (2026-12-27 00:00:00)\n"
        );
        ws.write("out_m4/pass.log", &pass_log)?;

        // (a) selected_ops にシェルメタ文字を含む細工 mapping -> exit 65
        let bad_sel = orig_map.replace("\"inc\"", "\"inc; id\"");
        ws.write("out_m4/bad_sel.json", &bad_sel)?;
        let (c1, _, _) = cli(
            &ws,
            &[
                "tla",
                "ingest",
                "--mapping",
                "out_m4/bad_sel.json",
                "--tlc-log",
                "out_m4/pass.log",
                "--snapshot",
                "s_bad1",
            ],
        );
        assert_eq!(c1, 65, "shell metachar in selected_ops must fail with 65");

        // (b) param_bounds キーにシェルメタ文字を含む細工 mapping -> exit 65
        let bad_pb = orig_map.replace("\"inc.d\"", "\"inc.d; id\"");
        ws.write("out_m4/bad_pb.json", &bad_pb)?;
        let (c2, _, _) = cli(
            &ws,
            &[
                "tla",
                "ingest",
                "--mapping",
                "out_m4/bad_pb.json",
                "--tlc-log",
                "out_m4/pass.log",
                "--snapshot",
                "s_bad2",
            ],
        );
        assert_eq!(
            c2, 65,
            "shell metachar in param_bounds key must fail with 65"
        );

        // (c) Minor-1: lasso 終端（Back to state / Stuttering）が欠落した途中切れ活性ログ -> exit 65
        let truncated_live = format!(
            "TLC2 Version 2.18\nParsing file {mod_name}.tla\nError: Temporal properties were violated.\nError: Property {prop_tla} is violated.\nError: The following behavior constitutes a counter-example:\nState 1: <Initial predicate>\n/\\ {v_x} = 0\n/\\ {v_done} = FALSE\n\n2 states generated, 2 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 1.\nFinished in 00s at (2026-12-27 00:00:00)\n"
        );
        ws.write("out_m4/trunc_live.log", &truncated_live)?;
        let (c3, _, _) = cli(
            &ws,
            &[
                "tla",
                "ingest",
                "--mapping",
                "out_m4/tla-mapping.json",
                "--tlc-log",
                "out_m4/trunc_live.log",
                "--snapshot",
                "s_bad3",
            ],
        );
        assert_eq!(
            c3, 65,
            "liveness log missing Back to state / Stuttering closure must fail with 65"
        );
    }

    // --- Major-5: --from-mapping での主体拡張・--op 絞り込みが競合/未使用エラーにならない ---
    {
        let ws = TempWs::new("f_r1_m5_from_mapping_scope")?;
        let schema = r#"
schema S5 version 1 {
  entity Wallet "wallet" { bal: Z "balance"; }
}
"#;
        let law = r#"
law L5 using S5 {
  operation add_one(w: Wallet, d1: Z) { w.bal' = w.bal + d1; }
  operation sub_one(w: Wallet, d2: Z) { w.bal' = w.bal - d2; }
  invariant required non_neg(w: Wallet) { w.bal >= 0 }
}
"#;
        let map = r#"
archmap M5 using S5 {
  origin o1 observed via static_analysis @ "src/lib.rs:1-1";
  snapshot s0 by o1 {
    subject w1: Wallet { bal = 5; }
    subject w2: Wallet { bal = 3; }
  }
}
"#;
        ws.setup_ws(schema, law, map)?;
        ws.write("src/lib.rs", "fn main() {}\n")?;

        // 1. 単一主体 w1 + 2 操作で初回エクスポート
        let (c1, _, e1) = cli(
            &ws,
            &[
                "tla",
                "export",
                "--law-module",
                "L5",
                "--snapshot",
                "s0",
                "--subject",
                "w1",
                "--bound",
                "bal=0..10",
                "--param",
                "add_one.d1=1..2",
                "--param",
                "sub_one.d2=1..2",
                "--out",
                "v1",
                "--create-parents",
            ],
        );
        assert_eq!(c1, 0, "v1 export failed: {e1}");

        // 2. --from-mapping で単一主体 -> 2 主体 (w1, w2) へ拡張しても conflicting_bound にならないこと
        let (c2, out2, e2) = cli(
            &ws,
            &[
                "tla",
                "export",
                "--from-mapping",
                "v1/tla-mapping.json",
                "--subject",
                "w1",
                "--subject",
                "w2",
                "--bound",
                "w2.bal=0..10",
                "--out",
                "v2",
                "--create-parents",
            ],
        );
        assert_eq!(
            c2, 0,
            "expanding single-subject mapping to 2 subjects failed: stderr={e2}, stdout={out2}"
        );

        // 3. --from-mapping で --op add_one へ絞り込み、さらに --subject w1 に戻しても
        //    対象外になった w2.bal / sub_one.d2 の引き継ぎが自動除外されて成功すること
        let (c3, out3, e3) = cli(
            &ws,
            &[
                "tla",
                "export",
                "--from-mapping",
                "v2/tla-mapping.json",
                "--subject",
                "w1",
                "--op",
                "add_one",
                "--out",
                "v3",
                "--create-parents",
            ],
        );
        assert_eq!(
            c3, 0,
            "narrowing --subject and --op via --from-mapping failed: stderr={e3}, stdout={out3}"
        );
    }

    Ok(())
}

// =========================================================================
// R2 監査回帰テスト（Major-1〜3 + Minor-1）
// =========================================================================

#[test]
fn group_f_r2_audit_regressions_majors_1_to_3() -> TRes {
    // --- R2 Major-1: 2 エンティティ同名フィールドでの --from-mapping + 部分 --subject が別エンティティへ境界漏れしない ---
    {
        let ws = TempWs::new("f_r2_m1_partial_subject_bleed")?;
        let schema = r#"
schema Shop2 version 1 {
  entity Order "order" { count: Z "order count"; }
  entity Inventory "inventory" { count: Z "inventory count"; }
}
"#;
        let law = r#"
law Shop2Law using Shop2 {
  operation take(o: Order, i: Inventory) when i.count >= o.count {
    i.count' = i.count - o.count;
  }
  invariant required non_neg(o: Order, i: Inventory) { i.count >= 0 and o.count >= 0 }
}
"#;
        let map = r#"
archmap MShop2 using Shop2 {
  origin o1 observed via static_analysis @ "src/lib.rs:1-1";
  snapshot s0 by o1 {
    subject o1: Order { count = 1; }
    subject i1: Inventory { count = 5; }
  }
}
"#;
        ws.setup_ws(schema, law, map)?;
        ws.write("src/lib.rs", "fn main() {}\n")?;

        let (c1, _, e1) = cli(
            &ws,
            &[
                "tla",
                "export",
                "--law-module",
                "Shop2Law",
                "--snapshot",
                "s0",
                "--subject",
                "o1",
                "--subject",
                "i1",
                "--bound",
                "o1.count=0..10",
                "--bound",
                "i1.count=0..100",
                "--out",
                "run1",
                "--create-parents",
            ],
        );
        assert_eq!(c1, 0, "run1 export failed: {e1}");

        // (a) --subject o1 のみ指定し i1.count を与えない場合、o1.count=0..10 が i1.count へサイレント適用されず exit 65
        let (c_miss, out_miss, err_miss) = cli(
            &ws,
            &[
                "tla",
                "export",
                "--from-mapping",
                "run1/tla-mapping.json",
                "--subject",
                "o1",
                "--out",
                "run2_miss",
                "--create-parents",
            ],
        );
        assert_eq!(
            c_miss, 65,
            "o1.count bound must NOT silently leak onto auto-completed i1.count: stdout={out_miss}, stderr={err_miss}"
        );

        // (b) --subject o1 に加えて i1.count=0..50 を明示すれば conflicting_bound なしで成功すること
        let (c_ok, out_ok, err_ok) = cli(
            &ws,
            &[
                "tla",
                "export",
                "--from-mapping",
                "run1/tla-mapping.json",
                "--subject",
                "o1",
                "--bound",
                "i1.count=0..50",
                "--out",
                "run2_ok",
                "--create-parents",
            ],
        );
        assert_eq!(
            c_ok, 0,
            "explicit i1.count bound with partial --subject must succeed without conflicting_bound: stdout={out_ok}, stderr={err_ok}"
        );
    }

    // --- R2 Major-2: 最小実現ハンドル (--on <h_mr>) 由来の --from-mapping が --law-module あり/なし両方で成功 ---
    {
        let ws = TempWs::new("f_r2_m2_realization_from_mapping")?;
        let schema = r#"
schema LinZ version 1 {
  entity State "linear state" {
    x: Z "coordinate";
  }
}
"#;
        let law = r#"
law LLinZ using LinZ {
  operation step_x(s: State) {
    s.x' = s.x + s.x;
  }
  invariant required ge0(s: State) { s.x >= 0 }
}
"#;
        let map = r#"
archmap MLinZ using LinZ {
  origin o1 observed via runtime_observation @ "src/lib.rs:1-1";
  snapshot s0 by o1 {
    subject st: State { x = 1; }
  }
  trace t_lin on LinZ.State observing Z by o1 {
    [] => 1;
    [step_x] => 2;
    [step_x, step_x] => 4;
  }
}
"#;
        ws.setup_ws(schema, law, map)?;
        ws.write("src/lib.rs", "fn main() {}\n")?;

        let (pc, pout, perr) = cli(&ws, &["plan-obs", "--from-trace", "t_lin"]);
        assert_eq!(
            pc, 0,
            "plan-obs --from-trace failed: stderr={perr}, stdout={pout}"
        );
        let mr_handle = require_handle(&parse_env(&pout)?);

        // (a) --law-module 指定あり -> --from-mapping で境界拡張
        let (e1, o1, err1) = cli(
            &ws,
            &[
                "tla",
                "export",
                "--on",
                &mr_handle,
                "--law-module",
                "LLinZ",
                "--bound",
                "x=0..10",
                "--out",
                "mr_with_law_1",
                "--create-parents",
            ],
        );
        assert_eq!(e1, 0, "realization export with law failed: {err1}\n{o1}");
        let (e1b, o1b, err1b) = cli(
            &ws,
            &[
                "tla",
                "export",
                "--from-mapping",
                "mr_with_law_1/tla-mapping.json",
                "--bound",
                "x=0..20",
                "--out",
                "mr_with_law_2",
                "--create-parents",
            ],
        );
        assert_eq!(
            e1b, 0,
            "--from-mapping on realization (with --law-module) failed: {err1b}\n{o1b}"
        );

        // (b) --law-module 省略 -> --from-mapping で境界拡張
        let (e2, o2, err2) = cli(
            &ws,
            &[
                "tla",
                "export",
                "--on",
                &mr_handle,
                "--bound",
                "x=0..10",
                "--out",
                "mr_no_law_1",
                "--create-parents",
            ],
        );
        assert_eq!(e2, 0, "realization export without law failed: {err2}\n{o2}");
        let (e2b, o2b, err2b) = cli(
            &ws,
            &[
                "tla",
                "export",
                "--from-mapping",
                "mr_no_law_1/tla-mapping.json",
                "--bound",
                "x=0..25",
                "--out",
                "mr_no_law_2",
                "--create-parents",
            ],
        );
        assert_eq!(
            e2b, 0,
            "--from-mapping on realization (without --law-module) failed: {err2b}\n{o2b}"
        );
    }

    // --- R2 Major-3 & Minor-1: param_bounds 値改ざん・不正 param_domain・不正 lasso 順序の exit 65 拒否 ---
    {
        let ws = TempWs::new("f_r2_m3_param_and_lasso_order")?;
        let schema = r#"
schema S6 version 1 {
  entity Job "job" { x: Z "x"; done: Bool "done"; }
}
"#;
        let law = r#"
law L6 using S6 {
  view reached(j: Job): Bool = j.done;
  operation inc(j: Job, d: Z) when not j.done { j.x' = j.x + d; }
  invariant required le5(j: Job) { j.x <= 5 }
}
"#;
        let map = r#"
archmap M6 using S6 {
  origin o1 observed via static_analysis @ "src/lib.rs:1-1";
  snapshot s0 by o1 { subject j1: Job { x = 0; done = false; } }
}
"#;
        ws.setup_ws(schema, law, map)?;
        ws.write("src/lib.rs", "fn main() {}\n")?;
        let (ec, _, eerr) = cli(
            &ws,
            &[
                "tla",
                "export",
                "--law-module",
                "L6",
                "--snapshot",
                "s0",
                "--subject",
                "j1",
                "--bound",
                "x=0..5",
                "--param",
                "inc.d=1..2",
                "--eventually",
                "reached",
                "--out",
                "out_r2",
                "--create-parents",
            ],
        );
        assert_eq!(ec, 0, "export failed: {eerr}");
        let orig_map = std::fs::read_to_string(ws.root.join("out_r2/tla-mapping.json"))?;
        let mo = archsig_ir::parse_wire_json(orig_map.as_bytes())?;
        let mod_name = mo.as_obj("m")?["module"].as_str("mod")?;
        let prop_tla = mo.as_obj("m")?["properties"].as_arr("p")?[0].as_obj("p0")?["tla_property"]
            .as_str("tp")?;
        let pass_log = format!(
            "TLC2 Version 2.18\nParsing file {mod_name}.tla\nModel checking completed. No error has been found.\n2 states generated, 2 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 1.\nFinished in 00s at (2026-12-27 00:00:00)\n"
        );
        ws.write("out_r2/pass.log", &pass_log)?;

        // (a) param_bounds の上限値のみ 2 -> 999 へ改ざん（assumptions は 1..2 のまま） -> exit 65
        let tampered_val = orig_map.replace("\"max\": \"2\"", "\"max\": \"999\"");
        ws.write("out_r2/tampered_pb_val.json", &tampered_val)?;
        let (c1, _, _) = cli(
            &ws,
            &[
                "tla",
                "ingest",
                "--mapping",
                "out_r2/tampered_pb_val.json",
                "--tlc-log",
                "out_r2/pass.log",
                "--snapshot",
                "s_t1",
            ],
        );
        assert_eq!(
            c1, 65,
            "tampered param_bounds range differing from assumptions must fail with 65"
        );

        // (b) assumptions の param_domain 書式不正 -> exit 65
        let tampered_assump =
            orig_map.replace("param_domain:inc.d in 1..2", "param_domain:malformed");
        ws.write("out_r2/tampered_assump.json", &tampered_assump)?;
        let (c2, _, _) = cli(
            &ws,
            &[
                "tla",
                "ingest",
                "--mapping",
                "out_r2/tampered_assump.json",
                "--tlc-log",
                "out_r2/pass.log",
                "--snapshot",
                "s_t2",
            ],
        );
        assert_eq!(
            c2, 65,
            "malformed param_domain assumption must fail with 65"
        );

        // (c) Minor-1: State 1 より前に Stuttering が出る破損ログ -> exit 65
        let bad_order_log = format!(
            "TLC2 Version 2.18\nParsing file {mod_name}.tla\nError: Temporal properties were violated.\nError: Property {prop_tla} is violated.\nStuttering\nState 1: <Initial predicate>\n/\\ x = 0\n/\\ done = FALSE\n\n2 states generated, 2 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 1.\nFinished in 00s at (2026-12-27 00:00:00)\n"
        );
        ws.write("out_r2/bad_order.log", &bad_order_log)?;
        let (c3, _, _) = cli(
            &ws,
            &[
                "tla",
                "ingest",
                "--mapping",
                "out_r2/tla-mapping.json",
                "--tlc-log",
                "out_r2/bad_order.log",
                "--snapshot",
                "s_t3",
            ],
        );
        assert_eq!(
            c3, 65,
            "premature Stuttering before State 1 must fail with 65"
        );
    }

    Ok(())
}
