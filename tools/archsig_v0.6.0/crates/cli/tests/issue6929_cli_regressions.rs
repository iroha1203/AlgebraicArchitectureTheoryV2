//! Issue #6929: 有限制御ガード付き多項式操作に対する `verify --all-words` 実 CLI E2E テスト。

use crate::common;

use archsig_ir::{UndeterminedCode, Verdict};
use common::{TRes, TempWs, cli, parse_env};
use std::fs;

#[test]
fn e2e_finite_control_all_words_established_counterexample_evidence_and_prop24_7() -> TRes {
    let ws = TempWs::new("issue6929_e2e")?;
    let schema = r#"
schema OrdSch version 1 {
  data Stage "段階" { Draft "下書"; Confirmed "確認"; Settled "精算"; }
  entity Order "注文" {
    stage: Stage "段階";
    due: Q "請求";
    paid: Q "支払";
    tag: Z "タグ";
  }
}
"#;
    let law = r#"
law OrdRules using OrdSch {
  invariant required safe_settled(o: Order) when o.stage == Stage.Settled {
    o.due == o.paid
  }

  operation bump_draft(o: Order, d: Q) when o.stage == Stage.Draft {
    o.due' = o.due + d;
  }

  operation pay_full(o: Order) when o.stage == Stage.Draft {
    o.stage' = Stage.Confirmed;
    o.paid' = o.due;
  }

  operation settle_safe(o: Order) when o.stage == Stage.Confirmed {
    o.stage' = Stage.Settled;
  }
}
"#;
    let map = r#"
archmap M using OrdSch {
  origin o observed via static_analysis @ "src/order.rs:5-20";
  snapshot v_ok by o {
    subject ord_ok: Order { stage = Stage.Draft; due = 10; paid = 0; tag = 0; }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;
    fs::create_dir_all(ws.root.join("src"))?;
    fs::write(
        ws.root.join("src/order.rs"),
        "// line 1\n// line 2\n// line 3\n// line 4\nfn process_order() {}\n",
    )?;

    // 1. Finite-control safe system -> exit 0 (Established) with evidence closure_identities & control_location_ideals
    let ok_out = cli(
        &ws,
        &[
            "verify",
            "--snapshot",
            "v_ok",
            "--target",
            "OrdRules.safe_settled",
            "--all-words",
            "--entity",
            "OrdSch.Order",
        ],
    );
    let ok_env = parse_env(&ok_out)?;
    assert_eq!(
        ok_env.verdict,
        Verdict::Established,
        "ok_out={}",
        ok_out.stdout
    );
    assert_eq!(ok_env.exit_code, 0);
    assert!(ok_env.proof_scope.as_ref().unwrap().reevaluation_verified);
    let handle = ok_env.handle.as_deref().expect("verify handle");
    let show_ev = cli(&ws, &["show", handle, "--evidence"]);
    assert_eq!(show_ev.exit_code, 0, "stderr={}", show_ev.stderr);
    assert!(show_ev.stdout.contains("control_location_ideals"));
    assert!(show_ev.stdout.contains("closure_identities"));
    assert!(show_ev.stdout.contains("control_location_count"));

    // 2. Broken transition -> exit 1 (Refuted) with shortest multi-step counterexample & reevaluation_verified = true
    let law_broken = r#"
law OrdRules using OrdSch {
  invariant required safe_settled(o: Order) when o.stage == Stage.Settled {
    o.due == o.paid
  }
  operation confirm(o: Order) when o.stage == Stage.Draft {
    o.stage' = Stage.Confirmed;
    o.due' = o.due + 10;
  }
  operation settle(o: Order) when o.stage == Stage.Confirmed {
    o.stage' = Stage.Settled;
  }
}
"#;
    ws.write("laws/l.law", law_broken)?;
    let bad_out = cli(
        &ws,
        &[
            "verify",
            "--snapshot",
            "v_ok",
            "--target",
            "OrdRules.safe_settled",
            "--all-words",
            "--entity",
            "OrdSch.Order",
        ],
    );
    let bad_env = parse_env(&bad_out)?;
    assert_eq!(
        bad_env.verdict,
        Verdict::Refuted,
        "bad_out={}",
        bad_out.stdout
    );
    assert_eq!(bad_env.exit_code, 1);
    assert!(bad_env.proof_scope.as_ref().unwrap().reevaluation_verified);
    assert_eq!(bad_env.findings[0].code, "safe_scheme_counterexample_word");
    let det_str = format!("{:?}", bad_env.findings[0].detail);
    assert!(det_str.contains("confirm"));
    assert!(det_str.contains("settle"));

    // 3. Numeric guard (Prop 24.7) -> exit 2 (guarded_operation_requires_model_check + RunTla)
    let law_num_guard = r#"
law OrdRules using OrdSch {
  invariant required safe_settled(o: Order) when o.stage == Stage.Settled {
    o.due == o.paid
  }
  operation bump(o: Order) when o.tag > 0 {
    o.due' = o.due + 1;
  }
}
"#;
    ws.write("laws/l.law", law_num_guard)?;
    let num_out = cli(
        &ws,
        &[
            "verify",
            "--snapshot",
            "v_ok",
            "--target",
            "OrdRules.safe_settled",
            "--all-words",
            "--entity",
            "OrdSch.Order",
        ],
    );
    let num_env = parse_env(&num_out)?;
    assert_eq!(num_env.verdict, Verdict::Undetermined);
    assert_eq!(num_env.exit_code, 2);
    assert_eq!(
        num_env.findings[0].code,
        UndeterminedCode::GuardedOperationRequiresModelCheck.as_str()
    );
    assert!(num_out.stdout.contains("tla export"));
    Ok(())
}
