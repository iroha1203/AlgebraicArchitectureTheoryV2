//! Stage B-4 `$tool-review` Rerun 4 指摘 3 件の回帰テスト（R4-F1..R4-F3）。

use archsig_common::control::Control;
use archsig_compiler::shigure_bridge::CompileCtx;
use archsig_compiler::{PlanObsMode, PlanObsRequest, compile_and_run_plan_obs};
use archsig_ir::{SourceFreshness, UnifiedIr, Verdict};
use archsig_lang::check::check_bundle;
use archsig_lang::parser::{
    archmap::parse_archmap_file, law::parse_law_file, schema::parse_schema_file,
    workspace::parse_workspace_file,
};
use archsig_lang::span::SourceFile;
use std::collections::BTreeMap;

fn compile_inline(schema: &str, law: &str, map: &str) -> UnifiedIr {
    let ws = "workspace R4 {\n  root \".\";\n  schemas [\"a.atoms\"];\n  laws [\"a.law\"];\n  maps [\"a.archmap\"];\n}\n".to_owned();
    let f0 = SourceFile::new(0, "archsig.workspace".to_owned(), ws);
    let f1 = SourceFile::new(1, "a.atoms".to_owned(), schema.to_owned());
    let f2 = SourceFile::new(2, "a.law".to_owned(), law.to_owned());
    let f3 = SourceFile::new(3, "a.archmap".to_owned(), map.to_owned());
    let w = parse_workspace_file(&f0).unwrap();
    let s = parse_schema_file(&f1).unwrap();
    let l = parse_law_file(&f2).unwrap();
    let m = parse_archmap_file(&f3).unwrap();
    let bundle = check_bundle(vec![f0, f1, f2, f3], &w, &[s], &[l], &[m], None).unwrap();
    archsig_ir::lower_bundle(&bundle, None).unwrap()
}

#[test]
fn r4_f1_trace_compound_observing_domain_and_ignore_step_args() {
    let schema = r#"
schema R4F1Sch version 1 {
  entity PairQ "pq" {
    x: Q "x";
    y: Q "y";
  }
  entity Mod5 "m5" {
    v: Fp(5) "v";
  }
}
"#;
    let law = r#"
law R4F1Law using R4F1Sch {
  expose xy(p: PairQ) {
    reads p.x, p.y;
  }
  operation tick(p: PairQ) {
    p.x' = p.x + p.y;
    p.y' = p.x;
  }
  operation step_m5(m: Mod5) {
    m.v' = m.v;
  }
}
"#;
    let map = r#"
archmap R4F1Map using R4F1Sch {
  origin o observed via runtime_observation @ "r4f1.rs:10";

  snapshot s0 by o {
    subject p1: PairQ { x = 0/1; y = 1/1; }
  }

  // 1a. observing (Q, Q) に整数 0/1 と有理数 1/2 が混在 -> CoeffDomain::Q として受理
  trace tr_q_mixed on PairQ observing (Q, Q) by o {
    [ ] => (0, 0);
    [ tick(1) ] => (1, 1/2);
    [ tick(1), tick(1) ] => (1/2, 5/4);
    [ tick(1), tick(1), tick(1) ] => (7/4, 3/2);
  }

  // 1b. observing (Q, Q) で整数リテラルのみでも Z でなく Q と推論されること
  trace tr_q_ints on PairQ observing (Q, Q) by o {
    [ ] => (0, 1);
    [ tick(1) ] => (1, 0);
    [ tick(1), tick(1) ] => (1, 1);
    [ tick(1), tick(1), tick(1) ] => (2, 1);
  }

  // 1c. observing (Z, Q) の混合型は整数出力のみでも UnsupportedCoeffRing (exit 2)
  trace tr_zq_bad on PairQ observing (Z, Q) by o {
    [ ] => (0, 1);
    [ tick(1) ] => (1, 0);
  }

  // 1d. observing Fp(5) + 整数ステップ引数 tick/step_m5(1) -> Fp(5) として Established
  trace tr_fp5 on Mod5 observing Fp(5) by o {
    [ ] => 2 mod 5;
    [ step_m5(1) ] => 2 mod 5;
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctx = CompileCtx {
        ir: &ir,
        state_dir: None,
        control: &Control::unlimited(),
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };

    let (e_qm, _) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::FromTrace,
            trace: Some("tr_q_mixed".to_owned()),
            max_state_dims: BTreeMap::from([("PairQ".to_owned(), 2)]),
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_ne!(e_qm.verdict, Verdict::Undetermined, "{e_qm:?}");

    let (e_qi, ev_qi) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::FromTrace,
            trace: Some("tr_q_ints".to_owned()),
            compare: Some("R4F1Law".to_owned()),
            exposes: vec!["R4F1Law.xy".to_owned()],
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_qi.verdict, Verdict::Established, "{e_qi:?}");
    let hankel_dbg = format!("{:?}", ev_qi.certificates["hankel_realization"]);
    assert!(
        !hankel_dbg.contains("snf_diagonals") || hankel_dbg.contains("\"snf_diagonals\": Arr([])"),
        "expected Q domain realization instead of Z SNF: {hankel_dbg}"
    );

    let (e_zq, _) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::FromTrace,
            trace: Some("tr_zq_bad".to_owned()),
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_zq.verdict, Verdict::Undetermined);
    assert_eq!(e_zq.exit_code, 2);
    assert!(
        e_zq.findings
            .iter()
            .any(|f| f.code == "unsupported_coeff_ring")
    );

    let (e_fp, _) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::FromTrace,
            trace: Some("tr_fp5".to_owned()),
            max_state_dims: BTreeMap::from([("Mod5".to_owned(), 1)]),
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_fp.verdict, Verdict::Established, "{e_fp:?}");
}

#[test]
fn r4_f2_hankel_default_state_dim_uses_entity_scalar_field_count() {
    let schema = r#"
schema R4F2Sch version 1 {
  entity Pair "pr" {
    x: Z "x";
    y: Z "y";
  }
}
"#;
    let law = r#"
law FibLaw using R4F2Sch {
  expose rev_xy(p: Pair) {
    reads p.y, p.x;
  }
  operation tick(p: Pair) {
    p.x' = p.x + p.y;
    p.y' = p.x;
  }
}
"#;
    let map = r#"
archmap R4F2Map using R4F2Sch {
  origin o observed via runtime_observation @ "r4f2.rs:10";

  snapshot s0 by o {
    subject p1: Pair { x = 0; y = 1; }
  }

  trace tr_yx on Pair observing (Z, Z) by o {
    [ ] => (1, 0);
    [ tick(1) ] => (0, 1);
    [ tick(1), tick(1) ] => (1, 1);
    [ tick(1), tick(1), tick(1) ] => (1, 2);
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctx = CompileCtx {
        ir: &ir,
        state_dir: None,
        control: &Control::unlimited(),
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };

    // --max-state-dim を一切渡さなくても Pair のスカラー場数 2 を自動採用して Established
    let (env, _) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::FromTrace,
            trace: Some("tr_yx".to_owned()),
            compare: Some("FibLaw".to_owned()),
            exposes: vec!["FibLaw.rev_xy".to_owned()],
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(env.verdict, Verdict::Established, "{env:?}");
    assert_eq!(env.exit_code, 0);
}

#[test]
fn r4_f3_interp_unrelated_view_param_colliding_with_subject_id_no_unobserved_leak() {
    let schema = r#"
schema R4F3Sch version 1 {
  entity Account "acc" {
    a: Z "a";
    secret: Z "secret";
  }
}
"#;
    let law = r#"
law R4F3Law using R4F3Sch {
  view leak(acc: Account): Z = acc.secret;
  invariant required a_is_one(acc: Account) {
    acc.a == 1
  }
}
"#;
    let map = r#"
archmap R4F3Map using R4F3Sch {
  origin o observed via static_analysis @ "r4f3.rs:10";

  // subject 名 `acc` と view 仮引数名 `acc` が偶然一致し、secret は Missing だが解釈分岐には無関係
  snapshot s0 by o {
    subject acc: Account { }
  }

  interpretation ip_a on s0 {
    branch lo by o { acc.a = 1; }
    branch hi by o { acc.a = 2; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctx = CompileCtx {
        ir: &ir,
        state_dir: None,
        control: &Control::unlimited(),
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };

    let (env, _) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::Interpretation,
            interpretation: Some("ip_a".to_owned()),
            targets: vec!["R4F3Law.a_is_one".to_owned()],
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(env.verdict, Verdict::Refuted, "{env:?}");
    assert_eq!(env.exit_code, 1);
    assert!(
        env.candidates.iter().any(|c| c.label == "acc.a"),
        "expected minimal observation acc.a, got: {:?}",
        env.candidates
    );
}
