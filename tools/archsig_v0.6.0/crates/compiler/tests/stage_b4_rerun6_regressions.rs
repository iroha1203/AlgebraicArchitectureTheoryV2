//! Stage B-4 `$tool-review` Rerun 6 指摘 3 件（Finding 1–3）の回帰テスト。

use archsig_common::control::Control;
use archsig_compiler::shigure_bridge::CompileCtx;
use archsig_compiler::{PlanObsMode, PlanObsRequest, compile_and_run_plan_obs};
use archsig_ir::{SourceFreshness, UnifiedIr, Verdict, WireJson};
use archsig_lang::check::check_bundle;
use archsig_lang::parser::{
    archmap::parse_archmap_file, law::parse_law_file, schema::parse_schema_file,
    workspace::parse_workspace_file,
};
use archsig_lang::span::SourceFile;

fn compile_inline(schema: &str, law: &str, map: &str) -> UnifiedIr {
    let ws = "workspace R6 {\n  root \".\";\n  schemas [\"a.atoms\"];\n  laws [\"a.law\"];\n  maps [\"a.archmap\"];\n}\n".to_owned();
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

fn chevalley_region_is_empty(chev: &WireJson, field: &str) -> bool {
    let obj = chev.as_obj("chevalley").unwrap();
    let reg = obj.get(field).unwrap().as_obj(field).unwrap();
    match reg.get("is_empty").unwrap() {
        WireJson::Bool(b) => *b,
        other => panic!("expected bool for `{field}.is_empty`, got {other:?}"),
    }
}

#[test]
fn f1_parametric_change_invertible_separates_pre_and_post_and_checks_missing() {
    let schema = r#"
schema R6F1Sch version 1 {
  entity Box "box" {
    x: Q "x";
    y: Q "y";
  }
}
"#;
    let law = r#"
law R6F1Law using R6F1Sch {
  invariant required target(b: Box) {
    b.x * b.y == 0/1
  }
  change diff_y(b: Box, k: Q) {
    allow b.y = k;
    invertible b.y' - b.y;
  }
  change pre_y(b: Box, k: Q) {
    allow b.y = k;
    invertible b.y;
  }
}
"#;
    let map = r#"
archmap R6F1Map using R6F1Sch {
  origin o1 observed via runtime_observation @ "r6f1.rs:10";

  snapshot s_obs by o1 {
    subject b1: Box { x = missing; y = 1/1; }
  }

  snapshot s_miss by o1 {
    subject b1: Box { x = missing; y = missing; }
  }

  interpretation i_obs on s_obs {
    branch br1(p: Q) where p != 0/1 by o1 {
      b1.x = p;
    }
  }

  interpretation i_miss on s_miss {
    branch br1(p: Q) where p != 0/1 by o1 {
      b1.x = p;
    }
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

    // 1a. invertible b.y' - b.y -> k - 1 != 0 なので k = 0 が残り Established
    let (e_diff, ev_diff) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::Interpretation,
            interpretation: Some("i_obs".to_owned()),
            change: Some("R6F1Law.diff_y".to_owned()),
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_diff.verdict, Verdict::Established, "{e_diff:?}");
    let chev = &ev_diff.certificates["chevalley"];
    assert!(
        !chevalley_region_is_empty(chev, "robust_all_pass"),
        "{chev:?}"
    );

    // 1b. 事前値 b.y が missing の状態で invertible b.y -> UnobservedDependency (exit 2)
    let (e_miss, _) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::Interpretation,
            interpretation: Some("i_miss".to_owned()),
            change: Some("R6F1Law.pre_y".to_owned()),
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_miss.verdict, Verdict::Undetermined, "{e_miss:?}");
    assert_eq!(e_miss.exit_code, 2);
    assert!(
        e_miss
            .findings
            .iter()
            .any(|f| f.code == "unobserved_dependency"),
        "{:?}",
        e_miss.findings
    );
    assert!(
        e_miss
            .missing_slots
            .iter()
            .any(|s| s.subject == "b1" && s.field == "y"),
        "{:?}",
        e_miss.missing_slots
    );
}

#[test]
fn f2_bool_parameters_in_polynomial_scheme_enforce_booleanity() {
    let schema = r#"
schema R6F2Sch version 1 {
  entity Box "box" {
    flag: Bool "flag";
    f0: Bool "f0";
    f1: Bool "f1";
  }
}
"#;
    let law = r#"
law R6F2Law using R6F2Sch {
  invariant required impossible(b: Box) {
    b.flag != b.f0 and b.flag != b.f1
  }
  change ch_flag(b: Box, flag: Bool) {
    allow b.flag = flag;
  }
}
"#;
    let map = r#"
archmap R6F2Map using R6F2Sch {
  origin o1 observed via runtime_observation @ "r6f2.rs:10";

  snapshot s_discrete by o1 {
    subject b1: Box { flag = false; f0 = false; f1 = true; }
  }

  snapshot s_miss by o1 {
    subject b1: Box { flag = missing; f0 = false; f1 = true; }
  }

  interpretation i_disc on s_discrete {
    branch br_f by o1 { b1.flag = false; }
  }

  interpretation i_param on s_miss {
    branch br_b(flag: Bool) by o1 {
      b1.flag = flag;
    }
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

    // 2a. 有限解釈 + スカラー Bool 変更パラメータ ch_flag -> flag in {0, 1} のみで Refuted
    let (e_ch, ev_ch) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::Interpretation,
            interpretation: Some("i_disc".to_owned()),
            change: Some("R6F2Law.ch_flag".to_owned()),
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_ch.verdict, Verdict::Refuted, "{e_ch:?}");
    let chev_ch = &ev_ch.certificates["chevalley"];
    assert!(chevalley_region_is_empty(chev_ch, "p_plus"), "{chev_ch:?}");

    // 2b. Bool パラメータ分岐 i_param（変更なし）-> flag in {0, 1} のみで Refuted（p_plus 空）
    let (e_br, ev_br) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::Interpretation,
            interpretation: Some("i_param".to_owned()),
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_br.verdict, Verdict::Refuted, "{e_br:?}");
    let chev_br = &ev_br.certificates["chevalley"];
    assert!(chevalley_region_is_empty(chev_br, "p_plus"), "{chev_br:?}");
}

#[test]
fn f3_check_fibers_fails_closed_on_missing_or_zero_subjects() {
    let schema = r#"
schema R6F3Sch version 1 {
  entity Svc "svc" {
    ok: Bool "ok";
    tag: Z "tag";
  }
  entity Other "oth" {
    v: Z "v";
  }
}
"#;
    let law = r#"
law R6F3Law using R6F3Sch {
  expose ex_tag(s: Svc) {
    reads s.tag;
  }
  invariant required svc_ok(s: Svc) {
    s.ok == true
  }
  invariant required oth_ok(o: Other) {
    o.v == 0
  }
}
"#;
    let map = r#"
archmap R6F3Map using R6F3Sch {
  origin o1 observed via runtime_observation @ "r6f3.rs:10";

  // 3a. target が参照する ok が全主体で missing
  snapshot s_target_miss by o1 {
    subject s1: Svc { ok = missing; tag = 1; }
    subject s2: Svc { ok = missing; tag = 1; }
  }

  // 3b. target 自体は真偽確定するが、expose が読む tag が missing
  snapshot s_expose_miss by o1 {
    subject s1: Svc { ok = true; tag = missing; }
    subject s2: Svc { ok = false; tag = 1; }
  }

  // 3c. 評価対象主体が 0 件のスナップショット
  snapshot s_zero_subj by o1 {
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

    let (e_tm, _) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::CheckFibers,
            snapshot: Some("s_target_miss".to_owned()),
            targets: vec!["R6F3Law.svc_ok".to_owned()],
            exposes: vec!["R6F3Law.ex_tag".to_owned()],
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_tm.verdict, Verdict::Undetermined, "{e_tm:?}");
    assert_eq!(e_tm.exit_code, 2);
    assert!(
        e_tm.findings
            .iter()
            .any(|f| f.code == "unobserved_dependency"),
        "{:?}",
        e_tm.findings
    );
    assert!(!e_tm.missing_slots.is_empty());

    let (e_em, _) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::CheckFibers,
            snapshot: Some("s_expose_miss".to_owned()),
            targets: vec!["R6F3Law.svc_ok".to_owned()],
            exposes: vec!["R6F3Law.ex_tag".to_owned()],
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_em.verdict, Verdict::Undetermined, "{e_em:?}");
    assert_eq!(e_em.exit_code, 2);
    assert!(
        e_em.findings
            .iter()
            .any(|f| f.code == "unobserved_dependency"),
        "{:?}",
        e_em.findings
    );
    assert!(
        e_em.missing_slots
            .iter()
            .any(|m| m.subject == "s1" && m.field == "tag"),
        "{:?}",
        e_em.missing_slots
    );

    let (e_zs, _) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::CheckFibers,
            snapshot: Some("s_zero_subj".to_owned()),
            targets: vec!["R6F3Law.svc_ok".to_owned()],
            exposes: vec!["R6F3Law.ex_tag".to_owned()],
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_eq!(e_zs.verdict, Verdict::Undetermined, "{e_zs:?}");
    assert_eq!(e_zs.exit_code, 2);
    assert!(
        e_zs.findings
            .iter()
            .any(|f| f.code == "applicability_condition_not_met"),
        "{:?}",
        e_zs.findings
    );
}
