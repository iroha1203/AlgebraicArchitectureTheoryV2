//! `solve --why-not`・Ariadne DAG/制御・診断上限の回帰テスト。

use crate::common;
use crate::common::TempDir;
use crate::common::compile_inline;
use crate::common::compile_multi;
use archsig_common::control::Checkpoint;
use archsig_common::control::Control;
use archsig_common::control::Signal;
use archsig_compiler::CompileCtx;
use archsig_compiler::ComposeRequest;
use archsig_compiler::DiffMode;
use archsig_compiler::DiffRequest;
use archsig_compiler::PlanObsMode;
use archsig_compiler::PlanObsRequest;
use archsig_compiler::SolveMode;
use archsig_compiler::SolveRequest;
use archsig_compiler::SolveRequestInput;
use archsig_compiler::TriageRequest;
use archsig_compiler::VerifyMode;
use archsig_compiler::VerifyRequest;
use archsig_compiler::WhyNotAssignment;
use archsig_compiler::compile_and_run_compose;
use archsig_compiler::compile_and_run_diff;
use archsig_compiler::compile_and_run_plan_obs;
use archsig_compiler::compile_and_run_solve;
use archsig_compiler::compile_and_run_triage;
use archsig_compiler::compile_and_run_verify;
use archsig_compiler::run_ariadne_optimize_scope_with_stats;
use archsig_ir::BackendKind;
use archsig_ir::InterruptKind;
use archsig_ir::IrRat;
use archsig_ir::IrValue;
use archsig_ir::NextAction;
use archsig_ir::SourceFreshness;
use archsig_ir::UndeterminedCode;
use archsig_ir::Verdict;
use archsig_ir::WireJson;
use archsig_ir::WireJsonExt;
use archsig_ir::resolve_exit_code;
use archsig_ir::validate_finding_detail;
use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::path::Path;
use std::sync::Arc;
use std::sync::atomic::AtomicUsize;
use std::sync::atomic::Ordering;

// --- merged from issue6918_schema_and_why_not ---

fn make_ctx<'a>(
    ir: &'a archsig_ir::UnifiedIr,
    state_dir: Option<&'a Path>,
    control: &'a Control,
) -> CompileCtx<'a> {
    common::test_ctx_with_state(ir, state_dir, control)
}

fn wire_field<'a>(w: &'a WireJson, key: &str) -> Option<&'a WireJson> {
    match w {
        WireJson::Obj(m) => m.get(key),
        _ => None,
    }
}

fn assert_all_details_valid(env: &archsig_ir::ResponseEnvelope) {
    assert!(
        env.validate(true).is_ok(),
        "envelope invalid: {:?}",
        env.issues
    );
    for f in &env.findings {
        assert!(
            matches!(f.detail, WireJson::Obj(_)),
            "finding `{}` must have Object detail",
            f.code
        );
        validate_finding_detail(f)
            .unwrap_or_else(|e| panic!("finding `{}` detail failed: {e}", f.code));
    }
}

#[test]
fn compute_commands_emit_validated_object_finding_details() {
    let tmp = TempDir::new("schema_compute");
    let schema = r#"
schema Sch version 1 {
  entity Item "item" {
    tier: Z "tier";
    cost: Z "cost";
    opt_flag: Bool "flag";
  }
}
"#;
    let law = r#"
law SchLaw using Sch {
  invariant required min_tier(x: Item) { x.tier >= 2 }
  invariant required min_cost(x: Item) { x.cost >= 10 }
  change fix_item(x: Item, p: Z, q: Z) {
    allow x.tier = p;
    allow x.cost = q;
  }
}
"#;
    let map = r#"
archmap SchMap using Sch {
  origin o_obs observed via static_analysis @ "src/main.rs:1";
  origin o_llm proposed via llm_candidate @ "src/main.rs:2";
  origin o_sta observed via static_analysis @ "src/main.rs:3";
  snapshot s_viol by o_obs {
    subject i1: Item { tier = 1; cost = 5; opt_flag = true; }
  }
  snapshot s_miss by o_obs {
    subject i1: Item { cost = 12; opt_flag = true; }
  }
  snapshot s_cand by o_obs {
    subject i1: Item { tier = 1; cost = 10; opt_flag = true; }
    candidate i1.tier = 3 by o_llm;
    candidate i1.tier = 5 by o_sta;
  }
  snapshot s_ok by o_obs {
    subject i1: Item { tier = 2; cost = 10; opt_flag = true; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctrl = Control::unlimited();
    let ctx = make_ctx(&ir, Some(&tmp.path), &ctrl);

    let (v_viol, _) = compile_and_run_verify(
        &ctx,
        &VerifyRequest {
            snapshot: Some("s_viol".to_owned()),
            ..VerifyRequest::default()
        },
    )
    .unwrap();
    assert_eq!(v_viol.verdict, Verdict::Refuted);
    assert!(!v_viol.findings.is_empty());
    assert_all_details_valid(&v_viol);

    let (v_miss, _) = compile_and_run_verify(
        &ctx,
        &VerifyRequest {
            snapshot: Some("s_miss".to_owned()),
            ..VerifyRequest::default()
        },
    )
    .unwrap();
    assert_eq!(v_miss.verdict, Verdict::Undetermined);
    assert_all_details_valid(&v_miss);

    let (p_obs, _) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::FromHandle,
            from_handle: Some(v_miss.handle.clone().unwrap()),
            ..PlanObsRequest::default()
        },
    )
    .unwrap();
    assert_all_details_valid(&p_obs);

    let (tr, _) = compile_and_run_triage(
        &ctx,
        &TriageRequest {
            snapshot: Some("s_cand".to_owned()),
            ..TriageRequest::default()
        },
    )
    .unwrap();
    assert_eq!(tr.verdict, Verdict::Refuted);
    assert_all_details_valid(&tr);

    let (df, _) = compile_and_run_diff(
        &ctx,
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("s_viol".to_owned()),
            target_snapshot: Some("s_ok".to_owned()),
            ..DiffRequest::default()
        },
    )
    .unwrap();
    assert_all_details_valid(&df);
}

#[test]
fn solve_why_not_reports_all_violations_without_short_circuiting_and_accepts_valid_finite() {
    let tmp = TempDir::new("whynot_finite");
    let schema = r#"
schema Fin version 1 {
  data Mode "mode" { A "a"; B "b"; C "c"; D "d"; }
  entity Node "node" {
    mode: Mode "m";
    pinned: Bool "p";
    tag: Z "t";
    score: Z "s";
  }
}
"#;
    let law = r#"
law FinLaw using Fin {
  view tag_double(n: Node): Z = n.tag + n.tag;
  invariant required ok_mode(n: Node) { n.mode != Mode.C }
  invariant required min_score(n: Node) { n.score >= 10 }
  change repair_node(n: Node) {
    fix n.pinned;
    fix tag_double;
    allow n.mode = Mode.A cost 2;
    allow n.mode = Mode.B cost 1;
    goal n.mode' == Mode.B;
  }
}
"#;
    let map = r#"
archmap FinMap using Fin {
  origin o1 observed via static_analysis @ "src/main.rs:1";
  snapshot s0 by o1 {
    subject n1: Node { mode = Mode.C; pinned = true; tag = 3; score = 5; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctrl = Control::unlimited();
    let ctx = make_ctx(&ir, Some(&tmp.path), &ctrl);

    // 1. 複数違反（fix field + fix view + finite out-of-range + goal + invariant）を短絡せずすべて報告する。
    let (refuted, _) = compile_and_run_solve(
        &ctx,
        &SolveRequest {
            change: "FinLaw.repair_node".to_owned(),
            snapshot: Some("s0".to_owned()),
            mode: SolveMode::WhyNot {
                assignments: vec![
                    WhyNotAssignment {
                        subject: "n1".to_owned(),
                        field: "pinned".to_owned(),
                        value: Some(IrValue::Bool(false)),
                        raw_repr: "n1.pinned=false".to_owned(),
                    },
                    WhyNotAssignment {
                        subject: "n1".to_owned(),
                        field: "tag".to_owned(),
                        value: Some(IrValue::Int(4.into())),
                        raw_repr: "n1.tag=4".to_owned(),
                    },
                    WhyNotAssignment {
                        subject: "n1".to_owned(),
                        field: "mode".to_owned(),
                        value: Some(IrValue::Ctor {
                            path: "Mode.D".to_owned(),
                            args: Vec::new(),
                        }),
                        raw_repr: "n1.mode=Mode.D".to_owned(),
                    },
                ],
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(refuted.verdict, Verdict::Refuted);
    assert_all_details_valid(&refuted);
    let codes: Vec<&str> = refuted.findings.iter().map(|f| f.code.as_str()).collect();
    assert!(codes.contains(&"why_not_fix_violated"), "codes={codes:?}");
    assert!(
        codes.contains(&"why_not_allow_out_of_scope"),
        "codes={codes:?}"
    );
    assert!(codes.contains(&"why_not_goal_violated"), "codes={codes:?}");
    assert!(
        codes.contains(&"why_not_invariant_violated"),
        "codes={codes:?}"
    );
    // fix は field と view の両方を独立に検査している。
    assert_eq!(
        refuted
            .findings
            .iter()
            .filter(|f| f.code == "why_not_fix_violated")
            .count(),
        2
    );

    // 2. 許容されないスロット変更 (`score` は allow 未記載だがここでは 10 に修正試み) は slot_not_allowed を返す。
    let (disallowed, _) = compile_and_run_solve(
        &ctx,
        &SolveRequest {
            change: "FinLaw.repair_node".to_owned(),
            snapshot: Some("s0".to_owned()),
            mode: SolveMode::WhyNot {
                assignments: vec![WhyNotAssignment {
                    subject: "n1".to_owned(),
                    field: "score".to_owned(),
                    value: Some(IrValue::Int(10.into())),
                    raw_repr: "n1.score=10".to_owned(),
                }],
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(disallowed.verdict, Verdict::Refuted);
    assert_all_details_valid(&disallowed);
    assert!(disallowed.findings.iter().any(|f| {
        f.code == "why_not_allow_out_of_scope"
            && matches!(
                wire_field(&f.detail, "reason"),
                Some(WireJson::Str(r)) if r == "slot_not_allowed"
            )
    }));

    // 3. `why-not` が競合フラグ（`diagnose=true`）と併用された場合は `usage` エラーを返す。
    let err = SolveRequest::try_from(SolveRequestInput {
        change: "FinLaw.repair_node".to_owned(),
        snapshot: Some("s0".to_owned()),
        diagnose: true,
        why_not: vec![WhyNotAssignment {
            subject: "n1".to_owned(),
            field: "mode".to_owned(),
            value: Some(IrValue::Ctor {
                path: "Mode.B".to_owned(),
                args: Vec::new(),
            }),
            raw_repr: "n1.mode=Mode.B".to_owned(),
        }],
        ..SolveRequestInput::default()
    })
    .unwrap_err();
    assert_eq!(err.code, "conflicting_flags");

    // 4. 全制約を満たすケース (`score >= 10` を満たすスナップショットで `mode = B`) は `established`。
    let map_ok = map.replace("score = 5;", "score = 12;");
    let ir_ok = compile_inline(schema, law, &map_ok);
    let ctx_ok = make_ctx(&ir_ok, Some(&tmp.path), &ctrl);
    let (ok, _) = compile_and_run_solve(
        &ctx_ok,
        &SolveRequest {
            change: "FinLaw.repair_node".to_owned(),
            snapshot: Some("s0".to_owned()),
            mode: SolveMode::WhyNot {
                assignments: vec![WhyNotAssignment {
                    subject: "n1".to_owned(),
                    field: "mode".to_owned(),
                    value: Some(IrValue::Ctor {
                        path: "Mode.B".to_owned(),
                        args: Vec::new(),
                    }),
                    raw_repr: "n1.mode=Mode.B".to_owned(),
                }],
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(
        ok.verdict,
        Verdict::Established,
        "findings={:?}, summary={}",
        ok.findings,
        ok.summary
    );
    assert_eq!(ok.candidates.len(), 1);
    assert!(ok.findings.is_empty());
}

#[test]
fn solve_why_not_algebraic_z_q_fp_reachability_and_undetermined() {
    let tmp = TempDir::new("whynot_alg");
    // Z 領域で `allow a.x = 2 * p`, `allow a.y = p + 1`: `x = 1` は整数 `p` が無く到達不能。
    let schema = r#"
schema Alg version 1 {
  entity Pair "pair" {
    x: Z "x";
    y: Z "y";
    qval: Q "q";
    fval: Fp(5) "f";
  }
}
"#;
    let law = r#"
law AlgLaw using Alg {
  invariant required sum_ok(a: Pair) { a.x + a.y == 4 }
  change step_z(a: Pair, p: Z) {
    allow a.x = 2 * p;
    allow a.y = p + 1;
  }
  change step_q(a: Pair, r: Q) {
    allow a.qval = 2 * r;
    invertible a.qval';
  }
}
"#;
    let law_fp = r#"
law FpLaw using Alg {
  invariant required fp_ok(a: Pair) { a.fval == 1 mod 5 }
  change step_fp(a: Pair, k: Fp(5)) {
    allow a.fval = k * k;
  }
}
"#;
    let map = r#"
archmap AlgMap using Alg {
  origin o1 observed via static_analysis @ "src/main.rs:1";
  snapshot s0 by o1 {
    subject a1: Pair { x = 0; y = 1; qval = 1/1; fval = 1 mod 5; }
  }
  snapshot s_miss by o1 {
    subject a1: Pair { x = 0; qval = 1/1; fval = 1 mod 5; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ir_fp = compile_multi(schema, &[("fp.law", law_fp)], map);
    let ctrl = Control::unlimited();
    let ctx = make_ctx(&ir, Some(&tmp.path), &ctrl);
    let ctx_fp = make_ctx(&ir_fp, Some(&tmp.path), &ctrl);

    // Z 到達不能 (`x = 1`)
    let (z_unreach, _) = compile_and_run_solve(
        &ctx,
        &SolveRequest {
            change: "AlgLaw.step_z".to_owned(),
            snapshot: Some("s0".to_owned()),
            mode: SolveMode::WhyNot {
                assignments: vec![WhyNotAssignment {
                    subject: "a1".to_owned(),
                    field: "x".to_owned(),
                    value: Some(IrValue::Int(1.into())),
                    raw_repr: "a1.x=1".to_owned(),
                }],
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(z_unreach.verdict, Verdict::Refuted);
    assert_all_details_valid(&z_unreach);
    assert!(
        z_unreach.findings.iter().any(|f| {
            f.code == "why_not_allow_out_of_scope"
                && matches!(
                    wire_field(&f.detail, "reason"),
                    Some(WireJson::Str(r)) if r == "algebraic_allow_unreachable"
                )
        }),
        "z_unreach findings={:?}, summary={}",
        z_unreach.findings,
        z_unreach.summary
    );

    // Q 可逆元 `invertible r` 違反 (`qval = 0/1` -> `r = 0`)
    let (q_inv, _) = compile_and_run_solve(
        &ctx,
        &SolveRequest {
            change: "AlgLaw.step_q".to_owned(),
            snapshot: Some("s0".to_owned()),
            mode: SolveMode::WhyNot {
                assignments: vec![WhyNotAssignment {
                    subject: "a1".to_owned(),
                    field: "qval".to_owned(),
                    value: Some(IrValue::Rat(
                        archsig_ir::IrRat::try_new(0.into(), 1.into()).unwrap(),
                    )),
                    raw_repr: "a1.qval=0".to_owned(),
                }],
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(q_inv.verdict, Verdict::Refuted);
    assert_all_details_valid(&q_inv);

    // Fp(5) の平方非剰余 (`2 mod 5` は `k^2 = 2 mod 5` 無解 -> 到達不能)
    let (fp_unreach, _) = compile_and_run_solve(
        &ctx_fp,
        &SolveRequest {
            change: "FpLaw.step_fp".to_owned(),
            snapshot: Some("s0".to_owned()),
            mode: SolveMode::WhyNot {
                assignments: vec![WhyNotAssignment {
                    subject: "a1".to_owned(),
                    field: "fval".to_owned(),
                    value: Some(IrValue::Fp {
                        value: 2.into(),
                        modulus: 5u32.into(),
                    }),
                    raw_repr: "a1.fval=2 mod 5".to_owned(),
                }],
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(fp_unreach.verdict, Verdict::Refuted);
    assert_all_details_valid(&fp_unreach);
    assert!(
        fp_unreach
            .findings
            .iter()
            .any(|f| f.code == "why_not_allow_out_of_scope"),
        "fp_unreach={:?}, verdict={:?}, summary={}",
        fp_unreach.findings,
        fp_unreach.verdict,
        fp_unreach.summary
    );

    // 未観測フィールド (`y` が `missing` のまま `a1.x=2`) -> `undetermined`
    let (undet, _) = compile_and_run_solve(
        &ctx,
        &SolveRequest {
            change: "AlgLaw.step_z".to_owned(),
            snapshot: Some("s_miss".to_owned()),
            mode: SolveMode::WhyNot {
                assignments: vec![WhyNotAssignment {
                    subject: "a1".to_owned(),
                    field: "x".to_owned(),
                    value: Some(IrValue::Int(2.into())),
                    raw_repr: "a1.x=2".to_owned(),
                }],
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(undet.verdict, Verdict::Undetermined);
    assert_all_details_valid(&undet);

    // 5. レビュー F-1/F-2/F-4 回帰検証:
    //    (a) Z + invertible の非単元 (`2 * p = 2, invertible a.x'` で `a1.x = 2`) は `why_not_goal_violated` (`invertible`)
    //    (b) Z + invertible で Z 上不能 (`a1.x = 1`) は `algebraic_allow_unreachable`
    //    (c) Q 非線形 (`allow a.qval = r * r` で `a1.qval = -1`) は `undetermined`（偽 `established` にしない）
    //    (d) `when` ガード不成立時は `goal` へ誤落下せず `undetermined` を維持しつつ `fix` 違反は検査
    let law_extra = r#"
law ExtraLaw using Alg {
  change z_inv(a: Pair, p: Z) {
    allow a.x = 2 * p;
    invertible a.x';
  }
  change q_nl(a: Pair, r: Q) {
    allow a.qval = r * r;
  }
  change q_inv(a: Pair, r: Q) {
    allow a.qval = 2 * r;
    invertible a.qval';
  }
  change guarded_chg(a: Pair) when a.x > 100 {
    fix a.y;
    allow a.x = 5;
    goal a.x' == 99;
  }
}
"#;
    let ir_ext = compile_multi(schema, &[("ext.law", law_extra)], map);
    let ctx_ext = make_ctx(&ir_ext, Some(&tmp.path), &ctrl);

    let (z_non_unit, _) = compile_and_run_solve(
        &ctx_ext,
        &SolveRequest {
            change: "ExtraLaw.z_inv".to_owned(),
            snapshot: Some("s0".to_owned()),
            mode: SolveMode::WhyNot {
                assignments: vec![WhyNotAssignment {
                    subject: "a1".to_owned(),
                    field: "x".to_owned(),
                    value: Some(IrValue::Int(2.into())),
                    raw_repr: "a1.x=2".to_owned(),
                }],
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(z_non_unit.verdict, Verdict::Refuted);
    assert!(
        z_non_unit
            .findings
            .iter()
            .any(|f| f.code == "why_not_goal_violated")
    );

    let (z_inv_unreach, _) = compile_and_run_solve(
        &ctx_ext,
        &SolveRequest {
            change: "ExtraLaw.z_inv".to_owned(),
            snapshot: Some("s0".to_owned()),
            mode: SolveMode::WhyNot {
                assignments: vec![WhyNotAssignment {
                    subject: "a1".to_owned(),
                    field: "x".to_owned(),
                    value: Some(IrValue::Int(1.into())),
                    raw_repr: "a1.x=1".to_owned(),
                }],
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(z_inv_unreach.verdict, Verdict::Refuted);
    assert!(
        z_inv_unreach
            .findings
            .iter()
            .any(|f| f.code == "why_not_allow_out_of_scope")
    );

    let (q_nonlin, _) = compile_and_run_solve(
        &ctx_ext,
        &SolveRequest {
            change: "ExtraLaw.q_nl".to_owned(),
            snapshot: Some("s0".to_owned()),
            mode: SolveMode::WhyNot {
                assignments: vec![WhyNotAssignment {
                    subject: "a1".to_owned(),
                    field: "qval".to_owned(),
                    value: Some(IrValue::Rat(
                        archsig_ir::IrRat::try_new((-1).into(), 1.into()).unwrap(),
                    )),
                    raw_repr: "a1.qval=-1".to_owned(),
                }],
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(q_nonlin.verdict, Verdict::Undetermined);
    assert_all_details_valid(&q_nonlin);

    // `when a.x > 100` が偽（`s0` で `x=0`）のとき `goal` は誤発火せず、`fix a.y` は検査される。
    let (when_undet, _) = compile_and_run_solve(
        &ctx_ext,
        &SolveRequest {
            change: "ExtraLaw.guarded_chg".to_owned(),
            snapshot: Some("s0".to_owned()),
            mode: SolveMode::WhyNot {
                assignments: vec![WhyNotAssignment {
                    subject: "a1".to_owned(),
                    field: "y".to_owned(),
                    value: Some(IrValue::Int(99.into())),
                    raw_repr: "a1.y=99".to_owned(),
                }],
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(when_undet.verdict, Verdict::Refuted);
    assert!(
        when_undet
            .findings
            .iter()
            .any(|f| f.code == "why_not_fix_violated")
    );
    assert!(
        !when_undet
            .findings
            .iter()
            .any(|f| f.code == "why_not_goal_violated")
    );

    // (e) Round-2 [2] 回帰: `Q + invertible` の有効割当 (`a1.qval = 4` -> `r = 2`) は `established`
    let (q_valid, _) = compile_and_run_solve(
        &ctx_ext,
        &SolveRequest {
            change: "ExtraLaw.q_inv".to_owned(),
            snapshot: Some("s0".to_owned()),
            mode: SolveMode::WhyNot {
                assignments: vec![WhyNotAssignment {
                    subject: "a1".to_owned(),
                    field: "qval".to_owned(),
                    value: Some(IrValue::Rat(
                        archsig_ir::IrRat::try_new(4.into(), 1.into()).unwrap(),
                    )),
                    raw_repr: "a1.qval=4".to_owned(),
                }],
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(
        q_valid.verdict,
        Verdict::Established,
        "findings={:?}",
        q_valid.findings
    );

    // (f) Round-2 [1] / #7041 回帰:
    // witness なしの非線形 `compose --compare-reading` 差異は偽 `Refuted` にせず `Undetermined` へ倒し、
    // 具体 witness を伴うアフィン不整合では `Refuted` と detail schema 検証を維持する。
    let nl_schema = r#"
schema NlSch version 1 {
  entity Pt "p" {
    x: Q "x";
    y: Q "y";
  }
}
"#;
    let coarse_law = r#"
law CoarseLaw using NlSch {
  invariant required r(p: Pt) { p.x * p.x + p.y * p.y == 1 }
}
"#;
    let fine_law = r#"
law FineLaw using NlSch {
  invariant required r(p: Pt) { p.x * p.x - p.y * p.y == 1 }
}
"#;
    let nl_map = r#"
archmap NlMap using NlSch {
  origin o observed via static_analysis @ "src/main.rs:1";
  snapshot s by o { subject p1: Pt { x = 1; y = 0; } }
}
"#;
    let ir_cmp = compile_multi(
        nl_schema,
        &[("coarse.law", coarse_law), ("fine.law", fine_law)],
        nl_map,
    );
    let ctx_cmp = make_ctx(&ir_cmp, Some(&tmp.path), &ctrl);
    let (cmp_res, _) = compile_and_run_compose(
        &ctx_cmp,
        &ComposeRequest::CompareReading {
            coarse: Some("CoarseLaw".to_owned()),
            fine: Some("FineLaw".to_owned()),
            correspondences: Vec::new(),
            snapshots: Vec::new(),
            coeff_target: None,
        },
    )
    .unwrap();
    assert_eq!(cmp_res.verdict, Verdict::Undetermined);
    assert_all_details_valid(&cmp_res);

    let aff_coarse_law = r#"
law CoarseAffLaw using NlSch {
  invariant required r(p: Pt) { p.x + p.y == 1 }
}
"#;
    let aff_fine_law = r#"
law FineAffLaw using NlSch {
  invariant required r(p: Pt) { p.x - p.y == 1 }
}
"#;
    let ir_cmp_aff = compile_multi(
        nl_schema,
        &[("coarse.law", aff_coarse_law), ("fine.law", aff_fine_law)],
        nl_map,
    );
    let ctx_cmp_aff = make_ctx(&ir_cmp_aff, Some(&tmp.path), &ctrl);
    let (cmp_aff, _) = compile_and_run_compose(
        &ctx_cmp_aff,
        &ComposeRequest::CompareReading {
            coarse: Some("CoarseAffLaw".to_owned()),
            fine: Some("FineAffLaw".to_owned()),
            correspondences: Vec::new(),
            snapshots: Vec::new(),
            coeff_target: None,
        },
    )
    .unwrap();
    assert_eq!(cmp_aff.verdict, Verdict::Refuted);
    assert_all_details_valid(&cmp_aff);
}

#[test]
fn issue7072_why_not_multi_fp_goal_preserves_resource_limit_and_adjust_limit() {
    let tmp = TempDir::new("whynot_fp_multi_limit");
    let schema = r#"
schema FpGoalSch version 1 {
  entity Pt "pt" {
    fval: Fp(5) "f";
  }
}
"#;
    let law = r#"
law FpGoalLaw using FpGoalSch {
  change set_fp(a: Pt, k: Fp(5)) {
    allow a.fval = k * k;
    goal k ^ 3 == 1 mod 5;
  }
}
"#;
    let map = r#"
archmap FpGoalMap using FpGoalSch {
  origin o1 observed via static_analysis @ "fp.rs:1";
  snapshot s0 by o1 {
    subject a1: Pt { fval = 1 mod 5; }
  }
}
"#;
    let mut ir = compile_inline(schema, law, map);
    let ctrl = Control::unlimited();
    let why_req = SolveRequest {
        change: "FpGoalLaw.set_fp".to_owned(),
        snapshot: Some("s0".to_owned()),
        mode: SolveMode::WhyNot {
            assignments: vec![WhyNotAssignment {
                subject: "a1".to_owned(),
                field: "fval".to_owned(),
                value: Some(IrValue::Fp {
                    value: 1.into(),
                    modulus: 5u32.into(),
                }),
                raw_repr: "a1.fval=1 mod 5".to_owned(),
            }],
        },
        ..SolveRequest::default()
    };
    let (ok_env, _) =
        compile_and_run_solve(&make_ctx(&ir, Some(&tmp.path), &ctrl), &why_req).unwrap();
    assert_eq!(ok_env.verdict, Verdict::Established);

    ir.limits.max_bigint_bits = 2;
    let (env, _) = compile_and_run_solve(&make_ctx(&ir, Some(&tmp.path), &ctrl), &why_req).unwrap();
    assert_eq!(env.verdict, Verdict::Undetermined);
    assert_eq!(resolve_exit_code(env.verdict, env.interrupt_kind), Ok(2));
    assert!(
        env.findings.iter().any(|f| {
            f.code == UndeterminedCode::ResourceLimitExceeded.as_str()
                && matches!(
                    wire_field(&f.detail, "limit_name"),
                    Some(WireJson::Str(n)) if n == "max_bigint_bits"
                )
        }),
        "expected resource_limit_exceeded finding with limit_name, got {:?}",
        env.findings
    );
    assert!(
        env.next_actions
            .iter()
            .any(|a| matches!(a, NextAction::AdjustLimit { limit_name, .. } if limit_name == "max_bigint_bits")),
        "expected AdjustLimit next_action, got {:?}",
        env.next_actions
    );
}

// --- merged from issue6931_ariadne_dag_lim1 ---

fn build_coupled_12_patch_dsl(patch5_x2_val: i64) -> (String, String, String) {
    let mut schema = String::from("schema Coupled12 version 1 {\n");
    for i in 0..12 {
        let _ = writeln!(
            schema,
            "  entity Patch{i:02} \"p{i}\" {{ x0: Q \"x0\"; x1: Q \"x1\"; x2: Q \"x2\"; x3: Q \"x3\"; bnd: Q \"b\"; edge: Q \"e\"; }}"
        );
    }
    schema.push_str("}\n");

    let mut law = String::from("law CoupledLaw using Coupled12 {\n");
    for i in 0..12 {
        let _ = writeln!(
            law,
            "  expose exp_{i:02}(p: Patch{i:02}) {{ reads p.x0, p.x1, p.x2, p.x3, p.bnd, p.edge; }}"
        );
        match i {
            0 => {
                let _ = writeln!(
                    law,
                    "  invariant required loc_{i:02}(p: Patch{i:02}) {{ p.x0 - p.bnd == 0 and p.x1 - p.x0 - p.edge == 0 and p.x1 == 1 and p.x2 + p.x3 == 2 }}"
                );
            }
            2 | 8 => {
                let _ = writeln!(
                    law,
                    "  invariant required loc_{i:02}(p: Patch{i:02}) {{ p.x0 - p.bnd == 0 and p.x1 - p.x0 + p.edge == 0 and p.x1 == 0 and p.x2 + p.x3 == 2 }}"
                );
            }
            5 => {
                let _ = writeln!(
                    law,
                    "  invariant required loc_{i:02}(p: Patch{i:02}) {{ p.x0 - p.bnd == 0 and p.x1 - p.x0 + p.edge == 0 and p.x1 == 1 and p.x2 + p.x3 == 2 }}"
                );
            }
            _ => {
                let _ = writeln!(
                    law,
                    "  invariant required loc_{i:02}(p: Patch{i:02}) {{ p.x0 - p.bnd == 0 and p.x1 - p.x0 == 1 and p.x2 + p.x3 == 2 }}"
                );
            }
        }
        if i + 1 < 12 {
            let _ = writeln!(
                law,
                "  invariant required couple_{i:02}(a: Patch{i:02}, b: Patch{next:02}) {{ a.bnd == b.bnd }}",
                next = i + 1
            );
        }
    }

    // change: 各パッチに内部変数 x0,x1,x3 + 境界変数 bnd (cost 0)、x2 は凍結観測値、{0, 2, 5, 8} に候補辺 (cost > 0)
    law.push_str("  change fix_all(\n");
    for i in 0..12 {
        let _ = writeln!(law, "    p{i:02}: Patch{i:02},");
        let _ = writeln!(
            law,
            "    v{i:02}_0: Q, v{i:02}_1: Q, v{i:02}_3: Q, vb_{i:02}: Q,",
            i = i
        );
    }
    law.push_str("    ve_00: Q, ve_02: Q, ve_05: Q, ve_08: Q\n  ) {\n");
    for i in 0..12 {
        let _ = writeln!(law, "    allow p{i:02}.x0 = v{i:02}_0 cost 0;");
        let _ = writeln!(law, "    allow p{i:02}.x1 = v{i:02}_1 cost 0;");
        let _ = writeln!(law, "    allow p{i:02}.x3 = v{i:02}_3 cost 0;");
        let _ = writeln!(law, "    allow p{i:02}.bnd = vb_{i:02} cost 0;");
    }
    law.push_str("    allow p00.edge = ve_00 cost 2;\n");
    law.push_str("    allow p02.edge = ve_02 cost 3;\n");
    law.push_str("    allow p05.edge = ve_05 cost 4;\n");
    law.push_str("    allow p08.edge = ve_08 cost 5;\n");
    law.push_str("  }\n}\n");

    let mut map = String::from(
        "archmap CoupledMap using Coupled12 {\n  origin o observed via static_analysis @ \"src/m.rs:1\";\n  snapshot s1 by o {\n",
    );
    for i in 0..12 {
        let x2_v = if i == 5 { patch5_x2_val } else { 0 };
        let _ = writeln!(
            map,
            "    subject n{i:02}: Patch{i:02} {{ x0 = 0; x1 = 0; x2 = {x2_v}; x3 = 0; bnd = 0; edge = 0; }}"
        );
    }
    map.push_str("  }\n}\n");
    (schema, law, map)
}

#[test]
fn issue6931_compiler_12_patch_ariadne_dual_and_dag_cache_byte_exact() {
    let tmp = TempDir::new("issue6931_cmp");
    let ctrl = Control::new(|_| None);
    let (s1, l1, m1) = build_coupled_12_patch_dsl(0);
    let ir1 = compile_inline(&s1, &l1, &m1);
    let ch1 = ir1.change_model.changes["CoupledLaw.fix_all"].clone();
    let req_opt = SolveRequest {
        change: "CoupledLaw.fix_all".to_owned(),
        snapshot: Some("s1".to_owned()),
        mode: SolveMode::Optimize {
            axes: vec!["scope".to_owned()],
            max_candidates: None,
        },
        ..SolveRequest::default()
    };
    let canon = req_opt.canonical_args("s1", &ch1.qname);

    // 1. 初回実行（第 2 段キャッシュへ全 12 葉と合併ノードを保存）
    let ctx1 = CompileCtx {
        ir: &ir1,
        state_dir: Some(&tmp.path),
        control: &ctrl,
        no_cache: false,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let run1 = run_ariadne_optimize_scope_with_stats(&ctx1, "s1", &ch1, &canon, None, &req_opt)
        .unwrap()
        .expect("Ariadne path must trigger on 12-patch coupled problem");
    assert_eq!(run1.envelope.verdict, Verdict::Established);
    assert!(
        run1.envelope
            .proof_scope
            .as_ref()
            .unwrap()
            .reevaluation_verified
    );
    assert_eq!(run1.cache_stats.leaf_misses, 12);
    assert!(run1.evidence.certificates.contains_key("ariadne"));
    let WireJson::Obj(ref ac) = run1.evidence.certificates["ariadne"] else {
        panic!("expected ariadne cert Obj");
    };
    assert_eq!(ac.get("patch_count"), Some(&WireJson::Nat(12)));
    // 上の連立式: bnd = b, b + e00 = 1, b - e02 = 0, b - e05 = 1, b - e08 = 0
    // e02 = b, e08 = b, e00 = 1 - b, e05 = b - 1.
    // b = 0 -> e00 = 1, e02 = 0, e05 = -1, e08 = 0 => scope {n00.edge, n05.edge}
    // b = 1 -> e00 = 0, e02 = 1, e05 = 0, e08 = 1 => scope {n02.edge, n08.edge}
    // 他は全解なし -> 極小範囲はちょうど {n00.edge, n05.edge} と {n02.edge, n08.edge}!
    let scopes_got: BTreeSet<BTreeSet<String>> = run1
        .envelope
        .candidates
        .iter()
        .map(|c| {
            let WireJson::Obj(o) = &c.payload else {
                panic!("cand Obj");
            };
            let WireJson::Arr(edges) = o.get("edges").unwrap() else {
                panic!("edges Arr");
            };
            edges
                .iter()
                .map(|w| match w {
                    WireJson::Str(s) => s.clone(),
                    _ => panic!("str"),
                })
                .collect()
        })
        .collect();
    let expected_scopes: BTreeSet<BTreeSet<String>> = [
        ["n00.edge".to_owned(), "n05.edge".to_owned()]
            .into_iter()
            .collect(),
        ["n02.edge".to_owned(), "n08.edge".to_owned()]
            .into_iter()
            .collect(),
    ]
    .into_iter()
    .collect();
    assert_eq!(scopes_got, expected_scopes);

    // 2. パッチ n05 の観測値のみを編集した workspace で第 2 段キャッシュ再利用 vs --no-cache
    let (s2, l2, m2) = build_coupled_12_patch_dsl(7);
    let ir2 = compile_inline(&s2, &l2, &m2);
    let ch2 = ir2.change_model.changes["CoupledLaw.fix_all"].clone();
    let ctx_cached = CompileCtx {
        ir: &ir2,
        state_dir: Some(&tmp.path),
        control: &ctrl,
        no_cache: false,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let run_cached =
        run_ariadne_optimize_scope_with_stats(&ctx_cached, "s1", &ch2, &canon, None, &req_opt)
            .unwrap()
            .expect("cached ariadne");
    assert_eq!(run_cached.cache_stats.leaf_hits, 11);
    assert_eq!(run_cached.cache_stats.leaf_misses, 1);

    let ctx_nocache = CompileCtx {
        ir: &ir2,
        state_dir: None,
        control: &ctrl,
        no_cache: true,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let run_nocache =
        run_ariadne_optimize_scope_with_stats(&ctx_nocache, "s1", &ch2, &canon, None, &req_opt)
            .unwrap()
            .expect("nocache ariadne");
    assert_eq!(
        run_cached.envelope.to_wire_json().to_pretty_json(),
        run_nocache.envelope.to_wire_json().to_pretty_json()
    );
    assert_eq!(
        run_cached.evidence.to_pretty_json(),
        run_nocache.evidence.to_pretty_json()
    );

    // 3. 通常 `compile_and_run_solve` 経路でも同一極小範囲と ReevalCheck 通過を確認
    let (plain_env, plain_ev) = compile_and_run_solve(&ctx_cached, &req_opt).unwrap();
    assert_eq!(plain_env.verdict, Verdict::Established);
    assert!(plain_ev.certificates.contains_key("ariadne"));
}

#[test]
fn issue6931_compiler_compose_migrate_and_solve_diagnose_tower_lim1() {
    let tmp = TempDir::new("issue6931_lim1");
    let ctrl = Control::new(|_| None);

    // 1. compose --migrate: 第13章 命題13.7型周期連接列（有限段成立だが lim^1 障害で Refuted）
    let schema = r#"
schema TowerS version 1 {
  entity Stage "段階状態" {
    val: Z "値";
  }
  entity ChainNode "連鎖ノード" {
    idx: Z "段番号";
    val: Z "値";
  }
  arrow Link owned by owner: ChainNode "段階遷移" {
    from: ChainNode;
    to: ChainNode;
    from_idx: Z "元段";
    to_idx: Z "先段";
    delta: Z "定数項";
  }
}
"#;
    let law = r#"
law TowerL using TowerS {
  correspondence step_even(prev: Stage -> next: Stage) {
    map prev.val -> 2 * next.val + 1;
  }
  correspondence step_odd(prev: Stage -> next: Stage) {
    map prev.val -> 2 * next.val;
  }
  correspondence step_unimod(prev: Stage -> next: Stage) {
    map prev.val -> next.val + 1;
  }
  migration rollout(s: Stage) {
    max_steps 4;
    phase p0 resource 1;
    phase p1 resource 1;
    step hop from p0 to p1 changes [s.val] cost 1 width 1;
  }

  invariant required chain_step(l: Link, f: ChainNode, t: ChainNode)
    when (l.from_idx == f.idx and l.to_idx == t.idx) {
    f.val - 2 * t.val == l.delta
  }
  change adj_chain(
    s0: ChainNode, s1: ChainNode, s2: ChainNode, s3: ChainNode, s4: ChainNode,
    d0: Z, d1: Z, d2: Z, d3: Z, d4: Z
  ) {
    allow s0.val = d0 cost 1;
    allow s1.val = d1 cost 1;
    allow s2.val = d2 cost 1;
    allow s3.val = d3 cost 1;
    allow s4.val = d4 cost 1;
  }
}
"#;
    let map = r#"
archmap TowerM using TowerS {
  origin o observed via static_analysis @ "t.rs:1";
  snapshot v0 by o {
    subject st0: Stage { val = 0; }
    subject s0: ChainNode { idx = 0; val = 0; }
    subject s1: ChainNode { idx = 1; val = 0; }
    subject s2: ChainNode { idx = 2; val = 0; }
    subject s3: ChainNode { idx = 3; val = 0; }
    subject s4: ChainNode { idx = 4; val = 0; }
    subject e0: Link owned by s0 { from = @v0/s0; to = @v0/s1; from_idx = 0; to_idx = 1; delta = 1; }
    subject e1: Link owned by s1 { from = @v0/s1; to = @v0/s2; from_idx = 1; to_idx = 2; delta = 0; }
    subject e2: Link owned by s2 { from = @v0/s2; to = @v0/s3; from_idx = 2; to_idx = 3; delta = 1; }
    subject e3: Link owned by s3 { from = @v0/s3; to = @v0/s4; from_idx = 3; to_idx = 4; delta = 0; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctx = CompileCtx {
        ir: &ir,
        state_dir: Some(&tmp.path),
        control: &ctrl,
        no_cache: true,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };

    let (mig_ref, ev_ref) = compile_and_run_compose(
        &ctx,
        &ComposeRequest::Migrate {
            correspondences: vec!["TowerL.step_even".to_owned(), "TowerL.step_odd".to_owned()],
            snapshots: Vec::new(),
            migration: Some("TowerL.rollout".to_owned()),
            max_steps: Some(4),
            from_phase: None,
            to_phase: None,
            require_full_domain: false,
        },
    )
    .unwrap();
    assert_eq!(mig_ref.verdict, Verdict::Refuted);
    let f = mig_ref
        .findings
        .iter()
        .find(|f| f.code == "tower_lim1_obstruction")
        .expect("must emit tower_lim1_obstruction finding");
    validate_finding_detail(f).unwrap();
    assert!(ev_ref.certificates.contains_key("tower_lim1"));

    // 2. 命題13.9型 ユニモジュラ単射遷移: Established + finite_determination_stage = 0
    let (mig_ok, ev_ok) = compile_and_run_compose(
        &ctx,
        &ComposeRequest::Migrate {
            correspondences: vec!["TowerL.step_unimod".to_owned()],
            snapshots: Vec::new(),
            migration: Some("TowerL.rollout".to_owned()),
            max_steps: Some(4),
            from_phase: None,
            to_phase: None,
            require_full_domain: false,
        },
    )
    .unwrap();
    assert_eq!(mig_ok.verdict, Verdict::Established);
    let WireJson::Obj(tl1) = &ev_ok.certificates["tower_lim1"] else {
        panic!("expected tower_lim1 cert");
    };
    assert_eq!(
        tl1.get("finite_determination_stage"),
        Some(&WireJson::Nat(0))
    );

    // 3. solve --diagnose 上の反復矢印連鎖: 有限段解ありでも lim^1 整合障害を診断
    let mut chain_bindings = std::collections::BTreeMap::new();
    for i in 0..5 {
        chain_bindings.insert(format!("s{i}"), ("v0".to_owned(), format!("s{i}")));
    }
    let (sol_env, sol_ev) = compile_and_run_solve(
        &ctx,
        &SolveRequest {
            change: "TowerL.adj_chain".to_owned(),
            snapshot: Some("v0".to_owned()),
            targets: vec!["TowerL.chain_step".to_owned()],
            law_module: None,
            bindings: chain_bindings,
            mode: SolveMode::Standard {
                diagnose: true,
                rational_relax: false,
                max_candidates: None,
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert!(
        sol_env
            .findings
            .iter()
            .any(|f| f.code == "tower_lim1_obstruction"),
        "verdict={:?} summary={} findings={:?} certs={:?}",
        sol_env.verdict,
        sol_env.summary,
        sol_env.findings,
        sol_ev.certificates
    );
    assert!(sol_ev.certificates.contains_key("tower_lim1"));
    assert!(
        sol_env
            .proof_scope
            .as_ref()
            .unwrap()
            .backends_used
            .contains(&BackendKind::Diagnostics)
    );
}

#[test]
fn issue6931_compiler_review_regressions_strict_preconditions() {
    let tmp = TempDir::new("issue6931_rev");
    let ctrl = Control::new(|_| None);

    // 1. solve --diagnose で閉サイクルや追加境界制約がある場合は塔診断を誤適用しない
    let schema = r#"
schema StrictTowerS version 1 {
  entity Stage2D "2次元段階" { u: Z "u"; v: Z "v"; }
  entity ChainNode "連鎖" { idx: Z "idx"; val: Z "val"; }
  arrow Link owned by owner: ChainNode "遷移" {
    from: ChainNode; to: ChainNode; from_idx: Z "fi"; to_idx: Z "ti"; delta: Z "d";
  }
}
"#;
    let law = r#"
law StrictTowerL using StrictTowerS {
  correspondence domain_restricted(prev: ChainNode -> next: ChainNode) {
    domain prev.val >= 0;
    map prev.val -> 2 * next.val + 1;
  }
  correspondence sym_non_ml(prev: Stage2D -> next: Stage2D) {
    map prev.u -> 2 * next.u + next.v + 1;
    map prev.v -> next.u + 2 * next.v;
  }
  migration rollout(s: Stage2D) {
    max_steps 4;
    phase p0 resource 1;
    phase p1 resource 1;
    step hop from p0 to p1 changes [s.u] cost 1 width 1;
  }
  migration rollout_c(s: ChainNode) {
    max_steps 4;
    phase p0 resource 1;
    phase p1 resource 1;
    step hop from p0 to p1 changes [s.val] cost 1 width 1;
  }
  invariant required chain_step(l: Link, f: ChainNode, t: ChainNode)
    when (l.from_idx == f.idx and l.to_idx == t.idx) {
    f.val - 2 * t.val == l.delta
  }
  invariant required start_zero(c: ChainNode) when (c.idx == 0) {
    c.val == 0
  }
  change adj(s0: ChainNode, s1: ChainNode, s2: ChainNode, d0: Z, d1: Z, d2: Z) {
    allow s0.val = d0 cost 1;
    allow s1.val = d1 cost 1;
    allow s2.val = d2 cost 1;
  }
}
"#;
    let map = r#"
archmap StrictTowerM using StrictTowerS {
  origin o observed via static_analysis @ "t.rs:1";
  snapshot v_bnd by o {
    subject s0: ChainNode { idx = 0; val = 0; }
    subject s1: ChainNode { idx = 1; val = 0; }
    subject s2: ChainNode { idx = 2; val = 0; }
    subject e0: Link owned by s0 { from = @v_bnd/s0; to = @v_bnd/s1; from_idx = 0; to_idx = 1; delta = 1; }
    subject e1: Link owned by s1 { from = @v_bnd/s1; to = @v_bnd/s2; from_idx = 1; to_idx = 2; delta = 0; }
  }
  snapshot v_cyc by o {
    subject s0: ChainNode { idx = 0; val = 0; }
    subject s1: ChainNode { idx = 1; val = 0; }
    subject s2: ChainNode { idx = 2; val = 0; }
    subject e0: Link owned by s0 { from = @v_cyc/s0; to = @v_cyc/s1; from_idx = 0; to_idx = 1; delta = 1; }
    subject e1: Link owned by s1 { from = @v_cyc/s1; to = @v_cyc/s2; from_idx = 1; to_idx = 2; delta = 0; }
    subject e2: Link owned by s2 { from = @v_cyc/s2; to = @v_cyc/s0; from_idx = 2; to_idx = 0; delta = 1; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctx = CompileCtx {
        ir: &ir,
        state_dir: Some(&tmp.path),
        control: &ctrl,
        no_cache: true,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };

    let mut b_bnd = std::collections::BTreeMap::new();
    let mut b_cyc = std::collections::BTreeMap::new();
    for i in 0..3 {
        b_bnd.insert(format!("s{i}"), ("v_bnd".to_owned(), format!("s{i}")));
        b_cyc.insert(format!("s{i}"), ("v_cyc".to_owned(), format!("s{i}")));
    }

    let (bnd_env, bnd_ev) = compile_and_run_solve(
        &ctx,
        &SolveRequest {
            change: "StrictTowerL.adj".to_owned(),
            snapshot: Some("v_bnd".to_owned()),
            targets: vec![
                "StrictTowerL.chain_step".to_owned(),
                "StrictTowerL.start_zero".to_owned(),
            ],
            law_module: None,
            bindings: b_bnd,
            mode: SolveMode::Standard {
                diagnose: true,
                rational_relax: false,
                max_candidates: None,
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert!(!bnd_ev.certificates.contains_key("tower_lim1"));
    assert!(
        !bnd_env
            .findings
            .iter()
            .any(|f| f.code == "tower_lim1_obstruction")
    );

    let (cyc_env, cyc_ev) = compile_and_run_solve(
        &ctx,
        &SolveRequest {
            change: "StrictTowerL.adj".to_owned(),
            snapshot: Some("v_cyc".to_owned()),
            targets: vec!["StrictTowerL.chain_step".to_owned()],
            law_module: None,
            bindings: b_cyc,
            mode: SolveMode::Standard {
                diagnose: true,
                rational_relax: false,
                max_candidates: None,
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert!(!cyc_ev.certificates.contains_key("tower_lim1"));
    assert!(
        !cyc_env
            .findings
            .iter()
            .any(|f| f.code == "tower_lim1_obstruction")
    );

    // 2. domain 制限つき correspondence は tower_lim1 で Refuted 誤適用しない
    let (_, dom_ev) = compile_and_run_compose(
        &ctx,
        &ComposeRequest::Migrate {
            correspondences: vec!["StrictTowerL.domain_restricted".to_owned()],
            snapshots: Vec::new(),
            migration: Some("StrictTowerL.rollout_c".to_owned()),
            max_steps: Some(4),
            from_phase: None,
            to_phase: None,
            require_full_domain: false,
        },
    )
    .unwrap();
    assert!(!dom_ev.certificates.contains_key("tower_lim1"));

    // 3. 2D 対称非 ML 系 (lim1_status = Undetermined) は Established にせず Undetermined で停止
    let (und_env, _) = compile_and_run_compose(
        &ctx,
        &ComposeRequest::Migrate {
            correspondences: vec!["StrictTowerL.sym_non_ml".to_owned()],
            snapshots: Vec::new(),
            migration: Some("StrictTowerL.rollout".to_owned()),
            max_steps: Some(4),
            from_phase: None,
            to_phase: None,
            require_full_domain: false,
        },
    )
    .unwrap();
    assert_eq!(und_env.verdict, Verdict::Undetermined);
}

// --- merged from issue7005_wave2_why_not ---

fn assert_valid(env: &archsig_ir::ResponseEnvelope) {
    assert!(
        env.validate(true).is_ok(),
        "invalid envelope: {:?}",
        env.issues
    );
    for f in &env.findings {
        validate_finding_detail(f)
            .unwrap_or_else(|e| panic!("finding `{}` detail failed: {e}", f.code));
    }
}

#[test]
fn s1_free_parameters_joint_goal_solve_and_fail_closed_undetermined() {
    let tmp = TempDir::new("i7005_s1");
    let schema = r#"
schema Alg version 1 {
  entity Pair "pair" {
    x: Z "x";
    y: Z "y";
    f: Fp(5) "f";
  }
}
"#;
    let law = r#"
law L using Alg {
  invariant required any(a: Pair) { a.y == a.y }
  change c_eq(a: Pair, p: Z, q: Z) {
    allow a.x = p + q;
    goal p == q;
  }
  change c_ineq(a: Pair, p: Z, q: Z) {
    allow a.x = p + q;
    goal p > 10;
  }
}
"#;
    let map = r#"
archmap M using Alg {
  origin o1 observed via static_analysis @ "src/main.rs:1";
  snapshot s0 by o1 {
    subject a1: Pair { x = 0; y = 1; f = 0 mod 5; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctrl = Control::unlimited();
    let ctx = make_ctx(&ir, Some(&tmp.path), &ctrl);

    // 1. Issue #7005 S-1 再現入力: a1.x = 2, 4, 6 は p = q = 1, 2, 3 で成立 (Established + reevaluation_verified=true)
    for val in [2i64, 4, 6] {
        let (env, ev) = compile_and_run_solve(
            &ctx,
            &SolveRequest {
                change: "L.c_eq".to_owned(),
                snapshot: Some("s0".to_owned()),
                mode: SolveMode::WhyNot {
                    assignments: vec![WhyNotAssignment {
                        subject: "a1".to_owned(),
                        field: "x".to_owned(),
                        value: Some(IrValue::Int(val.into())),
                        raw_repr: format!("a1.x={val}"),
                    }],
                },
                ..SolveRequest::default()
            },
        )
        .unwrap();
        assert_eq!(
            env.verdict,
            Verdict::Established,
            "a1.x={val} must be established, findings={:?}",
            env.findings
        );
        assert_valid(&env);
        let ps = env.proof_scope.as_ref().unwrap();
        assert!(
            ps.reevaluation_verified,
            "established candidate must be independently re-evaluated"
        );
        assert_eq!(
            wire_field(&ev.reevaluation, "checked"),
            Some(&WireJson::Bool(true))
        );
        assert_eq!(
            wire_field(&ev.reevaluation, "verified"),
            Some(&WireJson::Bool(true))
        );
    }

    // 2. a1.x = 3 は整数で p + q = 3 かつ p == q が不能 -> Refuted (`why_not_goal_violated`)
    let (odd, odd_ev) = compile_and_run_solve(
        &ctx,
        &SolveRequest {
            change: "L.c_eq".to_owned(),
            snapshot: Some("s0".to_owned()),
            mode: SolveMode::WhyNot {
                assignments: vec![WhyNotAssignment {
                    subject: "a1".to_owned(),
                    field: "x".to_owned(),
                    value: Some(IrValue::Int(3.into())),
                    raw_repr: "a1.x=3".to_owned(),
                }],
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(odd.verdict, Verdict::Refuted);
    assert_valid(&odd);
    assert!(
        odd.findings
            .iter()
            .any(|f| f.code == "why_not_goal_violated")
    );
    // S-4: Refuted では未実施の独立再評価を verified=true と偽らない。
    assert!(!odd.proof_scope.as_ref().unwrap().reevaluation_verified);
    assert_eq!(
        wire_field(&odd_ev.reevaluation, "checked"),
        Some(&WireJson::Bool(false))
    );
    // R2-3: 連立求解で厳密反証できた JointGoalUnsat では fixed_views_and_goals を skipped (passed=false) にしない。
    assert!(odd.proof_scope.as_ref().unwrap().applicability_satisfied);
    assert!(
        odd_ev
            .applicability_checks
            .iter()
            .any(|c| c.name == "fixed_views_and_goals" && c.passed)
    );

    // 3. 自由パラメータ + 非等式 `goal p > 10` で特殊解 (2,0) が不成立でも誤った Refuted にせず Undetermined
    let (ineq, _) = compile_and_run_solve(
        &ctx,
        &SolveRequest {
            change: "L.c_ineq".to_owned(),
            snapshot: Some("s0".to_owned()),
            mode: SolveMode::WhyNot {
                assignments: vec![WhyNotAssignment {
                    subject: "a1".to_owned(),
                    field: "x".to_owned(),
                    value: Some(IrValue::Int(2.into())),
                    raw_repr: "a1.x=2".to_owned(),
                }],
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(
        ineq.verdict,
        Verdict::Undetermined,
        "free-parameter inequality goal must not falsely refute: {:?}",
        ineq.findings
    );
    assert_valid(&ineq);

    // 4. Fp(5) 自由パラメータ: a1.f = 4 mod 5 は (p=2, q=2) で p == q 成立 -> Established
    let fp5_ir = compile_inline(
        r#"schema Fp5Sch version 1 { entity Cell "c" { f: Fp(5) "f"; } }"#,
        r#"law Fp5Law using Fp5Sch {
  invariant required ok(c: Cell) { c.f == c.f }
  change c_fp(c: Cell, p: Fp(5), q: Fp(5)) {
    allow c.f = p + q;
    goal p == q;
  }
}"#,
        r#"archmap Fp5Map using Fp5Sch {
  origin o1 observed via static_analysis @ "src/main.rs:1";
  snapshot s0 by o1 { subject c1: Cell { f = 0 mod 5; } }
}"#,
    );
    let ctx_fp5 = make_ctx(&fp5_ir, Some(&tmp.path), &ctrl);
    let (fp_ok, _) = compile_and_run_solve(
        &ctx_fp5,
        &SolveRequest {
            change: "Fp5Law.c_fp".to_owned(),
            snapshot: Some("s0".to_owned()),
            mode: SolveMode::WhyNot {
                assignments: vec![WhyNotAssignment {
                    subject: "c1".to_owned(),
                    field: "f".to_owned(),
                    value: Some(IrValue::Fp {
                        value: 4u32.into(),
                        modulus: 5u32.into(),
                    }),
                    raw_repr: "c1.f=4 mod 5".to_owned(),
                }],
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(
        fp_ok.verdict,
        Verdict::Established,
        "Fp(5) c1.f=4 has p=q=2 witness, findings={:?}",
        fp_ok.findings
    );
    assert_valid(&fp_ok);
}

#[test]
fn s2_p12_s4_pinned_slot_attribution_missing_baseline_missing_assign_and_limits() {
    let tmp = TempDir::new("i7005_s2_p12");
    let schema = r#"
schema Alg version 1 {
  entity Pair "pair" {
    x: Z "x";
    y: Z "y";
    f: Fp(7) "f";
  }
}
"#;
    let law = r#"
law L using Alg {
  invariant required trivial(a: Pair) { a.x == a.x }
  change coupled(a: Pair, p: Z) {
    allow a.x = 2 * p;
    allow a.y = p + 1;
  }
  change guarded(a: Pair) when a.x > 100 {
    fix a.y;
    allow a.x = 5;
  }
}
"#;
    let map = r#"
archmap M using Alg {
  origin o1 observed via static_analysis @ "src/main.rs:1";
  snapshot s0 by o1 {
    subject a1: Pair { x = 0; y = 1; f = 0 mod 7; }
  }
  snapshot s_miss_y by o1 {
    subject a1: Pair { x = 0; f = 0 mod 7; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctrl = Control::unlimited();
    let ctx = make_ctx(&ir, Some(&tmp.path), &ctrl);

    // 1. S-2 再現: baseline x=0, y=1 に --why-not a1.y=3 -> 未指定固定スロット a1.x=0 との競合を帰属
    let (pinned_ref, _) = compile_and_run_solve(
        &ctx,
        &SolveRequest {
            change: "L.coupled".to_owned(),
            snapshot: Some("s0".to_owned()),
            mode: SolveMode::WhyNot {
                assignments: vec![WhyNotAssignment {
                    subject: "a1".to_owned(),
                    field: "y".to_owned(),
                    value: Some(IrValue::Int(3.into())),
                    raw_repr: "a1.y=3".to_owned(),
                }],
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(pinned_ref.verdict, Verdict::Refuted);
    assert_valid(&pinned_ref);
    let allow_f = pinned_ref
        .findings
        .iter()
        .find(|f| f.code == "why_not_allow_out_of_scope")
        .expect("must emit why_not_allow_out_of_scope");
    assert_eq!(
        wire_field(&allow_f.detail, "subject"),
        Some(&WireJson::Str("a1".to_owned()))
    );
    assert_eq!(
        wire_field(&allow_f.detail, "field"),
        Some(&WireJson::Str("x".to_owned())),
        "conflict must be attributed to pinned unspecified slot `x`, detail={:?}",
        allow_f.detail
    );
    assert_eq!(
        wire_field(&allow_f.detail, "pinned_unspecified_slots"),
        Some(&WireJson::Arr(vec![WireJson::Str("a1.x=0".to_owned())]))
    );

    // 2. S-2 欠測 baseline: s_miss_y（y が未観測）で --why-not a1.x=2 -> 無制約 Established にせず Undetermined + missing_slots=[a1.y]
    let (miss_undet, _) = compile_and_run_solve(
        &ctx,
        &SolveRequest {
            change: "L.coupled".to_owned(),
            snapshot: Some("s_miss_y".to_owned()),
            mode: SolveMode::WhyNot {
                assignments: vec![WhyNotAssignment {
                    subject: "a1".to_owned(),
                    field: "x".to_owned(),
                    value: Some(IrValue::Int(2.into())),
                    raw_repr: "a1.x=2".to_owned(),
                }],
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(
        miss_undet.verdict,
        Verdict::Undetermined,
        "missing baseline on unspecified allow slot must return undetermined, findings={:?}",
        miss_undet.findings
    );
    assert_valid(&miss_undet);
    assert!(
        miss_undet
            .missing_slots
            .iter()
            .any(|m| m.subject == "a1" && m.field == "y"),
        "missing_slots must include a1.y: {:?}",
        miss_undet.missing_slots
    );

    // 3. S-2 単調性: s_miss_y でも a1.x=1 は 2*p=1 が整数不能なので依然 Refuted
    let (miss_ref, _) = compile_and_run_solve(
        &ctx,
        &SolveRequest {
            change: "L.coupled".to_owned(),
            snapshot: Some("s_miss_y".to_owned()),
            mode: SolveMode::WhyNot {
                assignments: vec![WhyNotAssignment {
                    subject: "a1".to_owned(),
                    field: "x".to_owned(),
                    value: Some(IrValue::Int(1.into())),
                    raw_repr: "a1.x=1".to_owned(),
                }],
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(miss_ref.verdict, Verdict::Refuted);
    assert_valid(&miss_ref);

    // 4. P-12: `=missing` 割当は代数 allow 上で Refuted (`assigned == "missing"`)
    let (assign_miss, _) = compile_and_run_solve(
        &ctx,
        &SolveRequest {
            change: "L.coupled".to_owned(),
            snapshot: Some("s0".to_owned()),
            mode: SolveMode::WhyNot {
                assignments: vec![WhyNotAssignment {
                    subject: "a1".to_owned(),
                    field: "x".to_owned(),
                    value: None,
                    raw_repr: "a1.x=missing".to_owned(),
                }],
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(assign_miss.verdict, Verdict::Refuted);
    assert_valid(&assign_miss);
    assert!(assign_miss.findings.iter().any(|f| {
        f.code == "why_not_allow_out_of_scope"
            && wire_field(&f.detail, "assigned") == Some(&WireJson::Str("missing".to_owned()))
    }));

    // 5. P-12: `max_fp_points` 上限超過 -> Undetermined (`resource_limit_exceeded`) + `adjust_limit`
    let fp_schema = r#"
schema FpSch version 1 {
  entity Cell "c" { f: Fp(7) "f"; }
}
"#;
    let fp_law = r#"
law FpLimLaw using FpSch {
  invariant required ok(c: Cell) { c.f == c.f }
  change big_fp(c: Cell, p: Fp(7), q: Fp(7), r: Fp(7)) {
    allow c.f = p + q + r;
  }
}
"#;
    let fp_map = r#"
archmap FpMap using FpSch {
  origin o1 observed via static_analysis @ "src/main.rs:1";
  snapshot s0 by o1 { subject c1: Cell { f = 0 mod 7; } }
}
"#;
    let mut ir_small = compile_inline(fp_schema, fp_law, fp_map);
    ir_small.limits.max_fp_points = 10;
    let ctx_small = make_ctx(&ir_small, Some(&tmp.path), &ctrl);
    let (fp_lim, _) = compile_and_run_solve(
        &ctx_small,
        &SolveRequest {
            change: "FpLimLaw.big_fp".to_owned(),
            snapshot: Some("s0".to_owned()),
            mode: SolveMode::WhyNot {
                assignments: vec![WhyNotAssignment {
                    subject: "c1".to_owned(),
                    field: "f".to_owned(),
                    value: Some(IrValue::Fp {
                        value: 1u32.into(),
                        modulus: 7u32.into(),
                    }),
                    raw_repr: "c1.f=1 mod 7".to_owned(),
                }],
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(fp_lim.verdict, Verdict::Undetermined);
    assert_valid(&fp_lim);
    assert!(
        fp_lim
            .findings
            .iter()
            .any(|f| f.code == "resource_limit_exceeded"),
        "expected resource_limit_exceeded, got {:?}",
        fp_lim.findings
    );
    assert!(!fp_lim.next_actions.is_empty());

    // 6. S-4: `when` ガード不成立 + `fix` 違反 -> Refuted でも `applicability_satisfied == false`
    let (when_fix, when_ev) = compile_and_run_solve(
        &ctx,
        &SolveRequest {
            change: "L.guarded".to_owned(),
            snapshot: Some("s0".to_owned()),
            mode: SolveMode::WhyNot {
                assignments: vec![WhyNotAssignment {
                    subject: "a1".to_owned(),
                    field: "y".to_owned(),
                    value: Some(IrValue::Int(99.into())),
                    raw_repr: "a1.y=99".to_owned(),
                }],
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(when_fix.verdict, Verdict::Refuted);
    assert!(
        !when_fix
            .proof_scope
            .as_ref()
            .unwrap()
            .applicability_satisfied,
        "failed when-guard must yield applicability_satisfied=false even when verdict=Refuted"
    );
    assert!(
        when_ev
            .applicability_checks
            .iter()
            .any(|c| c.name == "when_guard_applicable" && !c.passed)
    );
}

#[test]
fn wave2_review_regressions_q_invertible_discrete_overlay_skipped_and_pinned() {
    let tmp = TempDir::new("i7005_w2_rev");
    let ctrl = Control::unlimited();

    // 1. F-6: Q ドメインでの自由パラメータ非等式 (why_not.rs:624 を実際に踏んで nonlinear_point_existence_out_of_scope)、
    //    Q 連立 goal、および invertible 違反 (why_not_goal_violated + goal_kind == "invertible")。
    let q_ir = compile_inline(
        r#"schema QSch version 1 { entity Box "b" { x: Q "x"; y: Q "y"; } }"#,
        r#"law QLaw using QSch {
  invariant required ok(b: Box) { b.x == b.x }
  change q_ineq(b: Box, p: Q, q: Q) {
    allow b.x = p + q;
    goal p >= 10;
  }
  change q_joint(b: Box, p: Q, q: Q) {
    allow b.x = p + q;
    goal p == q;
  }
  change q_inv_unique(b: Box, p: Q) {
    allow b.x = p;
    invertible p;
  }
  change q_inv_free(b: Box, p: Q, q: Q) {
    allow b.x = p + q;
    goal p == q;
    invertible p - q;
  }
}"#,
        r#"archmap QMap using QSch {
  origin o1 observed via static_analysis @ "src/main.rs:1";
  snapshot s0 by o1 { subject b1: Box { x = 0; y = 1; } }
}"#,
    );
    let q_ctx = make_ctx(&q_ir, Some(&tmp.path), &ctrl);

    // 1a. Q 自由パラメータ非等式: a.x = 2 (特殊解 p=2, q=0 では p >= 10 不成立) -> nonlinear_point_existence_out_of_scope
    let (q_ineq, _) = compile_and_run_solve(
        &q_ctx,
        &SolveRequest {
            change: "QLaw.q_ineq".to_owned(),
            snapshot: Some("s0".to_owned()),
            mode: SolveMode::WhyNot {
                assignments: vec![WhyNotAssignment {
                    subject: "b1".to_owned(),
                    field: "x".to_owned(),
                    value: Some(IrValue::Rat(IrRat::try_new(2.into(), 1.into()).unwrap())),
                    raw_repr: "b1.x=2".to_owned(),
                }],
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(q_ineq.verdict, Verdict::Undetermined);
    assert!(
        q_ineq
            .findings
            .iter()
            .any(|f| f.code == "nonlinear_point_existence_out_of_scope"),
        "Q free-parameter inequality must hit nonlinear_point_existence_out_of_scope, got {:?}",
        q_ineq.findings
    );
    assert_valid(&q_ineq);

    // 1b. Q 連立 goal: b1.x = 3 -> p = q = 3/2 で Established + reevaluation_verified=true
    let (q_ok, _) = compile_and_run_solve(
        &q_ctx,
        &SolveRequest {
            change: "QLaw.q_joint".to_owned(),
            snapshot: Some("s0".to_owned()),
            mode: SolveMode::WhyNot {
                assignments: vec![WhyNotAssignment {
                    subject: "b1".to_owned(),
                    field: "x".to_owned(),
                    value: Some(IrValue::Rat(IrRat::try_new(3.into(), 1.into()).unwrap())),
                    raw_repr: "b1.x=3".to_owned(),
                }],
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(
        q_ok.verdict,
        Verdict::Established,
        "Q b1.x=3 has p=q=3/2: {:?}",
        q_ok.findings
    );
    assert!(q_ok.proof_scope.as_ref().unwrap().reevaluation_verified);
    assert_valid(&q_ok);

    // 1c. invertible 違反（一意解 b1.x = 0 -> p = 0 は Q で非単元）-> why_not_goal_violated (goal_kind="invertible")
    let (inv_u, _) = compile_and_run_solve(
        &q_ctx,
        &SolveRequest {
            change: "QLaw.q_inv_unique".to_owned(),
            snapshot: Some("s0".to_owned()),
            mode: SolveMode::WhyNot {
                assignments: vec![WhyNotAssignment {
                    subject: "b1".to_owned(),
                    field: "x".to_owned(),
                    value: Some(IrValue::Rat(IrRat::try_new(0.into(), 1.into()).unwrap())),
                    raw_repr: "b1.x=0".to_owned(),
                }],
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(inv_u.verdict, Verdict::Refuted);
    let inv_f = inv_u
        .findings
        .iter()
        .find(|f| f.code == "why_not_goal_violated")
        .expect("expected why_not_goal_violated for invertible violation");
    assert_eq!(
        wire_field(&inv_f.detail, "goal_kind"),
        Some(&WireJson::Str("invertible".to_owned()))
    );
    assert_valid(&inv_u);

    // 1d. invertible 違反（自由パラメータ + 連立 goal p == q で p - q = 0 が非単元）
    let (inv_f_res, _) = compile_and_run_solve(
        &q_ctx,
        &SolveRequest {
            change: "QLaw.q_inv_free".to_owned(),
            snapshot: Some("s0".to_owned()),
            mode: SolveMode::WhyNot {
                assignments: vec![WhyNotAssignment {
                    subject: "b1".to_owned(),
                    field: "x".to_owned(),
                    value: Some(IrValue::Rat(IrRat::try_new(4.into(), 1.into()).unwrap())),
                    raw_repr: "b1.x=4".to_owned(),
                }],
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(inv_f_res.verdict, Verdict::Refuted);
    let inv_ff = inv_f_res
        .findings
        .iter()
        .find(|f| f.code == "why_not_goal_violated")
        .expect("expected why_not_goal_violated for joint invertible violation");
    assert_eq!(
        wire_field(&inv_ff.detail, "goal_kind"),
        Some(&WireJson::Str("invertible".to_owned()))
    );
    assert_valid(&inv_f_res);

    // 2. F-2: 離散パラメータ + 数値パラメータ併用で到達不能な a1.x=3 を Established と誤判定しない（fail-closed）
    let mix_ir = compile_inline(
        r#"schema MixSch version 1 { entity E "e" { x: Z "x"; } }"#,
        r#"law MixLaw using MixSch {
  invariant required ok(a: E) { a.x == a.x }
  change c_mix(a: E, p: Z, flag: Bool) {
    allow a.x = if flag then 1 else 2;
  }
}"#,
        r#"archmap MixMap using MixSch {
  origin o1 observed via static_analysis @ "src/main.rs:1";
  snapshot s0 by o1 { subject a1: E { x = 1; } }
}"#,
    );
    let mix_ctx = make_ctx(&mix_ir, Some(&tmp.path), &ctrl);
    let (mix_res, _) = compile_and_run_solve(
        &mix_ctx,
        &SolveRequest {
            change: "MixLaw.c_mix".to_owned(),
            snapshot: Some("s0".to_owned()),
            mode: SolveMode::WhyNot {
                assignments: vec![WhyNotAssignment {
                    subject: "a1".to_owned(),
                    field: "x".to_owned(),
                    value: Some(IrValue::Int(3.into())),
                    raw_repr: "a1.x=3".to_owned(),
                }],
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(
        mix_res.verdict,
        Verdict::Undetermined,
        "mixed discrete+numeric algebraic why-not must fail closed, not Established: {:?}",
        mix_res.findings
    );
    assert!(!mix_res.proof_scope.as_ref().unwrap().reevaluation_verified);
    assert_valid(&mix_res);

    // 3. F-3: 非 allow スロット上書き時（a1.x=2,a1.y=5）に baseline 低下 goal を流用して偽の why_not_goal_violated を出さない
    // 4. F-4: スキップされた param-dependent goal で fixed_views_and_goals.passed == false
    // 5. F-8: 非線形 allow での未指定固定スロット帰属 + 複数連動スロット競合時の無関係スロット除外
    let z_ir = compile_inline(
        r#"schema ZSch version 1 {
  entity Quad "q" { x: Z "x"; y: Z "y"; z: Z "z"; w: Z "w"; }
}"#,
        r#"law ZLaw using ZSch {
  invariant required ok(a: Quad) { a.x == a.x }
  change c_ov_nonparam(a: Quad, p: Z, q: Z) {
    allow a.x = p + q;
    goal p == q;
    goal a.y' == 5;
  }
  change c_ov_param_ref(a: Quad, p: Z, q: Z) {
    allow a.x = p + q;
    goal p == a.y';
  }
  change c_skip_goal(a: Quad, p: Z) {
    allow a.x = 2 * p;
    goal p == 0;
  }
  change c_nl_pin(a: Quad, p: Z, q: Z) {
    allow a.x = p * q;
    allow a.y = p;
  }
  change c_multi_pin(a: Quad, p: Z, q: Z, r: Z) {
    allow a.x = p + q;
    allow a.y = p;
    allow a.z = q;
    allow a.w = r;
  }
  change c_disjoint_pin(a: Quad, p: Z, q: Z) {
    allow a.x = p;
    allow a.y = p;
    allow a.z = q;
    allow a.w = q + 1;
  }
  change c_only_pin(a: Quad, p: Z) {
    allow a.x = 2 * p + 1;
  }
  change c_unreach_miss(a: Quad, p: Z) {
    allow a.x = 2 * p;
    goal p == a.y';
  }
  change c_uniq_miss(a: Quad, p: Z) {
    allow a.x = 2 * p;
    goal p == a.y';
    goal p == 999;
  }
}"#,
        r#"archmap ZMap using ZSch {
  origin o1 observed via static_analysis @ "src/main.rs:1";
  snapshot s0 by o1 { subject a1: Quad { x = 0; y = 0; z = 0; w = 99; } }
}"#,
    );
    let z_ctx = make_ctx(&z_ir, Some(&tmp.path), &ctrl);
    let run_z = |ch: &str, assigns: Vec<(&str, Option<i64>)>| {
        let wn = assigns
            .into_iter()
            .map(|(f, v)| WhyNotAssignment {
                subject: "a1".to_owned(),
                field: f.to_owned(),
                value: v.map(|n| IrValue::Int(n.into())),
                raw_repr: match v {
                    Some(n) => format!("a1.{f}={n}"),
                    None => format!("a1.{f}=missing"),
                },
            })
            .collect();
        compile_and_run_solve(
            &z_ctx,
            &SolveRequest {
                change: ch.to_owned(),
                snapshot: Some("s0".to_owned()),
                mode: SolveMode::WhyNot { assignments: wn },
                ..SolveRequest::default()
            },
        )
        .unwrap()
    };

    // 3a. F-3: a1.x=2,a1.y=5 -> a1.y=5 は allow 外だが goal p==q と goal a.y'==5 は成立するので why_not_goal_violated は 0 件
    let (ov_np, _) = run_z("ZLaw.c_ov_nonparam", vec![("x", Some(2)), ("y", Some(5))]);
    assert_eq!(ov_np.verdict, Verdict::Refuted);
    assert!(
        ov_np
            .findings
            .iter()
            .any(|f| f.code == "why_not_allow_out_of_scope")
    );
    assert!(
        !ov_np
            .findings
            .iter()
            .any(|f| f.code == "why_not_goal_violated"),
        "overlay-satisfied goals must not emit spurious why_not_goal_violated: {:?}",
        ov_np.findings
    );
    assert_valid(&ov_np);

    // 3b. F-3: goal p == a.y' もターゲットオーバーレイ値 a1.y=5 で連立され (p=5, q=-3) で goal 違反なし
    let (ov_pr, _) = run_z("ZLaw.c_ov_param_ref", vec![("x", Some(2)), ("y", Some(5))]);
    assert_eq!(ov_pr.verdict, Verdict::Refuted);
    assert!(
        !ov_pr
            .findings
            .iter()
            .any(|f| f.code == "why_not_goal_violated"),
        "param goal referencing overridden non-allow slot must use overlay value: {:?}",
        ov_pr.findings
    );
    assert_valid(&ov_pr);

    // 4a. F-4: allow 到達不能で param-dependent goal をスキップした場合、fixed_views_and_goals は passed=false
    let (skip_res, skip_ev) = run_z("ZLaw.c_skip_goal", vec![("x", Some(3))]);
    assert_eq!(skip_res.verdict, Verdict::Refuted);
    assert!(
        skip_ev
            .applicability_checks
            .iter()
            .any(|c| c.name == "fixed_views_and_goals" && !c.passed),
        "skipped param-dependent goal must record fixed_views_and_goals passed=false: {:?}",
        skip_ev.applicability_checks
    );
    assert_valid(&skip_res);

    // 4b. F-4: 非代数 change の離散スカラーパラメータ参照 goal は黙殺せず Undetermined
    let fin_p_ir = compile_inline(
        r#"schema SwSch version 1 { entity Switch "s" { on: Bool "on"; } }"#,
        r#"law SwLaw using SwSch {
  invariant required ok(s: Switch) { s.on == s.on }
  change fin_p(s: Switch, flag: Bool) {
    allow s.on = true;
    goal flag == true;
  }
}"#,
        r#"archmap SwMap using SwSch {
  origin o1 observed via static_analysis @ "src/main.rs:1";
  snapshot s0 by o1 { subject s1: Switch { on = false; } }
}"#,
    );
    let fin_p_ctx = make_ctx(&fin_p_ir, Some(&tmp.path), &ctrl);
    let (fp_res, fp_ev) = compile_and_run_solve(
        &fin_p_ctx,
        &SolveRequest {
            change: "SwLaw.fin_p".to_owned(),
            snapshot: Some("s0".to_owned()),
            mode: SolveMode::WhyNot {
                assignments: vec![WhyNotAssignment {
                    subject: "s1".to_owned(),
                    field: "on".to_owned(),
                    value: Some(IrValue::Bool(true)),
                    raw_repr: "s1.on=true".to_owned(),
                }],
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(
        fp_res.verdict,
        Verdict::Undetermined,
        "non-algebraic change with unbound scalar param goal must be Undetermined: {:?}",
        fp_res.findings
    );
    assert!(
        fp_ev
            .applicability_checks
            .iter()
            .any(|c| c.name == "fixed_views_and_goals" && !c.passed)
    );
    assert_valid(&fp_res);

    // 5a. F-8: 非線形 allow (a.x = p*q; a.y = p; baseline a1.y=0) で a1.x=2 -> pinned_unspecified_slots に a1.y=0
    let (nl_pin, _) = compile_and_run_solve(
        &z_ctx,
        &SolveRequest {
            change: "ZLaw.c_nl_pin".to_owned(),
            snapshot: Some("s0".to_owned()),
            mode: SolveMode::WhyNot {
                assignments: vec![WhyNotAssignment {
                    subject: "a1".to_owned(),
                    field: "x".to_owned(),
                    value: Some(IrValue::Int(2.into())),
                    raw_repr: "a1.x=2".to_owned(),
                }],
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(nl_pin.verdict, Verdict::Refuted);
    let nl_f = nl_pin
        .findings
        .iter()
        .find(|f| f.code == "why_not_allow_out_of_scope")
        .expect("expected allow_out_of_scope for nonlinear pinned conflict");
    assert_eq!(
        wire_field(&nl_f.detail, "pinned_unspecified_slots"),
        Some(&WireJson::Arr(vec![WireJson::Str("a1.y=0".to_owned())])),
        "nonlinear conflict must attribute pinned a1.y=0: {:?}",
        nl_f.detail
    );
    assert_valid(&nl_pin);

    // 5b. F-8: 複数連動スロット競合 (a.x=p+q, a.y=p, a.z=q, a.w=r) で無関係な a1.w=99 を混入しない
    let (mp_pin, _) = compile_and_run_solve(
        &z_ctx,
        &SolveRequest {
            change: "ZLaw.c_multi_pin".to_owned(),
            snapshot: Some("s0".to_owned()),
            mode: SolveMode::WhyNot {
                assignments: vec![WhyNotAssignment {
                    subject: "a1".to_owned(),
                    field: "x".to_owned(),
                    value: Some(IrValue::Int(2.into())),
                    raw_repr: "a1.x=2".to_owned(),
                }],
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(mp_pin.verdict, Verdict::Refuted);
    let mp_f = mp_pin
        .findings
        .iter()
        .find(|f| f.code == "why_not_allow_out_of_scope")
        .expect("expected allow_out_of_scope for multi-pinned conflict");
    assert_eq!(
        wire_field(&mp_f.detail, "pinned_unspecified_slots"),
        Some(&WireJson::Arr(vec![
            WireJson::Str("a1.y=0".to_owned()),
            WireJson::Str("a1.z=0".to_owned()),
        ])),
        "unrelated pinned slot a1.w=99 must be excluded: {:?}",
        mp_f.detail
    );
    assert_valid(&mp_pin);

    // 6a. R2-1: 別連結成分の pinned 同士が矛盾 (a1.z=0, a1.w=99) -> 整合する a1.y=0 を誤帰属せず a1.z=0, a1.w=99 を抽出
    let (dj, _) = run_z("ZLaw.c_disjoint_pin", vec![("x", Some(0))]);
    assert_eq!(dj.verdict, Verdict::Refuted);
    let dj_f = dj
        .findings
        .iter()
        .find(|f| f.code == "why_not_allow_out_of_scope")
        .unwrap();
    assert_eq!(
        wire_field(&dj_f.detail, "pinned_unspecified_slots"),
        Some(&WireJson::Arr(vec![
            WireJson::Str("a1.z=0".to_owned()),
            WireJson::Str("a1.w=99".to_owned()),
        ])),
        "disjoint pinned conflict must blame a1.z/a1.w, not a1.y: {:?}",
        dj_f.detail
    );

    // 6b. R2-1: 非 allow スロットのみ指定時も未指定 allow baseline 矛盾 (a1.x=0) を pinned_unspecified_slots へ帰属
    let (op, _) = run_z("ZLaw.c_only_pin", vec![("y", Some(5))]);
    assert_eq!(op.verdict, Verdict::Refuted);
    let op_f = op
        .findings
        .iter()
        .find(|f| {
            f.code == "why_not_allow_out_of_scope"
                && wire_field(&f.detail, "reason")
                    == Some(&WireJson::Str("algebraic_allow_unreachable".to_owned()))
        })
        .expect("expected algebraic_allow_unreachable for pinned baseline a1.x=0");
    assert_eq!(
        wire_field(&op_f.detail, "pinned_unspecified_slots"),
        Some(&WireJson::Arr(vec![WireJson::Str("a1.x=0".to_owned())]))
    );

    // 7a. R2-2 シナリオ A: a1.y=missing があっても allow 像外 (a1.x=3) を短絡抑圧せず報告する
    let (um, um_ev) = run_z("ZLaw.c_unreach_miss", vec![("x", Some(3)), ("y", None)]);
    assert_eq!(um.verdict, Verdict::Refuted);
    assert!(um.findings.iter().any(|f| {
        f.code == "why_not_allow_out_of_scope"
            && wire_field(&f.detail, "reason")
                == Some(&WireJson::Str("algebraic_allow_unreachable".to_owned()))
    }));
    assert!(
        um_ev
            .applicability_checks
            .iter()
            .any(|c| c.name == "algebraic_allow_reachability" && c.passed)
    );

    // 7b. R2-2 シナリオ B: 一意解 p=1 確定時は a1.y=missing があっても別 goal (p == 999) 違反を抑圧しない
    let (qm, _) = run_z("ZLaw.c_uniq_miss", vec![("x", Some(2)), ("y", None)]);
    assert_eq!(qm.verdict, Verdict::Refuted);
    assert!(
        qm.findings
            .iter()
            .any(|f| f.code == "why_not_goal_violated"),
        "unique-solution goal violation must not be suppressed by a1.y=missing: {:?}",
        qm.findings
    );
}

// --- merged from issue7043_ariadne_control ---

fn build_ariadne_problem(with_candidate_edge: bool, rhs_const: i64) -> (String, String, String) {
    let mut schema = String::from("schema A7043 version 1 {\n");
    for i in 0..4 {
        let _ = writeln!(
            schema,
            "  entity P{i} \"p{i}\" {{ x0: Q \"x0\"; x1: Q \"x1\"; bnd: Q \"b\"; edge: Q \"e\"; }}"
        );
    }
    schema.push_str("}\n");

    let mut law = String::from("law L7043 using A7043 {\n");
    for i in 0..4 {
        let _ = writeln!(
            law,
            "  expose exp_{i}(p: P{i}) {{ reads p.x0, p.x1, p.bnd, p.edge; }}"
        );
        if with_candidate_edge && i < 2 {
            // S = empty (edge=0) だと P0.bnd == 0 と P1.bnd == 1 が couple_0 で矛盾し、
            // compute_dual_minimal_scopes の双対ヒット集合探索が確実に複数ステップ回る
            let target_bnd = i;
            let _ = writeln!(
                law,
                "  invariant required loc_{i}(p: P{i}) {{ p.x0 == 0 and p.bnd + p.edge == {target_bnd} and p.x1 == {rhs_const} }}"
            );
        } else {
            let _ = writeln!(
                law,
                "  invariant required loc_{i}(p: P{i}) {{ p.x0 - p.bnd == 0 and p.x1 - p.x0 == {rhs_const} }}"
            );
        }
        if i + 1 < 4 {
            let next = i + 1;
            let _ = writeln!(
                law,
                "  invariant required couple_{i}(a: P{i}, b: P{next}) {{ a.bnd == b.bnd }}"
            );
        }
    }
    law.push_str("  change fix_all(\n");
    for i in 0..4 {
        let _ = writeln!(law, "    p{i}: P{i}, v{i}_0: Q, v{i}_1: Q, vb_{i}: Q,");
    }
    law.push_str("    ve_0: Q, ve_1: Q\n  ) {\n");
    for i in 0..4 {
        let _ = writeln!(law, "    allow p{i}.x0 = v{i}_0 cost 0;");
        let _ = writeln!(law, "    allow p{i}.x1 = v{i}_1 cost 0;");
        let _ = writeln!(law, "    allow p{i}.bnd = vb_{i} cost 0;");
    }
    let e_cost = if with_candidate_edge { 2 } else { 0 };
    let _ = writeln!(law, "    allow p0.edge = ve_0 cost {e_cost};");
    let _ = writeln!(law, "    allow p1.edge = ve_1 cost {e_cost};");
    law.push_str("  }\n}\n");

    let mut map = String::from(
        "archmap M7043 using A7043 {\n  origin o observed via static_analysis @ \"src/m.rs:1\";\n  snapshot s1 by o {\n",
    );
    for i in 0..4 {
        let _ = writeln!(
            map,
            "    subject n{i}: P{i} {{ x0 = 0; x1 = 0; bnd = 0; edge = 0; }}"
        );
    }
    map.push_str("  }\n}\n");
    (schema, law, map)
}

fn counting_control() -> (Control, Arc<AtomicUsize>) {
    let hits = Arc::new(AtomicUsize::new(0));
    let hits_cl = Arc::clone(&hits);
    let ctl = Control::new(move |pt| {
        if pt == Checkpoint::Work {
            hits_cl.fetch_add(1, Ordering::SeqCst);
        }
        None
    });
    (ctl, hits)
}

fn cancel_at_work_hit(cancel_at_zero_based: usize) -> (Control, Arc<AtomicUsize>) {
    let hits = Arc::new(AtomicUsize::new(0));
    let hits_cl = Arc::clone(&hits);
    let ctl = Control::new(move |pt| {
        if pt == Checkpoint::Work && hits_cl.fetch_add(1, Ordering::SeqCst) >= cancel_at_zero_based
        {
            Some(Signal::Timeout)
        } else {
            None
        }
    });
    (ctl, hits)
}

#[test]
fn ariadne_cancel_returns_interrupted_exit_124_and_never_caches() {
    let (s, l, m) = build_ariadne_problem(false, 2);
    let ir = compile_inline(&s, &l, &m);
    let req = SolveRequest {
        change: "L7043.fix_all".to_owned(),
        snapshot: Some("s1".to_owned()),
        ..SolveRequest::default()
    };

    // 0. まず無キャンセルで Ariadne 経路全体の Checkpoint::Work 到達回数を実測する
    let (probe_ctl, probe_hits) = counting_control();
    let ctx_probe = CompileCtx {
        ir: &ir,
        state_dir: None,
        control: &probe_ctl,
        no_cache: true,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let (env_probe, ev_probe) = compile_and_run_solve(&ctx_probe, &req).unwrap();
    assert_eq!(env_probe.verdict, Verdict::Established);
    assert!(
        ev_probe.certificates.contains_key("ariadne"),
        "expected Ariadne solver path certificate"
    );
    let total_hits = probe_hits.load(Ordering::SeqCst);
    assert!(
        total_hits >= 5,
        "expected Ariadne path to hit >= 5 Work checkpoints (beyond expand_q_polys), got {total_hits}"
    );

    // 1. lower_solve_problem と expand_q_polys を通過した後の Ariadne 本体 / finalize 内で中断させる
    let tmp = TempDir::new("i7043_ariadne_cancel");
    let cancel_idx = total_hits - 1;
    let (cancel_ctl, cancel_hits) = cancel_at_work_hit(cancel_idx);
    let ctx_cancel = CompileCtx {
        ir: &ir,
        state_dir: Some(&tmp.path),
        control: &cancel_ctl,
        no_cache: false,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let (env_cancel, _) = compile_and_run_solve(&ctx_cancel, &req).unwrap();
    assert_eq!(env_cancel.verdict, Verdict::Interrupted);
    assert_eq!(env_cancel.interrupt_kind, Some(InterruptKind::Timeout));
    assert_eq!(env_cancel.exit_code, 124);
    assert!(
        cancel_hits.load(Ordering::SeqCst) > cancel_idx,
        "expected cancellation inside Ariadne after checkpoint #{cancel_idx}"
    );

    // 2. 直後に正常 Control で再実行すると、キャッシュに中断結果が残っておらず Established になる
    let ok_ctl = Control::unlimited();
    let ctx_ok = CompileCtx {
        ir: &ir,
        state_dir: Some(&tmp.path),
        control: &ok_ctl,
        no_cache: false,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let (env_ok, ev_ok) = compile_and_run_solve(&ctx_ok, &req).unwrap();
    assert_eq!(env_ok.verdict, Verdict::Established);
    assert_eq!(env_ok.exit_code, 0);
    assert!(ev_ok.certificates.contains_key("ariadne"));
}

#[test]
fn ariadne_optimize_scope_and_diagnose_honor_cancel_and_limits() {
    let tmp = TempDir::new("i7043_ariadne_opt");
    let (s, l, m) = build_ariadne_problem(true, 2);
    let mut ir = compile_inline(&s, &l, &m);
    let ch = ir.change_model.changes["L7043.fix_all"].clone();
    let req_opt = SolveRequest {
        change: "L7043.fix_all".to_owned(),
        snapshot: Some("s1".to_owned()),
        mode: SolveMode::Optimize {
            axes: vec!["scope".to_owned()],
            max_candidates: None,
        },
        ..SolveRequest::default()
    };
    let canon = req_opt.canonical_args("s1", &ch.qname);

    // 0. まず正常完了時の Ariadne optimize=scope の Work 回数を実測
    let (probe_ctl, probe_hits) = counting_control();
    let ctx_probe = CompileCtx {
        ir: &ir,
        state_dir: None,
        control: &probe_ctl,
        no_cache: true,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let opt_ok =
        run_ariadne_optimize_scope_with_stats(&ctx_probe, "s1", &ch, &canon, None, &req_opt)
            .unwrap()
            .expect("Ariadne optimize scope must succeed");
    assert_eq!(opt_ok.envelope.verdict, Verdict::Established);
    assert!(opt_ok.evidence.certificates.contains_key("ariadne"));
    let total_hits = probe_hits.load(Ordering::SeqCst);
    assert!(
        total_hits >= 5,
        "expected >= 5 checkpoints, got {total_hits}"
    );

    // 1. optimize=scope の Ariadne 本体/双対探索内部でのキャンセルが Interrupted (exit 124) になる
    let cancel_idx = total_hits - 1;
    let (cancel_ctl, cancel_hits) = cancel_at_work_hit(cancel_idx);
    let ctx_cancel = CompileCtx {
        ir: &ir,
        state_dir: Some(&tmp.path),
        control: &cancel_ctl,
        no_cache: false,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let opt_run =
        run_ariadne_optimize_scope_with_stats(&ctx_cancel, "s1", &ch, &canon, None, &req_opt)
            .unwrap()
            .expect("Ariadne optimize scope must handle cancellation directly");
    assert_eq!(opt_run.envelope.verdict, Verdict::Interrupted);
    assert_eq!(opt_run.envelope.exit_code, 124);
    assert!(cancel_hits.load(Ordering::SeqCst) > cancel_idx);

    // 2. max_bigint_bits は既定のまま max_hitting_set_steps = 1 を設定し、
    // expand_q_polys を通過した Ariadne 双対ヒット集合探索内で ResourceLimitExceeded になることを検証
    ir.limits.max_hitting_set_steps = 1;
    let ok_ctl = Control::unlimited();
    let ctx_lim = CompileCtx {
        ir: &ir,
        state_dir: Some(&tmp.path),
        control: &ok_ctl,
        no_cache: true,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let lim_run =
        run_ariadne_optimize_scope_with_stats(&ctx_lim, "s1", &ch, &canon, None, &req_opt)
            .unwrap()
            .expect("Ariadne optimize scope must surface TLS limit exceeded");
    assert_eq!(lim_run.envelope.verdict, Verdict::Undetermined);
    assert_eq!(lim_run.envelope.exit_code, 2);
    assert!(
        lim_run.envelope.findings.iter().any(|f| {
            f.code == archsig_ir::UndeterminedCode::ResourceLimitExceeded.as_str()
                && f.detail
                    .canonical()
                    .contains("Ariadne dual hitting-set refinement exceeded step limit")
        }),
        "expected Ariadne dual hitting-set limit finding, got {:?}",
        lim_run.envelope.findings
    );
}

#[test]
fn tor1_diag_cancellation_returns_interrupted_exit_124() {
    let schema = r#"
schema Tor7043 version 1 {
  entity Node "n" {
    x: Q "x";
    y: Q "y";
  }
}
"#;
    let law = r#"
law LTor using Tor7043 {
  invariant required grp_a(n: Node) { n.x + n.y == 3 }
  invariant required grp_b(n: Node) { n.x - n.y == 1 }
  change repair_xy(n: Node, vx: Q, vy: Q) {
    allow n.x = vx cost 1;
    allow n.y = vy cost 1;
  }
}
"#;
    let map = r#"
archmap MTor using Tor7043 {
  origin o observed via static_analysis @ "tor.rs:1";
  snapshot s1 by o {
    subject s: Node { x = 0; y = 0; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let mut req_no_diag = SolveRequest {
        change: "LTor.repair_xy".to_owned(),
        snapshot: Some("s1".to_owned()),
        mode: archsig_compiler::SolveMode::Standard {
            diagnose: false,
            rational_relax: false,
            max_candidates: None,
        },
        ..SolveRequest::default()
    };

    let (ctl_no_diag, hits_no_diag_c) = counting_control();
    let ctx_no = CompileCtx {
        ir: &ir,
        state_dir: None,
        control: &ctl_no_diag,
        no_cache: true,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let (env_no, _) = compile_and_run_solve(&ctx_no, &req_no_diag).unwrap();
    assert_eq!(env_no.verdict, Verdict::Established);
    let hits_before_diag = hits_no_diag_c.load(Ordering::SeqCst);

    req_no_diag.mode = archsig_compiler::SolveMode::Standard {
        diagnose: true,
        rational_relax: false,
        max_candidates: None,
    };
    let (ctl_with_diag, hits_with_diag_c) = counting_control();
    let ctx_yes = CompileCtx {
        ir: &ir,
        state_dir: None,
        control: &ctl_with_diag,
        no_cache: true,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let (env_yes, ev_yes) = compile_and_run_solve(&ctx_yes, &req_no_diag).unwrap();
    assert_eq!(env_yes.verdict, Verdict::Established);
    assert!(
        ev_yes.certificates.contains_key("derived_tor1"),
        "expected derived_tor1 diagnostic certificate"
    );
    let hits_with_diag = hits_with_diag_c.load(Ordering::SeqCst);
    assert!(
        hits_with_diag > hits_before_diag,
        "expected tor1_diag to record additional Work checkpoints ({hits_with_diag} > {hits_before_diag})"
    );

    // solve 本体を通過し tor1_diag 実行箇所で確実に中断させる
    let (cancel_ctl, cancel_hits) = cancel_at_work_hit(hits_before_diag);
    let ctx_cancel = CompileCtx {
        ir: &ir,
        state_dir: None,
        control: &cancel_ctl,
        no_cache: true,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let (env_cancel, _) = compile_and_run_solve(&ctx_cancel, &req_no_diag).unwrap();
    assert_eq!(env_cancel.verdict, Verdict::Interrupted);
    assert_eq!(env_cancel.interrupt_kind, Some(InterruptKind::Timeout));
    assert_eq!(env_cancel.exit_code, 124);
    assert!(cancel_hits.load(Ordering::SeqCst) > hits_before_diag);
}

#[test]
fn compiler_validate_task_honors_limits_and_cancel() {
    let schema = r#"
schema ValFp version 1 {
  entity Counter "c" {
    val: Fp(5) "v";
  }
}
"#;
    let law = r#"
law LValFp using ValFp {
  invariant required val_inv(c: Counter) {
    c.val == 1 mod 5
  }
  operation op_add(c: Counter, d: Fp(5)) {
    c.val' = c.val + d;
  }
}
"#;
    let map = r#"
archmap MValFp using ValFp {
  origin o observed via static_analysis @ "counter.rs:1";
  snapshot s1 by o {
    subject ctr: Counter {
      val = 1 mod 5;
    }
  }
}
"#;
    let mut ir = compile_inline(schema, law, map);
    let req = VerifyRequest {
        snapshot: Some("s1".to_owned()),
        targets: vec!["LValFp.val_inv".to_owned()],
        mode: VerifyMode::SafeScheme {
            entity: Some("Counter".to_owned()),
            param_vals: BTreeMap::from([("d".to_owned(), "0".to_owned())]),
            dual_probe: false,
        },
        ..VerifyRequest::default()
    };

    // 1. max_bigint_bits = 1 が validate_safe_scheme_task 内で捕捉され exit 2 (exit 65 ではない) になること
    ir.limits.max_bigint_bits = 1;
    let ok_ctl = Control::unlimited();
    let ctx_lim = CompileCtx {
        ir: &ir,
        state_dir: None,
        control: &ok_ctl,
        no_cache: true,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let (env_lim, _) = compile_and_run_verify(&ctx_lim, &req)
        .expect("validate_safe_scheme_task limit must map to Undetermined envelope, not IrError");
    assert_eq!(env_lim.verdict, Verdict::Undetermined);
    assert_eq!(env_lim.exit_code, 2);
    assert!(
        env_lim
            .findings
            .iter()
            .any(|f| f.code == "resource_limit_exceeded"),
        "expected resource_limit_exceeded finding, got {:?}",
        env_lim.findings
    );

    // 2. validate_safe_scheme_task の中断も Interrupted (exit 124) になること
    ir.limits.max_bigint_bits = 4096;
    let (cancel_ctl, _) = cancel_at_work_hit(0);
    let ctx_cancel = CompileCtx {
        ir: &ir,
        state_dir: None,
        control: &cancel_ctl,
        no_cache: true,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let (env_cancel, _) = compile_and_run_verify(&ctx_cancel, &req)
        .expect("validate_safe_scheme_task cancel must map to Interrupted envelope, not IrError");
    assert_eq!(env_cancel.verdict, Verdict::Interrupted);
    assert_eq!(env_cancel.interrupt_kind, Some(InterruptKind::Timeout));
    assert_eq!(env_cancel.exit_code, 124);
}

#[test]
fn checked_task_validate_paths_honor_limits_and_cancel() {
    let schema = r#"
schema ChkFp version 1 {
  entity Svc "s" {
    x: Fp(5) "x";
  }
}
"#;
    let law = r#"
law LChkFp using ChkFp {
  invariant required x_ok(s: Svc) {
    s.x == 1 mod 5
  }
}
"#;
    let map = r#"
archmap MChkFp using ChkFp {
  origin o observed via runtime_observation @ "chk.rs:1";
  snapshot s1 by o {
    subject sv: Svc { x = missing; }
  }
  interpretation i1 on s1 {
    branch b1 where true by o {
      sv.x = 1 mod 5;
    }
    branch b2 where true by o {
      sv.x = 2 mod 5;
    }
  }
}
"#;
    let mut ir = compile_inline(schema, law, map);
    let req = PlanObsRequest {
        mode: PlanObsMode::Interpretation,
        snapshot: Some("s1".to_owned()),
        targets: vec!["LChkFp.x_ok".to_owned()],
        interpretation: Some("i1".to_owned()),
        ..PlanObsRequest::default()
    };

    // CheckedRobustnessTask::validate で max_bigint_bits = 1 が exit 2 (exit 65 ではない) になること
    ir.limits.max_bigint_bits = 1;
    let ok_ctl = Control::unlimited();
    let ctx_lim = CompileCtx {
        ir: &ir,
        state_dir: None,
        control: &ok_ctl,
        no_cache: true,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let (env_lim, _) = compile_and_run_plan_obs(&ctx_lim, &req)
        .expect("CheckedRobustnessTask::validate limit must map to Undetermined, not IrError");
    assert_eq!(env_lim.verdict, Verdict::Undetermined);
    assert_eq!(env_lim.exit_code, 2);
    assert!(
        env_lim
            .findings
            .iter()
            .any(|f| f.code == "resource_limit_exceeded"),
        "expected resource_limit_exceeded finding, got {:?}",
        env_lim.findings
    );

    // CheckedRobustnessTask::validate で協調中断が Interrupted (exit 124) になること
    ir.limits.max_bigint_bits = 4096;
    let (cancel_ctl, _) = cancel_at_work_hit(0);
    let ctx_cancel = CompileCtx {
        ir: &ir,
        state_dir: None,
        control: &cancel_ctl,
        no_cache: true,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let (env_cancel, _) = compile_and_run_plan_obs(&ctx_cancel, &req)
        .expect("CheckedRobustnessTask::validate cancel must map to Interrupted, not IrError");
    assert_eq!(env_cancel.verdict, Verdict::Interrupted);
    assert_eq!(env_cancel.interrupt_kind, Some(InterruptKind::Timeout));
    assert_eq!(env_cancel.exit_code, 124);
}

// --- merged from issue7046_limits_diag_ariadne_regressions ---

#[test]
fn issue7046_limits_no_clamps_and_unsupported_coeff_ring() {
    let schema = r#"
schema LimS version 1 {
  data Mode "mode" { A "a"; B "b"; }
  entity Node "node" {
    m: Mode "m";
    z: Z "z";
    miss: Mode "miss";
  }
}
"#;
    let law = r#"
law LimL using LimS {
  invariant required ok_m(n: Node) { n.m != Mode.B and n.miss != Mode.B }
  operation inc(n: Node) {
    n.z' = n.z + 1;
  }
  change fix_n(n: Node, x: Z) {
    allow n.z = x cost 1;
    allow n.m = Mode.A cost 1;
  }
}
"#;
    let map = r#"
archmap LimM using LimS {
  origin o1 observed via static_analysis @ "src/lim.rs:10";
  snapshot s0 by o1 {
    subject n1: Node { m = Mode.B; z = 1; }
    subject n2: Node { m = Mode.B; z = 2; }
  }
}
"#;
    let mut ir = compile_inline(schema, law, map);

    // 1. max_enum_points = 1 が旧 `.max(16)` クランプで握りつぶされず ResourceLimitExceeded + limit_name が出ること
    ir.limits.max_enum_points = 1;
    let ctl = Control::unlimited();
    let ctx = CompileCtx {
        ir: &ir,
        state_dir: None,
        control: &ctl,
        no_cache: true,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let s_req = SolveRequest {
        change: "LimL.fix_n".to_owned(),
        snapshot: Some("s0".to_owned()),
        ..SolveRequest::default()
    };
    let (s_env, _) = compile_and_run_solve(&ctx, &s_req).unwrap();
    assert_eq!(s_env.verdict, Verdict::Undetermined);
    assert_eq!(s_env.findings[0].code, "resource_limit_exceeded");
    assert_eq!(
        s_env.findings[0]
            .detail
            .as_obj("d")
            .unwrap()
            .get("limit_name"),
        Some(&WireJson::Str("max_enum_points".to_owned()))
    );
    assert!(matches!(
        s_env.next_actions.first(),
        Some(NextAction::AdjustLimit { limit_name, current: 1, .. }) if limit_name == "max_enum_points"
    ));

    // 2. partial verify で max_completions = 1 -> limit_name == "max_completions"
    let map_part = r#"
archmap LimM using LimS {
  origin o1 observed via static_analysis @ "src/lim.rs:10";
  snapshot s0 by o1 {
    subject n1: Node { m = Mode.A; z = 1; }
    subject n2: Node { m = Mode.A; z = 2; }
  }
}
"#;
    let mut ir_part = compile_inline(schema, law, map_part);
    ir_part.limits.max_completions = 1;
    let ctx_part = CompileCtx {
        ir: &ir_part,
        state_dir: None,
        control: &ctl,
        no_cache: true,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let v_part_req = VerifyRequest {
        snapshot: Some("s0".to_owned()),
        ..VerifyRequest::default()
    };
    let (v_part_env, _) = compile_and_run_verify(&ctx_part, &v_part_req).unwrap();
    assert_eq!(v_part_env.verdict, Verdict::Undetermined);
    assert_eq!(v_part_env.findings[0].code, "resource_limit_exceeded");
    assert_eq!(
        v_part_env.findings[0]
            .detail
            .as_obj("d")
            .unwrap()
            .get("limit_name"),
        Some(&WireJson::Str("max_completions".to_owned()))
    );
    assert!(!v_part_env.next_actions.is_empty());

    // 3. safe_scheme verify で混在係数環 (Z と Fp) -> UnsupportedCoeffRing + 非空 next_actions
    let mixed_schema = r#"
schema MixS version 1 {
  entity Pair "pair" {
    a: Z "a";
    b: Fp(5) "b";
  }
}
"#;
    let mixed_law = r#"
law MixL using MixS {
  invariant required eq_zero(p: Pair) { p.a == 0 and p.b == p.b }
  operation bump(p: Pair) {
    p.a' = p.a + 1;
  }
}
"#;
    let mixed_map = r#"
archmap MixM using MixS {
  origin o1 observed via static_analysis @ "src/mix.rs:1";
  snapshot s0 by o1 {
    subject p1: Pair { a = 0; b = 0 mod 5; }
  }
}
"#;
    let ir_mix = compile_inline(mixed_schema, mixed_law, mixed_map);
    let ctx_mix = CompileCtx {
        ir: &ir_mix,
        state_dir: None,
        control: &ctl,
        no_cache: true,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let (v_mix_env, _) = compile_and_run_verify(
        &ctx_mix,
        &VerifyRequest {
            snapshot: Some("s0".to_owned()),
            mode: VerifyMode::SafeScheme {
                entity: None,
                param_vals: std::collections::BTreeMap::new(),
                dual_probe: false,
            },
            ..VerifyRequest::default()
        },
    )
    .unwrap();
    assert_eq!(v_mix_env.verdict, Verdict::Undetermined);
    assert_eq!(
        v_mix_env.findings[0].code,
        UndeterminedCode::UnsupportedCoeffRing.as_str()
    );
    assert!(!v_mix_env.next_actions.is_empty());
}

#[test]
fn issue7046_compose_merge_flag_and_provenance_locations() {
    // diff --impact で locations と decl_kind が設定され、Debug 名を出さないこと
    let schema = r#"
schema LocS version 1 {
  entity Box "b" { x: Z "x"; }
}
"#;
    let law = r#"
law LocL using LocS {
  invariant required pos(b: Box) { b.x >= 0 }
}
"#;
    let map = r#"
archmap LocM using LocS {
  origin o1 observed via static_analysis @ "src/box.rs:12";
  snapshot s0 by o1 {
    subject b1: Box { x = 1; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctl = Control::unlimited();
    let ctx = CompileCtx {
        ir: &ir,
        state_dir: None,
        control: &ctl,
        no_cache: true,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let (d_env, _) = compile_and_run_diff(
        &ctx,
        &DiffRequest {
            mode: DiffMode::Impact,
            changed_anchors: vec!["src/box.rs".to_owned()],
            ..DiffRequest::default()
        },
    )
    .unwrap();
    assert_eq!(d_env.verdict, Verdict::Established);
    assert!(!d_env.findings.is_empty());
    assert!(
        d_env.findings.iter().any(|f| !f.locations.is_empty()),
        "diff --impact findings must populate locations: {:?}",
        d_env.findings
    );
    assert_eq!(
        d_env.findings[0]
            .detail
            .as_obj("d")
            .unwrap()
            .get("decl_kind"),
        Some(&WireJson::Str("invariant".to_owned()))
    );

    // triage --aliases の分離文脈でも location が付くこと（Setting 17.5 context_closed）
    let t_schema = r#"
schema AliS version 1 {
  entity Leaf "lf" { tag: Z "tag"; }
  entity Node "nd" { tag: Z "tag"; next: Ref<Leaf> "next"; }
}
"#;
    let t_law = r#"
law AliL using AliS {
  invariant required pos_tag(n: Node) { n.tag >= 0 }
}
"#;
    let t_map = r#"
archmap AliM using AliS {
  origin o1 observed via static_analysis @ "src/ali.rs:4";
  snapshot s0 by o1 {
    subject a: Leaf { tag = 10; }
    subject b: Leaf { tag = 20; }
    subject n1: Node { tag = 1; next = @s0/a; }
    subject n2: Node { tag = 1; next = @s0/b; }
  }
}
"#;
    let ir_t = compile_inline(t_schema, t_law, t_map);
    let ctx_t = CompileCtx {
        ir: &ir_t,
        state_dir: None,
        control: &ctl,
        no_cache: true,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let (t_env, _) = compile_and_run_triage(
        &ctx_t,
        &TriageRequest {
            snapshot: Some("s0".to_owned()),
            aliases: true,
            context_closed: true,
            ..TriageRequest::default()
        },
    )
    .unwrap();
    let sep_f = t_env
        .findings
        .iter()
        .find(|f| f.code == "separating_context")
        .expect("separating_context finding expected");
    assert!(!sep_f.locations.is_empty());

    // compose holonomy/H^2 obstruction の next_action が `--merge`（`--mode merge` ではない）であること
    let hol_schema = r#"
schema HolS version 1 {
  entity P "p" {
    role: Text "role";
    bit: Z "bit";
  }
}
"#;
    let hol_law = r#"
law HolL using HolS {
  operation fwd(p: P) when p.role == "primary" {
    p.role' = "standby";
  }
  operation bwd(p: P) when p.role == "standby" {
    p.role' = "primary";
    p.bit' = 1 - p.bit;
  }
  correspondence c_sym(a: P -> b: P) {
    map a.role -> b.role;
    map a.bit -> b.bit;
    symmetry swap {
      primary -> standby;
      standby -> primary;
      fwd -> bwd;
      bwd -> fwd;
    }
  }
}
"#;
    let hol_map = r#"
archmap HolM using HolS {
  origin o1 observed via static_analysis @ "src/hol.rs:1";
  snapshot v_ok by o1 {
    subject n0: P { role = "primary"; bit = 0; }
    subject n1: P { role = "primary"; bit = 1; }
  }
}
"#;
    let ir_h = compile_inline(hol_schema, hol_law, hol_map);
    let ctx_h = CompileCtx {
        ir: &ir_h,
        state_dir: None,
        control: &ctl,
        no_cache: true,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let c_req = ComposeRequest::Merge {
        handles: Vec::new(),
        exposes: Vec::new(),
        correspondences: vec!["HolL.c_sym".to_owned()],
        snapshots: vec!["v_ok".to_owned()],
        change: None,
        law_module: None,
    };
    let (c_env, _) = compile_and_run_compose(&ctx_h, &c_req).unwrap();
    assert_eq!(c_env.verdict, Verdict::Refuted);
    for na in &c_env.next_actions {
        if let NextAction::RunCommand { command, .. } = na {
            assert!(
                !command.contains("--mode merge"),
                "legacy `--mode merge` must not be emitted: {command}"
            );
        }
    }
}

#[test]
fn issue7046_ariadne_refuted_witness_dual_diagnose_and_affine_baseline_hint() {
    // 1. Ariadne dual-scope --diagnose（tor1_diag 連携）+ Ariadne Refuted empty_witness
    let mut schema = String::from("schema A7046 version 1 {\n");
    for i in 0..3 {
        let _ = writeln!(
            schema,
            "  entity P{i} \"p{i}\" {{ x0: Q \"x0\"; bnd: Q \"b\"; edge: Q \"e\"; }}"
        );
    }
    schema.push_str("}\n");

    let mut law_diag = String::from("law L7046 using A7046 {\n");
    for i in 0..3 {
        let _ = writeln!(
            law_diag,
            "  expose exp_{i}(p: P{i}) {{ reads p.x0, p.bnd, p.edge; }}"
        );
        if i == 0 {
            let _ = writeln!(
                law_diag,
                "  invariant required loc_{i}(p: P{i}) {{ p.x0 == 0 and p.bnd + p.edge == 1 }}"
            );
        } else {
            let _ = writeln!(
                law_diag,
                "  invariant required loc_{i}(p: P{i}) {{ p.x0 == 0 and p.bnd == 0 }}"
            );
        }
        if i + 1 < 3 {
            let next = i + 1;
            let _ = writeln!(
                law_diag,
                "  invariant required couple_{i}(a: P{i}, b: P{next}) {{ a.bnd == b.bnd }}"
            );
        }
    }
    law_diag.push_str("  change fix_all(\n");
    for i in 0..3 {
        let _ = writeln!(law_diag, "    p{i}: P{i}, v{i}_0: Q, vb_{i}: Q,");
    }
    law_diag.push_str("    ve_0: Q\n  ) {\n");
    for i in 0..3 {
        let _ = writeln!(law_diag, "    allow p{i}.x0 = v{i}_0 cost 0;");
        let _ = writeln!(law_diag, "    allow p{i}.bnd = vb_{i} cost 0;");
    }
    law_diag.push_str("    allow p0.edge = ve_0 cost 2;\n  }\n}\n");

    let mut map = String::from(
        "archmap M7046 using A7046 {\n  origin o observed via static_analysis @ \"src/a.rs:1\";\n  snapshot s1 by o {\n",
    );
    for i in 0..3 {
        let _ = writeln!(
            map,
            "    subject n{i}: P{i} {{ x0 = 0; bnd = 0; edge = 0; }}"
        );
    }
    map.push_str("  }\n}\n");

    let ir_diag = compile_inline(&schema, &law_diag, &map);
    let ctl = Control::unlimited();
    let ctx_diag = CompileCtx {
        ir: &ir_diag,
        state_dir: None,
        control: &ctl,
        no_cache: true,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let (env_diag, ev_diag) = compile_and_run_solve(
        &ctx_diag,
        &SolveRequest {
            change: "L7046.fix_all".to_owned(),
            snapshot: Some("s1".to_owned()),
            mode: SolveMode::Standard {
                diagnose: true,
                rational_relax: false,
                max_candidates: None,
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(env_diag.verdict, Verdict::Established);
    assert!(ev_diag.certificates.contains_key("ariadne"));
    assert!(
        ev_diag.certificates.contains_key("derived_tor1"),
        "Ariadne dual --diagnose must emit derived_tor1 certificate, got keys: {:?}",
        ev_diag.certificates.keys().collect::<Vec<_>>()
    );

    // 不整合（Refuted）な Ariadne 問題で empty_witness が埋まること
    let law_refuted = law_diag.replace(
        "  invariant required loc_0(p: P0) { p.x0 == 0 and p.bnd + p.edge == 1 }\n",
        "  invariant required loc_0(p: P0) { p.x0 == 0 and p.x0 == 1 }\n",
    );
    let ir_ref = compile_inline(&schema, &law_refuted, &map);
    let ctx_ref = CompileCtx {
        ir: &ir_ref,
        state_dir: None,
        control: &ctl,
        no_cache: true,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let (env_ref, ev_ref) = compile_and_run_solve(
        &ctx_ref,
        &SolveRequest {
            change: "L7046.fix_all".to_owned(),
            snapshot: Some("s1".to_owned()),
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(env_ref.verdict, Verdict::Refuted);
    assert!(ev_ref.certificates.contains_key("ariadne"));
    assert!(
        ev_ref.certificates.contains_key("empty_witness"),
        "Ariadne Refuted must attach empty_witness, got keys: {:?}",
        ev_ref.certificates.keys().collect::<Vec<_>>()
    );

    // 2. Affine baseline hint: Z および Q で真に非線形な系（c.x * c.x == 100）を経由して
    //    `algebraic_advanced::try_hensel_newton_solve` -> `extract_baseline_hint_{z,q}` に到達させる
    let aff_schema = r#"
schema AffS version 1 {
  entity CellZ "cz" { x: Z "x"; }
  entity CellQ "cq" { x: Q "x"; }
}
"#;
    let aff_law = r#"
law AffL using AffS {
  invariant required sq_z(c: CellZ) { c.x * c.x == 100 }
  invariant required sq_q(c: CellQ) { c.x * c.x == 100 }
  change nudge_z_aff(c: CellZ, dx: Z) {
    allow c.x = dx + 3 cost 1;
  }
  change nudge_z_delta(c: CellZ, dd: Z) {
    allow c.x = c.x + dd cost 1;
  }
  change nudge_q_delta(c: CellQ, dd: Q) {
    allow c.x = c.x + dd cost 1;
  }
}
"#;
    let aff_map = r#"
archmap AffM using AffS {
  origin o observed via static_analysis @ "src/aff.rs:1";
  snapshot s0 by o {
    subject cz: CellZ { x = 10; }
    subject cq: CellQ { x = 10; }
  }
}
"#;
    let ir_aff = compile_inline(aff_schema, aff_law, aff_map);
    let ctx_aff = CompileCtx {
        ir: &ir_aff,
        state_dir: None,
        control: &ctl,
        no_cache: true,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };

    // 2a. Z 上 `allow c.x = dx + 3`（baseline x=10 -> hint dx=7）
    let (env_z_aff, ev_z_aff) = compile_and_run_solve(
        &ctx_aff,
        &SolveRequest {
            change: "AffL.nudge_z_aff".to_owned(),
            snapshot: Some("s0".to_owned()),
            targets: vec!["AffL.sq_z".to_owned()],
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(env_z_aff.verdict, Verdict::Established);
    let lift_z_aff = ev_z_aff
        .certificates
        .get("hensel_newton_lift")
        .and_then(|v| v.as_obj("hensel_newton_lift").ok())
        .expect("hensel_newton_lift certificate expected for nonlinear Z");
    assert_eq!(lift_z_aff.get("steps"), Some(&WireJson::Nat(0)));
    assert_eq!(lift_z_aff.get("prime"), Some(&WireJson::Null));
    let mut found_dx_7 = false;
    for c in &env_z_aff.candidates {
        if let Some(WireJson::Obj(pm)) = c
            .payload
            .as_obj("p")
            .ok()
            .and_then(|o| o.get("param_assignments"))
            && pm.get("dx") == Some(&WireJson::Str("7".to_owned()))
        {
            found_dx_7 = true;
        }
    }
    assert!(
        found_dx_7,
        "expected Z affine baseline hint solution param_assignments[dx]==\"7\", candidates: {:?}",
        env_z_aff.candidates
    );

    // 2b. Z 上標準差分書式 `allow c.x = c.x + dd`（baseline x=10 -> hint dd=0）
    let (env_z_delta, ev_z_delta) = compile_and_run_solve(
        &ctx_aff,
        &SolveRequest {
            change: "AffL.nudge_z_delta".to_owned(),
            snapshot: Some("s0".to_owned()),
            targets: vec!["AffL.sq_z".to_owned()],
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(env_z_delta.verdict, Verdict::Established);
    let lift_z_delta = ev_z_delta
        .certificates
        .get("hensel_newton_lift")
        .and_then(|v| v.as_obj("hensel_newton_lift").ok())
        .expect("hensel_newton_lift certificate expected for nonlinear Z delta");
    assert_eq!(lift_z_delta.get("steps"), Some(&WireJson::Nat(0)));
    assert!(
        env_z_delta.candidates.iter().any(|c| {
            c.payload
                .as_obj("p")
                .ok()
                .and_then(|o| o.get("param_assignments"))
                .and_then(|v| v.as_obj("pa").ok())
                .is_some_and(|pm| pm.get("dd") == Some(&WireJson::Str("0".to_owned())))
        }),
        "expected Z delta baseline hint param_assignments[dd]==\"0\", candidates: {:?}",
        env_z_delta.candidates
    );

    // 2c. Q 上標準差分書式 `allow c.x = c.x + dd`（baseline x=10 -> hint dd=0）
    let (env_q_delta, ev_q_delta) = compile_and_run_solve(
        &ctx_aff,
        &SolveRequest {
            change: "AffL.nudge_q_delta".to_owned(),
            snapshot: Some("s0".to_owned()),
            targets: vec!["AffL.sq_q".to_owned()],
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(env_q_delta.verdict, Verdict::Established);
    let lift_q_delta = ev_q_delta
        .certificates
        .get("hensel_newton_lift")
        .and_then(|v| v.as_obj("hensel_newton_lift").ok())
        .expect("hensel_newton_lift certificate expected for nonlinear Q delta");
    assert_eq!(lift_q_delta.get("steps"), Some(&WireJson::Nat(0)));
    assert_eq!(lift_q_delta.get("prime"), Some(&WireJson::Null));
    assert!(
        env_q_delta.candidates.iter().any(|c| {
            c.payload
                .as_obj("p")
                .ok()
                .and_then(|o| o.get("param_assignments"))
                .and_then(|v| v.as_obj("pa").ok())
                .is_some_and(|pm| pm.get("dd") == Some(&WireJson::Str("0".to_owned())))
        }),
        "expected Q delta baseline hint param_assignments[dd]==\"0\", candidates: {:?}",
        env_q_delta.candidates
    );
}
