//! Issue #6918 Pillar 1 & 3: 全計算コマンドの `findings[].detail` スキーマ遵守と `solve --why-not` 診断テスト。

use crate::common;

use archsig_common::control::Control;
use archsig_compiler::{
    CompileCtx, ComposeRequest, DiffMode, DiffRequest, PlanObsMode, PlanObsRequest, SolveMode,
    SolveRequest, SolveRequestInput, TriageRequest, VerifyRequest, WhyNotAssignment,
    compile_and_run_compose, compile_and_run_diff, compile_and_run_plan_obs, compile_and_run_solve,
    compile_and_run_triage, compile_and_run_verify,
};
use archsig_ir::{
    IrValue, NextAction, UndeterminedCode, Verdict, WireJson, resolve_exit_code,
    validate_finding_detail,
};
use common::{TempDir, compile_inline, compile_multi};
use std::path::Path;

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
