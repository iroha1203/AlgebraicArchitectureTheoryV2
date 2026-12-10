//! Issue #7061 統合回帰テスト：
//! - `ChangeConstraintLowerer`（有限 `forall` 展開・`SymbolicSlotCollector` 追跡・同名 entity FQN 分離）
//! - `RevisionConstraintLowerer`（`triage` 1-param 線形＋`AllowedTuples`、`diff` 非斉次 SNF 保存）
//! - `ComposeRequest` / `VerifyRequest` (`VerifyMode`) / `SolveRequest` (`SolveMode`) `canonical_args()` 1 バイト互換・排他フラグ検証

use crate::common;

use archsig_common::control::Control;
use archsig_compiler::{
    ComposeRequest, DiffMode, DiffRequest, SolveMode, SolveRequest, SolveRequestInput,
    TriageRequest, VerifyMode, VerifyRequest, ViolationLimit, WhyNotAssignment,
    compile_and_run_diff, compile_and_run_solve, compile_and_run_triage,
};
use archsig_ir::{UndeterminedCode, Verdict, WireJson, WireJsonExt};
use common::{TempDir, compile_inline, compile_multi_schemas};
use std::collections::BTreeMap;

#[test]
fn change_lowerer_optimize_forall_tracks_missing_slots_and_solves_when_complete() {
    let tmp = TempDir::new("chg_lower_opt_forall");
    let ctl = Control::unlimited();
    let schema = r#"
schema FinForall version 1 {
  entity RefNode "ref" { floor: Z "floor"; }
  entity Node "node" { score: Z "score"; }
}
"#;
    let law = r#"
law FinForallLaw using FinForall {
  invariant required min_floor(n: Node) {
    forall r: RefNode . n.score == r.floor
  }
  change bump(n: Node, ns: Z) {
    allow n.score = ns cost 1;
    observe_cost n.score = 1;
  }
}
"#;
    let map_ok = r#"
archmap FinForallMap using FinForall {
  origin o observed via static_analysis @ "ff.rs:1";
  snapshot s1 by o {
    subject r1: RefNode { floor = 5; }
    subject n1: Node { score = 1; }
  }
}
"#;
    let ir_ok = compile_inline(schema, law, map_ok);
    let ctx_ok = common::test_ctx_with_state(&ir_ok, Some(&tmp.path), &ctl);
    let (env_ok, _) = compile_and_run_solve(
        &ctx_ok,
        &SolveRequest {
            change: "FinForallLaw.bump".to_owned(),
            snapshot: Some("s1".to_owned()),
            targets: vec!["FinForallLaw.min_floor".to_owned()],
            mode: SolveMode::Optimize {
                axes: vec!["cost".to_owned()],
                max_candidates: None,
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(env_ok.verdict, Verdict::Established);

    // `forall` 本体内で読み取る他 entity フィールドが未観測のとき、`SymbolicSlotCollector` が欠測を検出すること。
    let map_miss = r#"
archmap FinForallMissMap using FinForall {
  origin o observed via static_analysis @ "ff2.rs:1";
  snapshot s_miss by o {
    subject r1: RefNode {}
    subject n1: Node { score = 1; }
  }
}
"#;
    let ir_miss = compile_inline(schema, law, map_miss);
    let ctx_miss = common::test_ctx_with_state(&ir_miss, Some(&tmp.path), &ctl);
    let (env_miss, _) = compile_and_run_solve(
        &ctx_miss,
        &SolveRequest {
            change: "FinForallLaw.bump".to_owned(),
            snapshot: Some("s_miss".to_owned()),
            targets: vec!["FinForallLaw.min_floor".to_owned()],
            mode: SolveMode::Optimize {
                axes: vec!["cost".to_owned()],
                max_candidates: None,
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(env_miss.verdict, Verdict::Undetermined);
    assert!(
        env_miss
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::UnobservedDependency.as_str()),
        "expected UnobservedDependency from SymbolicSlotCollector inside forall, got {:?}",
        env_miss.findings
    );
    assert!(
        !env_miss.missing_slots.is_empty(),
        "expected missing_slots for r1.floor"
    );
}

#[test]
fn change_lowerer_isolates_same_short_entity_names_across_schemas() {
    let tmp = TempDir::new("chg_lower_fqn_iso");
    let ctl = Control::unlimited();
    let schemas = [
        (
            "a.atoms",
            r#"
schema SchemaA version 1 {
  entity Acct "acct_a" { bal: Z "bal"; }
}
"#,
        ),
        (
            "b.atoms",
            r#"
schema SchemaB version 1 {
  entity Acct "acct_b" { bal: Z "bal"; }
}
"#,
        ),
    ];
    let laws = [(
        "laws.law",
        r#"
law LawAB using SchemaA, SchemaB {
  invariant required a_target(a: SchemaA.Acct) { a.bal == 0 }
  invariant required b_target(b: SchemaB.Acct) { b.bal == 20 }
  change tweak_a(a: SchemaA.Acct, nb: Z) {
    allow a.bal = nb;
  }
}
"#,
    )];
    let map = r#"
archmap MapAB using SchemaA, SchemaB {
  origin o observed via static_analysis @ "ab.rs:1";
  snapshot s1 by o {
    subject a1: SchemaA.Acct { bal = -5; }
    subject b1: SchemaB.Acct { bal = 20; }
  }
}
"#;
    let ir = compile_multi_schemas(&schemas, &laws, map);
    let ctx = common::test_ctx_with_state(&ir, Some(&tmp.path), &ctl);
    // `SchemaA.Acct.bal` の更新は `SchemaB.Acct.bal` と FQN `==` で厳密分離され、
    // `tweak_a` で `a_target` が解け、`b_target` も背景不変条件として破綻しない。
    let (env, _) = compile_and_run_solve(
        &ctx,
        &SolveRequest {
            change: "LawAB.tweak_a".to_owned(),
            snapshot: Some("s1".to_owned()),
            targets: vec!["LawAB.a_target".to_owned(), "LawAB.b_target".to_owned()],
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(env.verdict, Verdict::Established);
}

#[test]
fn revision_lowerer_shares_1param_affine_snf_and_allowed_tuples() {
    let tmp = TempDir::new("rev_lower_shared");
    let ctl = Control::unlimited();
    let schema = r#"
schema RevSch version 1 {
  entity Box "box" {
    w: Z "w";
    h: Z "h";
  }
}
"#;
    let law = r#"
law RevLaw using RevSch {
  invariant required box_eq(b: RevSch.Box) { b.w + b.h == 10 }
}
"#;
    let map = r#"
archmap RevMap using RevSch {
  origin o1 observed via static_analysis @ "rev.rs:1";
  snapshot s_base by o1 {
    subject b1: RevSch.Box { w = 4; h = 6; }
    subject b2: RevSch.Box { w = 3; h = 7; }
  }
  snapshot s_rev by o1 {
    subject b1: RevSch.Box { w = 4; }
    subject b2: RevSch.Box { w = 3; h = 7; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctx = common::test_ctx_with_state(&ir, Some(&tmp.path), &ctl);

    let (triage_env, _) = compile_and_run_triage(
        &ctx,
        &TriageRequest {
            snapshot: Some("s_rev".to_owned()),
            targets: vec!["RevLaw.box_eq".to_owned()],
            ..TriageRequest::default()
        },
    )
    .unwrap();
    assert!(triage_env.validate(true).is_ok());
    assert!(
        !triage_env.missing_slots.is_empty(),
        "expected missing_slots for b1.h in triage"
    );

    let (diff_env, _) = compile_and_run_diff(
        &ctx,
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("s_base".to_owned()),
            target_snapshot: Some("s_rev".to_owned()),
            targets: vec!["RevLaw.box_eq".to_owned()],
            ..DiffRequest::default()
        },
    )
    .unwrap();
    assert!(diff_env.validate(true).is_ok());
    assert!(
        !diff_env.missing_slots.is_empty(),
        "expected missing_slots for b1.h in diff"
    );
}

#[test]
fn request_modes_preserve_canonical_args_and_reject_conflicting_solve_flags() {
    let mut pm = BTreeMap::new();
    pm.insert("n.p".to_owned(), "1".to_owned());
    let mut bindings = BTreeMap::new();
    bindings.insert("x".to_owned(), ("s1".to_owned(), "sub1".to_owned()));

    // VerifyMode 全 4 モード + ViolationLimit
    assert_eq!(
        VerifyRequest {
            mode: VerifyMode::Invariants {
                violation_limit: None,
            },
            ..VerifyRequest::default()
        }
        .canonical_args("s1"),
        WireJson::obj([
            ("snapshot", WireJson::Str("s1".to_owned())),
            ("targets", WireJson::Arr(vec![])),
            ("eval", WireJson::Null),
            ("bindings", WireJson::Obj(BTreeMap::new().into())),
            ("on", WireJson::Null),
            ("all_words", WireJson::Bool(false)),
            ("entity", WireJson::Null),
            ("param_vals", WireJson::Obj(BTreeMap::new().into())),
            ("dual_probe", WireJson::Bool(false)),
            ("closed_scope", WireJson::Bool(false)),
            ("exposes", WireJson::Arr(vec![])),
            ("change", WireJson::Null),
        ])
        .to_canonical_json_line()
    );
    assert_eq!(
        VerifyRequest {
            mode: VerifyMode::Invariants {
                violation_limit: Some(ViolationLimit::FirstOnly),
            },
            ..VerifyRequest::default()
        }
        .canonical_args("s1"),
        VerifyRequest {
            mode: VerifyMode::Invariants {
                violation_limit: None,
            },
            ..VerifyRequest::default()
        }
        .canonical_args("s1")
    );
    assert!(
        VerifyRequest {
            mode: VerifyMode::Invariants {
                violation_limit: Some(ViolationLimit::All),
            },
            ..VerifyRequest::default()
        }
        .canonical_args("s1")
        .contains("\"all_violations\":true")
    );
    assert!(
        VerifyRequest {
            mode: VerifyMode::Invariants {
                violation_limit: Some(ViolationLimit::UpTo(7)),
            },
            ..VerifyRequest::default()
        }
        .canonical_args("s1")
        .contains("\"max_violations\":7")
    );
    assert!(
        VerifyRequest {
            mode: VerifyMode::EvalView {
                view: "V".to_owned(),
            },
            bindings,
            ..VerifyRequest::default()
        }
        .canonical_args("s1")
        .contains("\"eval\":\"V\"")
    );
    assert!(
        VerifyRequest {
            mode: VerifyMode::SafeScheme {
                entity: Some("E".to_owned()),
                param_vals: pm,
                dual_probe: true,
            },
            ..VerifyRequest::default()
        }
        .canonical_args("s1")
        .contains("\"all_words\":true")
    );
    assert!(
        VerifyRequest {
            mode: VerifyMode::ClosedScope {
                exposes: vec!["v".to_owned()],
                change: Some("c".to_owned()),
            },
            ..VerifyRequest::default()
        }
        .canonical_args("s1")
        .contains("\"closed_scope\":true")
    );

    // ComposeRequest 全 6 バリアント
    let c_assemble = ComposeRequest::Assemble {
        correspondences: vec!["r1".to_owned()],
        snapshots: vec!["s1".to_owned()],
        joins: vec!["j1".to_owned()],
    };
    assert!(c_assemble.canonical_args().contains("\"joins\":[\"j1\"]"));
    let c_merge = ComposeRequest::Merge {
        handles: vec!["h1".to_owned()],
        exposes: vec!["v1".to_owned()],
        correspondences: vec![],
        snapshots: vec![],
        change: None,
    };
    assert!(c_merge.canonical_args().contains("\"handles\":[\"h1\"]"));
    let c_vis = ComposeRequest::Visibility {
        exposes: vec!["v1".to_owned()],
        snapshots: vec!["s1".to_owned()],
        change: Some("c1".to_owned()),
    };
    assert!(c_vis.canonical_args().contains("\"exposes\":[\"v1\"]"));
    let c_rep = ComposeRequest::InternalReplace {
        exposes: vec![],
        correspondences: vec![],
        snapshots: vec![],
        change: Some("c1".to_owned()),
        before_law: Some("L1".to_owned()),
        after_law: Some("L2".to_owned()),
    };
    assert!(c_rep.canonical_args().contains("\"before_law\":\"L1\""));
    let c_mig = ComposeRequest::Migrate {
        correspondences: vec![],
        snapshots: vec![],
        migration: Some("m1".to_owned()),
        max_steps: Some(3),
        from_phase: Some("P1".to_owned()),
        to_phase: Some("P2".to_owned()),
        require_full_domain: true,
    };
    assert!(
        c_mig
            .canonical_args()
            .contains("\"require_full_domain\":true")
    );
    let c_cmp = ComposeRequest::CompareReading {
        coarse: Some("C".to_owned()),
        fine: Some("F".to_owned()),
        correspondences: vec![],
        snapshots: vec![],
        coeff_target: Some("Q".to_owned()),
    };
    assert!(c_cmp.canonical_args().contains("\"fine\":\"F\""));

    // SolveRequest::try_from 排他フラグ検証 + canonical_args
    let conflict = SolveRequest::try_from(SolveRequestInput {
        change: "C".to_owned(),
        rational_relax: true,
        optimize: vec!["cost".to_owned()],
        ..SolveRequestInput::default()
    });
    assert_eq!(conflict.unwrap_err().code, "conflicting_flags");

    let conflict_why_not = SolveRequest::try_from(SolveRequestInput {
        change: "C".to_owned(),
        diagnose: true,
        why_not: vec![WhyNotAssignment {
            subject: "s1".to_owned(),
            field: "f".to_owned(),
            value: None,
            raw_repr: "s1.f=1".to_owned(),
        }],
        ..SolveRequestInput::default()
    });
    assert_eq!(conflict_why_not.unwrap_err().code, "conflicting_flags");

    let std_req = SolveRequest {
        change: "Law.c".to_owned(),
        mode: SolveMode::Standard {
            diagnose: true,
            rational_relax: false,
            max_candidates: Some(2),
        },
        ..SolveRequest::default()
    };
    assert!(
        std_req
            .canonical_args("s1", "Law.c")
            .contains("\"diagnose\":true")
    );

    let opt_req = SolveRequest {
        change: "Law.c".to_owned(),
        mode: SolveMode::Optimize {
            axes: vec!["cost".to_owned()],
            max_candidates: Some(3),
        },
        ..SolveRequest::default()
    };
    assert!(
        opt_req
            .canonical_args("s1", "Law.c")
            .contains("\"optimize\":[\"cost\"]")
    );

    let mut req_dirs = BTreeMap::new();
    req_dirs.insert("x.a".to_owned(), "free".to_owned());
    let fut_req = SolveRequest {
        change: "Law.c".to_owned(),
        mode: SolveMode::FutureReq {
            target: "Law.inv".to_owned(),
            req_dirs,
            compare_laws: vec!["Law2".to_owned()],
        },
        ..SolveRequest::default()
    };
    let fut_canon = fut_req.canonical_args("s1", "Law.c");
    assert!(fut_canon.contains("\"future_req\":\"Law.inv\""));
    assert!(fut_canon.contains("\"compare_laws\":[\"Law2\"]"));

    let wn_req = SolveRequest {
        change: "Law.c".to_owned(),
        mode: SolveMode::WhyNot {
            assignments: vec![WhyNotAssignment {
                subject: "s1".to_owned(),
                field: "f".to_owned(),
                value: None,
                raw_repr: "s1.f=1".to_owned(),
            }],
        },
        ..SolveRequest::default()
    };
    assert!(
        wn_req
            .canonical_args("s1", "Law.c")
            .contains("\"why_not\":[\"s1.f=1\"]")
    );
}
