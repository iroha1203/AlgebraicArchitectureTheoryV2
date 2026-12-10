//! Issue #7040（P0-A: 式評価器・IR 正規化・多項式変換の意味論と境界是正）回帰テスト。

use crate::common;

use archsig_common::control::Control;
use archsig_compiler::{
    CompileCtx, ComposeMode, ComposeRequest, PlanObsMode, PlanObsRequest, SolveRequest,
    VerifyRequest, compile_and_run_compose, compile_and_run_plan_obs, compile_and_run_solve,
    compile_and_run_verify,
};
use archsig_eval::{SlotKey, plan_needed_observations};
use archsig_ir::{
    FieldState, IrRat, IrValue, NextAction, SourceFreshness, UndeterminedCode, Verdict,
    WireJsonExt,
};
use common::compile_inline;
use num_bigint::BigInt;
use std::collections::BTreeSet;

fn mk_ctx<'a>(ir: &'a archsig_ir::UnifiedIr, ctrl: &'a Control) -> CompileCtx<'a> {
    CompileCtx {
        ir,
        state_dir: None,
        control: ctrl,
        no_cache: true,
        no_fsync: true,
        source_freshness: SourceFreshness::Unchecked,
    }
}

#[test]
fn issue7040_1_ir_rat_math_ordering_and_plan_obs_min_cost() {
    let r_half = IrRat::try_new(BigInt::from(1), BigInt::from(2)).unwrap();
    let r_two_fifths = IrRat::try_new(BigInt::from(2), BigInt::from(5)).unwrap();
    assert!(r_two_fifths < r_half, "2/5 must be mathematically < 1/2");

    let schema = r#"
schema S version 1 {
  entity E "e" {
    a: Q "a";
    b: Q "b";
    s: Set<Q> "s";
  }
}
"#;
    let law = r#"
law L using S {
  expose ex(e: E) {
    reads e.s;
    observe_cost e.a = 1/2;
    observe_cost e.b = 2/5;
  }
  invariant required check(e: E) {
    e.a + e.b >= 0
  }
}
"#;
    let map = r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e1: E {
      s = {1/2, 2/5, 1/3};
    }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let e1 = &ir.object_model.snapshots["v1"].subjects["e1"];
    let FieldState::Known {
        value: IrValue::Set(set_vals),
        ..
    } = &e1.fields["s"]
    else {
        panic!("expected Set<Q>");
    };
    assert_eq!(
        set_vals,
        &vec![
            IrValue::Rat(IrRat::try_new(1.into(), 3.into()).unwrap()),
            IrValue::Rat(IrRat::try_new(2.into(), 5.into()).unwrap()),
            IrValue::Rat(IrRat::try_new(1.into(), 2.into()).unwrap()),
        ]
    );

    let missing = BTreeSet::from([
        SlotKey::new("v1", "e1", "a"),
        SlotKey::new("v1", "e1", "b"),
    ]);
    let plan = plan_needed_observations(&ir, Some("v1"), &missing, &[], None).unwrap();
    assert_eq!(plan.missing_slots.len(), 2);
    assert_eq!(plan.missing_slots[0].field, "b");
    assert_eq!(
        plan.minimal_for_feasibility,
        vec![SlotKey::new("v1", "e1", "b")]
    );
}

#[test]
fn issue7040_2_fp_negative_literal_and_ctor_qname_digest_invariance() {
    let schema = r#"
schema S version 1 {
  data Mode "mode" { A "a"; B "b"; }
  entity E "e" {
    fp_set: Set<Fp(7)> "fp_set";
    fp_val: Fp(7) "fp_val";
    q_val: Q "q_val";
    x: Q "x";
    mode: Mode "mode";
  }
}
"#;
    let law_unformatted = r#"
law L using S {
  invariant required ok(e: E) {
    (8 mod 7) in e.fp_set
    and e.mode == Mode.B
    and (match e.fp_val { -1 mod 7 => (8 mod 7) == (1 mod 7); _ => false; })
    and (match e.q_val { 2/4 => true; _ => false; })
  }
  change touch_mode(e: E, m: Mode, dx: Q) {
    allow e.mode = m;
    allow e.x = e.x + dx;
    goal e.x' == 1/2 and m == Mode.B and (match e.fp_val { -1 mod 7 => true; _ => false; })
      and (match e.q_val { 2/4 => true; _ => false; });
  }
}
"#;
    let law_formatted = r#"
law L using S {
  invariant required ok(e: E) {
    (1 mod 7) in e.fp_set
    and e.mode == S.Mode.B
    and (match e.fp_val { 6 mod 7 => (1 mod 7) == (1 mod 7); _ => false; })
    and (match e.q_val { 1/2 => true; _ => false; })
  }
  change touch_mode(e: E, m: Mode, dx: Q) {
    allow e.mode = m;
    allow e.x = e.x + dx;
    goal e.x' == 1/2 and m == S.Mode.B and (match e.fp_val { 6 mod 7 => true; _ => false; })
      and (match e.q_val { 1/2 => true; _ => false; });
  }
}
"#;
    let map_unformatted = r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e1: E {
      fp_set = {-1 mod 7, 6 mod 7, 8 mod 7};
      fp_val = 6 mod 7;
      q_val = 1/2;
      x = 0;
      mode = Mode.A;
    }
  }
}
"#;
    let map_formatted = r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e1: E {
      fp_set = {6 mod 7, 1 mod 7};
      fp_val = 6 mod 7;
      q_val = 2/4;
      x = 0;
      mode = S.Mode.A;
    }
  }
}
"#;
    let ir1 = compile_inline(schema, law_unformatted, map_unformatted);
    let ir2 = compile_inline(schema, law_formatted, map_formatted);

    let e1_a = &ir1.object_model.snapshots["v1"].subjects["e1"];
    let e1_b = &ir2.object_model.snapshots["v1"].subjects["e1"];
    assert_eq!(
        e1_a.fields["fp_set"], e1_b.fields["fp_set"],
        "Set<Fp(7)> with -1 mod 7 and 6 mod 7 must collapse to single canonical 6 mod 7"
    );
    assert_eq!(
        e1_a.fields["mode"], e1_b.fields["mode"],
        "short and qualified Ctor names must lower to identical FQCN"
    );
    assert_eq!(ir1.ir_digest, ir2.ir_digest);

    // Mixed coalgebra_specialize match on -1 mod 7 and 2/4 against canonical snapshot values (separate rings)
    let ctrl = Control::unlimited();
    let ir_fp = compile_inline(
        r#"schema S version 1 { data Mode "m" { A "a"; B "b"; } entity E "e" { fp_val: Fp(7) "fp"; y: Fp(7) "y"; mode: Mode "m"; } }"#,
        r#"law L using S {
          invariant required ok(e: E) { e.mode == Mode.B and (match e.fp_val { -1 mod 7 => e.y == 1 mod 7; _ => false; }) }
          change ch(e: E, m: Mode, dy: Fp(7)) {
            allow e.mode = m;
            allow e.y = e.y + dy;
            goal e.y' == 1 mod 7 and m == Mode.B and (match e.fp_val { -1 mod 7 => true; _ => false; });
          }
        }"#,
        r#"archmap M using S { origin o0 observed via static_analysis @ "src/a.rs:1"; snapshot v1 by o0 { subject e1: E { fp_val = 6 mod 7; y = 0 mod 7; mode = Mode.A; } } }"#,
    );
    let (env_fp, _) = compile_and_run_solve(
        &mk_ctx(&ir_fp, &ctrl),
        &SolveRequest {
            change: "L.ch".to_owned(),
            snapshot: Some("v1".to_owned()),
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(env_fp.verdict, Verdict::Established, "env_fp={env_fp:?}");

    let ir_q = compile_inline(
        r#"schema S version 1 { data Mode "m" { A "a"; B "b"; } entity E "e" { q_val: Q "q"; x: Q "x"; mode: Mode "m"; } }"#,
        r#"law L using S {
          invariant required ok(e: E) { e.mode == Mode.B and (match e.q_val { 2/4 => e.x == 1/2; _ => false; }) }
          change ch(e: E, m: Mode, dx: Q) {
            allow e.mode = m;
            allow e.x = e.x + dx;
            goal e.x' == 1/2 and m == Mode.B and (match e.q_val { 2/4 => true; _ => false; });
          }
        }"#,
        r#"archmap M using S { origin o0 observed via static_analysis @ "src/a.rs:1"; snapshot v1 by o0 { subject e1: E { q_val = 1/2; x = 0; mode = Mode.A; } } }"#,
    );
    let (env_q, _) = compile_and_run_solve(
        &mk_ctx(&ir_q, &ctrl),
        &SolveRequest {
            change: "L.ch".to_owned(),
            snapshot: Some("v1".to_owned()),
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(env_q.verdict, Verdict::Established, "env_q={env_q:?}");
}

#[test]
fn issue7040_3_expose_reads_separation_and_when_guard_and_multi_entity_fibers() {
    let schema = r#"
schema S version 1 {
  entity E "e" {
    pub_x: Q "pub_x";
    secret: Q "secret";
    active: Bool "active";
  }
  entity Other "other" {
    tag: Z "tag";
  }
}
"#;
    let law = r#"
law L using S {
  expose ex(e: E) when e.active {
    reads e.pub_x;
    observe_cost e.secret = 50;
  }
  invariant required sec_ok(e: E) {
    e.secret == 0
  }
  invariant required pub_ok(e: E) {
    e.pub_x == 1
  }
  change ch(e: E, d: Q) {
    allow e.secret = e.secret + d;
  }
}
"#;
    let map = r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e_on: E { pub_x = 1; secret = 0; active = true; }
    subject e_off_ok: E { pub_x = 1; secret = 0; active = false; }
    subject o_1: Other { tag = 42; }
  }
  snapshot v2 extends v1 by o0 {
    subject e_off_bad: E { pub_x = 0; secret = 0; active = false; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ex = &ir.visibility_cover.exposes["L.ex"];
    assert!(
        ex.reads_fields
            .contains(&("S.E".to_owned(), "pub_x".to_owned()))
    );
    assert!(
        !ex.reads_fields
            .contains(&("S.E".to_owned(), "secret".to_owned()))
    );
    assert!(
        !ex.reads_fields
            .contains(&("S.E".to_owned(), "active".to_owned()))
    );
    assert!(
        ex.cost_fields
            .contains(&("S.E".to_owned(), "secret".to_owned()))
    );
    assert!(
        ex.when_fields
            .contains(&("S.E".to_owned(), "active".to_owned()))
    );

    // Closed-scope verification must reject `sec_ok` because `secret` is NOT in `reads`
    let ctrl = Control::unlimited();
    let (env, _) = compile_and_run_verify(
        &mk_ctx(&ir, &ctrl),
        &VerifyRequest {
            closed_scope: true,
            snapshot: Some("v1".to_owned()),
            targets: vec!["L.sec_ok".to_owned()],
            exposes: vec!["L.ex".to_owned()],
            change: Some("L.ch".to_owned()),
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(env.verdict, Verdict::Undetermined);

    // Guarded expose in `plan-obs --check-fibers` returns Undetermined per fibers.rs spec.
    let (env_guarded, _) = compile_and_run_plan_obs(
        &mk_ctx(&ir, &ctrl),
        &PlanObsRequest {
            mode: PlanObsMode::CheckFibers,
            snapshot: Some("v1".to_owned()),
            targets: vec!["L.pub_ok".to_owned()],
            exposes: vec!["L.ex".to_owned()],
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(env_guarded.verdict, Verdict::Undetermined);

    // Multi-entity snapshot with unguarded expose in `plan-obs --check-fibers`:
    // must ignore `Other` subject o_1 and separate `v1` (Established) vs collide `v2` (Refuted).
    let law_unguarded = r#"
law L using S {
  expose ex(e: E) {
    reads e.active;
  }
  invariant required pub_ok(e: E) {
    e.pub_x == 1
  }
}
"#;
    let ir_u = compile_inline(schema, law_unguarded, map);
    let (fiber_v1, _) = compile_and_run_plan_obs(
        &mk_ctx(&ir_u, &ctrl),
        &PlanObsRequest {
            mode: PlanObsMode::CheckFibers,
            snapshot: Some("v1".to_owned()),
            targets: vec!["L.pub_ok".to_owned()],
            exposes: vec!["L.ex".to_owned()],
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(fiber_v1.verdict, Verdict::Established, "v1={fiber_v1:?}");

    let (fiber_v2, _) = compile_and_run_plan_obs(
        &mk_ctx(&ir_u, &ctrl),
        &PlanObsRequest {
            mode: PlanObsMode::CheckFibers,
            snapshot: Some("v2".to_owned()),
            targets: vec!["L.pub_ok".to_owned()],
            exposes: vec!["L.ex".to_owned()],
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(fiber_v2.verdict, Verdict::Refuted, "v2={fiber_v2:?}");
}

#[test]
fn issue7040_4_three_valued_index_if_enum_and_typed_empty_sum() {
    let schema = r#"
schema S version 1 {
  data Pay "pay" {
    Off "off";
    On(Bool) "on";
  }
  data Big "big" {
    Pair(Fp(5), Fp(5)) "pair";
  }
  entity Other "o" {}
  entity E "e" {
    xs: List<Z> "xs";
    opt: Option<Z> "opt";
    m: Map<Ref<Other>, Z> "m";
    m2: Map<Bool, Z> "m2";
    p: Pay "p";
    t: (Bool, Bool) "t";
    flag: Bool "flag";
  }
}
"#;
    let law = r#"
law L using S {
  invariant required oob_list(e: E) {
    e.xs[0] == 1
  }
  invariant required guarded_unknown_if(e: E) {
    if e.flag then e.xs[0] == 1 else true
  }
  invariant required map_miss(e: E) {
    forall o: Ref<Other>. e.m[o] == 1
  }
  invariant required map_absent(e: E) {
    e.m2[false] == 1
  }
  invariant required payload_data_quant(e: E) {
    exists x: Pay. x == Pay.On(true)
  }
  invariant required tuple_quant(e: E) {
    exists t: (Bool, Bool). t.0 and t.1
  }
  invariant required big_data_quant(e: E) {
    exists b: Big. b == Big.Pair(0 mod 5, 0 mod 5)
  }
  invariant required if_limit(e: E) {
    if e.flag then (exists b: Big. b == Big.Pair(0 mod 5, 0 mod 5)) else true
  }
  invariant required option_quant(e: E) {
    exists o: Option<Bool>. o == some(true)
  }
  invariant required empty_sum_fp(e: E) {
    some(sum(([] : List<Fp(7)>))) == some(0 mod 7)
  }
  invariant required empty_sum_q(e: E) {
    match sum(([] : List<Q>)) {
      0/1 => true;
      _ => false;
    }
  }
}
"#;
    let map = r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e1: E {
      xs = [];
      opt = none;
      m = map {};
      m2 = map {true => 1};
      p = Pay.On(true);
      t = (true, true);
      flag = missing;
    }
  }
  snapshot v2 extends v1 by o0 {
    subject o1: Other {}
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctrl = Control::unlimited();
    let ctx = mk_ctx(&ir, &ctrl);

    // 1. Out-of-bounds List index -> exit 2 (Undetermined)
    let (env_oob, _) = compile_and_run_verify(
        &ctx,
        &VerifyRequest {
            snapshot: Some("v1".to_owned()),
            targets: vec!["L.oob_list".to_owned()],
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(env_oob.verdict, Verdict::Undetermined);
    assert_eq!(env_oob.exit_code, 2);

    // 2. `if <missing> then xs[0] == 1 else true` -> 3-valued Unknown (not EvalError / exit 65)
    let eval_if = archsig_eval::evaluate_invariants(
        &ir,
        &archsig_eval::VerifyEvalOptions {
            snapshot: Some("v1".to_owned()),
            targets: vec!["L.guarded_unknown_if".to_owned()],
            ..Default::default()
        },
        Some(&ctrl),
    )
    .unwrap();
    assert_eq!(eval_if.len(), 1);
    match &eval_if[0].status {
        archsig_eval::InvariantStatus::Undetermined {
            code,
            missing_slots,
            ..
        } => {
            assert_eq!(*code, UndeterminedCode::UnobservedDependency);
            assert!(
                missing_slots.iter().any(|s| s.field == "flag"),
                "expected missing flag slot, got {missing_slots:?}"
            );
        }
        other => panic!("expected Undetermined from eval_if, got {other:?}"),
    }
    let (env_if, _) = compile_and_run_verify(
        &ctx,
        &VerifyRequest {
            snapshot: Some("v1".to_owned()),
            targets: vec!["L.guarded_unknown_if".to_owned()],
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(env_if.verdict, Verdict::Undetermined);
    assert_eq!(env_if.exit_code, 2);

    // 3. Missing Map slot type resolves to Z instead of "Unknown", and absent Map key -> ApplicabilityConditionNotMet
    let eval_map = archsig_eval::evaluate_invariants(
        &ir,
        &archsig_eval::VerifyEvalOptions {
            snapshot: Some("v2".to_owned()),
            targets: vec!["L.map_miss".to_owned()],
            ..Default::default()
        },
        Some(&ctrl),
    )
    .unwrap();
    assert_eq!(eval_map.len(), 1);
    match &eval_map[0].status {
        archsig_eval::InvariantStatus::Undetermined {
            code,
            missing_slots,
            ..
        } => {
            assert_eq!(*code, UndeterminedCode::UnobservedDependency);
            let k = missing_slots
                .iter()
                .find(|s| s.display_field().starts_with("m["))
                .expect("expected missing m[...] key slot");
            assert_eq!(archsig_eval::slot_key_to_ir_type(&ir, k), "Z");
        }
        other => panic!("expected Undetermined from L.map_miss, got {other:?}"),
    }

    let (env_map_absent, _) = compile_and_run_verify(
        &ctx,
        &VerifyRequest {
            snapshot: Some("v1".to_owned()),
            targets: vec!["L.map_absent".to_owned()],
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(env_map_absent.verdict, Verdict::Undetermined);
    assert_eq!(env_map_absent.exit_code, 2);
    assert_eq!(
        env_map_absent.findings[0].code,
        UndeterminedCode::ApplicabilityConditionNotMet.as_str()
    );

    // 4. Payload finite data, finite Tuple, empty sum Fp(7) & Q -> Established
    let (env_ok, _) = compile_and_run_verify(
        &ctx,
        &VerifyRequest {
            snapshot: Some("v1".to_owned()),
            targets: vec![
                "L.payload_data_quant".to_owned(),
                "L.tuple_quant".to_owned(),
                "L.option_quant".to_owned(),
                "L.empty_sum_fp".to_owned(),
                "L.empty_sum_q".to_owned(),
            ],
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(env_ok.verdict, Verdict::Established, "env_ok={env_ok:?}");

    // 5. Payload finite data exceeding max_enum_points -> ResourceLimitExceeded (exit 2)
    let mut ir_small_limit = ir.clone();
    ir_small_limit.limits.max_enum_points = 10;
    let ctrl2 = Control::unlimited();
    let (env_lim, _) = compile_and_run_verify(
        &mk_ctx(&ir_small_limit, &ctrl2),
        &VerifyRequest {
            snapshot: Some("v1".to_owned()),
            targets: vec!["L.big_data_quant".to_owned()],
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(env_lim.verdict, Verdict::Undetermined);
    assert_eq!(env_lim.exit_code, 2);
    assert_eq!(
        env_lim.findings[0].code,
        UndeterminedCode::ResourceLimitExceeded.as_str()
    );

    // eval_if with Unknown cond must preserve ResourceLimitExceeded from branch (not swallow as UnobservedDependency)
    let eval_if_lim = archsig_eval::evaluate_invariants(
        &ir_small_limit,
        &archsig_eval::VerifyEvalOptions {
            snapshot: Some("v1".to_owned()),
            targets: vec!["L.if_limit".to_owned()],
            ..Default::default()
        },
        Some(&ctrl2),
    );
    match eval_if_lim {
        Err(archsig_eval::EvalError::Undetermined { code, .. }) => {
            assert_eq!(code, UndeterminedCode::ResourceLimitExceeded);
        }
        other => panic!("expected Err(ResourceLimitExceeded) from eval_if branch, got {other:?}"),
    }
    let (env_if_lim, _) = compile_and_run_verify(
        &mk_ctx(&ir_small_limit, &ctrl2),
        &VerifyRequest {
            snapshot: Some("v1".to_owned()),
            targets: vec!["L.if_limit".to_owned()],
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(env_if_lim.verdict, Verdict::Undetermined);
    assert_eq!(env_if_lim.exit_code, 2);
    assert_eq!(
        env_if_lim.findings[0].code,
        UndeterminedCode::ResourceLimitExceeded.as_str()
    );

    // 6. Fp(p) limit check distinguishes max_fp_points vs max_enum_points
    let mut ir_fp_enum = ir.clone();
    ir_fp_enum.limits.max_fp_points = 100;
    ir_fp_enum.limits.max_enum_points = 3;
    let err = archsig_eval::enumerate_domain_values(
        &ir_fp_enum,
        "v1",
        &archsig_lang::check::schema::ResolvedType::Fp(5u32.into()),
        None,
    )
    .unwrap_err();
    let msg = err.to_string();
    assert!(msg.contains("max_enum_points=3"), "got {msg}");
    assert!(!msg.contains("max_fp_points"), "got {msg}");
}

#[test]
fn issue7040_5_poly_lower_views_let_bool_and_discrete_change_goal() {
    let schema_poly = r#"
schema S version 1 {
  entity E "e" {
    x: Q "x";
    y: Q "y";
  }
}
"#;
    let law_poly = r#"
law L using S {
  view outer(e: E): Q = e.x;
  view inner(e: E): Q = outer(e) + 1;
  view same_param(x: Q): Q = x * 2;
  view pred_ok(e: E): Bool = e.x + e.y == 10;

  invariant required poly_let_bool_view(e: E) {
    let t = inner(e) in
    true and pred_ok(e) and t == outer(e) + 1 and same_param(3) == 6
  }

  invariant required fixed_subj_view(e: E) {
    outer(e) + 0 == e.x
  }

  change fix_e(e: E, dx: Q) {
    allow e.x = e.x + dx;
    goal e.x' + e.y == 10 and same_param(e.x') == 4;
  }
}
"#;
    let map_poly = r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e1: E { x = 2; y = 8; }
  }
}
"#;
    let ir_poly = compile_inline(schema_poly, law_poly, map_poly);
    let ctrl = Control::unlimited();
    let ctx_poly = mk_ctx(&ir_poly, &ctrl);

    // 1. Verify let / Bool(true) / Bool view in polynomial invariant
    let (env_ver, _) = compile_and_run_verify(
        &ctx_poly,
        &VerifyRequest {
            snapshot: Some("v1".to_owned()),
            targets: vec!["L.poly_let_bool_view".to_owned()],
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(env_ver.verdict, Verdict::Established);

    // 2. Algebraic solve with Bool/let/view in constraints and ViewCall on post-state (`same_param(e.x') == 4`)
    let (env_sol_e, _) = compile_and_run_solve(
        &ctx_poly,
        &SolveRequest {
            change: "L.fix_e".to_owned(),
            snapshot: Some("v1".to_owned()),
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(
        env_sol_e.verdict,
        Verdict::Established,
        "env_sol_e={env_sol_e:?}"
    );

    let schema_disc = r#"
schema SD version 1 {
  entity D "d" {
    a: Bool "a";
    b: Bool "b";
  }
}
"#;
    let law_disc = r#"
law LD using SD {
  invariant required d_ok(d: D) {
    d.a or d.b
  }

  change fix_d(d: D, m: Bool) {
    allow d.a = m;
    allow d.b = not m;
    goal m and d.a';
  }
}
"#;
    let map_disc = r#"
archmap MD using SD {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject d1: D { a = false; b = false; }
  }
}
"#;
    let ir_disc = compile_inline(schema_disc, law_disc, map_disc);
    let ctx_disc = mk_ctx(&ir_disc, &ctrl);

    // 3. Discrete scalar-param `change` with coupled `allow` and scalar `m` in `goal`
    let (env_sol_d, _) = compile_and_run_solve(
        &ctx_disc,
        &SolveRequest {
            change: "LD.fix_d".to_owned(),
            snapshot: Some("v1".to_owned()),
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(
        env_sol_d.verdict,
        Verdict::Established,
        "env_sol_d={env_sol_d:?}"
    );
    assert_eq!(env_sol_d.candidates.len(), 1);
    let _ = compile_and_run_plan_obs(
        &ctx_disc,
        &PlanObsRequest {
            mode: PlanObsMode::Needed,
            snapshot: Some("v1".to_owned()),
            ..Default::default()
        },
    )
    .unwrap();
}

#[test]
fn issue7060_visibility_affine_unobserved_slot_fails_closed_not_zero() {
    let schema = r#"
schema SV version 1 {
  entity E "e" {
    x: Q "x";
    y: Q "y";
  }
}
"#;
    let law = r#"
law LV using SV {
  expose ex(e: E) {
    reads e.x;
  }
  invariant required sum_ok(e: E) {
    e.x + e.y == 10/1
  }
  change adj(e: E, k: Q) {
    allow e.x = k;
    allow e.y = 10/1 - k;
  }
}
"#;
    let map = r#"
archmap MV using SV {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e1: E {
      x = 3/1;
    }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctrl = Control::new(|_| None);
    let ctx = mk_ctx(&ir, &ctrl);
    let (env, _) = compile_and_run_compose(
        &ctx,
        &ComposeRequest {
            mode: ComposeMode::Visibility,
            snapshots: vec!["v1".to_owned()],
            exposes: vec!["LV.ex".to_owned()],
            change: Some("LV.adj".to_owned()),
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(env.verdict, Verdict::Undetermined);
    assert_eq!(env.exit_code, 2);
    assert!(
        env.findings
            .iter()
            .any(|f| f.code == UndeterminedCode::UnobservedDependency.as_str()),
        "expected UnobservedDependency finding, got {:?}",
        env.findings
    );
    assert!(
        env.missing_slots
            .iter()
            .any(|m| m.subject == "e1" && m.field == "y"),
        "expected missing_slots to include e1.y, got {:?}",
        env.missing_slots
    );
}

#[test]
fn issue7060_visibility_non_poly_expose_not_misclassified_as_nonlinear() {
    let schema = r#"
schema SNP version 1 {
  entity E "e" {
    x: Q "x";
    y: Q "y";
  }
}
"#;
    let law = r#"
law LNP using SNP {
  expose ex(e: E) {
    reads (if e.x == 1/1 then e.x else e.y);
  }
  invariant required sum_ok(e: E) {
    e.x + e.y == 10/1
  }
  change adj(e: E, k: Q) {
    allow e.x = k;
    allow e.y = 10/1 - k;
  }
}
"#;
    let map = r#"
archmap MNP using SNP {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e1: E {
      x = 3/1;
      y = 7/1;
    }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctrl = Control::new(|_| None);
    let ctx = mk_ctx(&ir, &ctrl);
    let (env, _) = compile_and_run_compose(
        &ctx,
        &ComposeRequest {
            mode: ComposeMode::Visibility,
            snapshots: vec!["v1".to_owned()],
            exposes: vec!["LNP.ex".to_owned()],
            change: Some("LNP.adj".to_owned()),
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(env.verdict, Verdict::Undetermined);
    assert_eq!(env.exit_code, 2);
    assert!(
        env.findings
            .iter()
            .any(|f| f.code == UndeterminedCode::ApplicabilityConditionNotMet.as_str()),
        "expected ApplicabilityConditionNotMet, got {:?}",
        env.findings
    );
    assert!(
        env.findings
            .iter()
            .all(|f| f.code != UndeterminedCode::NonlinearPointExistenceOutOfScope.as_str()),
        "non-polynomial `if` must not be misclassified as nonlinear_point_existence_out_of_scope: {:?}",
        env.findings
    );
}

#[test]
fn issue7060_visibility_finite_resource_limit_preserves_limit_info_and_adjust_limit() {
    let schema = r#"
schema SVLim version 1 {
  entity E "e" {
    flag: Bool "flag";
  }
}
"#;
    let law = r#"
law LVLim using SVLim {
  expose ex(e: E) {
    reads e.flag;
  }
  invariant required flag_ok(e: E) {
    e.flag == true
  }
  change set_flag(e: E, f: Bool) {
    allow e.flag = f;
  }
}
"#;
    let map = r#"
archmap MVLim using SVLim {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e1: E {
      flag = true;
    }
  }
}
"#;
    let mut ir = compile_inline(schema, law, map);
    ir.limits.max_enum_points = 1;
    let ctrl = Control::new(|_| None);
    let ctx = mk_ctx(&ir, &ctrl);
    let (env, _) = compile_and_run_compose(
        &ctx,
        &ComposeRequest {
            mode: ComposeMode::Visibility,
            snapshots: vec!["v1".to_owned()],
            exposes: vec!["LVLim.ex".to_owned()],
            change: Some("LVLim.set_flag".to_owned()),
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(env.verdict, Verdict::Undetermined);
    assert_eq!(env.exit_code, 2);
    let finding = env
        .findings
        .iter()
        .find(|f| f.code == UndeterminedCode::ResourceLimitExceeded.as_str())
        .expect("expected ResourceLimitExceeded finding");
    let detail_json = finding.detail.to_canonical_json_line();
    assert!(
        detail_json.contains("\"limit_name\":\"max_enum_points\"")
            && detail_json.contains("\"limit\":1")
            && detail_json.contains("\"observed\":2"),
        "expected structured limit fields in Finding.detail, got {detail_json}"
    );
    assert!(
        env.next_actions.iter().any(|a| matches!(
            a,
            NextAction::AdjustLimit {
                limit_name,
                current: 1,
                observed: 2,
                ..
            } if limit_name == "max_enum_points"
        )),
        "expected NextAction::AdjustLimit, got {:?}",
        env.next_actions
    );
}

#[test]
fn issue7060_verify_partial_binding_limit_preserves_limit_info_in_finding() {
    let schema = r#"
schema SPLim version 1 {
  entity E "e" {
    x: Z "x";
    y: Z "y";
  }
}
"#;
    let law = r#"
law LPLim using SPLim {
  invariant required pair_ok(a: E, b: E) {
    a.x + b.y == 10
  }
}
"#;
    let map = r#"
archmap MPLim using SPLim {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e1: E {
      x = 5;
    }
    subject e2: E {
      x = 5;
      y = 5;
    }
  }
}
"#;
    let mut ir = compile_inline(schema, law, map);
    ir.limits.max_enum_points = 1;
    let ctrl = Control::new(|_| None);
    let ctx = mk_ctx(&ir, &ctrl);
    let (env, _) = compile_and_run_verify(
        &ctx,
        &VerifyRequest {
            snapshot: Some("v1".to_owned()),
            targets: vec!["LPLim.pair_ok".to_owned()],
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(env.verdict, Verdict::Undetermined);
    assert_eq!(env.exit_code, 2);
    let finding = env
        .findings
        .iter()
        .find(|f| f.code == UndeterminedCode::ResourceLimitExceeded.as_str())
        .expect("expected ResourceLimitExceeded finding in partial verify");
    let detail_json = finding.detail.to_canonical_json_line();
    assert!(
        detail_json.contains("\"limit_name\":\"max_enum_points\"")
            && detail_json.contains("\"limit\":1")
            && detail_json.contains("\"observed\":2"),
        "expected structured limit fields in Finding.detail, got {detail_json}"
    );
    assert!(
        env.next_actions.iter().any(|a| matches!(
            a,
            NextAction::AdjustLimit {
                limit_name,
                current: 1,
                observed: 2,
                ..
            } if limit_name == "max_enum_points"
        )),
        "expected NextAction::AdjustLimit, got {:?}",
        env.next_actions
    );
}

#[test]
fn issue7060_internal_replace_non_poly_invariant_not_misclassified_as_nonlinear() {
    let schema = r#"
schema SIR version 1 {
  entity E "e" {
    x: Q "x";
    y: Q "y";
  }
}
"#;
    let law_before = r#"
law LIRBefore using SIR {
  expose boundary(e: E) {
    reads e.x;
  }
  invariant required branch_ok(e: E) {
    if e.x == 1/1 then e.y == 2/1 else e.y == 3/1
  }
}
"#;
    let law_after = r#"
law LIRAfter using SIR {
  expose boundary(e: E) {
    reads e.x;
  }
  invariant required simple_ok(e: E) {
    e.x + e.y == 3/1
  }
}
"#;
    let map = r#"
archmap MIR using SIR {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e1: E {
      x = 1/1;
      y = 2/1;
    }
  }
}
"#;
    let ir = compile_inline(schema, &format!("{law_before}\n{law_after}"), map);
    let ctrl = Control::new(|_| None);
    let ctx = mk_ctx(&ir, &ctrl);
    let (env, _) = compile_and_run_compose(
        &ctx,
        &ComposeRequest {
            mode: ComposeMode::InternalReplace,
            before_law: Some("LIRBefore".to_owned()),
            after_law: Some("LIRAfter".to_owned()),
            exposes: vec!["LIRBefore.boundary".to_owned()],
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(env.verdict, Verdict::Undetermined);
    assert_eq!(env.exit_code, 2);
    assert!(
        env.summary
            .contains("internal-replace requires polynomial equality constraints"),
        "expected non-polynomial ApplicabilityConditionNotMet reason, got summary={:?}",
        env.summary
    );
    assert!(
        !env.summary.contains("nonlinear_out_of_scope"),
        "must not misclassify non-polynomial `if` as nonlinear_out_of_scope: {:?}",
        env.summary
    );
}

#[test]
fn issue7060_solve_when_guard_resource_limit_preserves_limit_info_and_adjust_limit() {
    let schema = r#"
schema SWLim version 1 {
  entity E "e" {
    x: Z "x";
    y: Z "y";
  }
}
"#;
    let law = r#"
law LWLim using SWLim {
  invariant required ok(e: E) when (e.x ^ 100 == 0) {
    e.y == 1
  }
  change chg(e: E, dy: Z) {
    allow e.y = e.y + dy;
  }
}
"#;
    let map = r#"
archmap MWLim using SWLim {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e1: E {
      x = 2;
      y = 0;
    }
  }
}
"#;
    let mut ir = compile_inline(schema, law, map);
    ir.limits.max_bigint_bits = 16;
    let ctrl = Control::new(|_| None);
    let ctx = mk_ctx(&ir, &ctrl);
    let (env, _) = compile_and_run_solve(
        &ctx,
        &SolveRequest {
            change: "LWLim.chg".to_owned(),
            targets: vec!["LWLim.ok".to_owned()],
            snapshot: Some("v1".to_owned()),
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(env.verdict, Verdict::Undetermined);
    assert_eq!(env.exit_code, 2);
    let finding = env
        .findings
        .iter()
        .find(|f| f.code == UndeterminedCode::ResourceLimitExceeded.as_str())
        .expect("expected ResourceLimitExceeded finding when `when` guard hits max_bigint_bits");
    let detail_json = finding.detail.to_canonical_json_line();
    assert!(
        detail_json.contains("\"limit_name\":\"max_bigint_bits\"")
            && detail_json.contains("\"limit\":16"),
        "expected structured limit_name/limit in Finding.detail, got {detail_json}"
    );
    assert!(
        env.next_actions.iter().any(|a| matches!(
            a,
            NextAction::AdjustLimit {
                limit_name,
                current: 16,
                ..
            } if limit_name == "max_bigint_bits"
        )),
        "expected NextAction::AdjustLimit from `when` limit, got {:?}",
        env.next_actions
    );
}

#[test]
fn issue7060_coalgebra_specialize_guard_resource_limit_preserves_limit_info_and_adjust_limit() {
    let schema = r#"
schema SCSpecLim version 1 {
  entity E "e" {
    x: Z "x";
    y: Z "y";
    b: Bool "b";
  }
}
"#;
    let law = r#"
law LCSpecLim using SCSpecLim {
  invariant required ok_if(e: E) {
    if (e.x ^ 100 == 0) then e.b else e.b
  }
  invariant required ok_imp(e: E) {
    (e.x ^ 100 == 0) implies e.b
  }
  invariant required ok_or(e: E) {
    (e.x ^ 100 == 0) or e.b
  }
  change chg(e: E, flag: Bool) {
    allow e.b = flag;
  }
}
"#;
    let map = r#"
archmap MCSpecLim using SCSpecLim {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e1: E {
      x = 2;
      y = 0;
      b = false;
    }
  }
}
"#;
    let mut ir = compile_inline(schema, law, map);
    ir.limits.max_bigint_bits = 16;
    let ctrl = Control::new(|_| None);
    let ctx = mk_ctx(&ir, &ctrl);
    for target in ["LCSpecLim.ok_if", "LCSpecLim.ok_imp", "LCSpecLim.ok_or"] {
        let (env, _) = compile_and_run_solve(
            &ctx,
            &SolveRequest {
                change: "LCSpecLim.chg".to_owned(),
                targets: vec![target.to_owned()],
                snapshot: Some("v1".to_owned()),
                ..Default::default()
            },
        )
        .unwrap();
        assert_eq!(env.verdict, Verdict::Undetermined, "target={target}");
        assert_eq!(env.exit_code, 2, "target={target}");
        let finding = env
            .findings
            .iter()
            .find(|f| f.code == UndeterminedCode::ResourceLimitExceeded.as_str())
            .unwrap_or_else(|| {
                panic!(
                    "expected ResourceLimitExceeded for {target}, got {:?}",
                    env.findings
                )
            });
        let detail_json = finding.detail.to_canonical_json_line();
        assert!(
            detail_json.contains("\"limit_name\":\"max_bigint_bits\"")
                && detail_json.contains("\"limit\":16")
                && !detail_json.contains("\"missing_slots\""),
            "target={target}: expected structured limit_name/limit without missing_slots, got {detail_json}"
        );
        assert!(
            env.next_actions.iter().any(|a| matches!(
                a,
                NextAction::AdjustLimit {
                    limit_name,
                    current: 16,
                    ..
                } if limit_name == "max_bigint_bits"
            )),
            "target={target}: expected NextAction::AdjustLimit, got {:?}",
            env.next_actions
        );
    }
}

#[test]
fn issue7060_coalgebra_specialize_strong_kleene_and_unobserved_missing_slots() {
    let schema = r#"
schema SKleene version 1 {
  entity E "e" {
    x: Z "x";
    u1: Z "u1";
    u2: Z "u2";
    y: Z "y";
    b: Bool "b";
  }
}
"#;
    let law = r#"
law LKleene using SKleene {
  invariant required imp_unknown_true(e: E) {
    ((e.u1 == 0) implies (e.x == 2)) and (e.b or not e.b)
  }
  invariant required false_and_sym(e: E) {
    ((e.x == 99) and (e.b and (e.u1 == 0))) or (e.b or not e.b)
  }
  invariant required sym_true_implies(e: E) {
    (e.b or not e.b) implies (e.y == 0)
  }
  invariant required sym_false_implies_unobserved(e: E) {
    (e.b and not e.b) implies (e.u1 == 0)
  }
  invariant required sym_implies_false(e: E) {
    (not (e.y == 0)) implies false
  }
  invariant required not_and_implies_unobserved(e: E) {
    (e.u1 == 0) implies (not ((e.x == 99) and (e.y == 0)))
  }
  invariant required not_implies_false(e: E) {
    not ((e.y == 0) implies false)
  }
  invariant required or_both_unobserved(e: E) {
    ((e.u1 == 0) or (e.u2 == 0)) and (e.b or not e.b)
  }
  change chg(e: E, flag: Bool, dy: Z) {
    allow e.b = flag;
    allow e.y = e.y + dy;
    goal e.y' == 0;
  }
}
"#;
    let map = r#"
archmap MKleene using SKleene {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e1: E {
      x = 2;
      y = 0;
      b = false;
    }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctrl = Control::new(|_| None);
    let ctx = mk_ctx(&ir, &ctrl);

    for ok_target in [
        "LKleene.imp_unknown_true",
        "LKleene.false_and_sym",
        "LKleene.sym_true_implies",
        "LKleene.sym_false_implies_unobserved",
        "LKleene.sym_implies_false",
        "LKleene.not_and_implies_unobserved",
        "LKleene.not_implies_false",
    ] {
        let (env, _) = compile_and_run_solve(
            &ctx,
            &SolveRequest {
                change: "LKleene.chg".to_owned(),
                targets: vec![ok_target.to_owned()],
                snapshot: Some("v1".to_owned()),
                ..Default::default()
            },
        )
        .unwrap();
        env.validate(true).expect("env valid");
        assert_eq!(
            env.verdict,
            Verdict::Established,
            "target={ok_target}: env={env:?}"
        );
    }

    let (env_or, _) = compile_and_run_solve(
        &ctx,
        &SolveRequest {
            change: "LKleene.chg".to_owned(),
            targets: vec!["LKleene.or_both_unobserved".to_owned()],
            snapshot: Some("v1".to_owned()),
            ..Default::default()
        },
    )
    .unwrap();
    env_or
        .validate(true)
        .expect("unobserved Or envelope must validate cleanly");
    assert_eq!(env_or.verdict, Verdict::Undetermined);
    assert_eq!(env_or.exit_code, 2);
    assert!(
        env_or
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::UnobservedDependency.as_str()),
        "expected UnobservedDependency finding, got {:?}",
        env_or.findings
    );
    let fields: Vec<&str> = env_or
        .missing_slots
        .iter()
        .map(|s| s.field.as_str())
        .collect();
    assert!(
        fields.contains(&"u1") && fields.contains(&"u2"),
        "expected both u1 and u2 in missing_slots, got {:?}",
        env_or.missing_slots
    );
    let or_detail_json = env_or.findings[0].detail.to_canonical_json_line();
    assert!(
        or_detail_json.contains("\"missing_slots\""),
        "expected UnobservedDependency Finding.detail to contain missing_slots, got {or_detail_json}"
    );
}

#[test]
fn issue7060_map_key_missing_slot_verify_to_plan_obs_roundtrip() {
    let schema = r#"
schema SMapObs version 1 {
  entity E "e" {
    weights: Map<Ref<E>, Z> "weights";
    flag: Bool "flag";
  }
}
"#;
    let law = r#"
law LMapObs using SMapObs {
  expose ex(e: E) {
    reads e.weights;
    observe_cost e.weights = 7;
  }
  invariant required check_w(e: E) {
    forall o: Ref<E>. e.weights[o] == 0
  }
  invariant required ok_flag(e: E) {
    e.flag
  }
}
"#;
    let map = r#"
archmap MMapObs using SMapObs {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e1: E {
      weights = map { @v1/e1 => 0 };
      flag = true;
    }
  }
  snapshot v2 extends v1 by o0 {
    subject e2: E {
      weights = map { @v2/e1 => 0, @v2/e2 => 0 };
      flag = true;
    }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctrl = Control::unlimited();
    let tmp = common::TempDir::new("issue7060_map_key_roundtrip");
    let ctx = common::test_ctx_with_state(&ir, Some(&tmp.path), &ctrl);

    let (env_verify, _) = compile_and_run_verify(
        &ctx,
        &VerifyRequest {
            snapshot: Some("v2".to_owned()),
            targets: vec!["LMapObs.check_w".to_owned()],
            ..Default::default()
        },
    )
    .unwrap();
    env_verify
        .validate(true)
        .expect("verify envelope with missing map key must validate");
    assert_eq!(env_verify.verdict, Verdict::Undetermined);
    assert!(
        env_verify
            .missing_slots
            .iter()
            .any(|ms| ms.snapshot == "v2"
                && ms.subject == "e1"
                && ms.field == "weights[e2]"
                && ms.field_type == "Z"),
        "expected verify missing_slots to preserve weights[e2] and field_type Z, got {:?}",
        env_verify.missing_slots
    );

    let handle = env_verify
        .handle
        .as_deref()
        .expect("verify undetermined envelope must emit handle")
        .to_owned();
    let (env_obs, _) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::FromHandle,
            from_handle: Some(handle),
            targets: vec!["LMapObs.check_w".to_owned()],
            ..Default::default()
        },
    )
    .unwrap();
    env_obs
        .validate(true)
        .expect("plan-obs envelope from map-key handle must validate");
    assert!(
        env_obs
            .missing_slots
            .iter()
            .any(|ms| ms.snapshot == "v2"
                && ms.subject == "e1"
                && ms.field == "weights[e2]"
                && ms.field_type == "Z"),
        "expected plan-obs missing_slots to retain weights[e2] with field_type Z after --target filter, got {:?}",
        env_obs.missing_slots
    );
    assert!(
        env_obs
            .candidates
            .iter()
            .any(|c| c.label == "v2.e1.weights[e2]" && c.cost.as_deref() == Some("7")),
        "expected custom observe_cost 7 for v2.e1.weights[e2], got {:?}",
        env_obs.candidates
    );

    let (env_direct, _) = compile_and_run_plan_obs(
        &ctx,
        &PlanObsRequest {
            mode: PlanObsMode::Needed,
            from_handle: None,
            snapshot: Some("v2".to_owned()),
            targets: vec!["LMapObs.check_w".to_owned()],
            ..Default::default()
        },
    )
    .unwrap();
    env_direct
        .validate(true)
        .expect("direct plan-obs envelope with missing_map_keys must validate");
    assert!(
        env_direct
            .missing_slots
            .iter()
            .any(|ms| ms.snapshot == "v2"
                && ms.subject == "e1"
                && ms.field == "weights[e2]"
                && ms.field_type == "Z"),
        "expected direct plan-obs missing_slots to include weights[e2] with field_type Z, got {:?}",
        env_direct.missing_slots
    );
    assert!(
        env_direct
            .candidates
            .iter()
            .any(|c| c.label == "v2.e1.weights[e2]" && c.cost.as_deref() == Some("7")),
        "expected custom observe_cost 7 for direct plan-obs v2.e1.weights[e2], got {:?}",
        env_direct.candidates
    );
}

#[test]
fn issue7060_open_repair_complex_enum_limit_and_partial_lower_preserve_codes() {
    let schema = r#"
schema SComplexLim version 1 {
  entity E "e" {
    x: Q "x";
  }
}
"#;
    let law = r#"
law LComplexLim using SComplexLim {
  expose ex(e: E) {
    reads e.x;
  }
  invariant required pair_inv(a: E, b: E) {
    a.x == b.x
  }
  change chg(e: E, dx: Q) {
    allow e.x = e.x + dx;
  }
}
"#;
    let map = r#"
archmap MComplexLim using SComplexLim {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e1: E { x = 1; }
    subject e2: E { x = 1; }
    subject e3: E { x = 1; }
    subject e4: E { x = 1; }
  }
}
"#;
    let mut ir = compile_inline(schema, law, map);
    ir.limits.max_enum_points = 4;
    let ctrl = Control::unlimited();
    let ctx = mk_ctx(&ir, &ctrl);

    let (env, _) = compile_and_run_verify(
        &ctx,
        &VerifyRequest {
            snapshot: Some("v1".to_owned()),
            closed_scope: true,
            exposes: vec!["LComplexLim.ex".to_owned()],
            change: Some("LComplexLim.chg".to_owned()),
            ..Default::default()
        },
    )
    .unwrap();
    env.validate(true)
        .expect("closed-scope enum limit envelope must validate");
    assert_eq!(env.verdict, Verdict::Undetermined);
    assert_eq!(env.exit_code, 2);
    assert!(
        env.findings
            .iter()
            .any(|f| f.code == UndeterminedCode::ResourceLimitExceeded.as_str()),
        "expected ResourceLimitExceeded finding on open_repair_complex max_enum_points, got {:?}",
        env.findings
    );
    assert!(
        env.next_actions.iter().any(|a| matches!(
            a,
            NextAction::AdjustLimit { limit_name, current: 4, observed: 16, .. }
                if limit_name == "max_enum_points"
        )),
        "expected NextAction::AdjustLimit for max_enum_points, got {:?}",
        env.next_actions
    );
}

#[test]
fn issue7060_round11_ambient_partial_finite_repair_and_empty_origins_preserve_limits() {
    // 1. open_repair_complex ambient_mode hitting max_enum_points must NOT unsoundly return Established
    {
        let schema = r#"
schema SAmbLim version 1 {
  entity E "e" {
    x: Q "x";
    a: Q "a";
  }
}
"#;
        let law = r#"
law LAmbLim using SAmbLim {
  expose ex(e: E) {
    reads e.x;
  }
  invariant required local_ok(e: E) {
    e.x == 1
  }
  invariant required amb_pair(p: E, q: E) {
    p.a == q.a
  }
  change chg(e: E, dx: Q) {
    allow e.x = e.x + dx;
  }
}
"#;
        let map = r#"
archmap MAmbLim using SAmbLim {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e1: E { x = 1; a = 1; }
    subject e2: E { x = 1; a = 1; }
    subject e3: E { x = 1; a = 1; }
    subject e4: E { x = 1; a = 1; }
  }
}
"#;
        let mut ir = compile_inline(schema, law, map);
        ir.limits.max_enum_points = 4;
        let ctrl = Control::unlimited();
        let ctx = mk_ctx(&ir, &ctrl);
        let (env, _) = compile_and_run_verify(
            &ctx,
            &VerifyRequest {
                snapshot: Some("v1".to_owned()),
                targets: vec!["LAmbLim.local_ok".to_owned()],
                closed_scope: true,
                exposes: vec!["LAmbLim.ex".to_owned()],
                change: Some("LAmbLim.chg".to_owned()),
                ..Default::default()
            },
        )
        .unwrap();
        env.validate(true)
            .expect("ambient limit envelope must validate");
        assert_eq!(env.verdict, Verdict::Undetermined);
        assert!(
            env.findings
                .iter()
                .any(|f| f.code == UndeterminedCode::ResourceLimitExceeded.as_str()),
            "expected ResourceLimitExceeded from ambient_mode, got {:?}",
            env.findings
        );
        assert!(
            env.next_actions.iter().any(|a| matches!(
                a,
                NextAction::AdjustLimit { limit_name, .. } if limit_name == "max_enum_points"
            )),
            "expected AdjustLimit for ambient_mode max_enum_points, got {:?}",
            env.next_actions
        );
    }

    // 2. partial_lower eval_expr hitting max_bigint_bits must emit ResourceLimitExceeded (not UnsupportedCompletionClass)
    {
        let schema = r#"
schema SPowLim version 1 {
  entity E "e" {
    x: Z "x";
    b: Bool "b";
  }
}
"#;
        let law = r#"
law LPowLim using SPowLim {
  invariant required big_pow(e: E) {
    (e.x ^ 100 == 0) implies e.b
  }
}
"#;
        let map = r#"
archmap MPowLim using SPowLim {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e1: E {
      x = 2;
      b = missing;
    }
  }
}
"#;
        let mut ir = compile_inline(schema, law, map);
        ir.limits.max_bigint_bits = 16;
        let ctrl = Control::unlimited();
        let ctx = mk_ctx(&ir, &ctrl);
        let (env, _) = compile_and_run_verify(
            &ctx,
            &VerifyRequest {
                snapshot: Some("v1".to_owned()),
                targets: vec!["LPowLim.big_pow".to_owned()],
                ..Default::default()
            },
        )
        .unwrap();
        env.validate(true)
            .expect("partial_lower resource limit envelope must validate");
        assert_eq!(env.verdict, Verdict::Undetermined);
        assert_eq!(env.exit_code, 2);
        assert!(
            env.findings
                .iter()
                .any(|f| f.code == UndeterminedCode::ResourceLimitExceeded.as_str()),
            "expected ResourceLimitExceeded in partial_lower, got {:?}",
            env.findings
        );
        assert!(
            env.next_actions.iter().any(|a| matches!(
                a,
                NextAction::AdjustLimit { limit_name, current: 16, .. }
                    if limit_name == "max_bigint_bits"
            )),
            "expected AdjustLimit for max_bigint_bits in partial_lower, got {:?}",
            env.next_actions
        );
    }

    // 3. Finite repair InvariantStatus::Undetermined preserves limit_info & AdjustLimit in solve
    {
        let schema = r#"
schema SFinLim version 1 {
  entity Item "i" {
    x: Z "x";
    b: Bool "b";
  }
}
"#;
        let law = r#"
law LFinLim using SFinLim {
  invariant required quant_lim(i: Item) {
    i.b and ((i.x ^ 100) == 0)
  }
  change chg(i: Item, flag: Bool) {
    allow i.b = flag;
  }
}
"#;
        let map = r#"
archmap MFinLim using SFinLim {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject i1: Item { x = 2; b = false; }
  }
}
"#;
        let mut ir = compile_inline(schema, law, map);
        ir.limits.max_bigint_bits = 16;
        let ctrl = Control::unlimited();
        let ctx = mk_ctx(&ir, &ctrl);
        let mut bindings = std::collections::BTreeMap::new();
        bindings.insert("i".to_owned(), ("v1".to_owned(), "i1".to_owned()));
        let (env, _) = compile_and_run_solve(
            &ctx,
            &SolveRequest {
                change: "LFinLim.chg".to_owned(),
                targets: vec!["LFinLim.quant_lim".to_owned()],
                snapshot: Some("v1".to_owned()),
                bindings,
                ..Default::default()
            },
        )
        .unwrap();
        env.validate(true)
            .expect("finite repair limit envelope must validate");
        assert_eq!(env.verdict, Verdict::Undetermined);
        assert_eq!(env.exit_code, 2);
        assert!(
            env.findings
                .iter()
                .any(|f| f.code == UndeterminedCode::ResourceLimitExceeded.as_str()),
            "expected ResourceLimitExceeded in finite repair solve, got {:?}",
            env.findings
        );
        assert!(
            env.next_actions.iter().any(|a| matches!(
                a,
                NextAction::AdjustLimit { limit_name, current: 16, .. }
                    if limit_name == "max_bigint_bits"
            )),
            "expected AdjustLimit for max_bigint_bits in finite repair solve, got {:?}",
            env.next_actions
        );
    }

    // 4. compose --visibility with empty origins must not fail with exit 65
    {
        let schema = r#"
schema SEmptyOrig version 1 {
  entity E "e" {
    x: Z "x";
  }
}
"#;
        let law = r#"
law LEmptyOrig using SEmptyOrig {
  expose ex(e: E) {
    reads e.x;
  }
  invariant required pos(e: E) {
    e.x >= 0
  }
  change chg(e: E, dx: Z) {
    allow e.x = e.x + dx;
  }
}
"#;
        let map = r#"
archmap MEmptyOrig using SEmptyOrig {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e1: E {
      x = 1;
    }
  }
}
"#;
        let mut ir = compile_inline(schema, law, map);
        ir.object_model.origins.clear();
        let ctrl = Control::unlimited();
        let ctx = mk_ctx(&ir, &ctrl);
        let (env, _) = compile_and_run_compose(
            &ctx,
            &ComposeRequest {
                mode: ComposeMode::Visibility,
                exposes: vec!["LEmptyOrig.ex".to_owned()],
                change: Some("LEmptyOrig.chg".to_owned()),
                snapshots: vec!["v1".to_owned()],
                ..Default::default()
            },
        )
        .expect("empty origins in compose visibility must not error with exit 65");
        env.validate(true)
            .expect("empty origins visibility envelope must validate");
    }
}
