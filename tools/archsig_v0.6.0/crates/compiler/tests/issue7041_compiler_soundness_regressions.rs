//! Issue #7041（P0-B: 問題コンパイラの判定健全性と独立再評価の是正）回帰テスト。

mod common;

use archsig_common::control::{Control, Signal};
use archsig_compiler::{
    CompileCtx, ComposeMode, ComposeRequest, DiffMode, DiffRequest, PlanObsMode, PlanObsRequest,
    SolveRequest, TriageRequest, VerifyRequest, compile_and_run_compose, compile_and_run_diff,
    compile_and_run_plan_obs, compile_and_run_solve, compile_and_run_triage,
    compile_and_run_verify,
};
use archsig_ir::{SourceFreshness, UndeterminedCode, Verdict};
use common::compile_inline;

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
fn issue7041_1_coalgebra_truncation_returns_resource_limit_not_refuted() {
    let schema = r#"
schema S version 1 {
  data C "c" { A "a"; B "b"; C2 "c2"; D "d"; }
  entity E "e" {
    x: Q "x";
    c: C "c";
  }
}
"#;
    let law = r#"
law L using S {
  invariant required ok(e: E) {
    e.x == 10 and e.c == C.D
  }
  change fix_e(e: E, choice: C, dx: Q) {
    allow e.c = choice;
    allow e.x = e.x + dx;
    goal choice == C.D and e.x' == 10;
  }
}
"#;
    let map = r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e1: E { x = 0; c = C.A; }
  }
}
"#;
    let mut ir = compile_inline(schema, law, map);
    ir.limits.max_enum_points = 2;

    let ctrl = Control::unlimited();
    let (env_trunc, _) = compile_and_run_solve(
        &mk_ctx(&ir, &ctrl),
        &SolveRequest {
            change: "L.fix_e".to_owned(),
            snapshot: Some("v1".to_owned()),
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(env_trunc.verdict, Verdict::Undetermined, "{env_trunc:?}");
    assert_eq!(env_trunc.exit_code, 2);
    assert_eq!(
        env_trunc.findings[0].code,
        UndeterminedCode::ResourceLimitExceeded.as_str()
    );

    // Pre-cancelled control must report Interrupted and never pollute L1 cache
    let tmp = common::TempDir::new("issue7041_interrupt_cache");
    let ir_full = compile_inline(schema, law, map);
    let ctrl_cancel = Control::new(|_| Some(Signal::Timeout));
    let ctx_cancel = CompileCtx {
        ir: &ir_full,
        state_dir: Some(tmp.path()),
        control: &ctrl_cancel,
        no_cache: false,
        no_fsync: true,
        source_freshness: SourceFreshness::Unchecked,
    };
    let (env_int, _) = compile_and_run_solve(
        &ctx_cancel,
        &SolveRequest {
            change: "L.fix_e".to_owned(),
            snapshot: Some("v1".to_owned()),
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(env_int.verdict, Verdict::Interrupted, "{env_int:?}");

    let ctrl_ok = Control::unlimited();
    let ctx_ok = CompileCtx {
        ir: &ir_full,
        state_dir: Some(tmp.path()),
        control: &ctrl_ok,
        no_cache: false,
        no_fsync: true,
        source_freshness: SourceFreshness::Unchecked,
    };
    let (env_clean, _) = compile_and_run_solve(
        &ctx_ok,
        &SolveRequest {
            change: "L.fix_e".to_owned(),
            snapshot: Some("v1".to_owned()),
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(env_clean.verdict, Verdict::Established, "{env_clean:?}");
}

#[test]
fn issue7041_2_compare_reading_nonlinear_ideal_equiv_q_fp_and_z_undet() {
    let schema_q = r#"
schema SQ version 1 {
  entity E "e" { x: Q "x"; y: Q "y"; }
}
"#;
    let law_q = r#"
law CoarseMod using SQ {
  expose pub_c(e: E) { reads e.x, e.y; }
  invariant required coarse_inv(e: E) {
    e.x^2 - 1 == 0 and e.y == 0
  }
}
law FineMod using SQ {
  expose pub_f(e: E) { reads e.x, e.y; }
  invariant required fine_inv(e: E) {
    e.x^2 + e.y - 1 == 0 and e.y == 0
  }
}
"#;
    let map_q = r#"
archmap MQ using SQ {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e1: E { x = 1; y = 0; }
  }
}
"#;
    let ir_q = compile_inline(schema_q, law_q, map_q);
    let ctrl = Control::unlimited();
    let (env_q, _) = compile_and_run_compose(
        &mk_ctx(&ir_q, &ctrl),
        &ComposeRequest {
            mode: ComposeMode::CompareReading,
            coarse: Some("CoarseMod".to_owned()),
            fine: Some("FineMod".to_owned()),
            snapshots: vec!["v1".to_owned()],
            ..Default::default()
        },
    )
    .unwrap();
    assert_ne!(env_q.verdict, Verdict::Refuted, "env_q={env_q:?}");
    assert_eq!(env_q.verdict, Verdict::Established, "env_q={env_q:?}");

    let schema_fp = r#"
schema SFp version 1 {
  entity E "e" { x: Fp(5) "x"; y: Fp(5) "y"; }
}
"#;
    let law_fp = r#"
law CoarseMod using SFp {
  expose pub_c(e: E) { reads e.x, e.y; }
  invariant required coarse_inv(e: E) {
    e.x^2 - (1 mod 5) == 0 mod 5 and e.y == 0 mod 5
  }
}
law FineMod using SFp {
  expose pub_f(e: E) { reads e.x, e.y; }
  invariant required fine_inv(e: E) {
    e.x^2 + e.y - (1 mod 5) == 0 mod 5 and e.y == 0 mod 5
  }
}
"#;
    let map_fp = r#"
archmap MFp using SFp {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e1: E { x = 1 mod 5; y = 0 mod 5; }
  }
}
"#;
    let ir_fp = compile_inline(schema_fp, law_fp, map_fp);
    let (env_fp, _) = compile_and_run_compose(
        &mk_ctx(&ir_fp, &ctrl),
        &ComposeRequest {
            mode: ComposeMode::CompareReading,
            coarse: Some("CoarseMod".to_owned()),
            fine: Some("FineMod".to_owned()),
            snapshots: vec!["v1".to_owned()],
            coeff_target: Some("Fp(5)".to_owned()),
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(env_fp.verdict, Verdict::Established, "env_fp={env_fp:?}");

    let schema_z = r#"
schema SZ version 1 {
  entity E "e" { x: Z "x"; y: Z "y"; }
}
"#;
    let law_z = r#"
law CoarseMod using SZ {
  expose pub_c(e: E) { reads e.x, e.y; }
  invariant required coarse_inv(e: E) {
    e.x^2 - 1 == 0 and e.y == 0
  }
}
law FineMod using SZ {
  expose pub_f(e: E) { reads e.x, e.y; }
  invariant required fine_inv(e: E) {
    e.x^2 + e.y - 1 == 0 and e.y == 0
  }
}
"#;
    let map_z = r#"
archmap MZ using SZ {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e1: E { x = 1; y = 0; }
  }
}
"#;
    let ir_z = compile_inline(schema_z, law_z, map_z);
    let (env_z, _) = compile_and_run_compose(
        &mk_ctx(&ir_z, &ctrl),
        &ComposeRequest {
            mode: ComposeMode::CompareReading,
            coarse: Some("CoarseMod".to_owned()),
            fine: Some("FineMod".to_owned()),
            snapshots: vec!["v1".to_owned()],
            coeff_target: Some("Z".to_owned()),
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(env_z.verdict, Verdict::Undetermined, "env_z={env_z:?}");
}

#[test]
fn issue7041_3_compose_visibility_when_guard_and_unobserved_classification() {
    let schema = r#"
schema S version 1 {
  entity E "e" {
    x: Q "x";
    k: Q "k";
    active: Bool "active";
  }
}
"#;
    let law = r#"
law L using S {
  expose ex(e: E) when e.active {
    reads e.x;
  }
  invariant required ok(e: E) {
    e.x + e.k == 1
  }
  change ch(e: E, dx: Q) {
    allow e.x = e.x + dx;
  }
}
"#;
    let map = r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v_unobs by o0 {
    subject e1: E { x = 1; k = missing; active = true; }
  }
  snapshot v_when_off by o0 {
    subject e1: E { x = 1; k = 0; active = false; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctrl = Control::unlimited();

    // Unobserved fixed slot `e1.k` in affine visibility -> UnobservedDependency with missing_slots (NOT NonlinearVisibilityOutOfScope)
    let (env_u, _) = compile_and_run_compose(
        &mk_ctx(&ir, &ctrl),
        &ComposeRequest {
            mode: ComposeMode::Visibility,
            exposes: vec!["L.ex".to_owned()],
            change: Some("L.ch".to_owned()),
            snapshots: vec!["v_unobs".to_owned()],
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(env_u.verdict, Verdict::Undetermined, "env_u={env_u:?}");
    assert_eq!(env_u.exit_code, 2);
    assert_eq!(
        env_u.findings[0].code,
        UndeterminedCode::UnobservedDependency.as_str()
    );
    assert!(!env_u.missing_slots.is_empty());

    // `when = false` disables `ex`: `e.x` is unobservable through `ex`, so `ok` change `dx` is NOT visible!
    let (env_off, _) = compile_and_run_compose(
        &mk_ctx(&ir, &ctrl),
        &ComposeRequest {
            mode: ComposeMode::Visibility,
            exposes: vec!["L.ex".to_owned()],
            change: Some("L.ch".to_owned()),
            snapshots: vec!["v_when_off".to_owned()],
            ..Default::default()
        },
    )
    .unwrap();
    assert_ne!(env_off.verdict, Verdict::Established, "env_off={env_off:?}");
}

#[test]
fn issue7041_4_restore_when_unknown_fix_inv_and_safe_scheme_edge_cases() {
    // 1. Entity with 0 numeric fields for --all-words -> Undetermined (exit 2), NOT exit 64 unknown_target
    let schema_zero = r#"
schema S version 1 {
  entity FlagOnly "fo" { flag: Bool "flag"; }
}
"#;
    let law_zero = r#"
law L using S {
  invariant required flag_ok(f: FlagOnly) { f.flag }
  operation flip(f: FlagOnly) { f.flag' = not f.flag; }
}
"#;
    let map_zero = r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject f1: FlagOnly { flag = true; }
  }
}
"#;
    let ir_zero = compile_inline(schema_zero, law_zero, map_zero);
    let ctrl = Control::unlimited();
    let (env_zero, _) = compile_and_run_verify(
        &mk_ctx(&ir_zero, &ctrl),
        &VerifyRequest {
            snapshot: Some("v1".to_owned()),
            all_words: true,
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(env_zero.verdict, Verdict::Undetermined);
    assert_eq!(env_zero.exit_code, 2);

    // 2. Two modules with same-name unguarded operations must not fail validation in safe_scheme
    let schema_dup = r#"
schema S version 1 {
  entity E "e" { x: Q "x"; y: Q "y"; }
}
"#;
    let law_dup = r#"
law LA using S {
  invariant required sum_const(e: E) { e.x + e.y == 2 }
  operation advance(e: E) { e.x' = e.x + 1; e.y' = e.y - 1; }
}
law LB using S {
  invariant required sum_const_b(e: E) { e.x + e.y == 2 }
  operation advance(e: E) { e.x' = e.x + 2; e.y' = e.y - 2; }
}
"#;
    let map_dup = r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e1: E { x = 1; y = 1; }
  }
}
"#;
    let ir_dup = compile_inline(schema_dup, law_dup, map_dup);
    let (env_dup, _) = compile_and_run_verify(
        &mk_ctx(&ir_dup, &ctrl),
        &VerifyRequest {
            snapshot: Some("v1".to_owned()),
            all_words: true,
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(env_dup.verdict, Verdict::Established, "env_dup={env_dup:?}");

    // 3. `change` with `when <missing>` must not falsely return Established
    let schema_ch = r#"
schema S version 1 {
  entity E "e" { x: Q "x"; k: Q "k"; flag: Bool "flag"; }
}
"#;
    let law_ch = r#"
law L using S {
  invariant required ok(e: E) { e.x + e.k == 5 }
  change ch(e: E, d: Q) when e.flag {
    fix e.k;
    allow e.x = e.x + d;
    invertible d;
    goal e.x' == 4;
  }
}
"#;
    let map_ch = r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e1: E { x = 2; k = 1; flag = missing; }
  }
}
"#;
    let ir_ch = compile_inline(schema_ch, law_ch, map_ch);
    let (env_ch, _) = compile_and_run_solve(
        &mk_ctx(&ir_ch, &ctrl),
        &SolveRequest {
            change: "L.ch".to_owned(),
            snapshot: Some("v1".to_owned()),
            ..Default::default()
        },
    )
    .unwrap();
    assert_ne!(env_ch.verdict, Verdict::Established, "env_ch={env_ch:?}");
}

#[test]
fn issue7041_5_assemble_internal_replace_diff_triage_plan_obs_boundaries() {
    let ctrl = Control::unlimited();

    // 1. `compose --assemble`: reversed snapshot order & dot-boundary type match
    let schema_asm = r#"
schema SA version 1 {
  entity Node "node" { id: Z "id"; v: Q "v"; }
  entity MyNode "mynode" { id: Z "id"; w: Q "w"; }
}
"#;
    let law_asm = r#"
law LA using SA {
  correspondence match_nodes(a: Node -> b: Node) {
    map a.id -> b.id;
  }
  invariant required n_ok(n: Node) { n.v >= 0 }
}
"#;
    let map_asm = r#"
archmap MA using SA {
  origin o1 observed via static_analysis @ "src/a.rs:1";
  origin o2 observed via static_analysis @ "src/b.rs:1";
  snapshot s1 by o1 {
    subject n1: Node { id = 7; v = 1; }
  }
  snapshot s2 by o2 {
    subject m1: MyNode { id = 7; w = 2; }
    subject n2: Node { id = 7; v = 1; }
  }
}
"#;
    let ir_asm = compile_inline(schema_asm, law_asm, map_asm);
    let (env_fwd, _ev_fwd) = compile_and_run_compose(
        &mk_ctx(&ir_asm, &ctrl),
        &ComposeRequest {
            mode: ComposeMode::Assemble,
            snapshots: vec!["s1".to_owned(), "s2".to_owned()],
            correspondences: vec!["LA.match_nodes".to_owned()],
            joins: vec!["Node.id == Node.id".to_owned()],
            ..Default::default()
        },
    )
    .unwrap();
    let (env_rev, _ev_rev) = compile_and_run_compose(
        &mk_ctx(&ir_asm, &ctrl),
        &ComposeRequest {
            mode: ComposeMode::Assemble,
            snapshots: vec!["s2".to_owned(), "s1".to_owned()],
            correspondences: vec!["LA.match_nodes".to_owned()],
            joins: vec!["Node.id == Node.id".to_owned()],
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(env_fwd.verdict, Verdict::Established, "env_fwd={env_fwd:?}");
    assert_eq!(env_rev.verdict, Verdict::Established, "env_rev={env_rev:?}");
    assert_eq!(env_fwd.summary, env_rev.summary);
    assert_eq!(env_fwd.candidates[0].label, env_rev.candidates[0].label);

    // 2a. `compose --internal-replace`: affine lift with shared/external var `ext` succeeds cleanly
    let schema_rep_shared = r#"
schema SRS version 1 {
  entity Before "b" { ext: Q "ext"; b1: Q "b1"; }
  entity After "a" { ext: Q "ext"; a1: Q "a1"; }
}
"#;
    let law_rep_shared = r#"
law LRS using SRS {
  correspondence lift_shared(b: Before -> a: After) {
    map b.ext -> a.ext;
    lift a.a1 = 2 * b.b1 + b.ext;
  }
}
law BM using SRS {
  expose pub_b(b: Before) { reads b.ext; }
  invariant required ok_b(b: Before) { b.ext + 2 * b.b1 == 10 }
}
law AM using SRS {
  expose pub_a(a: After) { reads a.ext; }
  invariant required ok_a(a: After) { a.a1 == 10 }
}
"#;
    let map_rep_shared = r#"
archmap MRS using SRS {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject b1: Before { ext = 2; b1 = 4; }
    subject a1: After { ext = 2; a1 = 10; }
  }
}
"#;
    let ir_rep_shared = compile_inline(schema_rep_shared, law_rep_shared, map_rep_shared);
    let (env_rep_shared, _) = compile_and_run_compose(
        &mk_ctx(&ir_rep_shared, &ctrl),
        &ComposeRequest {
            mode: ComposeMode::InternalReplace,
            before_law: Some("BM".to_owned()),
            after_law: Some("AM".to_owned()),
            exposes: vec!["BM.pub_b".to_owned(), "AM.pub_a".to_owned()],
            correspondences: vec!["LRS.lift_shared".to_owned()],
            snapshots: vec!["v1".to_owned()],
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(
        env_rep_shared.verdict,
        Verdict::Established,
        "env_rep_shared={env_rep_shared:?}"
    );

    // 2b. `compose --internal-replace`: partial inversion (cannot invert 2 before-vars from 1 lift) -> Undetermined (exit 2)
    let schema_rep = r#"
schema SR version 1 {
  entity Before "b" { ext: Q "ext"; b1: Q "b1"; b2: Q "b2"; }
  entity After "a" { ext: Q "ext"; a1: Q "a1"; }
}
"#;
    let law_rep = r#"
law LR using SR {
  correspondence lift_part(b: Before -> a: After) {
    map b.ext -> a.ext;
    lift a.a1 = b.b1 + b.b2;
  }
}
law BM using SR {
  expose pub_b(b: Before) { reads b.ext; }
  invariant required ok_b(b: Before) { b.ext + b.b1 + b.b2 == 10 }
}
law AM using SR {
  expose pub_a(a: After) { reads a.ext; }
  invariant required ok_a(a: After) { a.ext + a.a1 == 10 }
}
"#;
    let map_rep = r#"
archmap MR using SR {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject b1: Before { ext = 2; b1 = 3; b2 = 5; }
    subject a1: After { ext = 2; a1 = 8; }
  }
}
"#;
    let ir_rep = compile_inline(schema_rep, law_rep, map_rep);
    let (env_rep, _) = compile_and_run_compose(
        &mk_ctx(&ir_rep, &ctrl),
        &ComposeRequest {
            mode: ComposeMode::InternalReplace,
            before_law: Some("BM".to_owned()),
            after_law: Some("AM".to_owned()),
            exposes: vec!["BM.pub_b".to_owned(), "AM.pub_a".to_owned()],
            correspondences: vec!["LR.lift_part".to_owned()],
            snapshots: vec!["v1".to_owned()],
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(env_rep.verdict, Verdict::Undetermined, "env_rep={env_rep:?}");
    assert_eq!(env_rep.exit_code, 2);

    // 3. `diff`: missing Bool coordinate gets {0, 1} completion domain
    let schema_diff = r#"
schema SD version 1 {
  entity E "e" { flag: Bool "flag"; }
}
"#;
    let law_diff = r#"
law LD using SD {
  invariant required flag_req(e: E) { e.flag }
}
"#;
    let map_diff = r#"
archmap MD using SD {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject e1: E { flag = true; }
  }
  snapshot v2 by o0 {
    subject e1: E { flag = missing; }
  }
}
"#;
    let ir_diff = compile_inline(schema_diff, law_diff, map_diff);
    let (env_diff, _) = compile_and_run_diff(
        &mk_ctx(&ir_diff, &ctrl),
        &DiffRequest {
            mode: DiffMode::Snapshots,
            base_snapshot: Some("v1".to_owned()),
            target_snapshot: Some("v2".to_owned()),
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(env_diff.verdict, Verdict::Undetermined, "env_diff={env_diff:?}");

    // 4. `triage`: second subject missing field read through view must NOT leak anchor subject value
    let schema_tr = r#"
schema ST version 1 {
  entity E "e" { x: Z "x"; h: Z "h"; }
}
"#;
    let law_tr = r#"
law LT using ST {
  view hidden_v(e: E): Z = e.h;
  expose obs(e: E) { reads e.x, hidden_v(e); }
  operation inc(e: E) { e.x' = e.x + 1; }
}
"#;
    let map_tr = r#"
archmap MT using ST {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject s_anchor: E { x = 1; h = 99; }
    subject s_miss: E { x = 1; h = missing; }
    candidate alias s_anchor == s_miss by o0;
  }
}
"#;
    let ir_tr = compile_inline(schema_tr, law_tr, map_tr);
    let (env_tr, _) = compile_and_run_triage(
        &mk_ctx(&ir_tr, &ctrl),
        &TriageRequest {
            snapshot: Some("v1".to_owned()),
            aliases: true,
            exposes: vec!["LT.obs".to_owned()],
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(env_tr.verdict, Verdict::Undetermined, "env_tr={env_tr:?}");
    assert_eq!(
        env_tr.findings[0].code,
        UndeterminedCode::UnobservedDependency.as_str()
    );

    // 5. `plan-obs --interpretation`: unrelated entity scalar ring (`Z` vs `Q`) must not cause UnsupportedCoeffRing
    let schema_po = r#"
schema SP version 1 {
  entity A "a" { x: Q "x"; }
  entity B "b" { z: Z "z"; }
}
"#;
    let law_po = r#"
law LP using SP {
  invariant required a_ok(a: A) { a.x == 1 }
  invariant optional b_ok(b: B) { b.z == 1 }
}
"#;
    let map_po = r#"
archmap MP using SP {
  origin o0 observed via static_analysis @ "src/a.rs:1";
  snapshot v1 by o0 {
    subject a1: A { x = missing; }
    subject b1: B { z = 1; }
  }
  interpretation ip on v1 {
    branch br0 by o0 { a1.x = 1; }
  }
}
"#;
    let ir_po = compile_inline(schema_po, law_po, map_po);
    let (env_po, _) = compile_and_run_plan_obs(
        &mk_ctx(&ir_po, &ctrl),
        &PlanObsRequest {
            mode: PlanObsMode::Needed,
            snapshot: Some("v1".to_owned()),
            interpretation: Some("ip".to_owned()),
            targets: vec!["LP.a_ok".to_owned()],
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(env_po.verdict, Verdict::Established, "env_po={env_po:?}");
}
