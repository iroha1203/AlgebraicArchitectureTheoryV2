//! `archsig-compiler` `solve` 経路 1〜4 + `billing` E2E + キャッシュ / `Control` 総合テスト。

use archsig_common::control::Control;
use archsig_compiler::shigure_bridge::CompileCtx;
use archsig_compiler::{
    SolveRequest, VerifyRequest, compile_and_run_solve, compile_and_run_verify,
};
use archsig_ir::{
    BackendKind, InterruptKind, SourceFreshness, UndeterminedCode, UnifiedIr, Verdict,
    lower_bundle, resolve_exit_code,
};
use archsig_lang::check::{check_bundle, load_workspace};
use archsig_lang::parser::{
    archmap::parse_archmap_file, law::parse_law_file, schema::parse_schema_file,
    workspace::parse_workspace_file,
};
use archsig_lang::span::SourceFile;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Duration;

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(name: &str) -> Self {
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        let dir = std::env::temp_dir().join(format!(
            "archsig_solve_test_{name}_{}_{}",
            std::process::id(),
            nanos
        ));
        fs::create_dir_all(&dir).unwrap();
        Self { path: dir }
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn compile_inline(schema: &str, law: &str, map: &str) -> UnifiedIr {
    let ws = "workspace T {\n  root \".\";\n  schemas [\"a.atoms\"];\n  laws [\"a.law\"];\n  maps [\"a.archmap\"];\n}\n";
    let f0 = SourceFile::new(0, "archsig.workspace".to_owned(), ws.to_owned());
    let f1 = SourceFile::new(1, "a.atoms".to_owned(), schema.to_owned());
    let f2 = SourceFile::new(2, "a.law".to_owned(), law.to_owned());
    let f3 = SourceFile::new(3, "a.archmap".to_owned(), map.to_owned());
    let w = parse_workspace_file(&f0).unwrap();
    let s = parse_schema_file(&f1).unwrap();
    let l = parse_law_file(&f2).unwrap();
    let m = parse_archmap_file(&f3).unwrap();
    let bundle = check_bundle(vec![f0, f1, f2, f3], &w, &[s], &[l], &[m], None).unwrap();
    lower_bundle(&bundle, None).unwrap()
}

fn run_solve(
    ir: &UnifiedIr,
    state_dir: Option<&Path>,
    req: &SolveRequest,
    no_cache: bool,
    control: &Control,
) -> (archsig_ir::ResponseEnvelope, archsig_ir::EvidenceDoc) {
    let ctx = CompileCtx {
        ir,
        state_dir,
        control,
        no_cache,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
    compile_and_run_solve(&ctx, req).unwrap()
}

fn verify_candidate(ir: &UnifiedIr, state_dir: &Path, snap: &str, handle: &str) -> Verdict {
    let ctx = CompileCtx {
        ir,
        state_dir: Some(state_dir),
        control: &Control::unlimited(),
        no_cache: false,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
    let (env, _) = compile_and_run_verify(
        &ctx,
        &VerifyRequest {
            snapshot: Some(snap.to_owned()),
            on_handle: Some(format!("{handle}#0")),
            ..VerifyRequest::default()
        },
    )
    .unwrap();
    env.verdict
}

#[test]
fn path1_finite_repair_multi_solution_fix_view_and_missing_slot() {
    let tmp = TempDir::new("path1");
    let schema = r#"
schema Fin version 1 {
  data Mode "mode" { A "a"; B "b"; C "c"; }
  entity Node "node" {
    mode: Mode "m";
    flag: Bool "f";
    obs:  Bool "o";
  }
}
"#;
    let law = r#"
law FinLaw using Fin {
  view flag_view(n: Node): Bool = n.flag;
  invariant required need_not_c(n: Node) { n.mode != Mode.C }
  invariant optional prefer_b(n: Node) { n.mode == Mode.B }

  change pick_mode(n: Node) {
    fix flag_view;
    fix prefer_b;
    allow n.mode = Mode.A cost 3;
    allow n.mode = Mode.B cost 1;
    allow n.mode = Mode.C cost 0;
  }

  invariant required need_obs(n: Node) { n.obs == true }
}
"#;
    let map = r#"
archmap FinMap using Fin {
  origin s observed via static_analysis @ "fin.rs:1";
  snapshot s_ok by s {
    subject n1: Node { mode = Mode.C; flag = true; obs = true; }
  }
  snapshot s_miss by s {
    subject n1: Node { mode = Mode.C; flag = true; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);

    let (env, ev) = run_solve(
        &ir,
        Some(&tmp.path),
        &SolveRequest {
            change: "FinLaw.pick_mode".to_owned(),
            snapshot: Some("s_ok".to_owned()),
            ..SolveRequest::default()
        },
        false,
        &Control::unlimited(),
    );
    assert_eq!(env.verdict, Verdict::Established);
    assert!(
        env.proof_scope
            .as_ref()
            .unwrap()
            .backends_used
            .contains(&BackendKind::FiniteRepair)
    );
    // `fix prefer_b` filters Mode.A so only Mode.B remains, while Mode.C fails `need_not_c`.
    assert_eq!(env.candidates.len(), 1);
    assert!(ev.certificates.contains_key("finite_repair"));
    let h = env.handle.as_deref().unwrap();
    assert!(h.starts_with("h_sol_"));
    assert_eq!(
        verify_candidate(&ir, &tmp.path, "s_ok", h),
        Verdict::Established
    );

    // Multi-solution check without `fix prefer_b`: test N-11 multi-candidate ordering and cost.
    let law_multi = law.replace("    fix prefer_b;\n", "");
    let ir_multi = compile_inline(schema, &law_multi, map);
    let (env_m, _) = run_solve(
        &ir_multi,
        Some(&tmp.path),
        &SolveRequest {
            change: "FinLaw.pick_mode".to_owned(),
            snapshot: Some("s_ok".to_owned()),
            ..SolveRequest::default()
        },
        false,
        &Control::unlimited(),
    );
    assert_eq!(env_m.verdict, Verdict::Established);
    assert_eq!(env_m.candidates.len(), 2);
    assert_eq!(env_m.candidates[0].cost.as_deref(), Some("1"));
    assert_eq!(env_m.candidates[1].cost.as_deref(), Some("3"));

    // N-6 missing slot -> Undetermined(UnobservedDependency) with non-empty missing_slots
    let (env_miss, _) = run_solve(
        &ir_multi,
        Some(&tmp.path),
        &SolveRequest {
            change: "FinLaw.pick_mode".to_owned(),
            snapshot: Some("s_miss".to_owned()),
            ..SolveRequest::default()
        },
        false,
        &Control::unlimited(),
    );
    assert_eq!(env_miss.verdict, Verdict::Undetermined);
    assert!(
        env_miss
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::UnobservedDependency.as_str())
    );
    assert!(!env_miss.missing_slots.is_empty());
}

#[test]
fn path2_z_snf_feasible_integer_obstruction_rational_relax_and_ineq() {
    let tmp = TempDir::new("path2");
    let schema = r#"
schema IntDom version 1 {
  entity Pair "p" { a: Z "a"; b: Z "b"; }
}
"#;
    let law_feas = r#"
law ZLaw using IntDom {
  invariant required sum_zero(p: Pair) { p.a + p.b == 0 }
  change shift(p: Pair, da: Z, db: Z) {
    allow p.a = p.a + da cost 1;
    allow p.b = p.b + db cost 1;
  }
}
"#;
    let map = r#"
archmap ZMap using IntDom {
  origin s observed via static_analysis @ "z.rs:1";
  snapshot s1 by s {
    subject p1: Pair { a = 3; b = 1; }
  }
}
"#;
    let ir = compile_inline(schema, law_feas, map);
    let (env, ev) = run_solve(
        &ir,
        Some(&tmp.path),
        &SolveRequest {
            change: "ZLaw.shift".to_owned(),
            snapshot: Some("s1".to_owned()),
            max_candidates: Some(4),
            ..SolveRequest::default()
        },
        false,
        &Control::unlimited(),
    );
    assert_eq!(env.verdict, Verdict::Established);
    assert!(
        env.proof_scope
            .as_ref()
            .unwrap()
            .backends_used
            .contains(&BackendKind::Snf)
    );
    assert!(env.candidates.len() >= 2);
    assert!(ev.certificates.contains_key("snf"));
    let h = env.handle.as_deref().unwrap();
    assert_eq!(
        verify_candidate(&ir, &tmp.path, "s1", h),
        Verdict::Established
    );

    // Use Case 9(c): rationally solvable (`2 * d == 3`) but Z-unsolvable -> Refuted + integer_obstruction + `--rational-relax`
    let law_obs = r#"
law ZObs using IntDom {
  invariant required even_balance(p: Pair) { 2 * p.a == 1 }
  change nudge(p: Pair, d: Z) {
    allow p.a = p.a + d cost 1;
  }
}
"#;
    let ir_obs = compile_inline(schema, law_obs, map);
    let (env_obs, ev_obs) = run_solve(
        &ir_obs,
        Some(&tmp.path),
        &SolveRequest {
            change: "ZObs.nudge".to_owned(),
            snapshot: Some("s1".to_owned()),
            rational_relax: true,
            ..SolveRequest::default()
        },
        false,
        &Control::unlimited(),
    );
    assert_eq!(env_obs.verdict, Verdict::Refuted);
    assert!(ev_obs.certificates.contains_key("empty_witness"));
    assert!(ev_obs.certificates.contains_key("integer_obstruction"));
    assert!(ev_obs.certificates.contains_key("rational_relaxation"));

    // Integer inequality -> Undetermined(IntegerInequalityOutOfScope)
    let law_ineq = r#"
law ZInq using IntDom {
  invariant required pos_a(p: Pair) { p.a >= 10 }
  change nudge(p: Pair, d: Z) {
    allow p.a = p.a + d cost 1;
  }
}
"#;
    let ir_ineq = compile_inline(schema, law_ineq, map);
    let (env_iq, _) = run_solve(
        &ir_ineq,
        Some(&tmp.path),
        &SolveRequest {
            change: "ZInq.nudge".to_owned(),
            snapshot: Some("s1".to_owned()),
            ..SolveRequest::default()
        },
        false,
        &Control::unlimited(),
    );
    assert_eq!(env_iq.verdict, Verdict::Undetermined);
    assert!(
        env_iq
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::IntegerInequalityOutOfScope.as_str())
    );
}

#[test]
fn path3_rational_halfspace_billing_e2e_farkas_iis_and_quantifier() {
    let tmp = TempDir::new("path3");
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let ws_path =
        manifest_dir.join("../../../../docs/tool/archsig_v0_6_0_io/examples/archsig.workspace");
    let billing_ir = lower_bundle(&load_workspace(&ws_path).unwrap(), None).unwrap();

    // BillingRules.adjust_discount on v1 (when skips discount_cap on Cancelled inv_cancel)
    let (env, ev) = run_solve(
        &billing_ir,
        Some(&tmp.path),
        &SolveRequest {
            change: "BillingRules.adjust_discount".to_owned(),
            snapshot: Some("v1".to_owned()),
            max_candidates: Some(3),
            ..SolveRequest::default()
        },
        false,
        &Control::unlimited(),
    );
    assert_eq!(env.verdict, Verdict::Established);
    assert!(
        env.proof_scope
            .as_ref()
            .unwrap()
            .backends_used
            .contains(&BackendKind::RationalHalfspace)
    );
    assert!(!env.candidates.is_empty());
    assert!(ev.certificates.contains_key("rational_halfspace"));
    let h = env.handle.as_deref().unwrap();
    assert_eq!(
        verify_candidate(&billing_ir, &tmp.path, "v1", h),
        Verdict::Established
    );

    // Infeasible rational halfspace -> Refuted + Farkas IIS
    let schema = r#"
schema QBox version 1 {
  entity Box "b" { x: Q "x"; }
}
"#;
    let law_inf = r#"
law QInf using QBox {
  invariant required lo(b: Box) { b.x >= 10 }
  invariant required hi(b: Box) { b.x <= 5 }
  change move(b: Box, dx: Q) {
    allow b.x = b.x + dx cost 1;
  }
}
"#;
    let map = r#"
archmap QMap using QBox {
  origin s observed via static_analysis @ "q.rs:1";
  snapshot s1 by s { subject b1: Box { x = 0; } }
}
"#;
    let ir_inf = compile_inline(schema, law_inf, map);
    let (env_inf, ev_inf) = run_solve(
        &ir_inf,
        Some(&tmp.path),
        &SolveRequest {
            change: "QInf.move".to_owned(),
            snapshot: Some("s1".to_owned()),
            ..SolveRequest::default()
        },
        false,
        &Control::unlimited(),
    );
    assert_eq!(env_inf.verdict, Verdict::Refuted);
    assert!(ev_inf.certificates.contains_key("empty_witness"));
    assert!(ev_inf.certificates.contains_key("farkas_iis"));

    // Infinite forall over Q -> Undetermined(RationalChangeQuantification)
    let law_q = r#"
law QQuant using QBox {
  invariant required all_q(b: Box) { forall y: Q . b.x + 0 * y >= 0 }
  change move(b: Box, dx: Q) {
    allow b.x = b.x + dx cost 1;
  }
}
"#;
    let ir_q = compile_inline(schema, law_q, map);
    let (env_q, _) = run_solve(
        &ir_q,
        Some(&tmp.path),
        &SolveRequest {
            change: "QQuant.move".to_owned(),
            snapshot: Some("s1".to_owned()),
            ..SolveRequest::default()
        },
        false,
        &Control::unlimited(),
    );
    assert_eq!(env_q.verdict, Verdict::Undetermined);
    assert!(
        env_q
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::RationalChangeQuantification.as_str())
    );
}

#[test]
fn path4_polynomial_invertible_fp_n8_n10_cache_and_interrupt() {
    let tmp = TempDir::new("path4");
    let schema = r#"
schema PolyS version 1 {
  entity St "st" { v: Q "v"; }
  entity StFp "sfp" { v: Fp(5) "v"; }
}
"#;
    let law_inv_contra = r#"
law InvContra using PolyS {
  change c_contra(s: St, d: Q) {
    allow s.v = s.v + d cost 1;
    goal s.v' == 0;
    invertible s.v';
  }
}
"#;
    let map = r#"
archmap PolyMap using PolyS {
  origin s observed via static_analysis @ "p.rs:1";
  snapshot s1 by s {
    subject st1: St { v = 1; }
    subject fp1: StFp { v = 1 mod 5; }
  }
}
"#;
    let ir_ic = compile_inline(schema, law_inv_contra, map);
    let (env_ic, ev_ic) = run_solve(
        &ir_ic,
        Some(&tmp.path),
        &SolveRequest {
            change: "InvContra.c_contra".to_owned(),
            snapshot: Some("s1".to_owned()),
            ..SolveRequest::default()
        },
        false,
        &Control::unlimited(),
    );
    assert_eq!(env_ic.verdict, Verdict::Refuted);
    assert!(ev_ic.certificates.contains_key("empty_witness"));

    // Invertible solvable (`goal s.v' == 2; invertible s.v';`)
    let law_inv_ok = r#"
law InvOk using PolyS {
  change c_ok(s: St, d: Q) {
    allow s.v = s.v + d cost 1;
    goal s.v' == 2;
    invertible s.v';
  }
}
"#;
    let ir_io = compile_inline(schema, law_inv_ok, map);
    let (env_io, _) = run_solve(
        &ir_io,
        Some(&tmp.path),
        &SolveRequest {
            change: "InvOk.c_ok".to_owned(),
            snapshot: Some("s1".to_owned()),
            ..SolveRequest::default()
        },
        false,
        &Control::unlimited(),
    );
    assert_eq!(env_io.verdict, Verdict::Established);
    let h_io = env_io.handle.as_deref().unwrap();
    assert_eq!(
        verify_candidate(&ir_io, &tmp.path, "s1", h_io),
        Verdict::Established
    );

    // Cache consistency (`no_cache=false` second call matches first; `no_cache=true` matches)
    let (env_cached, _) = run_solve(
        &ir_io,
        Some(&tmp.path),
        &SolveRequest {
            change: "InvOk.c_ok".to_owned(),
            snapshot: Some("s1".to_owned()),
            ..SolveRequest::default()
        },
        false,
        &Control::unlimited(),
    );
    let (env_nocache, _) = run_solve(
        &ir_io,
        Some(&tmp.path),
        &SolveRequest {
            change: "InvOk.c_ok".to_owned(),
            snapshot: Some("s1".to_owned()),
            ..SolveRequest::default()
        },
        true,
        &Control::unlimited(),
    );
    assert_eq!(env_cached.handle, env_io.handle);
    assert_eq!(env_nocache.handle, env_io.handle);

    // Pre-cancelled Control on fresh cache dir -> Interrupted (exit code 124) and not cached
    let tmp_int = TempDir::new("path4_int");
    let cancel_ctrl = Control::unlimited().with_timeout(Duration::from_nanos(1));
    std::thread::sleep(Duration::from_millis(2));
    let (env_int, _) = run_solve(
        &ir_io,
        Some(&tmp_int.path),
        &SolveRequest {
            change: "InvOk.c_ok".to_owned(),
            snapshot: Some("s1".to_owned()),
            ..SolveRequest::default()
        },
        false,
        &cancel_ctrl,
    );
    assert_eq!(env_int.verdict, Verdict::Interrupted);
    assert_eq!(env_int.interrupt_kind, Some(InterruptKind::Timeout));
    assert_eq!(
        resolve_exit_code(env_int.verdict, env_int.interrupt_kind).unwrap(),
        124
    );
    let (env_after_int, _) = run_solve(
        &ir_io,
        Some(&tmp_int.path),
        &SolveRequest {
            change: "InvOk.c_ok".to_owned(),
            snapshot: Some("s1".to_owned()),
            ..SolveRequest::default()
        },
        false,
        &Control::unlimited(),
    );
    assert_eq!(env_after_int.verdict, Verdict::Established);

    // Fp(5) quadratic (`v^2 == 4` -> solutions in F5)
    let law_fp = r#"
law FpLaw using PolyS {
  change c_fp(s: StFp, d: Fp(5)) {
    allow s.v = s.v + d cost 1;
    goal s.v' * s.v' == 4 mod 5;
  }
}
"#;
    let ir_fp = compile_inline(schema, law_fp, map);
    let (env_fp, _) = run_solve(
        &ir_fp,
        Some(&tmp.path),
        &SolveRequest {
            change: "FpLaw.c_fp".to_owned(),
            snapshot: Some("s1".to_owned()),
            ..SolveRequest::default()
        },
        false,
        &Control::unlimited(),
    );
    assert_eq!(env_fp.verdict, Verdict::Established);
    assert!(!env_fp.candidates.is_empty());

    // N-8 (`x * x + 1 == 0` over Q -> Undetermined(NonlinearPointExistenceOutOfScope))
    let law_n8 = r#"
law N8Law using PolyS {
  change c_n8(s: St, d: Q) {
    allow s.v = s.v + d cost 1;
    goal s.v' * s.v' + 1 == 0;
  }
}
"#;
    let ir_n8 = compile_inline(schema, law_n8, map);
    let (env_n8, _) = run_solve(
        &ir_n8,
        Some(&tmp.path),
        &SolveRequest {
            change: "N8Law.c_n8".to_owned(),
            snapshot: Some("s1".to_owned()),
            ..SolveRequest::default()
        },
        false,
        &Control::unlimited(),
    );
    assert_eq!(env_n8.verdict, Verdict::Undetermined);
    assert!(
        env_n8
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::NonlinearPointExistenceOutOfScope.as_str())
    );

    // Mutable field inside `when` guard -> Undetermined(ApplicabilityConditionNotMet)
    let law_mut_when = r#"
law MutWhen using PolyS {
  invariant required check_pos(s: St) when s.v > 0 { s.v >= 1 }
  change c_mw(s: St, d: Q) {
    allow s.v = s.v + d cost 1;
  }
}
"#;
    let ir_mw = compile_inline(schema, law_mut_when, map);
    let (env_mw, _) = run_solve(
        &ir_mw,
        Some(&tmp.path),
        &SolveRequest {
            change: "MutWhen.c_mw".to_owned(),
            snapshot: Some("s1".to_owned()),
            ..SolveRequest::default()
        },
        false,
        &Control::unlimited(),
    );
    assert_eq!(env_mw.verdict, Verdict::Undetermined);
    assert!(
        env_mw
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::ApplicabilityConditionNotMet.as_str())
    );
}
