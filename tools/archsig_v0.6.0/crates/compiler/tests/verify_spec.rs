//! `archsig-compiler` `verify` 全 4 経路総合テスト（基本 / partial / safe_scheme / open_repair / cache / Control）。

use archsig_common::control::Control;
use archsig_compiler::shigure_bridge::CompileCtx;
use archsig_compiler::{VerifyRequest, compile_and_run_verify};
use archsig_eval::encode_ir_value;
use archsig_ir::store::{StoredHandle, load_evidence, save_handle};
use archsig_ir::{
    BackendKind, CandidateEntry, InterruptKind, IrValue, NextAction, ProofScopeKind,
    RESPONSE_FORMAT, RESPONSE_SEMANTICS, ResponseEnvelope, SourceFreshness, UndeterminedCode,
    UnifiedIr, Verdict, WireJson, lower_bundle, resolve_exit_code,
};
use archsig_lang::check::{check_bundle, load_workspace};
use archsig_lang::parser::{
    archmap::parse_archmap_file, law::parse_law_file, schema::parse_schema_file,
    workspace::parse_workspace_file,
};
use archsig_lang::span::SourceFile;
use num_bigint::BigInt;
use std::collections::BTreeMap;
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
            "archsig_compiler_test_{name}_{}_{}",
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

fn run_verify(
    ir: &UnifiedIr,
    state_dir: Option<&Path>,
    req: &VerifyRequest,
    no_cache: bool,
    control: &Control,
) -> (ResponseEnvelope, archsig_ir::EvidenceDoc) {
    let ctx = CompileCtx {
        ir,
        state_dir,
        control,
        no_cache,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
    compile_and_run_verify(&ctx, req).unwrap()
}

#[test]
fn path1_basic_eval_refuted_on_handle_overlay_and_stale_handle() {
    let tmp = TempDir::new("path1");
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let ws_path =
        manifest_dir.join("../../../../docs/tool/archsig_v0_6_0_io/examples/archsig.workspace");
    let billing_ir = lower_bundle(&load_workspace(&ws_path).unwrap(), None).unwrap();

    // Established on billing v1 non_negative_total
    let (env_ok, _) = run_verify(
        &billing_ir,
        Some(&tmp.path),
        &VerifyRequest {
            snapshot: Some("v1".to_owned()),
            targets: vec!["BillingRules.non_negative_total".to_owned()],
            ..VerifyRequest::default()
        },
        false,
        &Control::unlimited(),
    );
    assert_eq!(env_ok.format, RESPONSE_FORMAT);
    assert_eq!(env_ok.semantics, RESPONSE_SEMANTICS);
    assert_eq!(env_ok.verdict, Verdict::Established);
    assert_eq!(
        env_ok.proof_scope.as_ref().unwrap().scope_kind,
        ProofScopeKind::ExactAlgebraicModel
    );

    // `--eval` on BillingRules.net_amount with `--bind inv=@v1/inv_cancel`
    let mut bindings = BTreeMap::new();
    bindings.insert("inv".to_owned(), ("v1".to_owned(), "inv_cancel".to_owned()));
    let (env_eval, _) = run_verify(
        &billing_ir,
        Some(&tmp.path),
        &VerifyRequest {
            snapshot: Some("v1".to_owned()),
            eval_view: Some("BillingRules.net_amount".to_owned()),
            bindings,
            ..VerifyRequest::default()
        },
        false,
        &Control::unlimited(),
    );
    assert_eq!(env_eval.verdict, Verdict::Established);
    assert!(env_eval.summary.contains("800"));

    // Refuted with 1-based SourceLocation
    let (env_refuted, _) = run_verify(
        &billing_ir,
        Some(&tmp.path),
        &VerifyRequest {
            snapshot: Some("v1".to_owned()),
            targets: vec!["BillingRules.cancel_zero_discount".to_owned()],
            ..VerifyRequest::default()
        },
        false,
        &Control::unlimited(),
    );
    assert_eq!(env_refuted.verdict, Verdict::Refuted);
    assert!(!env_refuted.findings.is_empty());
    let locs = &env_refuted.findings[0].locations;
    assert!(!locs.is_empty());
    assert!(locs.iter().all(|l| l.line_start >= 1));

    // `--on <handle>#0` candidate overlay re-verification + stale_handle rejection
    let overlay_payload = WireJson::obj([
        ("snapshot", WireJson::Str("v1".to_owned())),
        (
            "assignments",
            WireJson::Arr(vec![
                WireJson::obj([
                    ("subject", WireJson::Str("inv_cancel".to_owned())),
                    ("field", WireJson::Str("discount".to_owned())),
                    ("value", encode_ir_value(&IrValue::Int(BigInt::from(0)))),
                ]),
                WireJson::obj([
                    ("subject", WireJson::Str("inv_cancel".to_owned())),
                    ("field", WireJson::Str("total".to_owned())),
                    ("value", encode_ir_value(&IrValue::Int(BigInt::from(1000)))),
                ]),
            ]),
        ),
    ]);
    let mut overlay_env = env_refuted.clone();
    overlay_env.handle = Some("h_sol_010000000000".to_owned());
    overlay_env.candidates = vec![CandidateEntry {
        index: 0,
        kind: "repair".to_owned(),
        label: "zero_cancel_discount".to_owned(),
        cost: Some("1".to_owned()),
        payload: overlay_payload,
    }];
    let stored = StoredHandle {
        handle: "h_sol_010000000000".to_owned(),
        command: "solve".to_owned(),
        ir_digest: billing_ir.ir_digest.clone(),
        envelope: overlay_env,
    };
    save_handle(&tmp.path, &stored).unwrap();

    let (env_overlay, _) = run_verify(
        &billing_ir,
        Some(&tmp.path),
        &VerifyRequest {
            snapshot: Some("v1".to_owned()),
            targets: vec!["BillingRules.cancel_zero_discount".to_owned()],
            on_handle: Some("h_sol_010000000000#0".to_owned()),
            ..VerifyRequest::default()
        },
        false,
        &Control::unlimited(),
    );
    assert_eq!(env_overlay.verdict, Verdict::Established);

    // Stale handle against modified IR -> stale_handle error
    let stale_ir = compile_inline(
        "schema S version 1 { entity E \"E\" { x: Z \"x\"; } }",
        "law L using S { invariant required p(e: E) { e.x >= 0 } }",
        "archmap M using S { origin o observed via static_analysis @ \"a.rs:1-2\"; snapshot v1 by o { subject s: E { x = 1; } } }",
    );
    let stale_ctx = CompileCtx {
        ir: &stale_ir,
        state_dir: Some(&tmp.path),
        control: &Control::unlimited(),
        no_cache: false,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
    let stale_err = compile_and_run_verify(
        &stale_ctx,
        &VerifyRequest {
            snapshot: Some("v1".to_owned()),
            on_handle: Some("h_sol_010000000000#0".to_owned()),
            ..VerifyRequest::default()
        },
    )
    .unwrap_err();
    assert_eq!(stale_err.code, "stale_handle");
}

#[test]
fn path2_partial_unobserved_affine_tautology_contradiction_and_unsupported() {
    let tmp = TempDir::new("path2");
    let schema = r#"
schema S version 1 {
  entity EntryQ "有理数要素" {
    x: Q "x";
    y: Q "y";
  }
  entity EntryZ "整数要素" {
    k: Z "k";
  }
}
"#;
    let law = r#"
law L using S {
  invariant required dep_missing(e: EntryQ) {
    e.x + e.y == 10
  }
  invariant required affine_taut(e: EntryQ) {
    e.x + e.y - e.y == 1
  }
  invariant required affine_contra(e: EntryQ) {
    e.x + e.y - e.y == 2
  }
  invariant required nonlin_missing(e: EntryZ) {
    e.k * e.k == 4
  }
}
"#;
    let map = r#"
archmap M using S {
  origin o observed via static_analysis @ "partial.rs:1-5";
  snapshot s1 by o {
    subject item_q: EntryQ {
      x = 1;
    }
    subject item_z: EntryZ {
    }
  }
}
"#;
    let ir = compile_inline(schema, law, map);

    // 1. Contingent missing slot -> Undetermined(UnobservedDependency) + NextAction plan-obs
    let (env_dep, _) = run_verify(
        &ir,
        Some(&tmp.path),
        &VerifyRequest {
            snapshot: Some("s1".to_owned()),
            targets: vec!["L.dep_missing".to_owned()],
            ..VerifyRequest::default()
        },
        false,
        &Control::unlimited(),
    );
    assert_eq!(env_dep.verdict, Verdict::Undetermined);
    assert!(
        env_dep
            .proof_scope
            .as_ref()
            .unwrap()
            .backends_used
            .contains(&BackendKind::Partial)
    );
    assert!(
        env_dep
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::UnobservedDependency.as_str())
    );
    assert!(env_dep.next_actions.iter().any(|a| matches!(
        a,
        NextAction::RunCommand { command, .. } if command.contains("plan-obs")
    )));

    // 2. Affine tautology (e.x + e.y - e.y == 1 when e.x = 1, e.y missing) -> Established via Partial
    let (env_taut, _) = run_verify(
        &ir,
        Some(&tmp.path),
        &VerifyRequest {
            snapshot: Some("s1".to_owned()),
            targets: vec!["L.affine_taut".to_owned()],
            ..VerifyRequest::default()
        },
        false,
        &Control::unlimited(),
    );
    assert_eq!(env_taut.verdict, Verdict::Established);
    assert!(
        env_taut
            .proof_scope
            .as_ref()
            .unwrap()
            .backends_used
            .contains(&BackendKind::Partial)
    );

    // 3. Affine contradiction (e.x + e.y - e.y == 2 when e.x = 1, e.y missing) -> Refuted via Partial
    let (env_contra, _) = run_verify(
        &ir,
        Some(&tmp.path),
        &VerifyRequest {
            snapshot: Some("s1".to_owned()),
            targets: vec!["L.affine_contra".to_owned()],
            ..VerifyRequest::default()
        },
        false,
        &Control::unlimited(),
    );
    assert_eq!(env_contra.verdict, Verdict::Refuted);
    assert!(
        env_contra
            .proof_scope
            .as_ref()
            .unwrap()
            .backends_used
            .contains(&BackendKind::Partial)
    );

    // 4. Nonlinear formula with missing slot -> Undetermined(UnsupportedCompletionClass)
    let (env_nonlin, _) = run_verify(
        &ir,
        Some(&tmp.path),
        &VerifyRequest {
            snapshot: Some("s1".to_owned()),
            targets: vec!["L.nonlin_missing".to_owned()],
            ..VerifyRequest::default()
        },
        false,
        &Control::unlimited(),
    );
    assert_eq!(env_nonlin.verdict, Verdict::Undetermined);
    assert!(
        env_nonlin
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::UnsupportedCompletionClass.as_str())
    );
}

#[test]
fn path3_safe_scheme_established_refuted_dual_probe_and_guarded_tla() {
    let tmp = TempDir::new("path3");
    let schema = r#"
schema S version 1 {
  entity Counter "カウンタ" {
    val: Q "値";
  }
}
"#;
    let law_unguarded = r#"
law L using S {
  invariant required val_inv(c: Counter) {
    c.val == 5
  }
  operation step_add(c: Counter, d: Q) {
    c.val' = c.val + d;
  }
}
"#;
    let map = r#"
archmap M using S {
  origin o observed via static_analysis @ "counter.rs:1-5";
  snapshot s1 by o {
    subject ctr: Counter {
      val = 5;
    }
  }
}
"#;
    let ir_u = compile_inline(schema, law_unguarded, map);

    // Established when d = 0 (identity preserves val == 5 for all word lengths)
    let mut p_zero = BTreeMap::new();
    p_zero.insert("d".to_owned(), "0".to_owned());
    let (env_ok, ev_ok) = run_verify(
        &ir_u,
        Some(&tmp.path),
        &VerifyRequest {
            snapshot: Some("s1".to_owned()),
            targets: vec!["L.val_inv".to_owned()],
            all_words: true,
            entity: Some("Counter".to_owned()),
            param_vals: p_zero.clone(),
            dual_probe: false,
            ..VerifyRequest::default()
        },
        false,
        &Control::unlimited(),
    );
    assert_eq!(env_ok.verdict, Verdict::Established);
    assert_eq!(
        env_ok.proof_scope.as_ref().unwrap().backends_used,
        vec![BackendKind::SafeScheme]
    );
    assert!(ev_ok.certificates.contains_key("safe_scheme"));

    // Dual probe detects infinitesimal perturbation (+epsilon) on first-order c.val == 5 -> Refuted
    let (env_dual_first, _) = run_verify(
        &ir_u,
        Some(&tmp.path),
        &VerifyRequest {
            snapshot: Some("s1".to_owned()),
            targets: vec!["L.val_inv".to_owned()],
            all_words: true,
            entity: Some("Counter".to_owned()),
            param_vals: p_zero.clone(),
            dual_probe: true,
            ..VerifyRequest::default()
        },
        false,
        &Control::unlimited(),
    );
    assert_eq!(env_dual_first.verdict, Verdict::Refuted);

    // Double-root invariant (c.val - 5)^2 == 0 satisfies dual probe (epsilon^2 = 0) -> Established
    let law_double = r#"
law L using S {
  invariant required double_root(c: Counter) {
    (c.val - 5) * (c.val - 5) == 0
  }
  operation step_add(c: Counter, d: Q) {
    c.val' = c.val + d;
  }
}
"#;
    let ir_dbl = compile_inline(schema, law_double, map);
    let (env_dual_ok, _) = run_verify(
        &ir_dbl,
        Some(&tmp.path),
        &VerifyRequest {
            snapshot: Some("s1".to_owned()),
            targets: vec!["L.double_root".to_owned()],
            all_words: true,
            entity: Some("Counter".to_owned()),
            param_vals: p_zero,
            dual_probe: true,
            ..VerifyRequest::default()
        },
        false,
        &Control::unlimited(),
    );
    assert_eq!(env_dual_ok.verdict, Verdict::Established);

    // Refuted when d = 1 (shortest counterexample word breaks c.val == 5; reevaluation_verified == true)
    let mut p_one = BTreeMap::new();
    p_one.insert("d".to_owned(), "1".to_owned());
    let (env_bad, _) = run_verify(
        &ir_u,
        Some(&tmp.path),
        &VerifyRequest {
            snapshot: Some("s1".to_owned()),
            targets: vec!["L.val_inv".to_owned()],
            all_words: true,
            entity: Some("Counter".to_owned()),
            param_vals: p_one,
            ..VerifyRequest::default()
        },
        false,
        &Control::unlimited(),
    );
    assert_eq!(env_bad.verdict, Verdict::Refuted);
    assert_eq!(
        env_bad.proof_scope.as_ref().unwrap().backends_used,
        vec![BackendKind::SafeScheme]
    );
    assert!(env_bad.proof_scope.as_ref().unwrap().reevaluation_verified);

    // Guarded operation -> Undetermined(GuardedOperationRequiresModelCheck) + NextAction::RunTla
    let law_guarded = r#"
law L using S {
  invariant required val_inv(c: Counter) {
    c.val == 5
  }
  operation guarded_add(c: Counter, d: Q) when c.val >= 0 {
    c.val' = c.val + d;
  }
}
"#;
    let ir_g = compile_inline(schema, law_guarded, map);
    let (env_guard, _) = run_verify(
        &ir_g,
        Some(&tmp.path),
        &VerifyRequest {
            snapshot: Some("s1".to_owned()),
            targets: vec!["L.val_inv".to_owned()],
            all_words: true,
            entity: Some("Counter".to_owned()),
            ..VerifyRequest::default()
        },
        false,
        &Control::unlimited(),
    );
    assert_eq!(env_guard.verdict, Verdict::Undetermined);
    assert!(
        env_guard
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::GuardedOperationRequiresModelCheck.as_str())
    );
    assert!(
        env_guard
            .next_actions
            .iter()
            .any(|a| matches!(a, NextAction::RunTla { .. }))
    );
}

#[test]
fn path4_open_repair_refuted_feasible_ring_and_nonlinear() {
    let tmp = TempDir::new("path4");
    let schema_q = r#"
schema S version 1 {
  entity Cell "セル" {
    x: Q "値";
  }
}
"#;
    let map_q = r#"
archmap M using S {
  origin o observed via static_analysis @ "cell.rs:1-5";
  snapshot s1 by o {
    subject c1: Cell {
      x = 1;
    }
  }
}
"#;

    // 1. Impossible over Q -> Refuted with dual functional + reevaluation_verified
    let law_imposs = r#"
law L using S {
  expose obs(c: Cell) {
    reads c.x;
  }
  invariant required target_eq(c: Cell) {
    c.x == 10
  }
  change fixed_chg(c: Cell) cost 1 {
    fix c.x;
  }
}
"#;
    let ir_imposs = compile_inline(schema_q, law_imposs, map_q);
    let (env_imp, ev_imp) = run_verify(
        &ir_imposs,
        Some(&tmp.path),
        &VerifyRequest {
            snapshot: Some("s1".to_owned()),
            targets: vec!["L.target_eq".to_owned()],
            closed_scope: true,
            exposes: vec!["L.obs".to_owned()],
            change: Some("L.fixed_chg".to_owned()),
            ..VerifyRequest::default()
        },
        false,
        &Control::unlimited(),
    );
    assert_eq!(env_imp.verdict, Verdict::Refuted);
    assert_eq!(
        env_imp.proof_scope.as_ref().unwrap().backends_used,
        vec![BackendKind::OpenRepair]
    );
    assert!(env_imp.proof_scope.as_ref().unwrap().reevaluation_verified);
    assert!(ev_imp.certificates.contains_key("open_repair"));

    // 2. Feasible over Q -> Established
    let law_feas = r#"
law L using S {
  expose obs(c: Cell) {
    reads c.x;
  }
  invariant required target_eq(c: Cell) {
    c.x == 10
  }
  change allow_chg(c: Cell) cost 1 {
    allow c.x = 10 cost 1;
  }
}
"#;
    let ir_feas = compile_inline(schema_q, law_feas, map_q);
    let (env_feas, _) = run_verify(
        &ir_feas,
        Some(&tmp.path),
        &VerifyRequest {
            snapshot: Some("s1".to_owned()),
            targets: vec!["L.target_eq".to_owned()],
            closed_scope: true,
            exposes: vec!["L.obs".to_owned()],
            change: Some("L.allow_chg".to_owned()),
            ..VerifyRequest::default()
        },
        false,
        &Control::unlimited(),
    );
    assert_eq!(env_feas.verdict, Verdict::Established);
    assert_eq!(
        env_feas.proof_scope.as_ref().unwrap().backends_used,
        vec![BackendKind::OpenRepair]
    );

    // 3. Z coefficient ring -> Undetermined(UnsupportedCoeffRing)
    let schema_z = r#"
schema S version 1 {
  entity Cell "セル" {
    x: Z "整数";
  }
}
"#;
    let ir_z = compile_inline(schema_z, law_imposs, map_q);
    let (env_z, _) = run_verify(
        &ir_z,
        Some(&tmp.path),
        &VerifyRequest {
            snapshot: Some("s1".to_owned()),
            targets: vec!["L.target_eq".to_owned()],
            closed_scope: true,
            exposes: vec!["L.obs".to_owned()],
            change: Some("L.fixed_chg".to_owned()),
            ..VerifyRequest::default()
        },
        false,
        &Control::unlimited(),
    );
    assert_eq!(env_z.verdict, Verdict::Undetermined);
    assert!(
        env_z
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::UnsupportedCoeffRing.as_str())
    );

    // 4. Nonlinear invariant -> Undetermined(ApplicabilityConditionNotMet)
    let law_nonlin = r#"
law L using S {
  expose obs(c: Cell) {
    reads c.x;
  }
  invariant required target_sq(c: Cell) {
    c.x * c.x == 4
  }
  change fixed_chg(c: Cell) cost 1 {
    fix c.x;
  }
}
"#;
    let ir_nonlin = compile_inline(schema_q, law_nonlin, map_q);
    let (env_nl, _) = run_verify(
        &ir_nonlin,
        Some(&tmp.path),
        &VerifyRequest {
            snapshot: Some("s1".to_owned()),
            targets: vec!["L.target_sq".to_owned()],
            closed_scope: true,
            exposes: vec!["L.obs".to_owned()],
            change: Some("L.fixed_chg".to_owned()),
            ..VerifyRequest::default()
        },
        false,
        &Control::unlimited(),
    );
    assert_eq!(env_nl.verdict, Verdict::Undetermined);
    assert!(
        env_nl
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::ApplicabilityConditionNotMet.as_str())
    );
}

#[test]
fn cache_equivalence_and_cooperative_timeout_not_cached() {
    let tmp = TempDir::new("cache_ctrl");
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let ws_path =
        manifest_dir.join("../../../../docs/tool/archsig_v0_6_0_io/examples/archsig.workspace");
    let ir = lower_bundle(&load_workspace(&ws_path).unwrap(), None).unwrap();

    let req = VerifyRequest {
        snapshot: Some("v1".to_owned()),
        targets: vec!["BillingRules.non_negative_total".to_owned()],
        ..VerifyRequest::default()
    };

    // Cold run writes Stage-1 cache
    let (env_cold, _) = run_verify(&ir, Some(&tmp.path), &req, false, &Control::unlimited());
    // Cache hit run
    let (env_hit, _) = run_verify(&ir, Some(&tmp.path), &req, false, &Control::unlimited());
    // `--no-cache` run
    let (env_nocache, _) = run_verify(&ir, Some(&tmp.path), &req, true, &Control::unlimited());

    assert_eq!(
        env_cold.to_canonical_json_line(true),
        env_hit.to_canonical_json_line(true)
    );
    assert_eq!(
        env_hit.to_canonical_json_line(true),
        env_nocache.to_canonical_json_line(true)
    );
    if let Some(h) = &env_hit.handle {
        let _ = load_evidence(&tmp.path, h).unwrap();
    }

    // Timeout via cooperative Control (0ns -> triggers immediately on checkpoint)
    let tmp_int = TempDir::new("ctrl_int");
    let ctrl_timeout = Control::unlimited().with_timeout(Duration::from_nanos(1));
    std::thread::sleep(Duration::from_millis(5));
    let (env_int, _) = run_verify(&ir, Some(&tmp_int.path), &req, false, &ctrl_timeout);
    assert_eq!(env_int.verdict, Verdict::Interrupted);
    assert_eq!(env_int.interrupt_kind, Some(InterruptKind::Timeout));
    assert_eq!(
        resolve_exit_code(env_int.verdict, env_int.interrupt_kind).unwrap(),
        124
    );

    // Ensure Interrupted result was NOT cached into Stage-1 cache
    let (env_after, _) = run_verify(&ir, Some(&tmp_int.path), &req, false, &Control::unlimited());
    assert_eq!(env_after.verdict, Verdict::Established);
}
