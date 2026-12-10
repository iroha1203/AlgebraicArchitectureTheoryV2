//! Issue #7043 回帰テスト: Ariadne 経路・`tor1_diag` における TLS 実行文脈・協調中断・非キャッシュ検証。

use crate::common;

use archsig_common::control::{Checkpoint, Control, Signal};
use archsig_compiler::{
    CompileCtx, PlanObsMode, PlanObsRequest, SolveMode, SolveRequest, VerifyMode, VerifyRequest,
    compile_and_run_plan_obs, compile_and_run_solve, compile_and_run_verify,
    run_ariadne_optimize_scope_with_stats,
};
use archsig_ir::{InterruptKind, SourceFreshness, Verdict};
use common::{TempDir, compile_inline};
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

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
