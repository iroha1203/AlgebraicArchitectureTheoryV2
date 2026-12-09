//! Issue #7043 回帰テスト: Ariadne 経路・`tor1_diag` における TLS 実行文脈・協調中断・非キャッシュ検証。

mod common;

use archsig_common::control::{Checkpoint, Control, Signal};
use archsig_compiler::{
    CompileCtx, SolveRequest, compile_and_run_solve, run_ariadne_optimize_scope_with_stats,
};
use archsig_ir::{InterruptKind, SourceFreshness, Verdict};
use common::{TempDir, compile_inline};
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
        if i == 0 && with_candidate_edge {
            let _ = writeln!(
                law,
                "  invariant required loc_{i}(p: P{i}) {{ p.x0 - p.bnd == 0 and p.x1 - p.x0 - p.edge == 0 and p.x1 == {rhs_const} }}"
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
    law.push_str("    ve_0: Q\n  ) {\n");
    for i in 0..4 {
        let _ = writeln!(law, "    allow p{i}.x0 = v{i}_0 cost 0;");
        let _ = writeln!(law, "    allow p{i}.x1 = v{i}_1 cost 0;");
        let _ = writeln!(law, "    allow p{i}.bnd = vb_{i} cost 0;");
    }
    let e_cost = if with_candidate_edge { 2 } else { 0 };
    let _ = writeln!(law, "    allow p0.edge = ve_0 cost {e_cost};");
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

fn interrupt_on_second_work() -> Control {
    let hits = Arc::new(AtomicUsize::new(0));
    Control::new(move |pt| {
        if pt == Checkpoint::Work && hits.fetch_add(1, Ordering::SeqCst) >= 1 {
            Some(Signal::Timeout)
        } else {
            None
        }
    })
}

#[test]
fn ariadne_cancel_returns_interrupted_exit_124_and_never_caches() {
    let tmp = TempDir::new("i7043_ariadne_cancel");
    let (s, l, m) = build_ariadne_problem(false, 2);
    let ir = compile_inline(&s, &l, &m);
    let req = SolveRequest {
        change: "L7043.fix_all".to_owned(),
        snapshot: Some("s1".to_owned()),
        ..SolveRequest::default()
    };

    let cancel_ctl = interrupt_on_second_work();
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

    // 直後に正常 Control で再実行すると、キャッシュに中断結果が残っておらず Established になる
    let ok_ctl = Control::unlimited();
    let ctx_ok = CompileCtx {
        ir: &ir,
        state_dir: Some(&tmp.path),
        control: &ok_ctl,
        no_cache: false,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let (env_ok, _) = compile_and_run_solve(&ctx_ok, &req).unwrap();
    assert_eq!(env_ok.verdict, Verdict::Established);
    assert_eq!(env_ok.exit_code, 0);
}

#[test]
fn ariadne_optimize_scope_and_diagnose_honor_cancel_and_limits() {
    let tmp = TempDir::new("i7043_ariadne_opt");
    let (s, l, m) = build_ariadne_problem(true, 1025);
    let mut ir = compile_inline(&s, &l, &m);
    let ch = ir.change_model.changes["L7043.fix_all"].clone();
    let req_opt = SolveRequest {
        change: "L7043.fix_all".to_owned(),
        snapshot: Some("s1".to_owned()),
        optimize: vec!["scope".to_owned()],
        diagnose: true,
        ..SolveRequest::default()
    };
    let canon = req_opt.canonical_args("s1", &ch.qname);

    // 1. optimize=scope 経路でのキャンセルが Interrupted (exit 124) になる
    let cancel_ctl = interrupt_on_second_work();
    let ctx_cancel = CompileCtx {
        ir: &ir,
        state_dir: Some(&tmp.path),
        control: &cancel_ctl,
        no_cache: false,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let opt_run = run_ariadne_optimize_scope_with_stats(&ctx_cancel, "s1", &ch, &canon, None, &req_opt)
        .unwrap()
        .expect("Ariadne optimize scope must handle cancellation directly");
    assert_eq!(opt_run.envelope.verdict, Verdict::Interrupted);
    assert_eq!(opt_run.envelope.exit_code, 124);

    // 2. カスタム limits (max_bigint_bits = 1) が Ariadne TLS RUN_CONTEXT を通じて効く
    ir.limits.max_bigint_bits = 1;
    let ok_ctl = Control::unlimited();
    let ctx_lim = CompileCtx {
        ir: &ir,
        state_dir: Some(&tmp.path),
        control: &ok_ctl,
        no_cache: true,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let lim_run = run_ariadne_optimize_scope_with_stats(&ctx_lim, "s1", &ch, &canon, None, &req_opt)
        .unwrap()
        .expect("Ariadne optimize scope must surface TLS limit exceeded");
    assert_eq!(lim_run.envelope.verdict, Verdict::Undetermined);
    assert!(
        lim_run
            .envelope
            .findings
            .iter()
            .any(|f| f.code.contains("resource_limit_exceeded")),
        "expected resource_limit_exceeded finding, got {:?}",
        lim_run.envelope.findings
    );
}
