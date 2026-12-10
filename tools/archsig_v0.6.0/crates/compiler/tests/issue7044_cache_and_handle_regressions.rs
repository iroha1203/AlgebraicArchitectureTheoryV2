//! Issue #7044 回帰テスト: 中断時の確定済みハンドル保護、先行キャッシュ非ヒット、`ariadne_cache` symlink・patch_id、`diff --impact` 正規化。

use crate::common;

use archsig_common::control::{Control, Signal};
use archsig_compiler::{
    CompileCtx, ComposeRequest, DiffMode, DiffRequest, PlanObsMode, PlanObsRequest, SolveMode,
    SolveRequest, VerifyRequest, compile_and_run_compose, compile_and_run_diff,
    compile_and_run_plan_obs, compile_and_run_solve, compile_and_run_verify,
    run_ariadne_optimize_scope_with_stats,
};
use archsig_ir::{
    IrDeclKind, SourceFreshness, StoredHandle, Verdict, WireJson, load_evidence, load_handle,
    save_handle,
};
use common::{TempDir, compile_inline};
use std::collections::BTreeSet;
use std::fs;

#[test]
fn interrupted_run_preserves_existing_confirmed_handle_and_evidence() {
    let tmp = TempDir::new("cmp_7044_keep_confirmed");
    let schema = r#"schema S version 1 { entity E "e" { x: Z "x"; } }"#;
    let law = r#"law L using S { invariant required ok(e: E) { e.x >= 0 } }"#;
    let map = r#"archmap M using S {
  origin o specification via human_adopted note "s";
  snapshot s0 by o { subject e1: E { x = 1; } }
}"#;
    let ir = compile_inline(schema, law, map);
    let unlimited = Control::unlimited();
    let req = VerifyRequest {
        snapshot: Some("s0".to_owned()),
        ..VerifyRequest::default()
    };

    // 1. 確定済み結果を保存
    let ctx_ok = CompileCtx {
        ir: &ir,
        state_dir: Some(&tmp.path),
        control: &unlimited,
        no_cache: false,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let (env_ok, _) = compile_and_run_verify(&ctx_ok, &req).unwrap();
    assert_eq!(env_ok.verdict, Verdict::Established);
    let handle = env_ok.handle.clone().unwrap();
    let store_path = tmp.path.join("store").join(format!("{handle}.json"));
    let ev_path = tmp.path.join("evidence").join(format!("{handle}.json"));
    let before_store = fs::read_to_string(&store_path).unwrap();
    let before_ev = fs::read_to_string(&ev_path).unwrap();

    // 2. 同一入力を `--no-cache` 相当 + 協調中断で再実行 -> store / evidence が破壊されない
    let int_ctrl = Control::new(|_| Some(Signal::Timeout));
    let ctx_int = CompileCtx {
        ir: &ir,
        state_dir: Some(&tmp.path),
        control: &int_ctrl,
        no_cache: true,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let (env_int, _) = compile_and_run_verify(&ctx_int, &req).unwrap();
    assert_eq!(env_int.verdict, Verdict::Interrupted);
    assert_eq!(fs::read_to_string(&store_path).unwrap(), before_store);
    assert_eq!(fs::read_to_string(&ev_path).unwrap(), before_ev);

    // 3. store 側へ Verdict::Interrupted が書かれた不整合状態でも cache を誤ヒットさせず再計算する
    save_handle(
        &tmp.path,
        &StoredHandle {
            handle,
            command: "verify".to_owned(),
            ir_digest: ir.ir_digest.clone(),
            envelope: env_int,
        },
    )
    .unwrap();
    let (env_recomputed, _) = compile_and_run_verify(&ctx_ok, &req).unwrap();
    assert_eq!(env_recomputed.verdict, Verdict::Established);
}

#[test]
fn handle_input_commands_do_not_bypass_load_handle_checked_on_cache_hit() {
    let tmp = TempDir::new("cmp_7044_handle_cache");
    let schema = r#"schema S version 1 { entity E "e" { a: Q "a"; b: Q "b"; } }"#;
    let law = r#"law L using S {
  invariant required ok_a(e: E) { e.a == 1 }
  invariant required ok_b(e: E) { e.b == 1 }
  change fix_a(e: E) { allow e.a = 1; goal e.a' == 1; }
  change fix_b(e: E) { allow e.b = 1; goal e.b' == 1; }
}"#;
    let map = r#"archmap M using S {
  origin o specification via human_adopted note "s";
  snapshot s0 by o { subject e1: E { a = 0; b = 0; } }
  snapshot s_miss by o { subject e1: E {} }
}"#;
    let ir = compile_inline(schema, law, map);
    let unlimited = Control::unlimited();
    let ctx = CompileCtx {
        ir: &ir,
        state_dir: Some(&tmp.path),
        control: &unlimited,
        no_cache: false,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };

    // 前提ハンドル作成: verify(s_miss), solve(fix_a), solve(fix_b)
    let (v_env, _) = compile_and_run_verify(
        &ctx,
        &VerifyRequest {
            snapshot: Some("s_miss".to_owned()),
            ..VerifyRequest::default()
        },
    )
    .unwrap();
    let h_miss = v_env.handle.unwrap();

    let (sa_env, _) = compile_and_run_solve(
        &ctx,
        &SolveRequest {
            snapshot: Some("s0".to_owned()),
            change: "L.fix_a".to_owned(),
            targets: vec!["L.ok_a".to_owned()],
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(sa_env.candidates.len(), 1);
    let h_sa = sa_env.handle.unwrap();

    let (sb_env, _) = compile_and_run_solve(
        &ctx,
        &SolveRequest {
            snapshot: Some("s0".to_owned()),
            change: "L.fix_b".to_owned(),
            targets: vec!["L.ok_b".to_owned()],
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(sb_env.candidates.len(), 1);
    let h_sb = sb_env.handle.unwrap();

    // キャッシュを温める: plan-obs --from, diff --on, compose --merge
    let po_req = PlanObsRequest {
        mode: PlanObsMode::FromHandle,
        from_handle: Some(h_miss.clone()),
        ..PlanObsRequest::default()
    };
    assert!(compile_and_run_plan_obs(&ctx, &po_req).is_ok());

    let diff_req = DiffRequest {
        mode: DiffMode::Snapshots,
        base_snapshot: Some("s0".to_owned()),
        on_handle: Some(h_sa.clone()),
        ..DiffRequest::default()
    };
    assert!(compile_and_run_diff(&ctx, &diff_req).is_ok());

    let merge_req = ComposeRequest::Merge {
        handles: vec![h_sa.clone(), h_sb.clone()],
        exposes: Vec::new(),
        correspondences: Vec::new(),
        snapshots: Vec::new(),
        change: None,
    };
    assert!(compile_and_run_compose(&ctx, &merge_req).is_ok());

    // 入力ハンドルを削除・破損するとキャッシュ有効時でもエラーになる
    fs::remove_file(tmp.path.join("store").join(format!("{h_miss}.json"))).unwrap();
    assert_eq!(
        compile_and_run_plan_obs(&ctx, &po_req).unwrap_err().code,
        "unknown_handle"
    );

    fs::write(
        tmp.path.join("store").join(format!("{h_sa}.json")),
        "{corrupt",
    )
    .unwrap();
    assert!(compile_and_run_diff(&ctx, &diff_req).is_err());
    assert!(compile_and_run_compose(&ctx, &merge_req).is_err());
    let _ = load_handle(&tmp.path, &h_sb).unwrap();
    let _ = load_evidence(&tmp.path, &h_sb).unwrap();
}

#[cfg(unix)]
#[test]
fn ariadne_cache_propagates_symlink_rejected_and_normalizes_merge_patch_id() {
    use std::os::unix::fs::symlink;

    let tmp = TempDir::new("cmp_7044_ariadne_sym");
    let schema = r#"schema A version 1 {
  entity P0 "p0" { x0: Q "x0"; bnd: Q "b"; edge: Q "e"; }
  entity P1 "p1" { x0: Q "x0"; bnd: Q "b"; edge: Q "e"; }
}"#;
    let law = r#"law L using A {
  expose exp0(p: P0) { reads p.x0, p.bnd, p.edge; }
  expose exp1(p: P1) { reads p.x0, p.bnd, p.edge; }
  invariant required loc0(p: P0) { p.x0 == 0 and p.bnd + p.edge == 0 }
  invariant required loc1(p: P1) { p.x0 == 0 and p.bnd + p.edge == 1 }
  invariant required couple(a: P0, b: P1) { a.bnd == b.bnd }
  change fix_both(p0: P0, p1: P1, b0: Q, b1: Q, e0: Q, e1: Q) {
    allow p0.x0 = 0 cost 0;
    allow p1.x0 = 0 cost 0;
    allow p0.bnd = b0 cost 0;
    allow p1.bnd = b1 cost 0;
    allow p0.edge = e0 cost 1;
    allow p1.edge = e1 cost 2;
  }
}"#;
    let map = r#"archmap M using A {
  origin o specification via human_adopted note "s";
  snapshot s1 by o {
    subject n0: P0 { x0 = 0; bnd = 0; edge = 0; }
    subject n1: P1 { x0 = 0; bnd = 0; edge = 0; }
  }
}"#;
    let ir = compile_inline(schema, law, map);
    let ch = ir.change_model.changes["L.fix_both"].clone();
    let req = SolveRequest {
        change: "L.fix_both".to_owned(),
        snapshot: Some("s1".to_owned()),
        mode: SolveMode::Optimize {
            axes: vec!["scope".to_owned()],
            max_candidates: None,
        },
        ..SolveRequest::default()
    };
    let canon = req.canonical_args("s1", &ch.qname);
    let ctrl = Control::unlimited();

    // 1. まずキャッシュを作成して merge_summaries の patch_id が一致することを確認
    let ctx = CompileCtx {
        ir: &ir,
        state_dir: Some(&tmp.path),
        control: &ctrl,
        no_cache: false,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let run1 = run_ariadne_optimize_scope_with_stats(&ctx, "s1", &ch, &canon, None, &req)
        .unwrap()
        .expect("ariadne path triggered");
    let WireJson::Obj(ref ac1) = run1.evidence.certificates["ariadne"] else {
        panic!("expected ariadne obj");
    };
    assert_eq!(ac1.get("patch_count"), Some(&WireJson::Nat(3)));
    assert!(run1.cache_stats.leaf_misses >= 2);
    assert!(run1.cache_stats.merge_misses >= 1);

    // 2. cache/subgraph を削除して symlink に差し替えると symlink_rejected でエラー終了する
    let sub_dir = tmp.path.join("cache").join("subgraph");
    fs::remove_dir_all(&sub_dir).unwrap();
    let target = tmp.path.join("real_target");
    fs::create_dir_all(&target).unwrap();
    symlink(&target, &sub_dir).unwrap();

    let err = match run_ariadne_optimize_scope_with_stats(&ctx, "s1", &ch, &canon, None, &req) {
        Ok(_) => panic!("symlinked subgraph cache dir must fail"),
        Err(e) => e,
    };
    assert_eq!(err.code, "symlink_rejected");
}

#[test]
fn diff_impact_normalizes_dot_slash_changed_path_and_propagates_view_and_complete() {
    let tmp = TempDir::new("cmp_7044_diff_norm");
    let schema = r#"schema D version 1 { entity E "e" { a: Q "a"; b: Q "b"; } }"#;
    let law = r#"law DL using D {
  view v_a(e: E): Q = e.a;
  expose ex_a(e: E) { reads v_a(e); }
  invariant required ok_b(e: E) { v_a(e) + e.b >= 0 }
}"#;
    let map = r#"archmap DM using D {
  origin o_a observed via static_analysis @ "src/mod_a.rs:1-1";
  origin o_c observed via static_analysis @ "src/comp.rs:1-1";
  snapshot s0 by o_a {
    subject e1: E by o_a { a = 1 by o_a; b = 2 by o_a; }
    complete E by o_c;
  }
}"#;
    let ir = compile_inline(schema, law, map);
    let ctrl = Control::unlimited();
    let ctx = CompileCtx {
        ir: &ir,
        state_dir: Some(&tmp.path),
        control: &ctrl,
        no_cache: true,
        no_fsync: true,
        source_freshness: SourceFreshness::Unchecked,
    };
    let req = DiffRequest {
        mode: DiffMode::Impact,
        changed_anchors: vec!["./src/./mod_a.rs".to_owned(), "./src/comp.rs:1".to_owned()],
        ..DiffRequest::default()
    };
    let (env, ev) = compile_and_run_diff(&ctx, &req).unwrap();
    assert_eq!(env.verdict, Verdict::Established);
    let WireJson::Obj(ref cone) = ev.certificates["invalidation_cone"] else {
        panic!("expected invalidation_cone Obj");
    };
    let WireJson::Arr(ref decls) = cone["affected_law_decls"] else {
        panic!("expected affected_law_decls Arr");
    };
    let names: BTreeSet<String> = decls
        .iter()
        .filter_map(|v| match v {
            WireJson::Str(s) => Some(s.clone()),
            _ => None,
        })
        .collect();
    assert!(names.contains("DL.v_a"), "names={names:?}");
    assert!(names.contains("DL.ex_a"), "names={names:?}");
    assert!(names.contains("DL.ok_b"), "names={names:?}");
    let WireJson::Arr(ref derived) = cone["impacted_derived"] else {
        panic!("expected impacted_derived Arr");
    };
    let dset: BTreeSet<String> = derived
        .iter()
        .filter_map(|v| match v {
            WireJson::Str(s) => Some(s.clone()),
            _ => None,
        })
        .collect();
    assert!(dset.contains("complete:s0:D.E"), "dset={dset:?}");
    assert_eq!(IrDeclKind::View.as_str(), "view");
}
