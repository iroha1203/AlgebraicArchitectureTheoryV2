//! Issue #6931: コンパイラ統合テスト
//! - 12 パッチ結合単一連結成分でのアリアドネ局所消去・極小範囲・第 2 段 DAG キャッシュ再利用・`--no-cache` 1 バイト一致
//! - `compose --migrate` / `solve --diagnose` における反復塔 Mittag-Leffler / `lim^1` 大域整合判定

use crate::common;

use archsig_common::control::Control;
use archsig_compiler::{
    CompileCtx, ComposeRequest, SolveMode, SolveRequest, compile_and_run_compose,
    compile_and_run_solve, run_ariadne_optimize_scope_with_stats,
};
use archsig_ir::{
    BackendKind, SourceFreshness, Verdict, WireJson, WireJsonExt, validate_finding_detail,
};
use common::{TempDir, compile_inline};
use std::collections::BTreeSet;
use std::fmt::Write as _;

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
            bindings: chain_bindings,
            mode: SolveMode::Standard {
                diagnose: true,
                rational_relax: false,
                max_candidates: None,
            },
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
            bindings: b_bnd,
            mode: SolveMode::Standard {
                diagnose: true,
                rational_relax: false,
                max_candidates: None,
            },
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
            bindings: b_cyc,
            mode: SolveMode::Standard {
                diagnose: true,
                rational_relax: false,
                max_candidates: None,
            },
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
