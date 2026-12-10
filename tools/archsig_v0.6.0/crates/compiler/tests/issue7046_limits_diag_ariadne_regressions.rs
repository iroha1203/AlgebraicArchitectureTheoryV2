//! Issue #7046 コンパイラ回帰テスト: 50 種上限検出・クランプ撤廃・UnsupportedCoeffRing・`--merge`・location 付与・Ariadne 診断・Affine hint。

use crate::common;

use archsig_common::control::Control;
use archsig_compiler::{
    CompileCtx, ComposeRequest, DiffMode, DiffRequest, SolveMode, SolveRequest, TriageRequest,
    VerifyMode, VerifyRequest, compile_and_run_compose, compile_and_run_diff,
    compile_and_run_solve, compile_and_run_triage, compile_and_run_verify,
};
use archsig_ir::{NextAction, SourceFreshness, UndeterminedCode, Verdict, WireJson, WireJsonExt};
use common::compile_inline;
use std::fmt::Write as _;

#[test]
fn issue7046_limits_no_clamps_and_unsupported_coeff_ring() {
    let schema = r#"
schema LimS version 1 {
  data Mode "mode" { A "a"; B "b"; }
  entity Node "node" {
    m: Mode "m";
    z: Z "z";
    miss: Mode "miss";
  }
}
"#;
    let law = r#"
law LimL using LimS {
  invariant required ok_m(n: Node) { n.m != Mode.B and n.miss != Mode.B }
  operation inc(n: Node) {
    n.z' = n.z + 1;
  }
  change fix_n(n: Node, x: Z) {
    allow n.z = x cost 1;
    allow n.m = Mode.A cost 1;
  }
}
"#;
    let map = r#"
archmap LimM using LimS {
  origin o1 observed via static_analysis @ "src/lim.rs:10";
  snapshot s0 by o1 {
    subject n1: Node { m = Mode.B; z = 1; }
    subject n2: Node { m = Mode.B; z = 2; }
  }
}
"#;
    let mut ir = compile_inline(schema, law, map);

    // 1. max_enum_points = 1 が旧 `.max(16)` クランプで握りつぶされず ResourceLimitExceeded + limit_name が出ること
    ir.limits.max_enum_points = 1;
    let ctl = Control::unlimited();
    let ctx = CompileCtx {
        ir: &ir,
        state_dir: None,
        control: &ctl,
        no_cache: true,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let s_req = SolveRequest {
        change: "LimL.fix_n".to_owned(),
        snapshot: Some("s0".to_owned()),
        ..SolveRequest::default()
    };
    let (s_env, _) = compile_and_run_solve(&ctx, &s_req).unwrap();
    assert_eq!(s_env.verdict, Verdict::Undetermined);
    assert_eq!(s_env.findings[0].code, "resource_limit_exceeded");
    assert_eq!(
        s_env.findings[0]
            .detail
            .as_obj("d")
            .unwrap()
            .get("limit_name"),
        Some(&WireJson::Str("max_enum_points".to_owned()))
    );
    assert!(matches!(
        s_env.next_actions.first(),
        Some(NextAction::AdjustLimit { limit_name, current: 1, .. }) if limit_name == "max_enum_points"
    ));

    // 2. partial verify で max_completions = 1 -> limit_name == "max_completions"
    let map_part = r#"
archmap LimM using LimS {
  origin o1 observed via static_analysis @ "src/lim.rs:10";
  snapshot s0 by o1 {
    subject n1: Node { m = Mode.A; z = 1; }
    subject n2: Node { m = Mode.A; z = 2; }
  }
}
"#;
    let mut ir_part = compile_inline(schema, law, map_part);
    ir_part.limits.max_completions = 1;
    let ctx_part = CompileCtx {
        ir: &ir_part,
        state_dir: None,
        control: &ctl,
        no_cache: true,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let v_part_req = VerifyRequest {
        snapshot: Some("s0".to_owned()),
        ..VerifyRequest::default()
    };
    let (v_part_env, _) = compile_and_run_verify(&ctx_part, &v_part_req).unwrap();
    assert_eq!(v_part_env.verdict, Verdict::Undetermined);
    assert_eq!(v_part_env.findings[0].code, "resource_limit_exceeded");
    assert_eq!(
        v_part_env.findings[0]
            .detail
            .as_obj("d")
            .unwrap()
            .get("limit_name"),
        Some(&WireJson::Str("max_completions".to_owned()))
    );
    assert!(!v_part_env.next_actions.is_empty());

    // 3. safe_scheme verify で混在係数環 (Z と Fp) -> UnsupportedCoeffRing + 非空 next_actions
    let mixed_schema = r#"
schema MixS version 1 {
  entity Pair "pair" {
    a: Z "a";
    b: Fp(5) "b";
  }
}
"#;
    let mixed_law = r#"
law MixL using MixS {
  invariant required eq_zero(p: Pair) { p.a == 0 and p.b == p.b }
  operation bump(p: Pair) {
    p.a' = p.a + 1;
  }
}
"#;
    let mixed_map = r#"
archmap MixM using MixS {
  origin o1 observed via static_analysis @ "src/mix.rs:1";
  snapshot s0 by o1 {
    subject p1: Pair { a = 0; b = 0 mod 5; }
  }
}
"#;
    let ir_mix = compile_inline(mixed_schema, mixed_law, mixed_map);
    let ctx_mix = CompileCtx {
        ir: &ir_mix,
        state_dir: None,
        control: &ctl,
        no_cache: true,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let (v_mix_env, _) = compile_and_run_verify(
        &ctx_mix,
        &VerifyRequest {
            snapshot: Some("s0".to_owned()),
            mode: VerifyMode::SafeScheme {
                entity: None,
                param_vals: std::collections::BTreeMap::new(),
                dual_probe: false,
            },
            ..VerifyRequest::default()
        },
    )
    .unwrap();
    assert_eq!(v_mix_env.verdict, Verdict::Undetermined);
    assert_eq!(
        v_mix_env.findings[0].code,
        UndeterminedCode::UnsupportedCoeffRing.as_str()
    );
    assert!(!v_mix_env.next_actions.is_empty());
}

#[test]
fn issue7046_compose_merge_flag_and_provenance_locations() {
    // diff --impact で locations と decl_kind が設定され、Debug 名を出さないこと
    let schema = r#"
schema LocS version 1 {
  entity Box "b" { x: Z "x"; }
}
"#;
    let law = r#"
law LocL using LocS {
  invariant required pos(b: Box) { b.x >= 0 }
}
"#;
    let map = r#"
archmap LocM using LocS {
  origin o1 observed via static_analysis @ "src/box.rs:12";
  snapshot s0 by o1 {
    subject b1: Box { x = 1; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctl = Control::unlimited();
    let ctx = CompileCtx {
        ir: &ir,
        state_dir: None,
        control: &ctl,
        no_cache: true,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let (d_env, _) = compile_and_run_diff(
        &ctx,
        &DiffRequest {
            mode: DiffMode::Impact,
            changed_anchors: vec!["src/box.rs".to_owned()],
            ..DiffRequest::default()
        },
    )
    .unwrap();
    assert_eq!(d_env.verdict, Verdict::Established);
    assert!(!d_env.findings.is_empty());
    assert!(
        d_env.findings.iter().any(|f| !f.locations.is_empty()),
        "diff --impact findings must populate locations: {:?}",
        d_env.findings
    );
    assert_eq!(
        d_env.findings[0]
            .detail
            .as_obj("d")
            .unwrap()
            .get("decl_kind"),
        Some(&WireJson::Str("invariant".to_owned()))
    );

    // triage --aliases の分離文脈でも location が付くこと（Setting 17.5 context_closed）
    let t_schema = r#"
schema AliS version 1 {
  entity Leaf "lf" { tag: Z "tag"; }
  entity Node "nd" { tag: Z "tag"; next: Ref<Leaf> "next"; }
}
"#;
    let t_law = r#"
law AliL using AliS {
  invariant required pos_tag(n: Node) { n.tag >= 0 }
}
"#;
    let t_map = r#"
archmap AliM using AliS {
  origin o1 observed via static_analysis @ "src/ali.rs:4";
  snapshot s0 by o1 {
    subject a: Leaf { tag = 10; }
    subject b: Leaf { tag = 20; }
    subject n1: Node { tag = 1; next = @s0/a; }
    subject n2: Node { tag = 1; next = @s0/b; }
  }
}
"#;
    let ir_t = compile_inline(t_schema, t_law, t_map);
    let ctx_t = CompileCtx {
        ir: &ir_t,
        state_dir: None,
        control: &ctl,
        no_cache: true,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let (t_env, _) = compile_and_run_triage(
        &ctx_t,
        &TriageRequest {
            snapshot: Some("s0".to_owned()),
            aliases: true,
            context_closed: true,
            ..TriageRequest::default()
        },
    )
    .unwrap();
    let sep_f = t_env
        .findings
        .iter()
        .find(|f| f.code == "separating_context")
        .expect("separating_context finding expected");
    assert!(!sep_f.locations.is_empty());

    // compose holonomy/H^2 obstruction の next_action が `--merge`（`--mode merge` ではない）であること
    let hol_schema = r#"
schema HolS version 1 {
  entity P "p" {
    role: Text "role";
    bit: Z "bit";
  }
}
"#;
    let hol_law = r#"
law HolL using HolS {
  operation fwd(p: P) when p.role == "primary" {
    p.role' = "standby";
  }
  operation bwd(p: P) when p.role == "standby" {
    p.role' = "primary";
    p.bit' = 1 - p.bit;
  }
  correspondence c_sym(a: P -> b: P) {
    map a.role -> b.role;
    map a.bit -> b.bit;
    symmetry swap {
      primary -> standby;
      standby -> primary;
      fwd -> bwd;
      bwd -> fwd;
    }
  }
}
"#;
    let hol_map = r#"
archmap HolM using HolS {
  origin o1 observed via static_analysis @ "src/hol.rs:1";
  snapshot v_ok by o1 {
    subject n0: P { role = "primary"; bit = 0; }
    subject n1: P { role = "primary"; bit = 1; }
  }
}
"#;
    let ir_h = compile_inline(hol_schema, hol_law, hol_map);
    let ctx_h = CompileCtx {
        ir: &ir_h,
        state_dir: None,
        control: &ctl,
        no_cache: true,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let c_req = ComposeRequest::Merge {
        handles: Vec::new(),
        exposes: Vec::new(),
        correspondences: vec!["HolL.c_sym".to_owned()],
        snapshots: vec!["v_ok".to_owned()],
        change: None,
    };
    let (c_env, _) = compile_and_run_compose(&ctx_h, &c_req).unwrap();
    assert_eq!(c_env.verdict, Verdict::Refuted);
    for na in &c_env.next_actions {
        if let NextAction::RunCommand { command, .. } = na {
            assert!(
                !command.contains("--mode merge"),
                "legacy `--mode merge` must not be emitted: {command}"
            );
        }
    }
}

#[test]
fn issue7046_ariadne_refuted_witness_dual_diagnose_and_affine_baseline_hint() {
    // 1. Ariadne dual-scope --diagnose（tor1_diag 連携）+ Ariadne Refuted empty_witness
    let mut schema = String::from("schema A7046 version 1 {\n");
    for i in 0..3 {
        let _ = writeln!(
            schema,
            "  entity P{i} \"p{i}\" {{ x0: Q \"x0\"; bnd: Q \"b\"; edge: Q \"e\"; }}"
        );
    }
    schema.push_str("}\n");

    let mut law_diag = String::from("law L7046 using A7046 {\n");
    for i in 0..3 {
        let _ = writeln!(
            law_diag,
            "  expose exp_{i}(p: P{i}) {{ reads p.x0, p.bnd, p.edge; }}"
        );
        if i == 0 {
            let _ = writeln!(
                law_diag,
                "  invariant required loc_{i}(p: P{i}) {{ p.x0 == 0 and p.bnd + p.edge == 1 }}"
            );
        } else {
            let _ = writeln!(
                law_diag,
                "  invariant required loc_{i}(p: P{i}) {{ p.x0 == 0 and p.bnd == 0 }}"
            );
        }
        if i + 1 < 3 {
            let next = i + 1;
            let _ = writeln!(
                law_diag,
                "  invariant required couple_{i}(a: P{i}, b: P{next}) {{ a.bnd == b.bnd }}"
            );
        }
    }
    law_diag.push_str("  change fix_all(\n");
    for i in 0..3 {
        let _ = writeln!(law_diag, "    p{i}: P{i}, v{i}_0: Q, vb_{i}: Q,");
    }
    law_diag.push_str("    ve_0: Q\n  ) {\n");
    for i in 0..3 {
        let _ = writeln!(law_diag, "    allow p{i}.x0 = v{i}_0 cost 0;");
        let _ = writeln!(law_diag, "    allow p{i}.bnd = vb_{i} cost 0;");
    }
    law_diag.push_str("    allow p0.edge = ve_0 cost 2;\n  }\n}\n");

    let mut map = String::from(
        "archmap M7046 using A7046 {\n  origin o observed via static_analysis @ \"src/a.rs:1\";\n  snapshot s1 by o {\n",
    );
    for i in 0..3 {
        let _ = writeln!(
            map,
            "    subject n{i}: P{i} {{ x0 = 0; bnd = 0; edge = 0; }}"
        );
    }
    map.push_str("  }\n}\n");

    let ir_diag = compile_inline(&schema, &law_diag, &map);
    let ctl = Control::unlimited();
    let ctx_diag = CompileCtx {
        ir: &ir_diag,
        state_dir: None,
        control: &ctl,
        no_cache: true,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let (env_diag, ev_diag) = compile_and_run_solve(
        &ctx_diag,
        &SolveRequest {
            change: "L7046.fix_all".to_owned(),
            snapshot: Some("s1".to_owned()),
            mode: SolveMode::Standard {
                diagnose: true,
                rational_relax: false,
                max_candidates: None,
            },
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(env_diag.verdict, Verdict::Established);
    assert!(ev_diag.certificates.contains_key("ariadne"));
    assert!(
        ev_diag.certificates.contains_key("derived_tor1"),
        "Ariadne dual --diagnose must emit derived_tor1 certificate, got keys: {:?}",
        ev_diag.certificates.keys().collect::<Vec<_>>()
    );

    // 不整合（Refuted）な Ariadne 問題で empty_witness が埋まること
    let law_refuted = law_diag.replace(
        "  invariant required loc_0(p: P0) { p.x0 == 0 and p.bnd + p.edge == 1 }\n",
        "  invariant required loc_0(p: P0) { p.x0 == 0 and p.x0 == 1 }\n",
    );
    let ir_ref = compile_inline(&schema, &law_refuted, &map);
    let ctx_ref = CompileCtx {
        ir: &ir_ref,
        state_dir: None,
        control: &ctl,
        no_cache: true,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let (env_ref, ev_ref) = compile_and_run_solve(
        &ctx_ref,
        &SolveRequest {
            change: "L7046.fix_all".to_owned(),
            snapshot: Some("s1".to_owned()),
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(env_ref.verdict, Verdict::Refuted);
    assert!(ev_ref.certificates.contains_key("ariadne"));
    assert!(
        ev_ref.certificates.contains_key("empty_witness"),
        "Ariadne Refuted must attach empty_witness, got keys: {:?}",
        ev_ref.certificates.keys().collect::<Vec<_>>()
    );

    // 2. Affine baseline hint: Z および Q で真に非線形な系（c.x * c.x == 100）を経由して
    //    `algebraic_advanced::try_hensel_newton_solve` -> `extract_baseline_hint_{z,q}` に到達させる
    let aff_schema = r#"
schema AffS version 1 {
  entity CellZ "cz" { x: Z "x"; }
  entity CellQ "cq" { x: Q "x"; }
}
"#;
    let aff_law = r#"
law AffL using AffS {
  invariant required sq_z(c: CellZ) { c.x * c.x == 100 }
  invariant required sq_q(c: CellQ) { c.x * c.x == 100 }
  change nudge_z_aff(c: CellZ, dx: Z) {
    allow c.x = dx + 3 cost 1;
  }
  change nudge_z_delta(c: CellZ, dd: Z) {
    allow c.x = c.x + dd cost 1;
  }
  change nudge_q_delta(c: CellQ, dd: Q) {
    allow c.x = c.x + dd cost 1;
  }
}
"#;
    let aff_map = r#"
archmap AffM using AffS {
  origin o observed via static_analysis @ "src/aff.rs:1";
  snapshot s0 by o {
    subject cz: CellZ { x = 10; }
    subject cq: CellQ { x = 10; }
  }
}
"#;
    let ir_aff = compile_inline(aff_schema, aff_law, aff_map);
    let ctx_aff = CompileCtx {
        ir: &ir_aff,
        state_dir: None,
        control: &ctl,
        no_cache: true,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };

    // 2a. Z 上 `allow c.x = dx + 3`（baseline x=10 -> hint dx=7）
    let (env_z_aff, ev_z_aff) = compile_and_run_solve(
        &ctx_aff,
        &SolveRequest {
            change: "AffL.nudge_z_aff".to_owned(),
            snapshot: Some("s0".to_owned()),
            targets: vec!["AffL.sq_z".to_owned()],
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(env_z_aff.verdict, Verdict::Established);
    let lift_z_aff = ev_z_aff
        .certificates
        .get("hensel_newton_lift")
        .and_then(|v| v.as_obj("hensel_newton_lift").ok())
        .expect("hensel_newton_lift certificate expected for nonlinear Z");
    assert_eq!(lift_z_aff.get("steps"), Some(&WireJson::Nat(0)));
    assert_eq!(lift_z_aff.get("prime"), Some(&WireJson::Null));
    let mut found_dx_7 = false;
    for c in &env_z_aff.candidates {
        if let Some(WireJson::Obj(pm)) = c
            .payload
            .as_obj("p")
            .ok()
            .and_then(|o| o.get("param_assignments"))
            && pm.get("dx") == Some(&WireJson::Str("7".to_owned()))
        {
            found_dx_7 = true;
        }
    }
    assert!(
        found_dx_7,
        "expected Z affine baseline hint solution param_assignments[dx]==\"7\", candidates: {:?}",
        env_z_aff.candidates
    );

    // 2b. Z 上標準差分書式 `allow c.x = c.x + dd`（baseline x=10 -> hint dd=0）
    let (env_z_delta, ev_z_delta) = compile_and_run_solve(
        &ctx_aff,
        &SolveRequest {
            change: "AffL.nudge_z_delta".to_owned(),
            snapshot: Some("s0".to_owned()),
            targets: vec!["AffL.sq_z".to_owned()],
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(env_z_delta.verdict, Verdict::Established);
    let lift_z_delta = ev_z_delta
        .certificates
        .get("hensel_newton_lift")
        .and_then(|v| v.as_obj("hensel_newton_lift").ok())
        .expect("hensel_newton_lift certificate expected for nonlinear Z delta");
    assert_eq!(lift_z_delta.get("steps"), Some(&WireJson::Nat(0)));
    assert!(
        env_z_delta.candidates.iter().any(|c| {
            c.payload
                .as_obj("p")
                .ok()
                .and_then(|o| o.get("param_assignments"))
                .and_then(|v| v.as_obj("pa").ok())
                .is_some_and(|pm| pm.get("dd") == Some(&WireJson::Str("0".to_owned())))
        }),
        "expected Z delta baseline hint param_assignments[dd]==\"0\", candidates: {:?}",
        env_z_delta.candidates
    );

    // 2c. Q 上標準差分書式 `allow c.x = c.x + dd`（baseline x=10 -> hint dd=0）
    let (env_q_delta, ev_q_delta) = compile_and_run_solve(
        &ctx_aff,
        &SolveRequest {
            change: "AffL.nudge_q_delta".to_owned(),
            snapshot: Some("s0".to_owned()),
            targets: vec!["AffL.sq_q".to_owned()],
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(env_q_delta.verdict, Verdict::Established);
    let lift_q_delta = ev_q_delta
        .certificates
        .get("hensel_newton_lift")
        .and_then(|v| v.as_obj("hensel_newton_lift").ok())
        .expect("hensel_newton_lift certificate expected for nonlinear Q delta");
    assert_eq!(lift_q_delta.get("steps"), Some(&WireJson::Nat(0)));
    assert_eq!(lift_q_delta.get("prime"), Some(&WireJson::Null));
    assert!(
        env_q_delta.candidates.iter().any(|c| {
            c.payload
                .as_obj("p")
                .ok()
                .and_then(|o| o.get("param_assignments"))
                .and_then(|v| v.as_obj("pa").ok())
                .is_some_and(|pm| pm.get("dd") == Some(&WireJson::Str("0".to_owned())))
        }),
        "expected Q delta baseline hint param_assignments[dd]==\"0\", candidates: {:?}",
        env_q_delta.candidates
    );
}
