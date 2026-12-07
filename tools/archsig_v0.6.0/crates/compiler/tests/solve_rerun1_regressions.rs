//! PR #6882 敵対レビュー Rerun-1 Findings 1〜6 に対する回帰テスト。

use archsig_common::control::Control;
use archsig_compiler::shigure_bridge::CompileCtx;
use archsig_compiler::{SolveRequest, compile_and_run_solve};
use archsig_ir::{
    NextAction, SourceFreshness, UndeterminedCode, UnifiedIr, Verdict, WireJson, lower_bundle,
    resolve_exit_code,
};
use archsig_lang::check::check_bundle;
use archsig_lang::parser::{
    archmap::parse_archmap_file, law::parse_law_file, schema::parse_schema_file,
    workspace::parse_workspace_file,
};
use archsig_lang::span::SourceFile;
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
            "archsig_solve_rerun1_{name}_{}_{}",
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

fn run_solve_ctl(
    ir: &UnifiedIr,
    state_dir: Option<&Path>,
    req: &SolveRequest,
    control: &Control,
) -> (archsig_ir::ResponseEnvelope, archsig_ir::EvidenceDoc) {
    let ctx = CompileCtx {
        ir,
        state_dir,
        control,
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
    compile_and_run_solve(&ctx, req).unwrap()
}

fn run_solve(
    ir: &UnifiedIr,
    state_dir: Option<&Path>,
    req: &SolveRequest,
) -> (archsig_ir::ResponseEnvelope, archsig_ir::EvidenceDoc) {
    run_solve_ctl(ir, state_dir, req, &Control::unlimited())
}

#[test]
fn rerun1_f1_optimize_rejects_coupled_and_nonunit_enforces_fix_view_and_scope_limit() {
    let tmp = TempDir::new("f1");
    let schema_q = r#"
schema R1F1 version 1 {
  entity Acct "a" { x: Q "x"; y: Q "y"; }
}
"#;
    let law_q = r#"
law R1F1Law using R1F1 {
  view sum_xy(a: Acct): Q = a.x + a.y;
  invariant required pos(a: Acct) { a.x + a.y == 0 }
  invariant required target_x(a: Acct) { a.x == 1 }

  change coupled(a: Acct, d: Q) {
    allow a.x = a.x + d cost 1;
    allow a.y = a.y + d cost 1;
  }

  change fixed_view_change(a: Acct, dx: Q, dy: Q) {
    fix sum_xy;
    allow a.x = dx cost 1;
    allow a.y = dy cost 2;
    observe_cost a.x = 5;
    observe_cost a.x + a.y = 1;
  }
}
"#;
    let map_q = r#"
archmap R1F1Map using R1F1 {
  origin o observed via static_analysis @ "r1f1.rs:1";
  snapshot s1 by o {
    subject a1: Acct { x = 2; y = 2; }
  }
}
"#;
    let ir = compile_inline(schema_q, law_q, map_q);

    // 1. 同一探索変数共有 (coupled allow) -> Undetermined(ApplicabilityConditionNotMet)
    let (env_coupled, _) = run_solve(
        &ir,
        Some(&tmp.path),
        &SolveRequest {
            change: "R1F1Law.coupled".to_owned(),
            snapshot: Some("s1".to_owned()),
            targets: vec!["R1F1Law.pos".to_owned()],
            optimize: vec!["scope".to_owned()],
            ..SolveRequest::default()
        },
    );
    assert_eq!(env_coupled.verdict, Verdict::Undetermined);
    assert!(
        env_coupled
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::ApplicabilityConditionNotMet.as_str())
    );

    // 2. Z 非単元係数 (2 * dn) -> Undetermined(ApplicabilityConditionNotMet)
    let schema_z = r#"
schema R1F1Z version 1 {
  entity Cnt "c" { n: Z "n"; m: Z "m"; }
}
"#;
    let law_z = r#"
law R1F1ZLaw using R1F1Z {
  invariant required even_check(c: Cnt) { 2 * c.n == c.m }
  change nonunit_z(c: Cnt, dn: Z) {
    allow c.n = c.n + 2 * dn cost 1;
  }
}
"#;
    let map_z = r#"
archmap R1F1ZMap using R1F1Z {
  origin o observed via static_analysis @ "r1f1z.rs:1";
  snapshot s1 by o {
    subject c1: Cnt { n = 1; m = 4; }
  }
}
"#;
    let ir_z = compile_inline(schema_z, law_z, map_z);
    let (env_z, _) = run_solve(
        &ir_z,
        Some(&tmp.path),
        &SolveRequest {
            change: "R1F1ZLaw.nonunit_z".to_owned(),
            snapshot: Some("s1".to_owned()),
            optimize: vec!["scope".to_owned()],
            ..SolveRequest::default()
        },
    );
    assert_eq!(env_z.verdict, Verdict::Undetermined);
    assert!(
        env_z
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::ApplicabilityConditionNotMet.as_str())
    );

    // 3. `fix <view>` (fix sum_xy with a1.x=2, a1.y=2 -> sum=4) + `target_x(a.x==1)`:
    // もし fix sum_xy が効いていれば a.x=1 には y=3 が必須だが、もし ignore していれば pos(a.x+a.y==0) と両立しないため Refuted。
    // pos と target_x の両方を入れると fix sum_xy がなくても pos+target_x が、target_x のみでも a.y も変更必須。
    let (env_fv, _) = run_solve(
        &ir,
        Some(&tmp.path),
        &SolveRequest {
            change: "R1F1Law.fixed_view_change".to_owned(),
            snapshot: Some("s1".to_owned()),
            targets: vec!["R1F1Law.target_x".to_owned()],
            optimize: vec!["scope".to_owned(), "cost".to_owned()],
            ..SolveRequest::default()
        },
    );
    assert_eq!(env_fv.verdict, Verdict::Established);
    // fix sum_xy により x と y を両方変える必要があり {x} (cost=1)・{y} (cost=2) は除外され (0,5) と (3,1) のみ残る
    let fv_costs: Vec<(&str, &str)> = env_fv
        .candidates
        .iter()
        .map(|c| {
            let WireJson::Obj(p) = &c.payload else {
                panic!("expected Obj payload");
            };
            let sc = match p.get("scope_cost") {
                Some(WireJson::Str(s)) => s.as_str(),
                other => panic!("expected Str scope_cost, got {other:?}"),
            };
            let oc = match p.get("min_observation_cost") {
                Some(WireJson::Str(s)) => s.as_str(),
                other => panic!("expected Str min_observation_cost, got {other:?}"),
            };
            (sc, oc)
        })
        .collect();
    assert_eq!(fv_costs, vec![("0", "2"), ("3", "1")]);

    // 4. max_pareto_scopes 超過 -> Undetermined(ResourceLimitExceeded) + AdjustLimit
    let mut ir_small = ir.clone();
    ir_small.limits.max_pareto_scopes = 2;
    let (env_lim, _) = run_solve(
        &ir_small,
        Some(&tmp.path),
        &SolveRequest {
            change: "R1F1Law.fixed_view_change".to_owned(),
            snapshot: Some("s1".to_owned()),
            targets: vec!["R1F1Law.target_x".to_owned()],
            optimize: vec!["scope".to_owned()],
            ..SolveRequest::default()
        },
    );
    assert_eq!(env_lim.verdict, Verdict::Undetermined);
    assert!(
        env_lim
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::ResourceLimitExceeded.as_str())
    );
    assert!(env_lim.next_actions.iter().any(|a| matches!(
        a,
        NextAction::AdjustLimit { limit_name, .. } if limit_name == "max_pareto_scopes"
    )));
}

#[test]
fn rerun1_f2_finite_repair_allow_unobserved_and_multi_entity() {
    let tmp = TempDir::new("f2");
    let schema = r#"
schema R1F2 version 1 {
  data Mode "m" { A "a"; B "b"; }
  entity Node "n" { mode: Mode "mode"; }
}
"#;
    let law = r#"
law R1F2Law using R1F2 {
  invariant required is_b(n: Node) { n.mode == Mode.B }
  change copy_mode(dst: Node, src: Node) {
    allow dst.mode = src.mode cost 1;
    goal dst.mode' == Mode.B;
  }
}
"#;
    let map = r#"
archmap R1F2Map using R1F2 {
  origin o observed via static_analysis @ "r1f2.rs:1";
  snapshot s_miss by o {
    subject d1: Node { mode = Mode.A; }
    subject s1: Node { }
  }
  snapshot s_ok by o {
    subject d1: Node { mode = Mode.A; }
    subject s1: Node { mode = Mode.B; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let mut binds = BTreeMap::new();
    binds.insert("dst".to_owned(), ("s_miss".to_owned(), "d1".to_owned()));
    binds.insert("src".to_owned(), ("s_miss".to_owned(), "s1".to_owned()));

    // 1. allow 右辺が未観測フィールドを読む場合 -> 全ドメイン列挙へ逃げず Undetermined(UnobservedDependency)
    let (env_miss, _) = run_solve(
        &ir,
        Some(&tmp.path),
        &SolveRequest {
            change: "R1F2Law.copy_mode".to_owned(),
            snapshot: Some("s_miss".to_owned()),
            bindings: binds,
            targets: vec!["R1F2Law.is_b".to_owned()],
            ..SolveRequest::default()
        },
    );
    assert_eq!(env_miss.verdict, Verdict::Undetermined);
    assert!(
        env_miss
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::UnobservedDependency.as_str())
    );
    assert!(
        env_miss
            .missing_slots
            .iter()
            .any(|m| m.subject == "s1" && m.field == "mode")
    );

    // 2. 複数エンティティ引数が両方観測済みなら正常に src.mode=B を評価して Established
    let mut binds_ok = BTreeMap::new();
    binds_ok.insert("dst".to_owned(), ("s_ok".to_owned(), "d1".to_owned()));
    binds_ok.insert("src".to_owned(), ("s_ok".to_owned(), "s1".to_owned()));
    let (env_ok, _) = run_solve(
        &ir,
        Some(&tmp.path),
        &SolveRequest {
            change: "R1F2Law.copy_mode".to_owned(),
            snapshot: Some("s_ok".to_owned()),
            bindings: binds_ok,
            targets: vec!["R1F2Law.is_b".to_owned()],
            ..SolveRequest::default()
        },
    );
    assert_eq!(env_ok.verdict, Verdict::Established);
}

#[test]
fn rerun1_f3_optimize_and_future_req_preserve_missing_slots_on_omitted_fields() {
    let tmp = TempDir::new("f3");
    let schema = r#"
schema R1F3 version 1 {
  entity St "s" {
    x: Q "x";
    y: Q "y";
  }
}
"#;
    let law = r#"
law R1F3Law using R1F3 {
  invariant required sum_req(s: St) { s.x + s.y == 0 }
  invariant optional fut(s: St, t: Q) { s.x - t == 0 }
  change move_x(s: St, dx: Q) {
    allow s.x = s.x + dx cost 1;
  }
}
"#;
    let map = r#"
archmap R1F3Map using R1F3 {
  origin o observed via static_analysis @ "r1f3.rs:1";
  snapshot s1 by o {
    subject st1: St { x = 1; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);

    // 1. --optimize で省略 (FieldState::Missing) フィールド参照 -> Undetermined + missing_slots + plan-obs
    let (env_opt, _) = run_solve(
        &ir,
        Some(&tmp.path),
        &SolveRequest {
            change: "R1F3Law.move_x".to_owned(),
            snapshot: Some("s1".to_owned()),
            optimize: vec!["scope".to_owned()],
            ..SolveRequest::default()
        },
    );
    assert_eq!(env_opt.verdict, Verdict::Undetermined);
    assert!(
        env_opt
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::UnobservedDependency.as_str())
    );
    assert!(
        env_opt
            .missing_slots
            .iter()
            .any(|m| m.subject == "st1" && m.field == "y")
    );
    assert!(env_opt.next_actions.iter().any(
        |a| matches!(a, NextAction::RunCommand { command, .. } if command.contains("plan-obs"))
    ));

    // 2. --future-req でも FieldState::Missing -> UnobservedDependency + missing_slots + plan-obs
    let (env_fut, _) = run_solve(
        &ir,
        Some(&tmp.path),
        &SolveRequest {
            change: "R1F3Law.move_x".to_owned(),
            snapshot: Some("s1".to_owned()),
            future_req: Some("R1F3Law.fut".to_owned()),
            ..SolveRequest::default()
        },
    );
    assert_eq!(env_fut.verdict, Verdict::Undetermined);
    assert!(
        env_fut
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::UnobservedDependency.as_str())
    );
    assert!(
        env_fut
            .missing_slots
            .iter()
            .any(|m| m.subject == "st1" && m.field == "y")
    );
    assert!(env_fut.next_actions.iter().any(
        |a| matches!(a, NextAction::RunCommand { command, .. } if command.contains("plan-obs"))
    ));
}

#[test]
fn rerun1_f4_f5_f6_tuple_limit_diagnose_interrupt_targets_when_and_halfspace() {
    let tmp = TempDir::new("f456");

    // Finding 4: resolve_entity_tuples max_enum_points 超過 -> Undetermined (exit 2) + AdjustLimit
    let schema = r#"
schema R1F456 version 1 {
  entity Pair "p" {
    a: Q "a";
    b: Q "b";
  }
}
"#;
    let law_tup = r#"
law R1F456Law using R1F456 {
  invariant required ok_a(p: Pair) { p.b - p.b == 0 }
  invariant required block_b(p: Pair) { p.a == 0 }
  invariant optional fut_a(p: Pair, t: Q) { p.a - t == 0 }
  change adj(p: Pair, da: Q) {
    allow p.a = p.a + da cost 1;
  }
}
"#;
    let map_two = r#"
archmap R1F456Map using R1F456 {
  origin o observed via static_analysis @ "r1456.rs:1";
  snapshot s1 by o {
    subject p1: Pair { a = 0; b = 1; }
    subject p2: Pair { a = 0; b = 2; }
  }
}
"#;
    let ir_base = compile_inline(schema, law_tup, map_two);
    let mut ir_one_pt = ir_base.clone();
    ir_one_pt.limits.max_enum_points = 1;
    let (env_tup, _) = run_solve(
        &ir_one_pt,
        Some(&tmp.path),
        &SolveRequest {
            change: "R1F456Law.adj".to_owned(),
            snapshot: Some("s1".to_owned()),
            ..SolveRequest::default()
        },
    );
    assert_eq!(env_tup.verdict, Verdict::Undetermined);
    assert_eq!(
        resolve_exit_code(env_tup.verdict, env_tup.interrupt_kind),
        Ok(2)
    );
    assert!(
        env_tup
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::ResourceLimitExceeded.as_str())
    );
    assert!(env_tup.next_actions.iter().any(|a| matches!(
        a,
        NextAction::AdjustLimit { limit_name, .. } if limit_name == "max_enum_points"
    )));

    // Finding 6 (--future-req --target): block_b を除外して ok_a のみなら --future-req は Established
    let (env_ft, _) = run_solve(
        &ir_base,
        Some(&tmp.path),
        &SolveRequest {
            change: "R1F456Law.adj".to_owned(),
            snapshot: Some("s1".to_owned()),
            targets: vec!["R1F456Law.ok_a".to_owned()],
            future_req: Some("R1F456Law.fut_a".to_owned()),
            ..SolveRequest::default()
        },
    );
    assert_eq!(env_ft.verdict, Verdict::Established);

    // Finding 5: solve --diagnose under cooperative timeout -> Verdict::Interrupted
    let empty_tmp = TempDir::new("f5_int");
    let law_ref = r#"
law RefDiagLaw using R1F456 {
  invariant required r1(p: Pair) { p.a == 1 }
  invariant required r2(p: Pair) { p.a == 2 }
  change c(p: Pair, da: Q) {
    allow p.a = da cost 1;
  }
}
"#;
    let map_one = r#"
archmap RefDiagMap using R1F456 {
  origin o observed via static_analysis @ "rd.rs:1";
  snapshot s1 by o {
    subject p1: Pair { a = 0; b = 0; }
  }
}
"#;
    let ir_ref = compile_inline(schema, law_ref, map_one);
    let ctl = Control::unlimited().with_timeout(Duration::from_nanos(1));
    let (env_int, _) = run_solve_ctl(
        &ir_ref,
        Some(&empty_tmp.path),
        &SolveRequest {
            change: "RefDiagLaw.c".to_owned(),
            snapshot: Some("s1".to_owned()),
            diagnose: true,
            ..SolveRequest::default()
        },
        &ctl,
    );
    assert_eq!(env_int.verdict, Verdict::Interrupted);

    // Finding 6: QuantDomain::Type & Annotated inside `when` guard referencing mutable field
    let law_quant_when = r#"
law QWhenLaw using R1F456 {
  invariant required r(p: Pair) when (forall q: Pair . (q.a : Q) >= 0) { p.a >= 0 }
  change c(p: Pair, da: Q) {
    allow p.a = p.a + da cost 1;
  }
}
"#;
    let ir_qw = compile_inline(schema, law_quant_when, map_one);
    let (env_qw, _) = run_solve(
        &ir_qw,
        Some(&tmp.path),
        &SolveRequest {
            change: "QWhenLaw.c".to_owned(),
            snapshot: Some("s1".to_owned()),
            ..SolveRequest::default()
        },
    );
    assert_eq!(env_qw.verdict, Verdict::Undetermined);
    assert!(
        env_qw
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::ApplicabilityConditionNotMet.as_str())
    );

    // Finding 5: expand_*_polys max_poly_terms 超過 -> Undetermined(ResourceLimitExceeded) + AdjustLimit
    let law_poly = r#"
law PolyLimLaw using R1F456 {
  invariant required eq1(p: Pair) { (p.a + 1) * (p.a + 2) == 6 }
  change c(p: Pair, da: Q) {
    allow p.a = p.a + da cost 1;
  }
}
"#;
    let mut ir_poly = compile_inline(schema, law_poly, map_one);
    ir_poly.limits.max_poly_terms = 2;
    let (env_poly, _) = run_solve(
        &ir_poly,
        Some(&tmp.path),
        &SolveRequest {
            change: "PolyLimLaw.c".to_owned(),
            snapshot: Some("s1".to_owned()),
            ..SolveRequest::default()
        },
    );
    assert_eq!(env_poly.verdict, Verdict::Undetermined);
    assert!(
        env_poly
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::ResourceLimitExceeded.as_str())
    );
    assert!(env_poly.next_actions.iter().any(|a| matches!(
        a,
        NextAction::AdjustLimit { limit_name, .. } if limit_name == "max_poly_terms"
    )));

    // Finding 6: solve_halfspace honors max_enum_points < 4096 (no hidden .max(4096) floor)
    let law_hs = r#"
law HsLimLaw using R1F456 {
  invariant required u1(p: Pair) { p.b <= p.a + 1 }
  invariant required u2(p: Pair) { p.b <= -p.a + 2 }
  invariant required l1(p: Pair) { p.b >= 2 * p.a - 1 }
  invariant required l2(p: Pair) { p.b >= 3 * p.a - 3 }
  change c(p: Pair, da: Q, db: Q) {
    allow p.a = p.a + da cost 1;
    allow p.b = p.b + db cost 1;
  }
}
"#;
    let mut ir_hs = compile_inline(schema, law_hs, map_one);
    ir_hs.limits.max_enum_points = 3;
    let (env_hs, _) = run_solve(
        &ir_hs,
        Some(&tmp.path),
        &SolveRequest {
            change: "HsLimLaw.c".to_owned(),
            snapshot: Some("s1".to_owned()),
            ..SolveRequest::default()
        },
    );
    assert_eq!(env_hs.verdict, Verdict::Undetermined);
    assert!(
        env_hs
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::ResourceLimitExceeded.as_str())
    );
    assert!(env_hs.next_actions.iter().any(|a| matches!(
        a,
        NextAction::AdjustLimit { limit_name, current: 3, .. } if limit_name == "max_enum_points"
    )));
}
