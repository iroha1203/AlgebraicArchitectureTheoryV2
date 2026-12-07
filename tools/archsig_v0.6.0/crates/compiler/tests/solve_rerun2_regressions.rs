//! PR #6882 敵対レビュー Rerun-2 Findings 1〜7 に対する回帰テスト。

use archsig_common::control::Control;
use archsig_compiler::shigure_bridge::CompileCtx;
use archsig_compiler::{SolveRequest, compile_and_run_solve};
use archsig_ir::{
    NextAction, SourceFreshness, UndeterminedCode, UnifiedIr, Verdict, lower_bundle,
    resolve_exit_code,
};
use archsig_lang::check::check_bundle;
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
            "archsig_solve_rerun2_{name}_{}_{}",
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

fn compile_inline_multi(schemas: &[(&str, &str)], laws: &[(&str, &str)], map: &str) -> UnifiedIr {
    let schema_list = schemas
        .iter()
        .map(|(n, _)| format!("\"{n}\""))
        .collect::<Vec<_>>()
        .join(", ");
    let law_list = laws
        .iter()
        .map(|(n, _)| format!("\"{n}\""))
        .collect::<Vec<_>>()
        .join(", ");
    let ws = format!(
        "workspace T {{\n  root \".\";\n  schemas [{schema_list}];\n  laws [{law_list}];\n  maps [\"a.archmap\"];\n}}\n"
    );
    let mut files = Vec::new();
    let f0 = SourceFile::new(0, "archsig.workspace".to_owned(), ws);
    files.push(f0.clone());
    let mut next_id = 1usize;
    let mut schema_asts = Vec::new();
    for (name, src) in schemas {
        let f = SourceFile::new(next_id, (*name).to_owned(), (*src).to_owned());
        next_id += 1;
        files.push(f.clone());
        schema_asts.push(parse_schema_file(&f).unwrap());
    }
    let mut law_asts = Vec::new();
    for (name, src) in laws {
        let f = SourceFile::new(next_id, (*name).to_owned(), (*src).to_owned());
        next_id += 1;
        files.push(f.clone());
        law_asts.push(parse_law_file(&f).unwrap());
    }
    let fm = SourceFile::new(next_id, "a.archmap".to_owned(), map.to_owned());
    files.push(fm.clone());

    let w = parse_workspace_file(&f0).unwrap();
    let m = parse_archmap_file(&fm).unwrap();
    let bundle = check_bundle(files, &w, &schema_asts, &law_asts, &[m], None).unwrap();
    lower_bundle(&bundle, None).unwrap()
}

fn compile_inline(schema: &str, law: &str, map: &str) -> UnifiedIr {
    compile_inline_multi(&[("a.atoms", schema)], &[("a.law", law)], map)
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
fn rerun2_f1_f2_optimize_unobserved_allow_not_zero_and_timeout_interrupted() {
    let tmp = TempDir::new("f12");
    let schema = r#"
schema R2F1 version 1 {
  entity Acct "a" {
    x: Q "x";
    y: Q "y";
    z: Q "z";
  }
}
"#;
    let law = r#"
law R2F1Law using R2F1 {
  invariant required bal(a: Acct) { a.x + a.y == 0 }
  change adj_x(a: Acct, dx: Q) {
    allow a.x = dx cost 1;
  }
  change adj_from_z(a: Acct, dx: Q) {
    allow a.x = a.z + dx cost 1;
  }
}
"#;
    let map = r#"
archmap R2F1Map using R2F1 {
  origin o observed via static_analysis @ "r2f1.rs:1";
  snapshot s_miss_x by o {
    subject a1: Acct { y = 0; z = 1; }
  }
  snapshot s_miss_z by o {
    subject a1: Acct { x = 0; y = 0; }
  }
  snapshot s_full by o {
    subject a1: Acct { x = 5; y = -5; z = 0; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);

    // 1a. `allow a.x = dx` の初期値 `a1.x` が Missing -> 0 に丸めず Undetermined(UnobservedDependency)
    let (env_mx, _) = run_solve(
        &ir,
        Some(&tmp.path),
        &SolveRequest {
            change: "R2F1Law.adj_x".to_owned(),
            snapshot: Some("s_miss_x".to_owned()),
            optimize: vec!["scope".to_owned(), "cost".to_owned()],
            ..SolveRequest::default()
        },
    );
    assert_eq!(env_mx.verdict, Verdict::Undetermined);
    assert!(
        env_mx
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::UnobservedDependency.as_str())
    );
    assert!(
        env_mx
            .missing_slots
            .iter()
            .any(|m| m.subject == "a1" && m.field == "x")
    );
    assert!(env_mx.next_actions.iter().any(
        |a| matches!(a, NextAction::RunCommand { command, .. } if command.contains("plan-obs"))
    ));

    // 1b. `allow a.x = a.z + dx` で `a1.z` が Missing -> UnobservedDependency + missing_slots(a1.z)
    let (env_mz, _) = run_solve(
        &ir,
        Some(&tmp.path),
        &SolveRequest {
            change: "R2F1Law.adj_from_z".to_owned(),
            snapshot: Some("s_miss_z".to_owned()),
            optimize: vec!["scope".to_owned()],
            ..SolveRequest::default()
        },
    );
    assert_eq!(env_mz.verdict, Verdict::Undetermined);
    assert!(
        env_mz
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::UnobservedDependency.as_str())
    );
    assert!(
        env_mz
            .missing_slots
            .iter()
            .any(|m| m.subject == "a1" && m.field == "z")
    );

    // 2. --optimize + 協調タイムアウト -> Verdict::Interrupted
    let empty_tmp = TempDir::new("f2_int");
    let ctl = Control::unlimited().with_timeout(Duration::from_nanos(1));
    let (env_int, _) = run_solve_ctl(
        &ir,
        Some(&empty_tmp.path),
        &SolveRequest {
            change: "R2F1Law.adj_x".to_owned(),
            snapshot: Some("s_full".to_owned()),
            optimize: vec!["scope".to_owned(), "cost".to_owned()],
            ..SolveRequest::default()
        },
        &ctl,
    );
    assert_eq!(env_int.verdict, Verdict::Interrupted);
}

#[test]
fn rerun2_f4_finite_repair_check_goal_respects_when_guard() {
    let tmp = TempDir::new("f4");
    let schema = r#"
schema R2F4 version 1 {
  data Mode "m" { A "a"; C "c"; }
  entity Node "n" {
    active: Bool "active";
    mode: Mode "mode";
  }
}
"#;
    let law = r#"
law R2F4Law using R2F4 {
  invariant required check_active(n: Node) when n.active { n.mode == Mode.C }
  change gated(n: Node, x: Mode) when n.active {
    allow n.mode = x cost 1;
    goal n.mode' == Mode.C;
  }
}
"#;
    let map = r#"
archmap R2F4Map using R2F4 {
  origin o observed via static_analysis @ "r2f4.rs:1";
  snapshot s1 by o {
    subject n1: Node { active = true; mode = Mode.A; }
    subject n2: Node { active = false; mode = Mode.A; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let (env, _) = run_solve(
        &ir,
        Some(&tmp.path),
        &SolveRequest {
            change: "R2F4Law.gated".to_owned(),
            snapshot: Some("s1".to_owned()),
            ..SolveRequest::default()
        },
    );
    assert_eq!(env.verdict, Verdict::Established);
    assert_eq!(env.candidates.len(), 1);
    let cand_str = format!("{:?}", env.candidates[0].payload);
    assert!(cand_str.contains("n1"));
    assert!(!cand_str.contains("n2"));
}

#[test]
fn rerun2_f5_f6_f7_quant_post_overrides_limit_future_req_empty_and_using_schemas() {
    let tmp = TempDir::new("f567");

    // 5a. `QuantDomain::Type` で post_overrides が使われ、初期負値を救済できる
    let schema = r#"
schema R2F5 version 1 {
  entity Pair "p" { a: Q "a"; }
}
"#;
    let law_q = r#"
law R2F5Law using R2F5 {
  invariant required all_ten(p: Pair) { forall q: Pair . q.a >= 10 }
  change raise(p: Pair, d: Q) {
    allow p.a = p.a + d cost 1;
  }
}
"#;
    let map_q = r#"
archmap R2F5Map using R2F5 {
  origin o observed via static_analysis @ "r2f5.rs:1";
  snapshot s1 by o {
    subject p1: Pair { a = -5; }
  }
}
"#;
    let ir_q = compile_inline(schema, law_q, map_q);
    let (env_q, _) = run_solve(
        &ir_q,
        Some(&tmp.path),
        &SolveRequest {
            change: "R2F5Law.raise".to_owned(),
            snapshot: Some("s1".to_owned()),
            ..SolveRequest::default()
        },
    );
    assert_eq!(env_q.verdict, Verdict::Established);

    // 5b. QuantDomain::Type で max_enum_points 超過 -> ResourceLimitExceeded (exit 2)
    let mut ir_qlim = ir_q;
    ir_qlim.limits.max_enum_points = 0;
    let (env_qlim, _) = run_solve(
        &ir_qlim,
        Some(&tmp.path),
        &SolveRequest {
            change: "R2F5Law.raise".to_owned(),
            snapshot: Some("s1".to_owned()),
            ..SolveRequest::default()
        },
    );
    assert_eq!(env_qlim.verdict, Verdict::Undetermined);
    assert_eq!(
        resolve_exit_code(env_qlim.verdict, env_qlim.interrupt_kind),
        Ok(2)
    );
    assert!(
        env_qlim
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::ResourceLimitExceeded.as_str())
    );

    // 6. `--future-req` で change のエンティティ一致 0 件 -> IrError ではなく Undetermined(ApplicabilityConditionNotMet)
    let schema_emp = r#"
schema R2F6 version 1 {
  entity P "p" { x: Q "x"; }
  entity QEnt "q" { y: Q "y"; }
}
"#;
    let law_emp = r#"
law R2F6Law using R2F6 {
  invariant optional fut(q: QEnt, t: Q) { q.y - t == 0 }
  change c(p: P, dx: Q) {
    allow p.x = p.x + dx cost 1;
  }
}
"#;
    let map_emp = r#"
archmap R2F6Map using R2F6 {
  origin o observed via static_analysis @ "r2f6.rs:1";
  snapshot s_empty by o {
    subject q1: QEnt { y = 1; }
  }
}
"#;
    let ir_emp = compile_inline(schema_emp, law_emp, map_emp);
    let (env_emp, _) = run_solve(
        &ir_emp,
        Some(&tmp.path),
        &SolveRequest {
            change: "R2F6Law.c".to_owned(),
            snapshot: Some("s_empty".to_owned()),
            future_req: Some("R2F6Law.fut".to_owned()),
            ..SolveRequest::default()
        },
    );
    assert_eq!(env_emp.verdict, Verdict::Undetermined);
    assert!(
        env_emp
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::ApplicabilityConditionNotMet.as_str())
    );

    // 7. 複数スキーマの同名エンティティ (`Item`) 間で using_schemas 順に従って可変フィールドを検出
    let sch_a = r#"
schema SchA version 1 {
  entity Item "ia" { w: Q "w"; }
}
"#;
    let sch_b = r#"
schema SchB version 1 {
  entity Item "ib" { w: Q "w"; }
}
"#;
    let law_b = r#"
law LawB using SchB {
  invariant required pos_w(it: Item) when (forall x: Item . x.w >= 0) { it.w >= 0 }
  change step_w(it: Item, dw: Q) {
    allow it.w = it.w + dw cost 1;
  }
}
"#;
    let map_b = r#"
archmap MapB using SchB {
  origin o observed via static_analysis @ "r2f7.rs:1";
  snapshot s1 by o {
    subject i1: Item { w = 1; }
  }
}
"#;
    let ir_b = compile_inline_multi(
        &[("a.atoms", sch_a), ("b.atoms", sch_b)],
        &[("b.law", law_b)],
        map_b,
    );
    let (env_b, _) = run_solve(
        &ir_b,
        Some(&tmp.path),
        &SolveRequest {
            change: "LawB.step_w".to_owned(),
            snapshot: Some("s1".to_owned()),
            ..SolveRequest::default()
        },
    );
    assert_eq!(env_b.verdict, Verdict::Undetermined);
    assert!(
        env_b
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::ApplicabilityConditionNotMet.as_str())
    );
}

#[test]
fn rerun3_f1_rational_relax_and_nonlinear_q_cancel_interrupted() {
    let tmp = TempDir::new("r3f1");
    let schema = r#"
schema R3F1 version 1 {
  entity Num "n" { x: Z "x"; }
}
"#;
    let law = r#"
law R3F1Law using R3F1 {
  invariant required odd(n: Num) { 2 * n.x == 1 }
  change nudge(n: Num, dx: Z) {
    allow n.x = n.x + dx cost 1;
  }
}
"#;
    let map = r#"
archmap R3F1Map using R3F1 {
  origin o observed via static_analysis @ "r3f1.rs:1";
  snapshot s1 by o {
    subject n1: Num { x = 0; }
  }
}
"#;
    let ir_z = compile_inline(schema, law, map);
    let (env_ok, _) = run_solve(
        &ir_z,
        Some(&tmp.path),
        &SolveRequest {
            change: "R3F1Law.nudge".to_owned(),
            snapshot: Some("s1".to_owned()),
            rational_relax: true,
            ..SolveRequest::default()
        },
    );
    assert_eq!(env_ok.verdict, Verdict::Refuted);

    let empty_z = TempDir::new("r3f1_z_int");
    let ctl = Control::unlimited().with_timeout(Duration::from_nanos(1));
    let (env_z_int, _) = run_solve_ctl(
        &ir_z,
        Some(&empty_z.path),
        &SolveRequest {
            change: "R3F1Law.nudge".to_owned(),
            snapshot: Some("s1".to_owned()),
            rational_relax: true,
            ..SolveRequest::default()
        },
        &ctl,
    );
    assert_eq!(env_z_int.verdict, Verdict::Interrupted);
    assert_eq!(
        resolve_exit_code(env_z_int.verdict, env_z_int.interrupt_kind),
        Ok(124)
    );

    let schema_q = r#"
schema R3F1Q version 1 {
  entity Pair "p" { x: Q "x"; y: Q "y"; }
}
"#;
    let law_q = r#"
law R3F1QLaw using R3F1Q {
  invariant required prod(p: Pair) { p.x * p.y == 1 }
  change scale(p: Pair, dx: Q, dy: Q) {
    allow p.x = p.x + dx cost 1;
    allow p.y = p.y + dy cost 1;
  }
}
"#;
    let map_q = r#"
archmap R3F1QMap using R3F1Q {
  origin o observed via static_analysis @ "r3f1q.rs:1";
  snapshot s1 by o {
    subject p1: Pair { x = 1; y = 2; }
  }
}
"#;
    let ir_q = compile_inline(schema_q, law_q, map_q);
    let empty_q = TempDir::new("r3f1_q_int");
    let ctl_q = Control::unlimited().with_timeout(Duration::from_nanos(1));
    let (env_q_int, _) = run_solve_ctl(
        &ir_q,
        Some(&empty_q.path),
        &SolveRequest {
            change: "R3F1QLaw.scale".to_owned(),
            snapshot: Some("s1".to_owned()),
            ..SolveRequest::default()
        },
        &ctl_q,
    );
    assert_eq!(env_q_int.verdict, Verdict::Interrupted);
    assert_eq!(
        resolve_exit_code(env_q_int.verdict, env_q_int.interrupt_kind),
        Ok(124)
    );
}

#[test]
fn rerun3_f2_halfspace_infeasible_timeout_returns_interrupted() {
    let tmp = TempDir::new("r3f2");
    let schema = r#"
schema R3F2 version 1 {
  entity Box "b" { x: Q "x"; }
}
"#;
    let law = r#"
law R3F2Law using R3F2 {
  invariant required lo(b: Box) { b.x >= 2 }
  invariant required hi(b: Box) { b.x <= 1 }
  change shift(b: Box, dx: Q) {
    allow b.x = b.x + dx cost 1;
  }
}
"#;
    let map = r#"
archmap R3F2Map using R3F2 {
  origin o observed via static_analysis @ "r3f2.rs:1";
  snapshot s1 by o {
    subject b1: Box { x = 0; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let (env_refuted, ev_refuted) = run_solve(
        &ir,
        Some(&tmp.path),
        &SolveRequest {
            change: "R3F2Law.shift".to_owned(),
            snapshot: Some("s1".to_owned()),
            ..SolveRequest::default()
        },
    );
    assert_eq!(env_refuted.verdict, Verdict::Refuted);
    assert!(ev_refuted.certificates.contains_key("farkas_iis"));

    let empty_tmp = TempDir::new("r3f2_int");
    let ctl = Control::unlimited().with_timeout(Duration::from_nanos(1));
    let (env_int, _) = run_solve_ctl(
        &ir,
        Some(&empty_tmp.path),
        &SolveRequest {
            change: "R3F2Law.shift".to_owned(),
            snapshot: Some("s1".to_owned()),
            ..SolveRequest::default()
        },
        &ctl,
    );
    assert_eq!(env_int.verdict, Verdict::Interrupted);
    assert_eq!(
        resolve_exit_code(env_int.verdict, env_int.interrupt_kind),
        Ok(124)
    );
}

#[test]
fn rerun3_f3_finite_repair_when_strong_kleene_unknown_and_false() {
    let tmp = TempDir::new("r3f3");
    let schema = r#"
schema R3F3 version 1 {
  data Mode "m" { A "a"; C "c"; }
  entity Node "n" {
    active: Bool "active";
    guard: Mode "guard";
    mode: Mode "mode";
    aux: Mode "aux";
  }
}
"#;
    let law = r#"
law R3F3Law using R3F3 {
  invariant required check_ok(n: Node) { n.guard == Mode.C and n.mode == Mode.C }
  change gated(n: Node, d: Mode) when n.active {
    allow n.aux = d cost 1;
    goal n.guard == Mode.C;
    goal n.mode' == Mode.C;
  }
}
"#;
    let map = r#"
archmap R3F3Map using R3F3 {
  origin o observed via static_analysis @ "r3f3.rs:1";
  snapshot s_unk_false by o {
    subject n1: Node { active = true; mode = Mode.C; aux = Mode.A; }
    subject n2: Node { active = true; guard = Mode.C; mode = Mode.A; aux = Mode.A; }
  }
  snapshot s_unk_true by o {
    subject n1: Node { active = true; mode = Mode.C; aux = Mode.A; }
    subject n2: Node { active = true; guard = Mode.C; mode = Mode.C; aux = Mode.A; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let (env_uf, _) = run_solve(
        &ir,
        Some(&tmp.path),
        &SolveRequest {
            change: "R3F3Law.gated".to_owned(),
            snapshot: Some("s_unk_false".to_owned()),
            ..SolveRequest::default()
        },
    );
    assert_eq!(env_uf.verdict, Verdict::Refuted);

    let (env_ut, _) = run_solve(
        &ir,
        Some(&tmp.path),
        &SolveRequest {
            change: "R3F3Law.gated".to_owned(),
            snapshot: Some("s_unk_true".to_owned()),
            ..SolveRequest::default()
        },
    );
    assert_eq!(env_ut.verdict, Verdict::Undetermined);
    assert!(
        env_ut
            .missing_slots
            .iter()
            .any(|m| m.subject == "n1" && m.field == "guard")
    );
}

#[test]
fn rerun3_f4_quantifier_collection_exceeds_max_enum_points() {
    let tmp = TempDir::new("r3f4");
    let schema = r#"
schema R3F4 version 1 {
  entity Num "n" { x: Z "x"; }
}
"#;
    let law = r#"
law R3F4Law using R3F4 {
  invariant required qcol(n: Num) { forall k in [1, 2, 3, 4] . n.x + k >= 0 }
  change nudge(n: Num, dx: Z) {
    allow n.x = n.x + dx cost 1;
  }
}
"#;
    let map = r#"
archmap R3F4Map using R3F4 {
  origin o observed via static_analysis @ "r3f4.rs:1";
  snapshot s1 by o {
    subject n1: Num { x = 0; }
  }
}
"#;
    let mut ir = compile_inline(schema, law, map);
    ir.limits.max_enum_points = 2;
    let (env, _) = run_solve(
        &ir,
        Some(&tmp.path),
        &SolveRequest {
            change: "R3F4Law.nudge".to_owned(),
            snapshot: Some("s1".to_owned()),
            ..SolveRequest::default()
        },
    );
    assert_eq!(env.verdict, Verdict::Undetermined);
    assert_eq!(resolve_exit_code(env.verdict, env.interrupt_kind), Ok(2));
    assert!(
        env.findings
            .iter()
            .any(|f| f.code == UndeterminedCode::ResourceLimitExceeded.as_str())
    );
}

#[test]
fn rerun4_f1_allow_rhs_unobserved_without_constraint_ref_returns_unobserved() {
    let tmp = TempDir::new("r4f1");
    let schema = r#"
schema R4F1 version 1 {
  entity Box "b" {
    x: Q "x";
    y: Q "y";
  }
}
"#;
    let law = r#"
law R4F1Law using R4F1 {
  invariant required ok_y(b: Box) { b.y == 0 }
  change adj(b: Box, dx: Q, dy: Q) {
    allow b.x = b.x + dx cost 1;
    allow b.y = dy cost 1;
  }
}
"#;
    let map = r#"
archmap R4F1Map using R4F1 {
  origin o observed via static_analysis @ "r4f1.rs:1";
  snapshot s1 by o {
    subject b1: Box { y = 1; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let (env, _) = run_solve(
        &ir,
        Some(&tmp.path),
        &SolveRequest {
            change: "R4F1Law.adj".to_owned(),
            snapshot: Some("s1".to_owned()),
            ..SolveRequest::default()
        },
    );
    assert_eq!(env.verdict, Verdict::Undetermined);
    assert_eq!(resolve_exit_code(env.verdict, env.interrupt_kind), Ok(2));
    assert!(
        env.findings
            .iter()
            .any(|f| f.code == UndeterminedCode::UnobservedDependency.as_str())
    );
    assert!(
        env.missing_slots
            .iter()
            .any(|m| m.snapshot == "s1" && m.subject == "b1" && m.field == "x")
    );
    assert!(env.next_actions.iter().any(|a| match a {
        NextAction::RunCommand { command, .. } => command.contains("plan-obs"),
        _ => false,
    }));
}

#[test]
fn rerun4_f2_optimize_kernel_and_future_req_base_point_respect_guarded_limits_and_cancel() {
    let tmp = TempDir::new("r4f2");
    let schema_opt = r#"
schema R4F2Opt version 1 {
  entity Acct "a" {
    x: Q "x";
    y: Q "y";
  }
}
"#;
    let law_opt = r#"
law R4F2OptLaw using R4F2Opt {
  invariant required bal(a: Acct) { 9 * a.x + a.y == 0 }
  change adj(a: Acct, dx: Q, dy: Q) {
    allow a.x = a.x + dx cost 1;
    allow a.y = a.y + dy cost 1;
  }
}
"#;
    let map_opt = r#"
archmap R4F2OptMap using R4F2Opt {
  origin o observed via static_analysis @ "r4f2o.rs:1";
  snapshot s1 by o {
    subject a1: Acct { x = 1; y = 0; }
  }
}
"#;
    let mut ir_opt = compile_inline(schema_opt, law_opt, map_opt);
    ir_opt.limits.max_bigint_bits = 2;
    let (env_opt, _) = run_solve(
        &ir_opt,
        Some(&tmp.path),
        &SolveRequest {
            change: "R4F2OptLaw.adj".to_owned(),
            snapshot: Some("s1".to_owned()),
            optimize: vec!["scope".to_owned()],
            ..SolveRequest::default()
        },
    );
    assert_eq!(env_opt.verdict, Verdict::Undetermined);
    assert_eq!(
        resolve_exit_code(env_opt.verdict, env_opt.interrupt_kind),
        Ok(2)
    );
    assert!(
        env_opt
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::ResourceLimitExceeded.as_str())
    );

    let schema_fr = r#"
schema R4F2Fr version 1 {
  entity P "p" {
    x: Q "x";
    y: Q "y";
  }
}
"#;
    let law_fr = r#"
law R4F2FrLaw using R4F2Fr {
  invariant optional fut(p: P, t: Q) { 9 * p.x + p.y - t == 0 }
  change adj(p: P, dx: Q, dy: Q) {
    allow p.x = p.x + dx cost 1;
    allow p.y = p.y + dy cost 1;
  }
}
"#;
    let map_fr = r#"
archmap R4F2FrMap using R4F2Fr {
  origin o observed via static_analysis @ "r4f2f.rs:1";
  snapshot s1 by o {
    subject p1: P { x = 1; y = 1; }
  }
}
"#;
    let mut ir_fr = compile_inline(schema_fr, law_fr, map_fr);
    ir_fr.limits.max_bigint_bits = 2;
    let (env_fr, _) = run_solve(
        &ir_fr,
        Some(&tmp.path),
        &SolveRequest {
            change: "R4F2FrLaw.adj".to_owned(),
            snapshot: Some("s1".to_owned()),
            future_req: Some("R4F2FrLaw.fut".to_owned()),
            ..SolveRequest::default()
        },
    );
    assert_eq!(env_fr.verdict, Verdict::Undetermined);
    assert_eq!(
        resolve_exit_code(env_fr.verdict, env_fr.interrupt_kind),
        Ok(2)
    );
    assert!(
        env_fr
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::ResourceLimitExceeded.as_str())
    );

    let empty_fr = TempDir::new("r4f2_fr_int");
    let ctl = Control::unlimited().with_timeout(Duration::from_nanos(1));
    let (env_fr_int, _) = run_solve_ctl(
        &compile_inline(schema_fr, law_fr, map_fr),
        Some(&empty_fr.path),
        &SolveRequest {
            change: "R4F2FrLaw.adj".to_owned(),
            snapshot: Some("s1".to_owned()),
            future_req: Some("R4F2FrLaw.fut".to_owned()),
            ..SolveRequest::default()
        },
        &ctl,
    );
    assert_eq!(env_fr_int.verdict, Verdict::Interrupted);
    assert_eq!(
        resolve_exit_code(env_fr_int.verdict, env_fr_int.interrupt_kind),
        Ok(124)
    );
}
