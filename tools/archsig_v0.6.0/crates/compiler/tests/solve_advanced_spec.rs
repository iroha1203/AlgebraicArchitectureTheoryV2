//! `archsig-compiler` `solve` 経路 5〜7（診断・最適化・将来要求持ち上げ）＋ N-10・`--bind` 総合テスト。

use archsig_common::control::Control;
use archsig_compiler::shigure_bridge::CompileCtx;
use archsig_compiler::{
    SolveRequest, VerifyRequest, compile_and_run_solve, compile_and_run_verify,
};
use archsig_ir::{
    BackendKind, NextAction, SourceFreshness, UndeterminedCode, UnifiedIr, Verdict, lower_bundle,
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
            "archsig_solve_adv_test_{name}_{}_{}",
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

fn compile_inline_extra(schema: &str, laws: &[(&str, &str)], map: &str) -> UnifiedIr {
    let law_list: Vec<String> = laws.iter().map(|(n, _)| format!("\"{n}\"")).collect();
    let ws = format!(
        "workspace T {{\n  root \".\";\n  schemas [\"a.atoms\"];\n  laws [{}];\n  maps [\"a.archmap\"];\n}}\n",
        law_list.join(", ")
    );
    let mut files = vec![
        SourceFile::new(0, "archsig.workspace".to_owned(), ws.clone()),
        SourceFile::new(1, "a.atoms".to_owned(), schema.to_owned()),
        SourceFile::new(2, "a.archmap".to_owned(), map.to_owned()),
    ];
    let w = parse_workspace_file(&files[0]).unwrap();
    let s = parse_schema_file(&files[1]).unwrap();
    let m = parse_archmap_file(&files[2]).unwrap();
    let mut parsed_laws = Vec::with_capacity(laws.len());
    for (idx, (lname, lsrc)) in laws.iter().enumerate() {
        let sf = SourceFile::new(10 + idx, (*lname).to_owned(), (*lsrc).to_owned());
        parsed_laws.push(parse_law_file(&sf).unwrap());
        files.push(sf);
    }
    let bundle = check_bundle(files, &w, &[s], &parsed_laws, &[m], None).unwrap();
    lower_bundle(&bundle, None).unwrap()
}

fn run_solve(
    ir: &UnifiedIr,
    state_dir: Option<&Path>,
    req: &SolveRequest,
) -> (archsig_ir::ResponseEnvelope, archsig_ir::EvidenceDoc) {
    let ctx = CompileCtx {
        ir,
        state_dir,
        control: &Control::unlimited(),
        no_cache: false,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
    compile_and_run_solve(&ctx, req).unwrap()
}

#[test]
fn path5_auto_diagnose_explicit_lift_artin_and_n10_limit() {
    let tmp = TempDir::new("path5");
    let schema = r#"
schema DiagS version 1 {
  entity St "st" { x: Q "x"; y: Q "y"; }
}
"#;
    let law = r#"
law DiagLaw using DiagS {
  change c_diag(s: St, dx: Q, dy: Q) {
    allow s.x = s.x + dx cost 1;
    allow s.y = s.y + dy cost 1;
    goal s.x' * s.y' == 0 and s.x' + s.y' == 1 and s.x' * s.x' + s.y' * s.y' == 0;
  }
}
"#;
    let map = r#"
archmap DiagMap using DiagS {
  origin o observed via static_analysis @ "d.rs:1";
  snapshot s1 by o {
    subject st1: St { x = 0; y = 0; }
  }
}
"#;
    let ir = compile_inline_extra(schema, &[("a.law", law)], map);
    let (env, ev) = run_solve(
        &ir,
        Some(&tmp.path),
        &SolveRequest {
            change: "DiagLaw.c_diag".to_owned(),
            snapshot: Some("s1".to_owned()),
            diagnose: true,
            ..SolveRequest::default()
        },
    );
    assert_eq!(env.verdict, Verdict::Refuted);
    assert!(
        env.proof_scope
            .as_ref()
            .unwrap()
            .backends_used
            .contains(&BackendKind::Interaction)
    );
    assert!(ev.certificates.contains_key("interaction"));
    assert!(ev.certificates.contains_key("lift"));
    assert!(ev.certificates.contains_key("artin"));

    // N-10: tight max_buchberger_pairs = 1 -> Undetermined(ResourceLimitExceeded) + AdjustLimit
    let mut tight_ir = ir;
    tight_ir.limits.max_buchberger_pairs = 1;
    let (env_lim, _) = run_solve(
        &tight_ir,
        Some(&tmp.path),
        &SolveRequest {
            change: "DiagLaw.c_diag".to_owned(),
            snapshot: Some("s1".to_owned()),
            diagnose: false,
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
    assert!(
        env_lim
            .next_actions
            .iter()
            .any(|a| matches!(a, NextAction::AdjustLimit { .. }))
    );
}

#[test]
fn path6_optimize_scope_and_cost_q_conservation_and_z_rem() {
    let tmp = TempDir::new("path6");
    let schema_q = r#"
schema OptQ version 1 {
  entity Acct "a" { x: Q "x"; y: Q "y"; }
}
"#;
    let law_q = r#"
law OptQLaw using OptQ {
  invariant required sum_zero(a: Acct) { a.x + a.y == 0 }
  change rebalance(a: Acct, dx: Q, dy: Q) {
    allow a.x = a.x + dx cost 2;
    allow a.y = a.y + dy cost 3;
    observe_cost a.x = 1;
    observe_cost a.y = 4;
  }
}
"#;
    let map_q = r#"
archmap OptQMap using OptQ {
  origin o observed via static_analysis @ "oq.rs:1";
  snapshot s1 by o {
    subject a1: Acct { x = 5; y = -5; }
  }
}
"#;
    let ir_q = compile_inline_extra(schema_q, &[("a.law", law_q)], map_q);
    let (env_q, ev_q) = run_solve(
        &ir_q,
        Some(&tmp.path),
        &SolveRequest {
            change: "OptQLaw.rebalance".to_owned(),
            snapshot: Some("s1".to_owned()),
            optimize: vec!["scope".to_owned(), "cost".to_owned()],
            ..SolveRequest::default()
        },
    );
    assert_eq!(env_q.verdict, Verdict::Established);
    let ps_q = env_q.proof_scope.as_ref().unwrap();
    assert!(ps_q.backends_used.contains(&BackendKind::RepairObs));
    assert!(ps_q.reevaluation_verified);
    assert!(ev_q.certificates.contains_key("repair_obs"));
    assert!(!env_q.candidates.is_empty());
    if let archsig_ir::WireJson::Obj(map) = &ev_q.reevaluation {
        assert_eq!(map.get("checked"), Some(&archsig_ir::WireJson::Bool(true)));
    } else {
        panic!("expected WireJson::Obj for reevaluation");
    }

    // Z domain with `observe_cost rem(...)` -> integer_sufficiency + overwrite_pareto
    let schema_z = r#"
schema OptZ version 1 {
  entity Counter "c" { n: Z "n"; }
}
"#;
    let law_z = r#"
law OptZLaw using OptZ {
  invariant required even_check(c: Counter) { 2 * c.n == 0 }
  change step_n(c: Counter, dn: Z) {
    allow c.n = c.n + dn cost 1;
    observe_cost rem(c.n, 2) = 1;
  }
}
"#;
    let map_z = r#"
archmap OptZMap using OptZ {
  origin o observed via static_analysis @ "oz.rs:1";
  snapshot s1 by o {
    subject c1: Counter { n = 0; }
  }
}
"#;
    let ir_z = compile_inline_extra(schema_z, &[("a.law", law_z)], map_z);
    let (env_z, ev_z) = run_solve(
        &ir_z,
        Some(&tmp.path),
        &SolveRequest {
            change: "OptZLaw.step_n".to_owned(),
            snapshot: Some("s1".to_owned()),
            optimize: vec!["scope".to_owned(), "cost".to_owned()],
            ..SolveRequest::default()
        },
    );
    assert_eq!(env_z.verdict, Verdict::Established);
    assert!(
        env_z
            .proof_scope
            .as_ref()
            .unwrap()
            .backends_used
            .contains(&BackendKind::RepairObs)
    );
    assert!(ev_z.certificates.contains_key("repair_obs"));
}

#[test]
fn path7_future_req_smooth_obstructed_compare_law_and_z_unsupported() {
    let tmp = TempDir::new("path7");
    let schema = r#"
schema LiftS version 1 {
  entity Cfg "cfg" { a: Q "a"; b: Q "b"; }
  entity CfgZ "cfgz" { a: Z "a"; }
}
"#;
    let main_law = r#"
law BaseLaw using LiftS {
  invariant required base_sum(c: Cfg) { c.a + c.b == 0 }
  invariant optional smooth_req(c: Cfg, t: Q) { c.a - t == 0 }
  invariant optional blocked_req(c: Cfg, t: Q) { c.a + c.b - t == 0 }
  change adjust(c: Cfg, da: Q, db: Q) {
    allow c.a = c.a + da cost 1;
    allow c.b = c.b + db cost 1;
  }
}
"#;
    let extra_law = r#"
law TightLaw using LiftS {
  invariant required lock_b(c: Cfg) { c.b == 0 }
}
"#;
    let map = r#"
archmap LiftMap using LiftS {
  origin o observed via static_analysis @ "l.rs:1";
  snapshot s1 by o {
    subject c1: Cfg { a = 0; b = 0; }
    subject cz1: CfgZ { a = 0; }
  }
}
"#;
    let ir = compile_inline_extra(schema, &[("a.law", main_law), ("b.law", extra_law)], map);

    // Smooth lift: BaseLaw.smooth_req with --compare-law TightLaw -> Established + future_req cert
    let (env_ok, ev_ok) = run_solve(
        &ir,
        Some(&tmp.path),
        &SolveRequest {
            change: "BaseLaw.adjust".to_owned(),
            snapshot: Some("s1".to_owned()),
            future_req: Some("BaseLaw.smooth_req".to_owned()),
            compare_laws: vec!["TightLaw".to_owned()],
            ..SolveRequest::default()
        },
    );
    assert_eq!(env_ok.verdict, Verdict::Established);
    assert!(
        env_ok
            .proof_scope
            .as_ref()
            .unwrap()
            .backends_used
            .contains(&BackendKind::MultiLift)
    );
    assert!(ev_ok.certificates.contains_key("future_req"));

    // Obstructed lift: blocked_req asks c.a + c.b - t == 0 while base_sum requires c.a + c.b == 0 -> Refuted!
    let mut req_dirs = BTreeMap::new();
    req_dirs.insert("t".to_owned(), "1".to_owned());
    let (env_obs, ev_obs) = run_solve(
        &ir,
        Some(&tmp.path),
        &SolveRequest {
            change: "BaseLaw.adjust".to_owned(),
            snapshot: Some("s1".to_owned()),
            future_req: Some("BaseLaw.blocked_req".to_owned()),
            req_dirs,
            compare_laws: vec!["TightLaw".to_owned()],
            ..SolveRequest::default()
        },
    );
    assert_eq!(env_obs.verdict, Verdict::Refuted);
    assert!(ev_obs.certificates.contains_key("future_req"));

    // Z domain with --future-req -> Undetermined(UnsupportedCoeffRing)
    let law_z = r#"
law ZFreq using LiftS {
  invariant optional req_z(c: CfgZ, t: Z) { c.a - t == 0 }
  change adj_z(c: CfgZ, da: Z) {
    allow c.a = c.a + da cost 1;
  }
}
"#;
    let ir_z = compile_inline_extra(schema, &[("a.law", law_z)], map);
    let (env_z, _) = run_solve(
        &ir_z,
        Some(&tmp.path),
        &SolveRequest {
            change: "ZFreq.adj_z".to_owned(),
            snapshot: Some("s1".to_owned()),
            future_req: Some("ZFreq.req_z".to_owned()),
            ..SolveRequest::default()
        },
    );
    assert_eq!(env_z.verdict, Verdict::Undetermined);
    assert!(
        env_z
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::UnsupportedCoeffRing.as_str())
    );
}

#[test]
fn solve_with_explicit_bind_isolates_target_subject() {
    let tmp = TempDir::new("bind");
    let schema = r#"
schema BindS version 1 {
  entity Acc "acc" { bal: Q "bal"; }
}
"#;
    let law = r#"
law BindLaw using BindS {
  change set_ten(a: Acc, d: Q) {
    allow a.bal = a.bal + d cost 1;
    goal a.bal' == 10;
  }
}
"#;
    let map = r#"
archmap BindMap using BindS {
  origin o observed via static_analysis @ "b.rs:1";
  snapshot s1 by o {
    subject a1: Acc { bal = 4; }
    subject a2: Acc { bal = 7; }
  }
}
"#;
    let ir = compile_inline_extra(schema, &[("a.law", law)], map);
    let mut bindings = BTreeMap::new();
    bindings.insert("a".to_owned(), ("s1".to_owned(), "a2".to_owned()));
    let (env, _) = run_solve(
        &ir,
        Some(&tmp.path),
        &SolveRequest {
            change: "BindLaw.set_ten".to_owned(),
            snapshot: Some("s1".to_owned()),
            bindings: bindings.clone(),
            ..SolveRequest::default()
        },
    );
    assert_eq!(env.verdict, Verdict::Established);
    assert_eq!(env.candidates.len(), 1);
    assert!(env.candidates[0].label.contains("d=3"));

    // Confirm verify --on h_sol_...#0 also succeeds.
    let h = env.handle.as_deref().unwrap();
    let vctx = CompileCtx {
        ir: &ir,
        state_dir: Some(&tmp.path),
        control: &Control::unlimited(),
        no_cache: false,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
    let (venv, _) = compile_and_run_verify(
        &vctx,
        &VerifyRequest {
            snapshot: Some("s1".to_owned()),
            on_handle: Some(format!("{h}#0")),
            bindings,
            ..VerifyRequest::default()
        },
    )
    .unwrap();
    assert_eq!(venv.verdict, Verdict::Established);
}
