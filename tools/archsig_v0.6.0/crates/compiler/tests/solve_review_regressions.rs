//! PR #6882 敵対レビュー Finding 1〜5 に対する回帰テスト。

use archsig_common::control::Control;
use archsig_compiler::shigure_bridge::CompileCtx;
use archsig_compiler::{SolveRequest, compile_and_run_solve};
use archsig_ir::{
    BackendKind, NextAction, SourceFreshness, UndeterminedCode, UnifiedIr, Verdict, WireJson,
    lower_bundle, resolve_exit_code,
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
            "archsig_solve_rev_reg_{name}_{}_{}",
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

fn compile_inline_laws(schema: &str, laws: &[(&str, &str)], map: &str) -> UnifiedIr {
    let mut law_list = String::new();
    for (idx, (name, _)) in laws.iter().enumerate() {
        if idx > 0 {
            law_list.push_str(", ");
        }
        law_list.push_str(&format!("\"{name}\""));
    }
    let ws = format!(
        "workspace T {{\n  root \".\";\n  schemas [\"a.atoms\"];\n  laws [{law_list}];\n  maps [\"a.archmap\"];\n}}\n"
    );
    let mut files = Vec::new();
    let f0 = SourceFile::new(0, "archsig.workspace".to_owned(), ws);
    files.push(f0.clone());
    let f1 = SourceFile::new(1, "a.atoms".to_owned(), schema.to_owned());
    files.push(f1.clone());
    let mut next_id = 2usize;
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
    let s = parse_schema_file(&f1).unwrap();
    let m = parse_archmap_file(&fm).unwrap();
    let bundle = check_bundle(files, &w, &[s], &law_asts, &[m], None).unwrap();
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
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
    compile_and_run_solve(&ctx, req).unwrap()
}

fn wire_str<'a>(obj: &'a BTreeMap<String, WireJson>, key: &str) -> &'a str {
    match obj.get(key) {
        Some(WireJson::Str(s)) => s.as_str(),
        other => panic!("expected Str for `{key}`, found {other:?}"),
    }
}

fn wire_bool(obj: &BTreeMap<String, WireJson>, key: &str) -> bool {
    match obj.get(key) {
        Some(WireJson::Bool(b)) => *b,
        other => panic!("expected Bool for `{key}`, found {other:?}"),
    }
}

#[test]
fn finding1_optimize_pareto_front_views_multisubject_and_z_sufficiency() {
    let tmp = TempDir::new("f1");

    // 1. 絶対上書き Q 最適化: 正確な 4 点パレート前線 + supported_by_positive_weights + 再評価一致
    let schema_q = r#"
schema OptAbsQ version 1 {
  entity Acct "a" {
    x: Q "x";
    y: Q "y";
  }
}
"#;
    let law_q = r#"
law OptAbsQLaw using OptAbsQ {
  invariant required bal(a: Acct) { a.x + a.y == 0 }
  change abs_rep(a: Acct, dx: Q, dy: Q) {
    allow a.x = dx cost 2;
    allow a.y = dy cost 3;
    observe_cost a.x = 1;
    observe_cost a.y = 4;
  }
}
"#;
    let map_q = r#"
archmap OptAbsQMap using OptAbsQ {
  origin o observed via static_analysis @ "oaq.rs:1";
  snapshot s1 by o {
    subject a1: Acct { x = 5; y = -5; }
  }
}
"#;
    let ir_q = compile_inline_laws(schema_q, &[("a.law", law_q)], map_q);
    let (env_q, ev_q) = run_solve(
        &ir_q,
        Some(&tmp.path),
        &SolveRequest {
            change: "OptAbsQLaw.abs_rep".to_owned(),
            snapshot: Some("s1".to_owned()),
            optimize: vec!["scope".to_owned(), "cost".to_owned()],
            ..SolveRequest::default()
        },
    );
    assert_eq!(env_q.verdict, Verdict::Established);
    let ps_q = env_q.proof_scope.as_ref().unwrap();
    assert!(ps_q.backends_used.contains(&BackendKind::RepairObs));
    assert!(ps_q.reevaluation_verified);
    if let WireJson::Obj(rmap) = &ev_q.reevaluation {
        assert_eq!(rmap.get("checked"), Some(&WireJson::Bool(true)));
    } else {
        panic!("expected reevaluation object");
    }

    let pts: Vec<(&str, &str, bool)> = env_q
        .candidates
        .iter()
        .map(|c| {
            let WireJson::Obj(p) = &c.payload else {
                panic!("expected Obj payload");
            };
            (
                wire_str(p, "scope_cost"),
                wire_str(p, "min_observation_cost"),
                wire_bool(p, "supported_by_positive_weights"),
            )
        })
        .collect();
    assert_eq!(
        pts,
        vec![
            ("0", "5", true),
            ("2", "4", false),
            ("3", "1", true),
            ("5", "0", true),
        ]
    );

    // 2. 非線形 Q は --optimize で Undetermined(ApplicabilityConditionNotMet)
    let law_nl = r#"
law OptNlLaw using OptAbsQ {
  invariant required nl(a: Acct) { a.x * a.x == 4 }
  change fix_x(a: Acct, dx: Q) {
    allow a.x = dx cost 1;
    observe_cost a.x = 1;
  }
}
"#;
    let ir_nl = compile_inline_laws(schema_q, &[("a.law", law_nl)], map_q);
    let (env_nl, _) = run_solve(
        &ir_nl,
        Some(&tmp.path),
        &SolveRequest {
            change: "OptNlLaw.fix_x".to_owned(),
            snapshot: Some("s1".to_owned()),
            optimize: vec!["scope".to_owned()],
            ..SolveRequest::default()
        },
    );
    assert_eq!(env_nl.verdict, Verdict::Undetermined);
    assert!(
        env_nl
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::ApplicabilityConditionNotMet.as_str())
    );

    // 3. 複数 subject で独立探索変数の場合は edge ID が衝突せず成功し、4. view.observe_cost が採用される
    let law_view = r#"
law OptViewLaw using OptAbsQ {
  view obs_sum(a: Acct): Q observe_cost 1 = a.x + a.y;
  invariant required bal(a: Acct) { a.x + a.y == 0 }
  change reb_shared(a: Acct, dx: Q) {
    allow a.x = a.x + dx cost 2;
  }
  change reb_indep(a: Acct, b: Acct, dx1: Q, dx2: Q) {
    allow a.x = a.x + dx1 cost 2;
    allow b.x = b.x + dx2 cost 2;
  }
}
"#;
    let map_multi = r#"
archmap OptMultiMap using OptAbsQ {
  origin o observed via static_analysis @ "om.rs:1";
  snapshot s1 by o {
    subject a1: Acct { x = 1; y = -1; }
    subject a2: Acct { x = -3; y = 3; }
  }
}
"#;
    let ir_view = compile_inline_laws(schema_q, &[("a.law", law_view)], map_multi);
    // 単一変数 `dx` を 2 subject に結合展開（`--bind` 無し）すると独立パラメータ違反で Undetermined
    let (env_shared, _) = run_solve(
        &ir_view,
        Some(&tmp.path),
        &SolveRequest {
            change: "OptViewLaw.reb_shared".to_owned(),
            snapshot: Some("s1".to_owned()),
            optimize: vec!["scope".to_owned(), "cost".to_owned()],
            ..SolveRequest::default()
        },
    );
    assert_eq!(env_shared.verdict, Verdict::Undetermined);
    assert!(
        env_shared
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::ApplicabilityConditionNotMet.as_str())
    );

    let mut bind_multi = BTreeMap::new();
    bind_multi.insert("a".to_owned(), ("s1".to_owned(), "a1".to_owned()));
    bind_multi.insert("b".to_owned(), ("s1".to_owned(), "a2".to_owned()));
    let (env_view, _) = run_solve(
        &ir_view,
        Some(&tmp.path),
        &SolveRequest {
            change: "OptViewLaw.reb_indep".to_owned(),
            snapshot: Some("s1".to_owned()),
            bindings: bind_multi,
            optimize: vec!["scope".to_owned(), "cost".to_owned()],
            ..SolveRequest::default()
        },
    );
    assert_eq!(env_view.verdict, Verdict::Established);
    let uses_view_query = env_view.candidates.iter().any(|c| {
        if let WireJson::Obj(p) = &c.payload
            && let Some(WireJson::Arr(qs)) = p.get("optimal_query_set")
        {
            return qs
                .iter()
                .any(|q| matches!(q, WireJson::Str(s) if s.starts_with("obs_view_lin_")));
        }
        false
    });
    assert!(uses_view_query, "expected obs_view_lin query in candidates");

    // 5. Z 領域: 2 * c.n == c.m と observe_cost rem(c.m, 2) = 1 で整数十分性証明書が生成される
    let schema_z = r#"
schema OptZ2 version 1 {
  entity Counter "c" {
    n: Z "n";
    m: Z "m";
  }
}
"#;
    let law_z = r#"
law OptZ2Law using OptZ2 {
  invariant required parity(c: Counter) { 2 * c.n == c.m }
  change adj(c: Counter, dn: Z) {
    allow c.n = c.n + dn cost 1;
    observe_cost rem(c.m, 2) = 1;
  }
}
"#;
    let map_z = r#"
archmap OptZ2Map using OptZ2 {
  origin o observed via static_analysis @ "oz2.rs:1";
  snapshot s1 by o {
    subject c1: Counter { n = 2; m = 4; }
  }
}
"#;
    let ir_z = compile_inline_laws(schema_z, &[("a.law", law_z)], map_z);
    let (env_z, ev_z) = run_solve(
        &ir_z,
        Some(&tmp.path),
        &SolveRequest {
            change: "OptZ2Law.adj".to_owned(),
            snapshot: Some("s1".to_owned()),
            optimize: vec!["scope".to_owned(), "cost".to_owned()],
            ..SolveRequest::default()
        },
    );
    assert!(matches!(
        env_z.verdict,
        Verdict::Established | Verdict::Refuted
    ));
    let Some(WireJson::Obj(ro_obj)) = ev_z.certificates.get("repair_obs") else {
        panic!("expected repair_obs certificate");
    };
    assert!(
        matches!(ro_obj.get("integer_sufficiency"), Some(WireJson::Obj(_))),
        "expected integer_sufficiency certificate, got {:?}",
        ro_obj.get("integer_sufficiency")
    );
}

#[test]
fn finding2_finite_repair_bind_limit_exit2_and_when_missing() {
    let tmp = TempDir::new("f2");
    let schema = r#"
schema FinS version 1 {
  data Mode "mode" { A "a"; B "b"; C "c"; }
  entity Node "n" {
    active: Bool "active";
    mode: Mode "mode";
  }
}
"#;
    let law_bind = r#"
law FinLaw using FinS {
  invariant required is_c(n: Node) { n.mode == Mode.C }
  change set_mode(n: Node, x: Mode) {
    allow n.mode = x cost 1;
    goal n.mode' == Mode.C;
  }
  change gated(n: Node, x: Mode) when n.active {
    allow n.mode = x cost 1;
    goal n.mode' == Mode.C;
  }
}
"#;
    let map_two = r#"
archmap FinMap using FinS {
  origin o observed via static_analysis @ "fin.rs:1";
  snapshot s1 by o {
    subject n1: Node { active = true; mode = Mode.A; }
    subject n2: Node { active = true; mode = Mode.A; }
  }
  snapshot s_part by o {
    subject n1: Node { active = true; mode = Mode.A; }
    subject n2: Node { mode = Mode.A; }
  }
}
"#;
    let ir = compile_inline_laws(schema, &[("a.law", law_bind)], map_two);

    // 1. `--bind` は指定 subject (n2) のみに絞り込む
    let mut bindings = BTreeMap::new();
    bindings.insert("n".to_owned(), ("s1".to_owned(), "n2".to_owned()));
    let (env_b, _) = run_solve(
        &ir,
        Some(&tmp.path),
        &SolveRequest {
            change: "FinLaw.set_mode".to_owned(),
            snapshot: Some("s1".to_owned()),
            bindings,
            ..SolveRequest::default()
        },
    );
    assert_eq!(env_b.verdict, Verdict::Established);
    assert_eq!(env_b.candidates.len(), 1);
    let cand_str = format!("{:?}", env_b.candidates[0].payload);
    assert!(
        cand_str.contains("n2"),
        "expected n2 in candidate: {cand_str}"
    );
    assert!(
        !cand_str.contains("n1"),
        "unexpected n1 in candidate: {cand_str}"
    );

    // 2. max_enum_points 超過 -> Undetermined (exit 2, ResourceLimitExceeded, AdjustLimit)
    let mut ir_small = ir.clone();
    ir_small.limits.max_enum_points = 1;
    let (env_lim, _) = run_solve(
        &ir_small,
        Some(&tmp.path),
        &SolveRequest {
            change: "FinLaw.set_mode".to_owned(),
            snapshot: Some("s1".to_owned()),
            ..SolveRequest::default()
        },
    );
    assert_eq!(env_lim.verdict, Verdict::Undetermined);
    assert_eq!(
        resolve_exit_code(env_lim.verdict, env_lim.interrupt_kind),
        Ok(2)
    );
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

    // 3. change `when` が一部 entity で true・別 entity で未観測 -> Undetermined(UnobservedDependency) + missing_slots
    let (env_wm, _) = run_solve(
        &ir,
        Some(&tmp.path),
        &SolveRequest {
            change: "FinLaw.gated".to_owned(),
            snapshot: Some("s_part".to_owned()),
            ..SolveRequest::default()
        },
    );
    assert_eq!(env_wm.verdict, Verdict::Undetermined);
    assert_eq!(
        resolve_exit_code(env_wm.verdict, env_wm.interrupt_kind),
        Ok(2)
    );
    assert!(
        env_wm
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::UnobservedDependency.as_str())
    );
    assert!(
        env_wm
            .missing_slots
            .iter()
            .any(|m| m.subject == "n2" && m.field == "active")
    );
}

#[test]
fn finding3_view_expanded_mutable_when_guard_rejected() {
    let tmp = TempDir::new("f3");
    let schema = r#"
schema ViewWhenS version 1 {
  entity St "s" { v: Q "v"; }
}
"#;
    let map = r#"
archmap ViewWhenM using ViewWhenS {
  origin o observed via static_analysis @ "vw.rs:1";
  snapshot s1 by o {
    subject st1: St { v = 1; }
  }
}
"#;

    // 1. 不変条件 `when` が `view` 経由で可変フィールド `s.v` を読む場合
    let law_inv_view = r#"
law ViewWhenInv using ViewWhenS {
  view net(s: St): Q = s.v;
  invariant required check_v(s: St) when net(s) > 0 { s.v >= 1 }
  change c1(s: St, d: Q) {
    allow s.v = s.v + d cost 1;
  }
}
"#;
    let ir_iv = compile_inline_laws(schema, &[("a.law", law_inv_view)], map);
    let (env_iv, _) = run_solve(
        &ir_iv,
        Some(&tmp.path),
        &SolveRequest {
            change: "ViewWhenInv.c1".to_owned(),
            snapshot: Some("s1".to_owned()),
            ..SolveRequest::default()
        },
    );
    assert_eq!(env_iv.verdict, Verdict::Undetermined);
    assert!(
        env_iv
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::ApplicabilityConditionNotMet.as_str())
    );

    // 2. change `when` が `view` 経由で可変フィールド `s.v` を読む場合
    let law_ch_view = r#"
law ViewWhenCh using ViewWhenS {
  view net(s: St): Q = s.v;
  invariant required check_v(s: St) { s.v >= 1 }
  change c2(s: St, d: Q) when net(s) > 0 {
    allow s.v = s.v + d cost 1;
  }
}
"#;
    let ir_cv = compile_inline_laws(schema, &[("a.law", law_ch_view)], map);
    let (env_cv, _) = run_solve(
        &ir_cv,
        Some(&tmp.path),
        &SolveRequest {
            change: "ViewWhenCh.c2".to_owned(),
            snapshot: Some("s1".to_owned()),
            ..SolveRequest::default()
        },
    );
    assert_eq!(env_cv.verdict, Verdict::Undetermined);
    assert!(
        env_cv
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::ApplicabilityConditionNotMet.as_str())
    );
}

#[test]
fn finding4_solve_lower_when_missing_and_future_req_fidelity() {
    let tmp = TempDir::new("f4");
    let schema = r#"
schema F4S version 1 {
  entity Acct "a" {
    flag: Bool "flag";
    bal: Q "bal";
    tag: Q "tag";
  }
}
"#;
    // 1. 代数 solve でも change `when` の部分欠測が MissingSlot に保持される
    let law_wm = r#"
law F4WmLaw using F4S {
  invariant required non_neg(a: Acct) { a.bal >= 0 }
  change adj(a: Acct, d: Q) when a.flag {
    allow a.bal = a.bal + d cost 1;
  }
}
"#;
    let map_wm = r#"
archmap F4WmMap using F4S {
  origin o observed via static_analysis @ "f4w.rs:1";
  snapshot s1 by o {
    subject a1: Acct { flag = true; bal = 1; tag = 0; }
    subject a2: Acct { bal = 2; tag = 0; }
  }
}
"#;
    let ir_wm = compile_inline_laws(schema, &[("a.law", law_wm)], map_wm);
    let (env_wm, _) = run_solve(
        &ir_wm,
        Some(&tmp.path),
        &SolveRequest {
            change: "F4WmLaw.adj".to_owned(),
            snapshot: Some("s1".to_owned()),
            ..SolveRequest::default()
        },
    );
    assert_eq!(env_wm.verdict, Verdict::Undetermined);
    assert!(
        env_wm
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::UnobservedDependency.as_str())
    );
    assert!(
        env_wm
            .missing_slots
            .iter()
            .any(|m| m.subject == "a2" && m.field == "flag")
    );

    // 2. future_req: inv.when_expr・fix・--bind・2モジュール同名不変条件の保持
    let law_m1 = r#"
law FutM1 using F4S {
  invariant required rule(a: Acct) when a.flag { a.bal + a.tag == 0 }
  invariant optional req_tag(a: Acct, t: Q) { a.tag - t == 0 }
  change prep_fix(a: Acct, db: Q) {
    fix a.tag;
    allow a.bal = a.bal + db cost 1;
  }
  change prep_free(a: Acct, db: Q, dt: Q) {
    allow a.bal = a.bal + db cost 1;
    allow a.tag = a.tag + dt cost 1;
  }
  change prep_inv(a: Acct, db: Q) {
    allow a.bal = a.bal + db cost 1;
    invertible a.bal';
  }
}
"#;
    let law_m2 = r#"
law FutM2 using F4S {
  invariant required rule(a: Acct) { a.bal - a.tag == 0 }
}
"#;
    let map_fut = r#"
archmap FutMap using F4S {
  origin o observed via static_analysis @ "fut.rs:1";
  snapshot s1 by o {
    subject a1: Acct { flag = true; bal = 0; tag = 0; }
    subject a2: Acct { flag = false; bal = 0; tag = 0; }
  }
}
"#;
    let ir_fut = compile_inline_laws(schema, &[("m1.law", law_m1), ("m2.law", law_m2)], map_fut);

    // 2a. `--bind a=Acct:a1` + prep_free: FutM1.rule(when true) と FutM2.rule(同名) の両方が保持され Refuted
    let mut bind_a1 = BTreeMap::new();
    bind_a1.insert("a".to_owned(), ("s1".to_owned(), "a1".to_owned()));
    let mut dirs_t1 = BTreeMap::new();
    dirs_t1.insert("t".to_owned(), "1".to_owned());
    let (env_a1, _) = run_solve(
        &ir_fut,
        Some(&tmp.path),
        &SolveRequest {
            change: "FutM1.prep_free".to_owned(),
            snapshot: Some("s1".to_owned()),
            bindings: bind_a1,
            future_req: Some("FutM1.req_tag".to_owned()),
            req_dirs: dirs_t1.clone(),
            ..SolveRequest::default()
        },
    );
    assert_eq!(env_a1.verdict, Verdict::Refuted);

    // 2b. `--bind a=Acct:a2` + prep_free: a2.flag=false で FutM1.rule は除外され Established
    let mut bind_a2 = BTreeMap::new();
    bind_a2.insert("a".to_owned(), ("s1".to_owned(), "a2".to_owned()));
    let (env_a2, _) = run_solve(
        &ir_fut,
        Some(&tmp.path),
        &SolveRequest {
            change: "FutM1.prep_free".to_owned(),
            snapshot: Some("s1".to_owned()),
            bindings: bind_a2.clone(),
            future_req: Some("FutM1.req_tag".to_owned()),
            req_dirs: dirs_t1.clone(),
            ..SolveRequest::default()
        },
    );
    assert_eq!(env_a2.verdict, Verdict::Established);

    // 2c. `--bind a=Acct:a2` + prep_fix: `fix a.tag` が効いて tag=0 固定となり Refuted
    let (env_fix, _) = run_solve(
        &ir_fut,
        Some(&tmp.path),
        &SolveRequest {
            change: "FutM1.prep_fix".to_owned(),
            snapshot: Some("s1".to_owned()),
            bindings: bind_a2,
            future_req: Some("FutM1.req_tag".to_owned()),
            req_dirs: dirs_t1,
            ..SolveRequest::default()
        },
    );
    assert_eq!(env_fix.verdict, Verdict::Refuted);

    // 3. future_req で invertible 句がある場合 -> Undetermined(ApplicabilityConditionNotMet)
    let (env_inv, _) = run_solve(
        &ir_fut,
        Some(&tmp.path),
        &SolveRequest {
            change: "FutM1.prep_inv".to_owned(),
            snapshot: Some("s1".to_owned()),
            future_req: Some("FutM1.req_tag".to_owned()),
            ..SolveRequest::default()
        },
    );
    assert_eq!(env_inv.verdict, Verdict::Undetermined);
    assert!(
        env_inv
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::ApplicabilityConditionNotMet.as_str())
    );
}

#[test]
fn finding5_unique_z_non_unit_invertible_emits_empty_witness() {
    let tmp = TempDir::new("f5");
    let schema = r#"
schema InvZS version 1 {
  entity Pair "p" { a: Z "a"; b: Z "b"; }
}
"#;
    let law = r#"
law InvZLaw using InvZS {
  invariant required check_b(p: Pair) { p.b == 1 }
  change set_two(p: Pair, da: Z) {
    allow p.a = p.a + da cost 1;
    goal p.a' == 2;
    invertible p.a';
  }
}
"#;
    let map = r#"
archmap InvZMap using InvZS {
  origin o observed via static_analysis @ "iz.rs:1";
  snapshot s1 by o {
    subject p1: Pair { a = 1; b = 1; }
  }
}
"#;
    let ir = compile_inline_laws(schema, &[("a.law", law)], map);
    let (env, ev) = run_solve(
        &ir,
        Some(&tmp.path),
        &SolveRequest {
            change: "InvZLaw.set_two".to_owned(),
            snapshot: Some("s1".to_owned()),
            ..SolveRequest::default()
        },
    );
    assert_eq!(env.verdict, Verdict::Refuted);
    let Some(ew) = ev.certificates.get("empty_witness") else {
        panic!("expected empty_witness certificate on unique Z unit refutation");
    };
    let ew_str = format!("{ew:?}");
    assert!(
        ew_str.contains("unique_z_non_unit_invertible"),
        "expected unique_z_non_unit_invertible in {ew_str}"
    );
}
