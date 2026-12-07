//! Stage B-3 統合テスト（前半）: `compose` モード 1 (`--assemble`)・モード 2 (`--merge`)・モード 3 (`--visibility`)。

use archsig_common::control::Control;
use archsig_compiler::shigure_bridge::CompileCtx;
use archsig_compiler::{
    ComposeMode, ComposeRequest, SolveRequest, compile_and_run_compose, compile_and_run_solve,
};
use archsig_ir::{
    NextAction, SourceFreshness, UndeterminedCode, UnifiedIr, Verdict, resolve_exit_code,
};
use archsig_lang::check::check_bundle;
use archsig_lang::parser::{
    archmap::parse_archmap_file, law::parse_law_file, schema::parse_schema_file,
    workspace::parse_workspace_file,
};
use archsig_lang::span::SourceFile;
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
            "archsig_compose_spec_{name}_{}_{}",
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
    let ws = "workspace T {\n  root \".\";\n  schemas [\"a.atoms\"];\n  laws [\"a.law\"];\n  maps [\"a.archmap\"];\n}\n".to_owned();
    let f0 = SourceFile::new(0, "archsig.workspace".to_owned(), ws);
    let f1 = SourceFile::new(1, "a.atoms".to_owned(), schema.to_owned());
    let f2 = SourceFile::new(2, "a.law".to_owned(), law.to_owned());
    let f3 = SourceFile::new(3, "a.archmap".to_owned(), map.to_owned());
    let w = parse_workspace_file(&f0).unwrap();
    let s = parse_schema_file(&f1).unwrap();
    let l = parse_law_file(&f2).unwrap();
    let m = parse_archmap_file(&f3).unwrap();
    let bundle = check_bundle(vec![f0, f1, f2, f3], &w, &[s], &[l], &[m], None).unwrap();
    archsig_ir::lower_bundle(&bundle, None).unwrap()
}

fn run_compose(
    ir: &UnifiedIr,
    state_dir: Option<&Path>,
    req: &ComposeRequest,
) -> (archsig_ir::ResponseEnvelope, archsig_ir::EvidenceDoc) {
    let ctx = CompileCtx {
        ir,
        state_dir,
        control: &Control::unlimited(),
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
    compile_and_run_compose(&ctx, req).unwrap()
}

fn run_solve_handle(ir: &UnifiedIr, state_dir: &Path, change: &str, snapshot: &str) -> String {
    let ctx = CompileCtx {
        ir,
        state_dir: Some(state_dir),
        control: &Control::unlimited(),
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
    let (env, _) = compile_and_run_solve(
        &ctx,
        &SolveRequest {
            change: change.to_owned(),
            snapshot: Some(snapshot.to_owned()),
            ..SolveRequest::default()
        },
    )
    .unwrap();
    assert_eq!(env.verdict, Verdict::Established);
    format!("{}#0", env.handle.unwrap())
}

#[test]
fn mode1_assemble_3_teams_conflict_visibility_insufficient_and_missing() {
    let tmp = TempDir::new("assemble");
    let schema = r#"
schema AsmSch version 1 {
  entity Rec "r" {
    key: Z "key";
    qty: Z "qty";
    price: Z "price";
    total: Z "total";
  }
}
"#;
    let law = r#"
law AsmLaw using AsmSch {
  invariant required total_ok(r: Rec) { r.total == r.qty * r.price }
  correspondence link_ab(a: Rec -> b: Rec) {
    map a.key -> b.key;
  }
  correspondence link_bc(b: Rec -> c: Rec) {
    map b.key -> c.key;
  }
}
"#;
    let map = r#"
archmap AsmMap using AsmSch {
  origin o observed via static_analysis @ "asm.rs:1";
  snapshot s_ord by o {
    subject r1: Rec { key = 7; qty = 3; price = 10; total = 30; }
  }
  snapshot s_inv by o {
    subject r2: Rec { key = 7; qty = 3; price = 10; total = 30; }
  }
  snapshot s_bil by o {
    subject r3: Rec { key = 7; qty = 3; price = 10; total = 30; }
  }
  snapshot s_bad_overlap by o {
    subject r4: Rec { key = 7; qty = 9; price = 10; total = 90; }
  }
  snapshot s_bad_law_a by o {
    subject r5a: Rec { key = 7; qty = 3; price = 10; }
  }
  snapshot s_bad_law_b by o {
    subject r5b: Rec { key = 7; total = 99; }
  }
  snapshot s_disjoint by o {
    subject r6: Rec { key = 88; qty = 3; price = 10; total = 30; }
  }
  snapshot s_miss by o {
    subject r7: Rec { key = 99; qty = 3; total = 30; }
  }
  snapshot s_miss2 by o {
    subject r8: Rec { key = 99; qty = 3; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);

    // 1a. 3 担当整合統合 -> Established + reevaluation_verified
    let (env_ok, ev_ok) = run_compose(
        &ir,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::Assemble,
            snapshots: vec!["s_ord".to_owned(), "s_inv".to_owned(), "s_bil".to_owned()],
            correspondences: vec!["AsmLaw.link_ab".to_owned(), "AsmLaw.link_bc".to_owned()],
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env_ok.verdict, Verdict::Established);
    assert_eq!(
        resolve_exit_code(env_ok.verdict, env_ok.interrupt_kind),
        Ok(0)
    );
    assert!(env_ok.proof_scope.as_ref().unwrap().reevaluation_verified);
    assert!(ev_ok.certificates.contains_key("assembled_map"));

    // 1b. --join 付き重なり矛盾 -> Refuted (cech_overlap_conflict)
    let (env_con, ev_con) = run_compose(
        &ir,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::Assemble,
            snapshots: vec!["s_ord".to_owned(), "s_bad_overlap".to_owned()],
            joins: vec!["Rec.key==Rec.key".to_owned()],
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env_con.verdict, Verdict::Refuted);
    assert!(ev_con.certificates.contains_key("empty_witness"));

    // 1c. 個別値ではなく全体 Law 違反 -> Refuted (global_law_violated)
    let (env_law, _) = run_compose(
        &ir,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::Assemble,
            snapshots: vec!["s_bad_law_a".to_owned(), "s_bad_law_b".to_owned()],
            correspondences: vec!["AsmLaw.link_ab".to_owned()],
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env_law.verdict, Verdict::Refuted);

    // 1d. 共有キー一致なし -> Undetermined(VisibilityInsufficient) + compose --visibility
    let (env_vis, _) = run_compose(
        &ir,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::Assemble,
            snapshots: vec!["s_ord".to_owned(), "s_disjoint".to_owned()],
            correspondences: vec!["AsmLaw.link_ab".to_owned()],
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env_vis.verdict, Verdict::Undetermined);
    assert_eq!(
        resolve_exit_code(env_vis.verdict, env_vis.interrupt_kind),
        Ok(2)
    );
    assert!(
        env_vis
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::VisibilityInsufficient.as_str())
    );
    assert!(env_vis.next_actions.iter().any(|a| match a {
        NextAction::RunCommand { command, .. } => command.contains("compose --visibility"),
        _ => false,
    }));

    // 1e. 全体 Law 評価時の欠測 -> Undetermined(UnobservedDependency)
    let (env_miss, _) = run_compose(
        &ir,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::Assemble,
            snapshots: vec!["s_miss".to_owned(), "s_miss2".to_owned()],
            correspondences: vec!["AsmLaw.link_ab".to_owned()],
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env_miss.verdict, Verdict::Undetermined);
    assert!(
        env_miss
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::UnobservedDependency.as_str())
    );
    assert!(!env_miss.missing_slots.is_empty());
}

#[test]
fn mode2_merge_2pr_diagram_3pr_triple_lift_and_nonabelian_overlap() {
    let tmp = TempDir::new("merge");
    // 2a. 2 本 PR 合流（独立変更と競合）
    let sch2 = r#"
schema Merge2 version 1 {
  entity Acct "a" {
    x: Q "x";
    y: Q "y";
    z: Q "z";
  }
}
"#;
    let law2 = r#"
law Merge2Law using Merge2 {
  invariant required ok(a: Acct) { a.x + a.y == a.z }
  change pr_a(a: Acct, dx: Q, dz: Q) {
    allow a.x = a.x + dx cost 1;
    allow a.z = a.z + dz cost 1;
    goal a.x' == a.x + 2;
  }
  change pr_b(a: Acct, dy: Q, dz: Q) {
    allow a.y = a.y + dy cost 1;
    allow a.z = a.z + dz cost 1;
    goal a.y' == a.y + 3;
  }
  change pr_b_only_y(a: Acct, dy: Q) {
    allow a.y = a.y + dy cost 1;
    goal a.y' == a.y + 3;
  }
}
"#;
    let map2 = r#"
archmap Merge2Map using Merge2 {
  origin o observed via static_analysis @ "m2.rs:1";
  snapshot s1 by o {
    subject a1: Acct { x = 1; y = 1; z = 2; }
  }
}
"#;
    let ir2 = compile_inline(sch2, law2, map2);
    let h_a_z = run_solve_handle(&ir2, &tmp.path, "Merge2Law.pr_a", "s1");
    let h_b_z = run_solve_handle(&ir2, &tmp.path, "Merge2Law.pr_b", "s1");

    // 両 PR が異なる値に z を更新（a は z=4、b は z=5） -> 競合 Refuted
    let (env_conflict, _) = run_compose(
        &ir2,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::Merge,
            handles: vec![h_a_z, h_b_z],
            snapshots: vec!["s1".to_owned()],
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env_conflict.verdict, Verdict::Refuted);

    // 2 本が disjoint 更新で不変条件も保たれる場合（x+dx と y+dy 独立・z は pr_a で同期）
    let law_ok = r#"
law MergeOkLaw using Merge2 {
  invariant required bound_sum(a: Acct) { a.x + a.y <= 10 }
  change pa(a: Acct, dx: Q) {
    allow a.x = a.x + dx cost 1;
    goal a.x' == 3;
  }
  change pb(a: Acct, dy: Q) {
    allow a.y = a.y + dy cost 1;
    goal a.y' == 4;
  }
}
"#;
    let ir_ok = compile_inline(sch2, law_ok, map2);
    let h_pa = run_solve_handle(&ir_ok, &tmp.path, "MergeOkLaw.pa", "s1");
    let h_pb = run_solve_handle(&ir_ok, &tmp.path, "MergeOkLaw.pb", "s1");
    let (env_merged, ev_merged) = run_compose(
        &ir_ok,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::Merge,
            handles: vec![h_pa, h_pb],
            snapshots: vec!["s1".to_owned()],
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env_merged.verdict, Verdict::Established);
    assert!(
        env_merged
            .proof_scope
            .as_ref()
            .unwrap()
            .reevaluation_verified
    );
    assert!(
        ev_merged.certificates.contains_key("diagram"),
        "certs={:?}, summary={}",
        ev_merged.certificates.keys().collect::<Vec<_>>(),
        env_merged.summary
    );

    // 2b. 3 本 PR triple_lift (Q 上成立と Z 上 UnsupportedCoeffRing)
    let sch3 = r#"
schema Merge3 version 1 {
  entity Tri "t" { x1: Q "x1"; x2: Q "x2"; x3: Q "x3"; y: Q "y"; }
}
"#;
    let law3 = r#"
law Merge3Law using Merge3 {
  invariant required surf(t: Tri) { t.x1 * t.x2 * t.x3 == t.y * t.y }
  change p1(t: Tri, d: Q) { allow t.x1 = t.x1 + d cost 1; goal t.x1' == 1; }
  change p2(t: Tri, d: Q) { allow t.x2 = t.x2 + d cost 1; goal t.x2' == 1; }
  change p3(t: Tri, d: Q) { allow t.x3 = t.x3 + d cost 1; goal t.x3' == 1; }
  change amb(t: Tri, d1: Q, d2: Q, d3: Q, dy: Q) {
    allow t.x1 = t.x1 + d1 cost 1;
    allow t.x2 = t.x2 + d2 cost 1;
    allow t.x3 = t.x3 + d3 cost 1;
    allow t.y = t.y + dy cost 1;
  }
}
"#;
    let map3 = r#"
archmap Merge3Map using Merge3 {
  origin o observed via static_analysis @ "m3.rs:1";
  snapshot s1 by o {
    subject t1: Tri { x1 = 0; x2 = 0; x3 = 0; y = 0; }
  }
}
"#;
    let ir3 = compile_inline(sch3, law3, map3);
    let h1 = run_solve_handle(&ir3, &tmp.path, "Merge3Law.p1", "s1");
    let h2 = run_solve_handle(&ir3, &tmp.path, "Merge3Law.p2", "s1");
    let h3 = run_solve_handle(&ir3, &tmp.path, "Merge3Law.p3", "s1");
    let (env_tri, _) = run_compose(
        &ir3,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::Merge,
            handles: vec![h1, h2, h3],
            change: Some("Merge3Law.amb".to_owned()),
            snapshots: vec!["s1".to_owned()],
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env_tri.verdict, Verdict::Refuted);

    let sch_z = r#"
schema MergeZ version 1 {
  entity TriZ "tz" { x1: Z "x1"; x2: Z "x2"; }
}
"#;
    let law_z = r#"
law MergeZLaw using MergeZ {
  invariant required eqz(t: TriZ) { t.x1 - t.x1 == 0 }
  change p1(t: TriZ, d: Z) { allow t.x1 = t.x1 + d cost 1; goal t.x1' == 1; }
  change p2(t: TriZ, d: Z) { allow t.x2 = t.x2 + d cost 1; goal t.x2' == 1; }
  change p3(t: TriZ, d: Z) { allow t.x1 = t.x1 + d cost 1; goal t.x1' == 2; }
}
"#;
    let map_z = r#"
archmap MergeZMap using MergeZ {
  origin o observed via static_analysis @ "mz.rs:1";
  snapshot s1 by o {
    subject t1: TriZ { x1 = 0; x2 = 0; }
  }
}
"#;
    let ir_z = compile_inline(sch_z, law_z, map_z);
    let hz1 = run_solve_handle(&ir_z, &tmp.path, "MergeZLaw.p1", "s1");
    let hz2 = run_solve_handle(&ir_z, &tmp.path, "MergeZLaw.p2", "s1");
    let hz3 = run_solve_handle(&ir_z, &tmp.path, "MergeZLaw.p3", "s1");
    let (env_z_unsup, _) = run_compose(
        &ir_z,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::Merge,
            handles: vec![hz1, hz2, hz3],
            snapshots: vec!["s1".to_owned()],
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env_z_unsup.verdict, Verdict::Undetermined);
    assert!(
        env_z_unsup
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::UnsupportedCoeffRing.as_str())
    );

    // 2c. 3 パッチ+ nonabelian_overlap: S_3 自動生成元閉包（整合系 Established + 不整合系 Refuted）
    let sch_ov = r#"
schema OvSch version 1 {
  data Role "r" { A "a"; B "b"; C "c"; }
  entity Node "n" { r: Role "r"; }
}
"#;
    let law_ov = r#"
law OvLaw using OvSch {
  expose p1(n: Node) { reads n.r; }
  expose p2(n: Node) { reads n.r; }
  expose p3(n: Node) { reads n.r; }
  correspondence link12(n1: Node -> n2: Node) {
    symmetry rot {
      A -> B;
      B -> C;
      C -> A;
    }
    transition rot;
  }
  correspondence link23(n1: Node -> n2: Node) {
    symmetry flip {
      A -> B;
      B -> A;
    }
    transition flip;
  }
  correspondence link13(n1: Node -> n2: Node) {
    symmetry flip {
      A -> B;
      B -> A;
    }
    transition flip;
  }
}
"#;
    let map_ov = r#"
archmap OvMap using OvSch {
  origin o observed via static_analysis @ "ov.rs:1";
  snapshot s1 by o {
    subject n1: Node { r = Role.A; }
  }
}
"#;
    let ir_ov = compile_inline(sch_ov, law_ov, map_ov);
    let (env_ov, ev_ov) = run_compose(
        &ir_ov,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::Merge,
            exposes: vec![
                "OvLaw.p1".to_owned(),
                "OvLaw.p2".to_owned(),
                "OvLaw.p3".to_owned(),
            ],
            correspondences: vec![
                "OvLaw.link12".to_owned(),
                "OvLaw.link23".to_owned(),
                "OvLaw.link13".to_owned(),
            ],
            snapshots: vec!["s1".to_owned()],
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env_ov.verdict, Verdict::Established);
    let sh_wire = ev_ov.certificates["shigure_outcome"].to_canonical_json_line();
    assert!(sh_wire.contains("nonabelian_overlap"));

    // allow_symmetry を [id] に制限して非自明コサイクルが補正不能な場合は Refuted
    let law_ov_bad = r#"
law OvBadLaw using OvSch {
  expose p1(n: Node) { reads n.r; }
  expose p2(n: Node) { reads n.r; }
  expose p3(n: Node) { reads n.r; }
  correspondence link12(n1: Node -> n2: Node) {
    symmetry id {
      A -> A;
      B -> B;
      C -> C;
    }
    symmetry rot {
      A -> B;
      B -> C;
      C -> A;
    }
    transition rot;
    allow_symmetry [id];
  }
  correspondence link23(n1: Node -> n2: Node) {
    symmetry id {
      A -> A;
      B -> B;
      C -> C;
    }
    symmetry rot {
      A -> B;
      B -> C;
      C -> A;
    }
    transition rot;
    allow_symmetry [id];
  }
  correspondence link13(n1: Node -> n2: Node) {
    symmetry id {
      A -> A;
      B -> B;
      C -> C;
    }
    symmetry rot {
      A -> B;
      B -> C;
      C -> A;
    }
    transition rot;
    allow_symmetry [id];
  }
}
"#;
    let ir_ov_bad = compile_inline(sch_ov, law_ov_bad, map_ov);
    let (env_ov_bad, _) = run_compose(
        &ir_ov_bad,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::Merge,
            exposes: vec![
                "OvBadLaw.p1".to_owned(),
                "OvBadLaw.p2".to_owned(),
                "OvBadLaw.p3".to_owned(),
            ],
            correspondences: vec![
                "OvBadLaw.link12".to_owned(),
                "OvBadLaw.link23".to_owned(),
                "OvBadLaw.link13".to_owned(),
            ],
            snapshots: vec!["s1".to_owned()],
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env_ov_bad.verdict, Verdict::Refuted);
}

#[test]
fn mode3_visibility_finite_affine_nonlinear_and_limit() {
    let tmp = TempDir::new("vis");
    // 3a. 有限表モード: 現在の reads(m) だけでは不十分 + optional_reads(flag) で最小公開補完
    let sch_fin = r#"
schema VisFin version 1 {
  data Mode "m" { A "a"; B "b"; }
  entity Item "i" {
    m: Mode "m";
    flag: Bool "flag";
  }
}
"#;
    let law_fin = r#"
law VisFinLaw using VisFin {
  expose pub_api(i: Item) {
    reads i.m;
    optional_reads i.flag cost 2;
  }
  invariant required flag_ok(i: Item) { i.flag == true }
  change ch(i: Item, nm: Mode, nf: Bool) {
    allow i.m = nm cost 1;
    allow i.flag = nf cost 1;
  }
}
"#;
    let map_fin = r#"
archmap VisFinMap using VisFin {
  origin o observed via static_analysis @ "vf.rs:1";
  snapshot s1 by o {
    subject i1: Item { m = Mode.A; flag = true; }
  }
}
"#;
    let ir_fin = compile_inline(sch_fin, law_fin, map_fin);
    let (env_fin, ev_fin) = run_compose(
        &ir_fin,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::Visibility,
            exposes: vec!["VisFinLaw.pub_api".to_owned()],
            change: Some("VisFinLaw.ch".to_owned()),
            snapshots: vec!["s1".to_owned()],
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env_fin.verdict, Verdict::Established);
    assert!(ev_fin.certificates.contains_key("visibility_detail"));
    assert!(!env_fin.candidates.is_empty());

    // 有限表上限 max_enum_points 超過 -> ResourceLimitExceeded
    let mut ir_fin_lim = ir_fin;
    ir_fin_lim.limits.max_enum_points = 1;
    let (env_lim, _) = run_compose(
        &ir_fin_lim,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::Visibility,
            exposes: vec!["VisFinLaw.pub_api".to_owned()],
            change: Some("VisFinLaw.ch".to_owned()),
            snapshots: vec!["s1".to_owned()],
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env_lim.verdict, Verdict::Undetermined);
    assert!(
        env_lim
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::ResourceLimitExceeded.as_str())
    );

    // 3b. アフィン Q モード: 偽一致反例 + 最小コスト追加公開
    let sch_aff = r#"
schema VisAff version 1 {
  entity Pt "p" {
    x: Q "x";
    y: Q "y";
  }
}
"#;
    let law_aff = r#"
law VisAffLaw using VisAff {
  expose pub_api(p: Pt) {
    reads p.x;
    optional_reads p.y cost 1;
  }
  invariant required check_y(p: Pt) { p.y == 0 }
  change move(p: Pt, dx: Q, dy: Q) {
    allow p.x = p.x + dx cost 1;
    allow p.y = p.y + dy cost 1;
  }
}
"#;
    let map_aff = r#"
archmap VisAffMap using VisAff {
  origin o observed via static_analysis @ "va.rs:1";
  snapshot s1 by o {
    subject p1: Pt { x = 0; y = 0; }
  }
}
"#;
    let ir_aff = compile_inline(sch_aff, law_aff, map_aff);
    let (env_aff, ev_aff) = run_compose(
        &ir_aff,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::Visibility,
            exposes: vec!["VisAffLaw.pub_api".to_owned()],
            change: Some("VisAffLaw.move".to_owned()),
            snapshots: vec!["s1".to_owned()],
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env_aff.verdict, Verdict::Established);
    assert!(!env_aff.candidates.is_empty());
    let vjson = ev_aff.certificates["visibility_detail"].to_canonical_json_line();
    assert!(vjson.contains("initial_locally_visible"));

    // 3c. 非線形無限域 -> NonlinearPointExistenceOutOfScope
    let law_nl = r#"
law VisNlLaw using VisAff {
  expose pub_api(p: Pt) { reads p.x; }
  invariant required quad(p: Pt) { p.x * p.y == 1 }
  change move(p: Pt, dx: Q, dy: Q) {
    allow p.x = p.x + dx cost 1;
    allow p.y = p.y + dy cost 1;
  }
}
"#;
    let ir_nl = compile_inline(sch_aff, law_nl, map_aff);
    let (env_nl, _) = run_compose(
        &ir_nl,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::Visibility,
            exposes: vec!["VisNlLaw.pub_api".to_owned()],
            change: Some("VisNlLaw.move".to_owned()),
            snapshots: vec!["s1".to_owned()],
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env_nl.verdict, Verdict::Undetermined);
    assert!(
        env_nl
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::NonlinearPointExistenceOutOfScope.as_str())
    );
}
