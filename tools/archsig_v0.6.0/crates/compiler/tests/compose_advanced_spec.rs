//! Stage B-3 統合テスト（後半）: `compose` モード 4 (`--internal-replace`)・
//! モード 5 (`--migrate`)・モード 6 (`--compare-reading`)・中断・決定論性・キャッシュ。

use archsig_common::control::Control;
use archsig_compiler::shigure_bridge::CompileCtx;
use archsig_compiler::{ComposeMode, ComposeRequest, compile_and_run_compose};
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
            "archsig_compose_adv_{name}_{}_{}",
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

fn compile_multi(schema: &str, laws: &[(&str, &str)], map: &str) -> UnifiedIr {
    let law_list = laws
        .iter()
        .map(|(n, _)| format!("\"{n}\""))
        .collect::<Vec<_>>()
        .join(", ");
    let ws = format!(
        "workspace T {{\n  root \".\";\n  schemas [\"a.atoms\"];\n  laws [{law_list}];\n  maps [\"a.archmap\"];\n}}\n"
    );
    let f0 = SourceFile::new(0, "archsig.workspace".to_owned(), ws);
    let f1 = SourceFile::new(1, "a.atoms".to_owned(), schema.to_owned());
    let mut files = vec![f0.clone(), f1.clone()];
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
    archsig_ir::lower_bundle(&bundle, None).unwrap()
}

fn run_compose_ctl(
    ir: &UnifiedIr,
    state_dir: Option<&Path>,
    req: &ComposeRequest,
    control: &Control,
    no_cache: bool,
) -> (archsig_ir::ResponseEnvelope, archsig_ir::EvidenceDoc) {
    let ctx = CompileCtx {
        ir,
        state_dir,
        control,
        no_cache,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
    compile_and_run_compose(&ctx, req).unwrap()
}

fn run_compose(
    ir: &UnifiedIr,
    state_dir: Option<&Path>,
    req: &ComposeRequest,
) -> (archsig_ir::ResponseEnvelope, archsig_ir::EvidenceDoc) {
    run_compose_ctl(ir, state_dir, req, &Control::unlimited(), true)
}

#[test]
fn mode4_internal_replace_equiv_refuted_and_coeff_out_of_scope() {
    let tmp = TempDir::new("rep");
    let schema = r#"
schema RepSch version 1 {
  entity Mod "m" {
    pub_x: Q "pub_x";
    pub_y: Q "pub_y";
    priv_b: Q "priv_b";
    priv_a: Q "priv_a";
  }
}
"#;
    let boundary = r#"
law Boundary using RepSch {
  expose api(m: Mod) { reads m.pub_x, m.pub_y; }
}
"#;
    let before_eq = r#"
law ImplBefore using RepSch {
  invariant required rel_b(m: Mod) { m.pub_x - m.priv_b == 0 and m.priv_b - m.pub_y == 0 }
}
"#;
    let after_eq = r#"
law ImplAfterEq using RepSch {
  invariant required rel_a(m: Mod) { m.pub_x - 2 * m.priv_a == 0 and 2 * m.priv_a - m.pub_y == 0 }
}
"#;
    let after_diff = r#"
law ImplAfterDiff using RepSch {
  invariant required rel_d(m: Mod) { m.pub_x - m.priv_a == 0 and m.priv_a + 1 - m.pub_y == 0 }
}
"#;
    let map = r#"
archmap RepMap using RepSch {
  origin o observed via static_analysis @ "rep.rs:1";
  snapshot s1 by o {
    subject m1: Mod { pub_x = 0; pub_y = 0; priv_b = 0; priv_a = 0; }
  }
}
"#;
    let ir = compile_multi(
        schema,
        &[
            ("bnd.law", boundary),
            ("bef.law", before_eq),
            ("aeq.law", after_eq),
            ("adiff.law", after_diff),
        ],
        map,
    );

    // 4a. 内部変数を消去すると共有境界 (pub_x == pub_y) が厳密一致 -> Established
    let (env_eq, ev_eq) = run_compose(
        &ir,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::InternalReplace,
            exposes: vec!["Boundary.api".to_owned()],
            before_law: Some("ImplBefore".to_owned()),
            after_law: Some("ImplAfterEq".to_owned()),
            snapshots: vec!["s1".to_owned()],
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env_eq.verdict, Verdict::Established);
    assert!(ev_eq.certificates.contains_key("internal_replace"));

    // 4b. 共有関係が食い違う -> Refuted（1 点環境反例）
    let (env_diff, _) = run_compose(
        &ir,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::InternalReplace,
            exposes: vec!["Boundary.api".to_owned()],
            before_law: Some("ImplBefore".to_owned()),
            after_law: Some("ImplAfterDiff".to_owned()),
            snapshots: vec!["s1".to_owned()],
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env_diff.verdict, Verdict::Refuted);

    // 4c. Z 上での消去要求 -> UnsupportedCoeffRing
    let sch_z = r#"
schema RepZ version 1 {
  entity ModZ "mz" { px: Z "px"; py: Z "py"; iz: Z "iz"; }
}
"#;
    let bnd_z = r#"law BndZ using RepZ { expose api(m: ModZ) { reads m.px, m.py; } }"#;
    let bef_z = r#"law BefZ using RepZ { invariant required l(m: ModZ) { m.px == m.iz and m.iz == m.py } }"#;
    let aft_z = r#"law AftZ using RepZ { invariant required l(m: ModZ) { m.px == 2 * m.iz and 2 * m.iz == m.py } }"#;
    let map_z = r#"
archmap RepZMap using RepZ {
  origin o observed via static_analysis @ "rz.rs:1";
  snapshot s1 by o { subject m1: ModZ { px = 0; py = 0; iz = 0; } }
}
"#;
    let ir_z = compile_multi(
        sch_z,
        &[("bz.law", bnd_z), ("bf.law", bef_z), ("af.law", aft_z)],
        map_z,
    );
    let (env_z, _) = run_compose(
        &ir_z,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::InternalReplace,
            exposes: vec!["BndZ.api".to_owned()],
            before_law: Some("BefZ".to_owned()),
            after_law: Some("AftZ".to_owned()),
            snapshots: vec!["s1".to_owned()],
            ..ComposeRequest::default()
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
fn mode5_migrate_bridges_state_graph_tree_path_transfer_and_unbounded_n9() {
    let tmp = TempDir::new("mig");
    let schema = r#"
schema MigSch version 1 {
  entity Svc "s" {
    x: Q "x";
    y: Q "y";
    z: Q "z";
  }
}
"#;
    let law = r#"
law MigLaw using MigSch {
  operation inc(s: Svc) {
    s.x' = s.x + 1;
    s.y' = s.y + 1;
    s.z' = s.z + 1;
  }
  correspondence v1_to_v2(a: Svc -> b: Svc) {
    map a.x -> b.x;
    lift b.y = a.x;
    domain a.x == a.x;
    translate inc -> [inc];
    check_word w_ok(s: Svc) [inc(s)];
  }
  correspondence v2_to_v3(a: Svc -> b: Svc) {
    map a.x -> b.x;
    map a.y -> b.y;
    lift b.z = a.y;
    domain a.x == a.x;
    translate inc -> [inc];
  }
  migration rollout_bounded(s: Svc) {
    max_concurrent_changes 2;
    max_temporary_bridges 2;
    max_steps 3;
    bridge br_xy between p0 and p1;
    phase p0 resource 1;
    phase p1 resource 1;
    phase p2 resource 1;
    nudge s01 from p0 to p1 changes [s.x] cost 1 width 1;
    nudge s12 from p1 to p2 changes [s.y, s.z] cost 2 width 1 after s01;
  }
  migration rollout_unbounded(s: Svc) {
    max_concurrent_changes 1;
    phase p0 resource 1;
    phase p1 resource 1;
    nudge s01 from p0 to p1 changes [s.x] cost 1 width 1;
  }
  migration rollout_tight_budget(s: Svc) {
    max_concurrent_changes 1;
    max_temporary_bridges 0;
    max_steps 2;
    bridge b01 between p0 and p1;
    bridge b12 between p1 and p2;
    bridge b02 between p0 and p2;
    phase p0 resource 1;
    phase p1 resource 1;
    phase p2 resource 1;
    nudge s01 from p0 to p1 changes [s.x] cost 1 width 1;
  }
}
"#;
    // 注意: parser は `step` がキーワード
    let law = law.replace("nudge ", "step ");
    let map = r#"
archmap MigMap using MigSch {
  origin o observed via static_analysis @ "mig.rs:1";
  snapshot s1 by o {
    subject svc1: Svc { x = 1; y = 1; z = 1; }
  }
}
"#;
    let ir = compile_multi(schema, &[("m.law", &law)], map);

    // 5a. 全機能統合（named_bridges + state_graph + tree_groupoid + path + 多段 transfer + require_full_domain）
    let (env_ok, ev_ok) = run_compose(
        &ir,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::Migrate,
            migration: Some("MigLaw.rollout_bounded".to_owned()),
            correspondences: vec!["MigLaw.v1_to_v2".to_owned(), "MigLaw.v2_to_v3".to_owned()],
            require_full_domain: true,
            ..ComposeRequest::default()
        },
    );
    assert_eq!(
        env_ok.verdict,
        Verdict::Established,
        "summary={}, findings={:?}",
        env_ok.summary,
        env_ok.findings
    );
    assert!(ev_ok.certificates.contains_key("migration_plan"));
    assert!(ev_ok.certificates.contains_key("transfer"));
    assert!(ev_ok.certificates.contains_key("path"));
    let mp_json = ev_ok.certificates["migration_plan"].to_canonical_json_line();
    assert!(mp_json.contains("tree_groupoid"));
    assert!(mp_json.contains("named_bridges"));
    assert!(mp_json.contains("state_graph"));

    // 5b. 橋上限違反 (max_temporary_bridges = 0 で三角グラフ) -> Refuted
    let (env_ref, _) = run_compose(
        &ir,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::Migrate,
            migration: Some("MigLaw.rollout_tight_budget".to_owned()),
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env_ref.verdict, Verdict::Refuted);

    // 5c. N-9 無界探索（max_steps・--max-steps ともに未指定）-> UnboundedSearchOutOfScope + --max-steps 提案
    let (env_unb, _) = run_compose(
        &ir,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::Migrate,
            migration: Some("MigLaw.rollout_unbounded".to_owned()),
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env_unb.verdict, Verdict::Undetermined);
    assert_eq!(
        resolve_exit_code(env_unb.verdict, env_unb.interrupt_kind),
        Ok(2)
    );
    assert!(
        env_unb
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::UnboundedSearchOutOfScope.as_str())
    );
    assert!(env_unb.next_actions.iter().any(|a| match a {
        NextAction::RunCommand { command, .. } => command.contains("--max-steps"),
        _ => false,
    }));
}

#[test]
fn mode6_compare_reading_diagnostics_atlas_int_obs_disconnected_timeout_and_cache() {
    let tmp = TempDir::new("cmp");
    let schema = r#"
schema CmpSch version 1 {
  entity E "e" {
    a: Z "a";
    b: Z "b";
  }
}
"#;
    let coarse = r#"
law CoarseLaw using CmpSch {
  expose c0(e: E) { reads e.a, e.b; }
  invariant required sum_c(e: E) { e.a + e.b == 0 }
}
"#;
    let fine = r#"
law FineLaw using CmpSch {
  expose f0(e: E) { reads e.a, e.b; }
  expose f1(e: E) { reads e.b; }
  invariant required sum_f(e: E) { e.a + e.b == 0 }
}
"#;
    let fine_disconn = r#"
law FineDisconn using CmpSch {
  expose p0(e: E) { reads e.a; }
  expose p1(e: E) { reads e.b; }
  invariant required ok_d(e: E) { e.a == e.a }
}
"#;
    let corr = r#"
law CmpCorr using CmpSch {
  correspondence fine_to_coarse(f: E -> c: E) {
    map f.a -> c.a;
  }
}
"#;
    let map = r#"
archmap CmpMap using CmpSch {
  origin o observed via static_analysis @ "cmp.rs:1";
  snapshot s1 by o {
    subject e1: E { a = 0; b = 0; }
  }
}
"#;
    let ir = compile_multi(
        schema,
        &[
            ("c.law", coarse),
            ("f.law", fine),
            ("fd.law", fine_disconn),
            ("cc.law", corr),
        ],
        map,
    );

    // 6a. --coarse / --fine / --correspondence / --coeff-target Fp(2)
    let req_cmp = ComposeRequest {
        mode: ComposeMode::CompareReading,
        coarse: Some("CoarseLaw".to_owned()),
        fine: Some("FineLaw".to_owned()),
        correspondences: vec!["CmpCorr.fine_to_coarse".to_owned()],
        coeff_target: Some("Fp(2)".to_owned()),
        ..ComposeRequest::default()
    };
    let (env_1, ev_1) =
        run_compose_ctl(&ir, Some(&tmp.path), &req_cmp, &Control::unlimited(), false);
    assert_eq!(
        env_1.verdict,
        Verdict::Established,
        "summary={}, findings={:?}",
        env_1.summary,
        env_1.findings
    );
    assert!(ev_1.certificates.contains_key("diagnostics"));
    assert!(ev_1.certificates.contains_key("atlas"));
    assert!(ev_1.certificates.contains_key("integer_obstruction"));

    // 決定論性とキャッシュヒット確認
    let (env_2, ev_2) =
        run_compose_ctl(&ir, Some(&tmp.path), &req_cmp, &Control::unlimited(), false);
    assert_eq!(env_1.handle, env_2.handle);
    assert_eq!(
        env_1.to_canonical_json_line(true).unwrap(),
        env_2.to_canonical_json_line(true).unwrap()
    );
    assert_eq!(ev_1.to_pretty_json(), ev_2.to_pretty_json());

    // 6b. 非連結神経・パッチグラフ -> DisconnectedGraphOutOfScope
    let (env_disc, _) = run_compose(
        &ir,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::CompareReading,
            coarse: Some("CoarseLaw".to_owned()),
            fine: Some("FineDisconn".to_owned()),
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env_disc.verdict, Verdict::Undetermined);
    assert!(
        env_disc
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::DisconnectedGraphOutOfScope.as_str())
    );

    // 6c. 協調タイムアウト -> Verdict::Interrupted (exit 124)
    let int_tmp = TempDir::new("cmp_int");
    let ctl = Control::unlimited().with_timeout(Duration::from_nanos(1));
    let (env_int, _) = run_compose_ctl(&ir, Some(&int_tmp.path), &req_cmp, &ctl, true);
    assert_eq!(env_int.verdict, Verdict::Interrupted);
    assert_eq!(
        resolve_exit_code(env_int.verdict, env_int.interrupt_kind),
        Ok(124)
    );
}
