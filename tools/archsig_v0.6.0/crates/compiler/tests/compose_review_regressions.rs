//! Stage B-3 PR #6884 敵対レビュー指摘 1–6 の回帰テスト（偽陽性・黙殺・フォールバック遮断）。

use archsig_common::control::Control;
use archsig_compiler::shigure_bridge::CompileCtx;
use archsig_compiler::{
    ComposeMode, ComposeRequest, SolveRequest, compile_and_run_compose, compile_and_run_solve,
};
use archsig_ir::{SourceFreshness, UndeterminedCode, UnifiedIr, Verdict, resolve_exit_code};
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
            "archsig_compose_rev_{name}_{}_{}",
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
    let mut law_asts = Vec::with_capacity(laws.len());
    for (lname, lsrc) in laws {
        let lf = SourceFile::new(next_id, (*lname).to_owned(), (*lsrc).to_owned());
        next_id += 1;
        files.push(lf.clone());
        law_asts.push(parse_law_file(&lf).unwrap());
    }
    let fm = SourceFile::new(next_id, "a.archmap".to_owned(), map.to_owned());
    files.push(fm.clone());

    let ws_ast = parse_workspace_file(&f0).unwrap();
    let s_ast = parse_schema_file(&f1).unwrap();
    let m_ast = parse_archmap_file(&fm).unwrap();
    let bundle = check_bundle(files, &ws_ast, &[s_ast], &law_asts, &[m_ast], None).unwrap();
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

fn solve_handle(ir: &UnifiedIr, state_dir: &Path, target: &str, snap: &str) -> String {
    let ctx = CompileCtx {
        ir,
        state_dir: Some(state_dir),
        control: &Control::unlimited(),
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
    let req = SolveRequest {
        change: target.to_owned(),
        snapshot: Some(snap.to_owned()),
        ..SolveRequest::default()
    };
    let (env, _) = compile_and_run_solve(&ctx, &req).unwrap();
    assert_eq!(env.verdict, Verdict::Established);
    format!("{}#0", env.handle.unwrap())
}

#[test]
fn f1_compare_reading_incompatible_laws_disconnected_with_corr_and_multi_chart() {
    let tmp = TempDir::new("f1");
    let schema = r#"
schema F1Sch version 1 {
  entity E "e" { a: Q "a"; b: Q "b"; c: Q "c"; }
}
"#;
    let coarse = r#"
law CoarseBad using F1Sch {
  expose c0(e: E) { reads e.a, e.b; }
  invariant required sum_zero(e: E) { e.a + e.b == 0 }
}
"#;
    let fine_incompat = r#"
law FineBad using F1Sch {
  expose f0(e: E) { reads e.a, e.b; }
  expose f1(e: E) { reads e.b; }
  invariant required diff_five(e: E) { e.a - e.b == 5 }
}
"#;
    let fine_disconn = r#"
law FineDis using F1Sch {
  expose p0(e: E) { reads e.a; }
  expose p1(e: E) { reads e.b; }
  invariant required sum_ok(e: E) { e.a + e.b == 0 }
}
"#;
    let corr = r#"
law F1Corr using F1Sch {
  correspondence f_to_c(f: E -> c: E) { map f.a -> c.a; }
}
"#;
    let coarse_multi = r#"
law CoarseMulti using F1Sch {
  expose c0(e: E) { reads e.a, e.b; }
  expose c1(e: E) { reads e.b, e.c; }
  invariant required eq_ok(e: E) { e.a + e.b == 0 }
}
"#;
    let fine_multi = r#"
law FineMulti using F1Sch {
  expose f0(e: E) { reads e.a, e.b; }
  expose f1(e: E) { reads e.b, e.c; }
  invariant required eq_ok_f(e: E) { e.a + e.b == 0 }
}
"#;
    let map = r#"
archmap F1Map using F1Sch {
  origin o observed via static_analysis @ "f1.rs:1";
  snapshot s1 by o { subject e1: E { a = 0; b = 0; c = 0; } }
}
"#;
    let ir = compile_multi(
        schema,
        &[
            ("c.law", coarse),
            ("f.law", fine_incompat),
            ("fd.law", fine_disconn),
            ("cc.law", corr),
            ("cm.law", coarse_multi),
            ("fm.law", fine_multi),
        ],
        map,
    );

    // 1. Incompatible required invariants -> Refuted (not Established)
    let (env_incompat, _) = run_compose(
        &ir,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::CompareReading,
            coarse: Some("CoarseBad".to_owned()),
            fine: Some("FineBad".to_owned()),
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env_incompat.verdict, Verdict::Refuted);
    assert!(
        env_incompat
            .findings
            .iter()
            .any(|f| f.code == "compare_reading_law_incompatibility")
    );

    // 2. Disconnected expose patches WITH correspondence map -> DisconnectedGraphOutOfScope (no bypass)
    let (env_disc, _) = run_compose(
        &ir,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::CompareReading,
            coarse: Some("CoarseBad".to_owned()),
            fine: Some("FineDis".to_owned()),
            correspondences: vec!["F1Corr.f_to_c".to_owned()],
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

    // 3. Multi-chart coarse vs fine -> AtlasRefinementSpec executed and Established
    let (env_multi, ev_multi) = run_compose(
        &ir,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::CompareReading,
            coarse: Some("CoarseMulti".to_owned()),
            fine: Some("FineMulti".to_owned()),
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env_multi.verdict, Verdict::Established);
    let atlas_wire = ev_multi.certificates["atlas"].to_canonical_json_line();
    assert!(atlas_wire.contains("\"refinement\":{"));
}

#[test]
fn f2_visibility_compound_reads_inequality_z_fp_sign_coupled_allow_and_mixed() {
    let tmp = TempDir::new("f2");
    // Compound reads + coupled allow + inequality invariant
    let sch_q = r#"
schema F2Q version 1 {
  entity Pt "p" { x: Q "x"; y: Q "y"; }
}
"#;
    let law_sum_only = r#"
law F2Sum using F2Q {
  expose api(p: Pt) {
    reads p.x + p.y;
    optional_reads p.x cost 1;
  }
  invariant required check_x(p: Pt) { p.x == 0 }
  change ch(p: Pt, dx: Q) {
    allow p.x = p.x + dx cost 1;
    allow p.y = p.y - dx cost 1;
  }
}
"#;
    let law_ineq = r#"
law F2Ineq using F2Q {
  expose api(p: Pt) { reads p.x + p.y; }
  invariant required pos_x(p: Pt) { p.x >= 0 }
  change ch(p: Pt, dx: Q) {
    allow p.x = p.x + dx cost 1;
    allow p.y = p.y - dx cost 1;
  }
}
"#;
    let map_q = r#"
archmap F2QMap using F2Q {
  origin o observed via static_analysis @ "f2q.rs:1";
  snapshot s1 by o { subject p1: Pt { x = 0; y = 0; } }
}
"#;
    let ir_ineq = compile_multi(sch_q, &[("ineq.law", law_ineq)], map_q);
    let ir_sum = compile_multi(sch_q, &[("sum.law", law_sum_only)], map_q);

    // 1. Inequality invariant must return Undetermined(ApplicabilityConditionNotMet), NOT Established
    let (env_ineq, _) = run_compose(
        &ir_ineq,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::Visibility,
            exposes: vec!["F2Ineq.api".to_owned()],
            change: Some("F2Ineq.ch".to_owned()),
            snapshots: vec!["s1".to_owned()],
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env_ineq.verdict, Verdict::Undetermined);
    assert!(
        env_ineq
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::ApplicabilityConditionNotMet.as_str())
    );

    // 2. reads p.x + p.y with coupled dx=1 -> (1, -1) preserves p.x + p.y == 0 while breaking p.x == 0
    // -> must NOT be initially locally visible; requires optional_reads p.x (cost 1)
    let (env_sum, ev_sum) = run_compose(
        &ir_sum,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::Visibility,
            exposes: vec!["F2Sum.api".to_owned()],
            change: Some("F2Sum.ch".to_owned()),
            snapshots: vec!["s1".to_owned()],
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env_sum.verdict, Verdict::Established);
    let vd = ev_sum.certificates["visibility_detail"].to_canonical_json_line();
    assert!(vd.contains("\"initial_locally_visible\":false"));
    assert!(
        env_sum
            .candidates
            .iter()
            .any(|c| c.label.contains("F2Sum.api::opt_0"))
    );

    // 3. Z and Fp(5) constant sign check (p.y == 2 holds initially at y=2 and breaks when y shifts)
    let sch_z = r#"
schema F2Z version 1 {
  entity Pz "p" { x: Z "x"; y: Z "y"; }
}
"#;
    let law_z = r#"
law F2ZLaw using F2Z {
  expose api(p: Pz) { reads p.x; optional_reads p.y cost 1; }
  invariant required y_two(p: Pz) { p.y == 2 }
  change ch(p: Pz, dx: Z, dy: Z) { allow p.x = p.x + dx cost 1; allow p.y = p.y + dy cost 1; }
}
"#;
    let map_z = r#"
archmap F2ZMap using F2Z {
  origin o observed via static_analysis @ "f2z.rs:1";
  snapshot s1 by o { subject p1: Pz { x = 0; y = 2; } }
}
"#;
    let ir_z = compile_multi(sch_z, &[("z.law", law_z)], map_z);
    let (env_z, _) = run_compose(
        &ir_z,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::Visibility,
            exposes: vec!["F2ZLaw.api".to_owned()],
            change: Some("F2ZLaw.ch".to_owned()),
            snapshots: vec!["s1".to_owned()],
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env_z.verdict, Verdict::Established);

    // 4. Mixed Bool + Z parameter -> UnsupportedCompletionClass (exit 2), NOT IrError::Invalid (exit 65)
    let sch_mix = r#"
schema F2Mix version 1 {
  entity Mix "m" { b: Bool "b"; n: Z "n"; }
}
"#;
    let law_mix = r#"
law F2MixLaw using F2Mix {
  expose api(m: Mix) { reads m.b; }
  invariant required ok(m: Mix) { m.b == true }
  change ch(m: Mix, nb: Bool, dn: Z) { allow m.b = nb cost 1; allow m.n = m.n + dn cost 1; }
}
"#;
    let map_mix = r#"
archmap F2MixMap using F2Mix {
  origin o observed via static_analysis @ "f2m.rs:1";
  snapshot s1 by o { subject m1: Mix { b = true; n = 0; } }
}
"#;
    let ir_mix = compile_multi(sch_mix, &[("mix.law", law_mix)], map_mix);
    let (env_mix, _) = run_compose(
        &ir_mix,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::Visibility,
            exposes: vec!["F2MixLaw.api".to_owned()],
            change: Some("F2MixLaw.ch".to_owned()),
            snapshots: vec!["s1".to_owned()],
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env_mix.verdict, Verdict::Undetermined);
    assert_eq!(
        resolve_exit_code(env_mix.verdict, env_mix.interrupt_kind),
        Ok(2)
    );
    assert!(
        env_mix
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::UnsupportedCompletionClass.as_str())
    );
}

#[test]
fn f3_internal_replace_boundary_leak_and_strict_iso() {
    let tmp = TempDir::new("f3");
    let schema = r#"
schema F3Sch version 1 {
  entity M "m" { pub_x: Q "pub_x"; pub_y: Q "pub_y"; ext_s: Q "ext_s"; priv_b: Q "priv_b"; priv_a: Q "priv_a"; }
}
"#;
    let bnd = r#"
law Bnd using F3Sch {
  expose api(m: M) { reads m.pub_x, m.pub_y; }
}
"#;
    let bef_leak = r#"
law BefLeak using F3Sch {
  invariant required r(m: M) { m.pub_x == m.ext_s and m.pub_y == m.ext_s }
}
"#;
    let aft_leak = r#"
law AftLeak using F3Sch {
  invariant required r(m: M) { m.pub_x == m.ext_s and m.pub_y == m.ext_s }
}
"#;
    let bef_ok = r#"
law BefOk using F3Sch {
  invariant required r(m: M) { m.pub_x == m.priv_b and m.priv_b == m.pub_y }
}
"#;
    let aft_ok = r#"
law AftOk using F3Sch {
  invariant required r(m: M) { m.pub_x == 2 * m.priv_a and 2 * m.priv_a == m.pub_y }
}
"#;
    let corr_iso = r#"
law CorrIso using F3Sch {
  correspondence iso(b: M -> a: M) {
    map b.pub_x -> a.pub_x;
    map b.pub_y -> a.pub_y;
    lift a.priv_a = 1/2 * b.priv_b;
  }
}
"#;
    let map = r#"
archmap F3Map using F3Sch {
  origin o observed via static_analysis @ "f3.rs:1";
  snapshot s1 by o { subject m1: M { pub_x = 0; pub_y = 0; ext_s = 0; priv_b = 0; priv_a = 0; } }
}
"#;
    let ir = compile_multi(
        schema,
        &[
            ("b.law", bnd),
            ("bl.law", bef_leak),
            ("al.law", aft_leak),
            ("bo.law", bef_ok),
            ("ao.law", aft_ok),
            ("ci.law", corr_iso),
        ],
        map,
    );

    // Boundary leak via non-exposed shared dependency m.ext_s -> Undetermined(ApplicabilityConditionNotMet)
    let (env_leak, ev_leak) = run_compose(
        &ir,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::InternalReplace,
            exposes: vec!["Bnd.api".to_owned()],
            before_law: Some("BefLeak".to_owned()),
            after_law: Some("AftLeak".to_owned()),
            snapshots: vec!["s1".to_owned()],
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env_leak.verdict, Verdict::Undetermined);
    assert!(
        env_leak
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::ApplicabilityConditionNotMet.as_str())
    );
    let rep_json = ev_leak.certificates["internal_replace"].to_canonical_json_line();
    assert!(rep_json.contains("\"closed_cover_valid\":false"));

    // Genuine strict iso correspondence lift expression (priv_b / 2 -> 2 * a.priv_a = pub_x)
    let (env_iso, ev_iso) = run_compose(
        &ir,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::InternalReplace,
            exposes: vec!["Bnd.api".to_owned()],
            before_law: Some("BefOk".to_owned()),
            after_law: Some("AftOk".to_owned()),
            correspondences: vec!["CorrIso.iso".to_owned()],
            snapshots: vec!["s1".to_owned()],
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env_iso.verdict, Verdict::Established);
    let iso_json = ev_iso.certificates["internal_replace"].to_canonical_json_line();
    assert!(iso_json.contains("\"strict_iso_verified\":true"));
}

#[test]
fn f4_f5_f6_migrate_merge_and_assemble_regressions() {
    let tmp = TempDir::new("f456");

    // F4: Migrate real operation updates detect bad_inc + strict tree precedence
    let sch4 = r#"
schema F4Sch version 1 {
  entity S "s" { x: Q "x"; y: Q "y"; }
}
"#;
    let law4 = r#"
law F4Law using F4Sch {
  operation old_inc(s: S) {
    s.x' = s.x + 1;
  }
  operation bad_new_inc(s: S) {
    s.x' = s.x + 99;
    s.y' = s.y + 1;
  }
  correspondence v1_to_v2(a: S -> b: S) {
    map a.x -> b.x;
    lift b.y = a.x;
    translate bad_new_inc -> [old_inc];
    check_word w(s: S) [bad_new_inc(s)];
  }
  migration m_bad(s: S) {
    max_steps 2;
    phase p0 resource 1;
    phase p1 resource 1;
    nudge s01 from p0 to p1 changes [s.x] cost 1 width 1;
  }
  migration m_strict(s: S) {
    max_steps 1;
    phase p0 resource 1;
    phase p1 resource 1;
    nudge s01 from p0 to p1 changes [s.x] cost 1 width 1;
    nudge s02 from p0 to p1 changes [s.y] cost 1 width 1 after s01;
  }
}
"#
    .replace("nudge ", "step ");
    let map4 = r#"
archmap F4Map using F4Sch {
  origin o observed via static_analysis @ "f4.rs:1";
  snapshot s1 by o { subject s0: S { x = 1; y = 1; } }
}
"#;
    let ir4 = compile_multi(sch4, &[("f4.law", &law4)], map4);
    let (env_bad_op, _) = run_compose(
        &ir4,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::Migrate,
            migration: Some("F4Law.m_bad".to_owned()),
            correspondences: vec!["F4Law.v1_to_v2".to_owned()],
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env_bad_op.verdict, Verdict::Refuted);

    let (env_strict, _) = run_compose(
        &ir4,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::Migrate,
            migration: Some("F4Law.m_strict".to_owned()),
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env_strict.verdict, Verdict::Refuted);

    // F5: Nonabelian overlap effective_descent=false on disjoint exposes + triple_lift mutable guard & missing non-mutable slot
    let sch5 = r#"
schema F5Sch version 1 {
  data R "r" { A "a"; B "b"; C "c"; }
  entity N "n" { r: R "r"; u: Q "u"; v: Q "v"; mut_g: Q "mg"; }
}
"#;
    let law5 = r#"
law F5Law using F5Sch {
  expose p1(n: N) { reads n.r; }
  expose p2(n: N) { reads n.r; }
  expose p3_disjoint(n: N) { reads n.u; }
  correspondence link12(a: N -> b: N) {
    symmetry rot { A -> B; B -> C; C -> A; }
    transition rot;
  }
  correspondence link23(a: N -> b: N) {
    symmetry flip { A -> B; B -> A; }
    transition flip;
  }
  correspondence link13(a: N -> b: N) {
    symmetry rot { A -> B; B -> C; C -> A; }
    transition rot;
  }
  invariant required tri(n: N) when (n.mut_g == 0) { n.u + n.v == 0 }
  change c1(n: N, d: Q) { allow n.u = n.u + d cost 1; allow n.v = n.v - d cost 1; goal n.u' == 1; }
  change c2(n: N, d: Q) { allow n.v = n.v + d cost 1; allow n.u = n.u - d cost 1; goal n.v' == 2; }
  change c3(n: N, d: Q) { allow n.u = n.u + d cost 1; allow n.v = n.v - d cost 1; goal n.u' == 3; }
  change amb(n: N, du: Q, dv: Q, dm: Q) {
    allow n.u = n.u + du cost 1;
    allow n.v = n.v + dv cost 1;
    allow n.mut_g = n.mut_g + dm cost 1;
  }
}
"#;
    let map5 = r#"
archmap F5Map using F5Sch {
  origin o observed via static_analysis @ "f5.rs:1";
  snapshot s1 by o { subject n1: N { r = R.A; u = 0; v = 0; mut_g = 0; } }
}
"#;
    let ir5 = compile_multi(sch5, &[("f5.law", law5)], map5);
    let (env_desc, _) = run_compose(
        &ir5,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::Merge,
            exposes: vec![
                "F5Law.p1".to_owned(),
                "F5Law.p2".to_owned(),
                "F5Law.p3_disjoint".to_owned(),
            ],
            correspondences: vec![
                "F5Law.link12".to_owned(),
                "F5Law.link23".to_owned(),
                "F5Law.link13".to_owned(),
            ],
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env_desc.verdict, Verdict::Undetermined);
    assert!(
        env_desc
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::ApplicabilityConditionNotMet.as_str())
    );

    let h1 = solve_handle(&ir5, &tmp.path, "F5Law.c1", "s1");
    let h2 = solve_handle(&ir5, &tmp.path, "F5Law.c2", "s1");
    let h3 = solve_handle(&ir5, &tmp.path, "F5Law.c3", "s1");
    let (env_guard, _) = run_compose(
        &ir5,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::Merge,
            handles: vec![h1, h2, h3],
            change: Some("F5Law.amb".to_owned()),
            snapshots: vec!["s1".to_owned()],
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env_guard.verdict, Verdict::Undetermined);
    assert!(
        env_guard
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::ApplicabilityConditionNotMet.as_str())
    );

    // F6: Assemble real operation naturality conflict + cross-entity invariant evaluation
    let sch6 = r#"
schema F6Sch version 1 {
  entity Order "o" { key: Z "key"; x: Z "x"; }
  entity Invoice "i" { key: Z "key"; inv_ok: Bool "inv_ok"; }
}
"#;
    let law6 = r#"
law F6Law using F6Sch {
  invariant required inv_valid(i: Invoice) { i.inv_ok == true }
  operation bump_o(o: Order) { o.key' = o.key + 1; o.x' = o.x; }
  operation stay_i(i: Invoice) { i.key' = i.key; i.inv_ok' = i.inv_ok; }
  correspondence o_to_i_bad(o: Order -> i: Invoice) {
    map o.key -> i.key;
    translate bump_o -> [stay_i];
  }
  correspondence o_to_i_no_tr(o: Order -> i: Invoice) {
    map o.key -> i.key;
  }
}
"#;
    let map6 = r#"
archmap F6Map using F6Sch {
  origin o observed via static_analysis @ "f6.rs:1";
  snapshot s_ord by o { subject o1: Order { key = 7; x = 10; } }
  snapshot s_inv_bad by o { subject i1: Invoice { key = 7; inv_ok = false; } }
}
"#;
    let ir6 = compile_multi(sch6, &[("f6.law", law6)], map6);

    let (env_nat, _) = run_compose(
        &ir6,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::Assemble,
            snapshots: vec!["s_ord".to_owned(), "s_inv_bad".to_owned()],
            correspondences: vec!["F6Law.o_to_i_bad".to_owned()],
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env_nat.verdict, Verdict::Refuted);
    assert!(
        env_nat
            .findings
            .iter()
            .any(|f| f.code == "operation_naturality_conflict")
    );

    let (env_cross, _) = run_compose(
        &ir6,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::Assemble,
            snapshots: vec!["s_ord".to_owned(), "s_inv_bad".to_owned()],
            correspondences: vec!["F6Law.o_to_i_no_tr".to_owned()],
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env_cross.verdict, Verdict::Refuted);
    assert!(
        env_cross
            .findings
            .iter()
            .any(|f| f.code == "global_law_violated")
    );
}

#[test]
fn rerun3_migrate_preserve_optional_and_compare_reading_interrupt_and_vis_unknown() {
    let tmp = TempDir::new("rerun3");

    // F1: migrate preserve が optional invariant (when付き / スカラー引数付き) を素通りせず拒否する
    let sch1 = r#"
schema R3M version 1 {
  entity E "e" { a: Z "a"; b: Z "b"; }
}
"#;
    let law_opt_when = r#"
law OptWhen using R3M {
  invariant optional ow(e: E) when (e.a == 0) { e.b == 0 }
  operation step_ok(e: E) { e.b' = e.b; }
  correspondence c(a: E -> b: E) {
    map a.a -> b.a;
    map a.b -> b.b;
    preserve ow;
    translate step_ok -> [step_ok];
  }
  migration mig(e: E) {
    max_steps 1;
    phase p0 resource 1;
    phase p1 resource 1;
    step s01 from p0 to p1 changes [e.b] cost 1 width 1;
  }
}
"#;
    let law_opt_scalar = r#"
law OptScalar using R3M {
  invariant optional os(e: E, k: Z) { e.b == k }
  operation step_ok(e: E) { e.b' = e.b; }
  correspondence c(a: E -> b: E) {
    map a.a -> b.a;
    map a.b -> b.b;
    preserve os;
    translate step_ok -> [step_ok];
  }
  migration mig(e: E) {
    max_steps 1;
    phase p0 resource 1;
    phase p1 resource 1;
    step s01 from p0 to p1 changes [e.b] cost 1 width 1;
  }
}
"#;
    let map1 = r#"
archmap R3MMap using R3M {
  origin o observed via static_analysis @ "r3m.rs:1";
  snapshot s1 by o { subject e1: E { a = 0; b = 0; } }
}
"#;
    let ir1 = compile_multi(
        sch1,
        &[("ow.law", law_opt_when), ("os.law", law_opt_scalar)],
        map1,
    );
    for (mig, corr) in [
        ("OptWhen.mig", "OptWhen.c"),
        ("OptScalar.mig", "OptScalar.c"),
    ] {
        let (env, _) = run_compose(
            &ir1,
            Some(&tmp.path),
            &ComposeRequest {
                mode: ComposeMode::Migrate,
                migration: Some(mig.to_owned()),
                correspondences: vec![corr.to_owned()],
                ..ComposeRequest::default()
            },
        );
        assert_eq!(env.verdict, Verdict::Undetermined);
        assert!(
            env.findings
                .iter()
                .any(|f| f.code == UndeterminedCode::ApplicabilityConditionNotMet.as_str())
        );
    }

    // F2: compare-reading のスナップショット評価中 EvalError::Interrupted が exit 130 Interrupted へ伝播する
    let law_cmp = r#"
law R3Cmp using R3M {
  expose f0(e: E) { reads e.a, e.b; }
  invariant required ok(e: E) { e.b == 0 }
}
"#;
    let ir2 = compile_multi(sch1, &[("cmp.law", law_cmp)], map1);
    let stopped = std::sync::Arc::new(std::sync::atomic::AtomicI32::new(2));
    let ctl = Control::from_signal_flag(stopped, 2, 15);
    let ctx_int = CompileCtx {
        ir: &ir2,
        state_dir: Some(&tmp.path),
        control: &ctl,
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
    let (env_int, _) = archsig_compiler::compose_compare_reading::run_compare_reading(
        &ctx_int,
        "compare-reading --coarse R3Cmp --fine R3Cmp --snapshot s1",
        None,
        &ComposeRequest {
            mode: ComposeMode::CompareReading,
            coarse: Some("R3Cmp".to_owned()),
            fine: Some("R3Cmp".to_owned()),
            coeff_target: Some("Z".to_owned()),
            snapshots: vec!["s1".to_owned()],
            ..ComposeRequest::default()
        },
    )
    .unwrap();
    assert_eq!(env_int.verdict, Verdict::Interrupted);
    assert_eq!(
        resolve_exit_code(env_int.verdict, env_int.interrupt_kind),
        Ok(130)
    );

    // F3: 有限 visibility の allow RHS で動的 Unknown 遭遇時に missing_slots 付き UnobservedDependency (exit 2)
    let sch3 = r#"
schema R3Vis version 1 {
  entity V "v" { k: Bool "k"; hidden: Bool "hidden"; }
}
"#;
    let law3 = r#"
law R3VLaw using R3Vis {
  expose api(v: V) { reads v.k; }
  invariant required check_k(v: V) { v.k == true }
  change ch(v: V, nb: Bool) { allow v.k = (if nb then v.hidden else true) cost 1; }
}
"#;
    let map3 = r#"
archmap R3VMap using R3Vis {
  origin o observed via static_analysis @ "r3v.rs:1";
  snapshot s1 by o { subject v1: V { k = true; hidden = missing; } }
}
"#;
    let ir3 = compile_multi(sch3, &[("v.law", law3)], map3);
    let (env3, _) = run_compose(
        &ir3,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::Visibility,
            exposes: vec!["R3VLaw.api".to_owned()],
            change: Some("R3VLaw.ch".to_owned()),
            snapshots: vec!["s1".to_owned()],
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env3.verdict, Verdict::Undetermined);
    assert!(
        env3.findings
            .iter()
            .any(|f| f.code == UndeterminedCode::UnobservedDependency.as_str())
    );
    assert!(!env3.missing_slots.is_empty());
}
