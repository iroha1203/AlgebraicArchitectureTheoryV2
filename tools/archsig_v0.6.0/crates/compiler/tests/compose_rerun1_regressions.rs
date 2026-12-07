//! Stage B-3 PR #6884 Rerun 1 指摘 (F-R1〜F-R10) の回帰テスト。

use archsig_common::control::Control;
use archsig_compiler::shigure_bridge::CompileCtx;
use archsig_compiler::{ComposeMode, ComposeRequest, compile_and_run_compose};
use archsig_ir::{SourceFreshness, UndeterminedCode, UnifiedIr, Verdict};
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
            "archsig_compose_r1_{name}_{}_{}",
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

#[test]
fn fr1_fr2_fr8_compare_reading_degree1_zr_fp_nonlinear_and_snapshot() {
    let tmp = TempDir::new("fr128");
    let schema = r#"
schema CRSch version 1 {
  entity E "e" { a: Q "a"; b: Q "b"; c: Q "c"; }
}
"#;
    // F-R1: 3 チャート三角ループ（H^1 = Z）が 1 チャート粗神経（H^1 = 0）へ潰れる -> degree=1 零性反映 Refuted
    let coarse_1 = r#"
law CoarseOne using CRSch {
  expose big(e: E) { reads e.a, e.b, e.c; }
  invariant required eq_ok(e: E) { e.a + e.b == 0 }
}
"#;
    let fine_cycle = r#"
law FineCycle using CRSch {
  expose c0(e: E) { reads e.a, e.b; }
  expose c1(e: E) { reads e.b, e.c; }
  expose c2(e: E) { reads e.c, e.a; }
  invariant required eq_ok_f(e: E) { e.b + e.a == 0 }
}
"#;
    // F-R2 (非線形同値式の順序入替) + F-R8 (--snapshot 切替)
    let coarse_nl = r#"
law CoarseNl using CRSch {
  expose big(e: E) { reads e.a, e.b; }
  invariant required prod_c(e: E) { e.a * e.b == 1 }
}
"#;
    let fine_nl = r#"
law FineNl using CRSch {
  expose big(e: E) { reads e.a, e.b; }
  invariant required prod_f(e: E) { 1 == e.b * e.a }
}
"#;
    let map_q = r#"
archmap CRMap using CRSch {
  origin o observed via static_analysis @ "cr.rs:1";
  snapshot s_ok by o { subject e1: E { a = 1; b = 1; c = 0; } }
  snapshot s_bad by o { subject e1: E { a = 2; b = 3; c = 0; } }
}
"#;
    let ir_q = compile_multi(
        schema,
        &[
            ("c1.law", coarse_1),
            ("fc.law", fine_cycle),
            ("cnl.law", coarse_nl),
            ("fnl.law", fine_nl),
        ],
        map_q,
    );

    let (env_cyc, ev_cyc) = run_compose(
        &ir_q,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::CompareReading,
            coarse: Some("CoarseOne".to_owned()),
            fine: Some("FineCycle".to_owned()),
            snapshots: vec!["s_ok".to_owned()],
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env_cyc.verdict, Verdict::Refuted);
    let io_wire = ev_cyc.certificates["integer_obstruction"].to_canonical_json_line();
    assert!(io_wire.contains("\"degree\":1"), "io_wire={io_wire}");
    assert!(
        io_wire.contains("\"zero_reflecting\":false"),
        "io_wire={io_wire}"
    );

    let (env_nl_ok, ev_nl_ok) = run_compose(
        &ir_q,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::CompareReading,
            coarse: Some("CoarseNl".to_owned()),
            fine: Some("FineNl".to_owned()),
            snapshots: vec!["s_ok".to_owned()],
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env_nl_ok.verdict, Verdict::Established);
    let diag_ok = ev_nl_ok.certificates["diagnostics"].to_canonical_json_line();
    assert!(
        diag_ok.contains("\"value_label\":\"0\""),
        "diag_ok={diag_ok}"
    );

    // F-R8: --snapshot s_bad を渡すと不変条件違反 readout = 1 が計測される（無指定/単一以外でも尊重）
    let (env_nl_bad, ev_nl_bad) = run_compose(
        &ir_q,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::CompareReading,
            coarse: Some("CoarseNl".to_owned()),
            fine: Some("FineNl".to_owned()),
            snapshots: vec!["s_bad".to_owned()],
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env_nl_bad.verdict, Verdict::Established);
    let diag_bad = ev_nl_bad.certificates["diagnostics"].to_canonical_json_line();
    assert!(
        diag_bad.contains("\"value_label\":\"1\""),
        "diag_bad={diag_bad}"
    );

    // F-R2: Fp(5) アフィン同値式と非同値式の比較
    let sch_fp = r#"
schema FpSch version 1 {
  entity F "f" { a: Fp(5) "a"; b: Fp(5) "b"; }
}
"#;
    let c_fp = r#"
law CFp using FpSch {
  expose f0(f: F) { reads f.a, f.b; }
  invariant required sum_c(f: F) { f.a + f.b == 0 mod 5 }
}
"#;
    let f_fp_eq = r#"
law FFpEq using FpSch {
  expose f0(f: F) { reads f.a, f.b; }
  invariant required sum_f(f: F) { f.b + f.a == 0 mod 5 }
}
"#;
    let f_fp_bad = r#"
law FFpBad using FpSch {
  expose f0(f: F) { reads f.a, f.b; }
  invariant required sum_bad(f: F) { f.a + 2 mod 5 * f.b == 0 mod 5 }
}
"#;
    let map_fp = r#"
archmap FpMap using FpSch {
  origin o observed via static_analysis @ "fp.rs:1";
  snapshot s1 by o { subject f1: F { a = 0 mod 5; b = 0 mod 5; } }
}
"#;
    let ir_fp = compile_multi(
        sch_fp,
        &[
            ("c.law", c_fp),
            ("feq.law", f_fp_eq),
            ("fbad.law", f_fp_bad),
        ],
        map_fp,
    );
    let (env_fp_ok, _) = run_compose(
        &ir_fp,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::CompareReading,
            coarse: Some("CFp".to_owned()),
            fine: Some("FFpEq".to_owned()),
            coeff_target: Some("Fp(5)".to_owned()),
            ..ComposeRequest::default()
        },
    );
    assert_eq!(
        env_fp_ok.verdict,
        Verdict::Established,
        "fp_ok summary={} findings={:?}",
        env_fp_ok.summary,
        env_fp_ok.findings
    );

    let (env_fp_bad, _) = run_compose(
        &ir_fp,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::CompareReading,
            coarse: Some("CFp".to_owned()),
            fine: Some("FFpBad".to_owned()),
            coeff_target: Some("Fp(5)".to_owned()),
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env_fp_bad.verdict, Verdict::Refuted);
    assert!(
        env_fp_bad
            .findings
            .iter()
            .any(|f| f.code == "compare_reading_law_incompatibility")
    );
}

#[test]
fn fr3_migrate_scalar_arg_check_word_and_lift_word() {
    let tmp = TempDir::new("fr3");
    let schema = r#"
schema M3Sch version 1 {
  entity S "s" { x: Q "x"; y: Q "y"; }
}
"#;
    let law = r#"
law M3Law using M3Sch {
  operation inc_old(s: S, d: Q) {
    s.x' = s.x + d;
  }
  operation inc_new(s: S, d: Q) {
    s.x' = s.x + d;
    s.y' = s.y + d;
  }
  correspondence c12(a: S -> b: S) {
    map a.x -> b.x;
    lift b.y = a.x;
    translate inc_new -> [inc_old];
    lift_word lw(s: S, k: Q) [inc_old(s, k)] max_length 2;
    check_word cw(s: S, k: Q) [inc_new(s, k)];
  }
  migration mig(s: S) {
    max_steps 2;
    phase p0 resource 1;
    phase p1 resource 1;
    step s01 from p0 to p1 changes [s.x] cost 1 width 1;
  }
}
"#;
    let map = r#"
archmap M3Map using M3Sch {
  origin o observed via static_analysis @ "m3.rs:1";
  snapshot s1 by o { subject s0: S { x = 0; y = 0; } }
}
"#;
    let ir = compile_multi(schema, &[("m3.law", law)], map);
    let (env, _) = run_compose(
        &ir,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::Migrate,
            migration: Some("M3Law.mig".to_owned()),
            correspondences: vec!["M3Law.c12".to_owned()],
            max_steps: Some(2),
            ..ComposeRequest::default()
        },
    );
    assert_eq!(
        env.verdict,
        Verdict::Established,
        "fr3 summary={} findings={:?}",
        env.summary,
        env.findings
    );
}

#[test]
fn fr4_fr10_visibility_finite_undet_missing_scope_param_and_compound_opt() {
    let tmp = TempDir::new("fr410");
    // 1. Finite enumeration out-of-scope (infinite data type) -> Undetermined(FiniteEnumerationOutOfScope), exit 2
    let sch_inf = r#"
schema InfDataSch version 1 {
  data Boxed "b" { Box(Z) "bx"; }
  entity E "e" { flag: Bool "flag"; }
}
"#;
    let law_inf = r#"
law InfLaw using InfDataSch {
  expose api(e: E) { reads e.flag; }
  invariant required ok(e: E) { e.flag == true }
  change ch(e: E, b: Boxed) { allow e.flag = false cost 1; }
}
"#;
    let map_inf = r#"
archmap InfMap using InfDataSch {
  origin o observed via static_analysis @ "inf.rs:1";
  snapshot s1 by o { subject e1: E { flag = true; } }
}
"#;
    let ir_inf = compile_multi(sch_inf, &[("inf.law", law_inf)], map_inf);
    let (env_inf, _) = run_compose(
        &ir_inf,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::Visibility,
            exposes: vec!["InfLaw.api".to_owned()],
            change: Some("InfLaw.ch".to_owned()),
            snapshots: vec!["s1".to_owned()],
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env_inf.verdict, Verdict::Undetermined);
    assert!(
        env_inf
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::FiniteEnumerationOutOfScope.as_str())
    );

    // 2. required invariant が未公開欠測スロット e.z を参照 + compound optional_reads (e.a == e.b)
    let sch_fin = r#"
schema FinVisSch version 1 {
  entity E "e" { a: Bool "a"; b: Bool "b"; z: Bool "z"; }
}
"#;
    let law_missing_inv = r#"
law MissInvLaw using FinVisSch {
  expose api(e: E) { reads e.a; }
  invariant required check_z(e: E) { e.z == true }
  change ch(e: E, na: Bool) { allow e.a = na cost 1; }
}
"#;
    let map_miss = r#"
archmap FinVisMap using FinVisSch {
  origin o observed via static_analysis @ "fv.rs:1";
  snapshot s_miss by o { subject e1: E { a = true; b = true; z = missing; } }
  snapshot s_full by o { subject e1: E { a = true; b = true; z = true; } }
}
"#;
    let law_cmp_opt = r#"
law CmpOptLaw using FinVisSch {
  expose api(e: E) {
    reads e.a;
    optional_reads (e.a == e.b) cost 1;
  }
  invariant required same(e: E) { e.a == e.b }
  change ch(e: E, nb: Bool) {
    allow e.a = e.a cost 1;
    allow e.b = nb cost 1;
  }
}
"#;
    let ir_fin = compile_multi(
        sch_fin,
        &[("miss.law", law_missing_inv), ("cmp.law", law_cmp_opt)],
        map_miss,
    );
    let (env_miss, _) = run_compose(
        &ir_fin,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::Visibility,
            exposes: vec!["MissInvLaw.api".to_owned()],
            change: Some("MissInvLaw.ch".to_owned()),
            snapshots: vec!["s_miss".to_owned()],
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

    let (env_opt, _) = run_compose(
        &ir_fin,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::Visibility,
            exposes: vec!["CmpOptLaw.api".to_owned()],
            change: Some("CmpOptLaw.ch".to_owned()),
            snapshots: vec!["s_full".to_owned()],
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env_opt.verdict, Verdict::Established);
    assert!(
        env_opt
            .candidates
            .iter()
            .any(|c| c.label.contains("CmpOptLaw.api::opt_0"))
    );
}

#[test]
fn fr5_fr6_fr7_fr9_triple_missing_assemble_when_and_inverted_allow() {
    let tmp = TempDir::new("fr5679");

    // F-R5: triple_lift all ambient slots Missing -> UnobservedDependency (not exit 65)
    let sch5 = r#"
schema F5MissSch version 1 {
  entity T "t" { x1: Q "x1"; x2: Q "x2"; x3: Q "x3"; }
}
"#;
    let law5 = r#"
law F5MissLaw using F5MissSch {
  invariant required ok(t: T) { t.x1 + t.x2 + t.x3 == 0 }
  change p1(t: T, d: Q) { allow t.x1 = t.x1 + d cost 1; }
  change p2(t: T, d: Q) { allow t.x2 = t.x2 + d cost 1; }
  change p3(t: T, d: Q) { allow t.x3 = t.x3 + d cost 1; }
  change amb(t: T, d1: Q, d2: Q, d3: Q) {
    allow t.x1 = t.x1 + d1 cost 1;
    allow t.x2 = t.x2 + d2 cost 1;
    allow t.x3 = t.x3 + d3 cost 1;
  }
}
"#;
    let map5 = r#"
archmap F5MissMap using F5MissSch {
  origin o observed via static_analysis @ "f5m.rs:1";
  snapshot s_miss by o { subject t1: T { x1 = missing; x2 = missing; x3 = missing; } }
  snapshot s_ok by o { subject t1: T { x1 = 0; x2 = 0; x3 = 0; } }
}
"#;
    let ir5 = compile_multi(sch5, &[("f5.law", law5)], map5);
    let solve_ok = |tgt: &str| {
        let ctx = CompileCtx {
            ir: &ir5,
            state_dir: Some(&tmp.path),
            control: &Control::unlimited(),
            no_cache: true,
            no_fsync: false,
            source_freshness: SourceFreshness::Fresh,
        };
        let (env, _) = archsig_compiler::compile_and_run_solve(
            &ctx,
            &archsig_compiler::SolveRequest {
                change: tgt.to_owned(),
                snapshot: Some("s_ok".to_owned()),
                ..archsig_compiler::SolveRequest::default()
            },
        )
        .unwrap();
        format!("{}#0", env.handle.unwrap())
    };
    let h1 = solve_ok("F5MissLaw.p1");
    let h2 = solve_ok("F5MissLaw.p2");
    let h3 = solve_ok("F5MissLaw.p3");
    let (env_miss5, _) = run_compose(
        &ir5,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::Merge,
            handles: vec![h1, h2, h3],
            change: Some("F5MissLaw.amb".to_owned()),
            snapshots: vec!["s_miss".to_owned()],
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env_miss5.verdict, Verdict::Undetermined);
    assert!(!env_miss5.missing_slots.is_empty());
    assert!(
        env_miss5
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::UnobservedDependency.as_str())
    );

    // F-R6: multi_type assemble with expose + explicit Missing -> UnobservedDependency (not VisibilityInsufficient),
    // AND Known wins over Missing across same-type equivalence members.
    let sch6 = r#"
schema F6MSch version 1 {
  entity Order "o" { key: Z "key"; }
  entity Invoice "i" { key: Z "key"; paid: Bool "paid"; }
}
"#;
    let law6 = r#"
law F6MLaw using F6MSch {
  expose bnd(o: Order) { reads o.key; }
  invariant required paid_ok(i: Invoice) { i.paid == true }
  correspondence c(o: Order -> i: Invoice) { map o.key -> i.key; }
}
"#;
    let map6 = r#"
archmap F6MMap using F6MSch {
  origin o observed via static_analysis @ "f6m.rs:1";
  snapshot s_ord by o { subject o1: Order { key = 1; } }
  snapshot s_inv_miss by o { subject i1: Invoice { key = 1; paid = missing; } }
  snapshot s_inv_known by o { subject i2: Invoice { key = 1; paid = true; } }
}
"#;
    let ir6 = compile_multi(sch6, &[("f6m.law", law6)], map6);
    let (env6_miss, _) = run_compose(
        &ir6,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::Assemble,
            snapshots: vec!["s_ord".to_owned(), "s_inv_miss".to_owned()],
            correspondences: vec!["F6MLaw.c".to_owned()],
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env6_miss.verdict, Verdict::Undetermined);
    assert!(
        env6_miss
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::UnobservedDependency.as_str())
    );

    let (env6_known, _) = run_compose(
        &ir6,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::Assemble,
            snapshots: vec![
                "s_ord".to_owned(),
                "s_inv_miss".to_owned(),
                "s_inv_known".to_owned(),
            ],
            correspondences: vec!["F6MLaw.c".to_owned()],
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env6_known.verdict, Verdict::Established);

    // F-R7: internal-replace rejects when_expr + affine visibility rejects mutable when_expr
    let sch7 = r#"
schema F7Sch version 1 {
  entity M "m" { x: Q "x"; g: Q "g"; }
}
"#;
    let law7 = r#"
law F7Law using F7Sch {
  expose bnd(m: M) { reads m.x; }
  invariant required guarded(m: M) when (m.g == 0) { m.x == 0 }
  change ch_g(m: M, dx: Q, dg: Q) { allow m.x = m.x + dx cost 1; allow m.g = m.g + dg cost 1; }
}
"#;
    let map7 = r#"
archmap F7Map using F7Sch {
  origin o observed via static_analysis @ "f7.rs:1";
  snapshot s1 by o { subject m1: M { x = 0; g = 0; } }
}
"#;
    let ir7 = compile_multi(sch7, &[("f7.law", law7)], map7);
    let (env7_ir, _) = run_compose(
        &ir7,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::InternalReplace,
            exposes: vec!["F7Law.bnd".to_owned()],
            before_law: Some("F7Law".to_owned()),
            after_law: Some("F7Law".to_owned()),
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env7_ir.verdict, Verdict::Undetermined);
    assert!(
        env7_ir
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::ApplicabilityConditionNotMet.as_str())
    );

    let (env7_vis, _) = run_compose(
        &ir7,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::Visibility,
            exposes: vec!["F7Law.bnd".to_owned()],
            change: Some("F7Law.ch_g".to_owned()),
            snapshots: vec!["s1".to_owned()],
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env7_vis.verdict, Verdict::Undetermined);
    assert!(
        env7_vis
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::ApplicabilityConditionNotMet.as_str())
    );

    // F-R9: nonabelian_overlap 向き反転時に allow_symmetry の 3-cycle 非対合元も正しく反転される
    let sch9 = r#"
schema F9Sch version 1 {
  data R "r" { A "a"; B "b"; C "c"; }
  entity N "n" { r: R "r"; }
}
"#;
    let law9 = r#"
law F9Law using F9Sch {
  expose p1(n: N) { reads n.r; }
  expose p2(n: N) { reads n.r; }
  expose p3(n: N) { reads n.r; }
  correspondence link12(a: N -> b: N) {
    symmetry id { A -> A; B -> B; C -> C; }
    symmetry rot { A -> B; B -> C; C -> A; }
    symmetry rot2 { A -> C; B -> A; C -> B; }
    transition id;
    allow_symmetry [id];
  }
  correspondence link23(a: N -> b: N) {
    symmetry id { A -> A; B -> B; C -> C; }
    symmetry rot { A -> B; B -> C; C -> A; }
    symmetry rot2 { A -> C; B -> A; C -> B; }
    transition rot;
    allow_symmetry [rot];
  }
  correspondence link31(a: N -> b: N) {
    symmetry id { A -> A; B -> B; C -> C; }
    symmetry rot { A -> B; B -> C; C -> A; }
    symmetry rot2 { A -> C; B -> A; C -> B; }
    transition rot2;
    allow_symmetry [rot2];
  }
}
"#;
    let map9 = r#"
archmap F9Map using F9Sch {
  origin o observed via static_analysis @ "f9.rs:1";
  snapshot s1 by o { subject n1: N { r = R.A; } }
}
"#;
    let ir9 = compile_multi(sch9, &[("f9.law", law9)], map9);
    let (env9, _) = run_compose(
        &ir9,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::Merge,
            exposes: vec![
                "F9Law.p1".to_owned(),
                "F9Law.p2".to_owned(),
                "F9Law.p3".to_owned(),
            ],
            correspondences: vec![
                "F9Law.link12".to_owned(),
                "F9Law.link23".to_owned(),
                "F9Law.link31".to_owned(),
            ],
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env9.verdict, Verdict::Established);
}

#[test]
fn fr2_cycle_finite_undet_when_guard_z_exact_unobserved_and_usage() {
    let tmp = TempDir::new("fr2cycle");

    // F-R2-1: 有限 visibility で別 invariant が InvariantStatus::Undetermined（スカラー引数など）
    // -> all_ok = false で Established 誤転落せず即 Undetermined(FiniteEnumerationOutOfScope)
    let sch_v = r#"
schema F21Sch version 1 {
  entity E "e" { a: Bool "a"; b: Bool "b"; }
}
"#;
    let law_v = r#"
law F21Law using F21Sch {
  expose api(e: E) { reads e.a; }
  invariant required check_a(e: E) { e.a == true }
  invariant required extra_param(e: E, k: Z) { k == k }
  change ch(e: E, na: Bool) { allow e.a = na cost 1; }
}
"#;
    let map_v = r#"
archmap F21Map using F21Sch {
  origin o observed via static_analysis @ "f21.rs:1";
  snapshot s1 by o { subject e1: E { a = true; b = true; } }
}
"#;
    let ir_v = compile_multi(sch_v, &[("f21.law", law_v)], map_v);
    let (env_v, _) = run_compose(
        &ir_v,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::Visibility,
            exposes: vec!["F21Law.api".to_owned()],
            change: Some("F21Law.ch".to_owned()),
            snapshots: vec!["s1".to_owned()],
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env_v.verdict, Verdict::Undetermined);
    assert!(
        env_v
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::FiniteEnumerationOutOfScope.as_str())
    );

    // F-R2-2 + F-R2-3 + F-R2-4 + F-R2-5: compare-reading の when_expr 拒否、Z 厳密不整合、欠測 missing_slots、未知 snapshot usage exit 64
    let sch_z = r#"
schema CRZSch version 1 {
  entity E "e" { a: Z "a"; b: Z "b"; }
}
"#;
    let c_z_unsat = r#"
law CZUnsat using CRZSch {
  expose f0(e: E) { reads e.a; }
  invariant required no_z(e: E) { 2 * e.a == 1 }
}
"#;
    let f_z_unsat = r#"
law FZUnsat using CRZSch {
  expose f0(e: E) { reads e.a; }
  invariant required no_z2(e: E) { e.a == 0 and e.a == 1 }
}
"#;
    let f_z_sat = r#"
law FZSat using CRZSch {
  expose f0(e: E) { reads e.a; }
  invariant required zero_ok(e: E) { e.a == 0 }
}
"#;
    let c_when = r#"
law CWhen using CRZSch {
  expose f0(e: E) { reads e.a, e.b; }
  invariant required gw(e: E) when (e.a == 1) { e.b == 0 }
}
"#;
    let f_when = r#"
law FWhen using CRZSch {
  expose f0(e: E) { reads e.a, e.b; }
  invariant required gw2(e: E) when (e.a == 2) { e.b == 0 }
}
"#;
    let map_z = r#"
archmap CRZMap using CRZSch {
  origin o observed via static_analysis @ "crz.rs:1";
  snapshot s_miss by o { subject e1: E { a = missing; b = 0; } }
  snapshot s_ok by o { subject e1: E { a = 0; b = 0; } }
}
"#;
    let ir_z = compile_multi(
        sch_z,
        &[
            ("czu.law", c_z_unsat),
            ("fzu.law", f_z_unsat),
            ("fzs.law", f_z_sat),
            ("cw.law", c_when),
            ("fw.law", f_when),
        ],
        map_z,
    );

    // F-R2-3: Z 上で双方とも整数解なし（2a == 1 と a == 0 ∧ a == 1）-> Q 近似 Refuted ではなく Established
    let (env_zu, _) = run_compose(
        &ir_z,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::CompareReading,
            coarse: Some("CZUnsat".to_owned()),
            fine: Some("FZUnsat".to_owned()),
            coeff_target: Some("Z".to_owned()),
            snapshots: vec!["s_ok".to_owned()],
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env_zu.verdict, Verdict::Established);

    // F-R2-3: 2a == 1（Z 解なし）vs a == 0（Z 解あり）-> Refuted
    let (env_zs, _) = run_compose(
        &ir_z,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::CompareReading,
            coarse: Some("CZUnsat".to_owned()),
            fine: Some("FZSat".to_owned()),
            coeff_target: Some("Z".to_owned()),
            snapshots: vec!["s_ok".to_owned()],
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env_zs.verdict, Verdict::Refuted);

    // F-R2-2: when_expr が異なる compare-reading -> Undetermined(ApplicabilityConditionNotMet)
    let (env_w, _) = run_compose(
        &ir_z,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::CompareReading,
            coarse: Some("CWhen".to_owned()),
            fine: Some("FWhen".to_owned()),
            coeff_target: Some("Z".to_owned()),
            snapshots: vec!["s_ok".to_owned()],
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env_w.verdict, Verdict::Undetermined);
    assert!(
        env_w
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::ApplicabilityConditionNotMet.as_str())
    );

    // F-R2-4: --snapshot s_miss で欠測スロット遭遇 -> UnobservedDependency + non-empty missing_slots
    let (env_miss, _) = run_compose(
        &ir_z,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::CompareReading,
            coarse: Some("FZSat".to_owned()),
            fine: Some("FZSat".to_owned()),
            coeff_target: Some("Z".to_owned()),
            snapshots: vec!["s_miss".to_owned()],
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env_miss.verdict, Verdict::Undetermined);
    assert!(!env_miss.missing_slots.is_empty());
    assert!(
        env_miss
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::UnobservedDependency.as_str())
    );

    // F-R2-5: 未知 snapshot 指定 -> ExitCode::Usage (64)
    let ctx_unk = CompileCtx {
        ir: &ir_z,
        state_dir: Some(&tmp.path),
        control: &Control::unlimited(),
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
    let err_unk = compile_and_run_compose(
        &ctx_unk,
        &ComposeRequest {
            mode: ComposeMode::CompareReading,
            coarse: Some("FZSat".to_owned()),
            fine: Some("FZSat".to_owned()),
            snapshots: vec!["no_such_snap".to_owned()],
            ..ComposeRequest::default()
        },
    )
    .unwrap_err();
    assert_eq!(err_unk.exit, archsig_lang::error::LangExitKind::Usage);

    // F-R2-2 (migrate preserve when_expr): preserve 対象が when_expr 付き -> ApplicabilityConditionNotMet
    let law_mw = r#"
law MWhen using CRZSch {
  invariant required g_keep(e: E) when (e.a == 0) { e.b == 0 }
  operation step_ok(e: E) { e.b' = e.b; }
  correspondence c(a: E -> b: E) {
    map a.a -> b.a;
    map a.b -> b.b;
    preserve g_keep;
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
    let ir_mw = compile_multi(sch_z, &[("mw.law", law_mw)], map_z);
    let (env_mw, _) = run_compose(
        &ir_mw,
        Some(&tmp.path),
        &ComposeRequest {
            mode: ComposeMode::Migrate,
            migration: Some("MWhen.mig".to_owned()),
            correspondences: vec!["MWhen.c".to_owned()],
            ..ComposeRequest::default()
        },
    );
    assert_eq!(env_mw.verdict, Verdict::Undetermined);
    assert!(
        env_mw
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::ApplicabilityConditionNotMet.as_str())
    );
}
