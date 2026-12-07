//! Stage B-4 統合テスト: `triage`（多源統合 `multisource` ＋ 別名/文脈同値 `occurrence`）＆キャッシュ等価性。

use archsig_common::control::Control;
use archsig_compiler::shigure_bridge::CompileCtx;
use archsig_compiler::{TriageRequest, compile_and_run_triage};
use archsig_ir::{BackendKind, FindingKind, SourceFreshness, UnifiedIr, Verdict};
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
            "archsig_triage_spec_{name}_{}_{}",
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

fn run_triage(
    ir: &UnifiedIr,
    state_dir: Option<&Path>,
    req: &TriageRequest,
    no_cache: bool,
) -> (archsig_ir::ResponseEnvelope, archsig_ir::EvidenceDoc) {
    let ctx = CompileCtx {
        ir,
        state_dir,
        control: &Control::unlimited(),
        no_cache,
        source_freshness: SourceFreshness::Fresh,
    };
    compile_and_run_triage(&ctx, req).unwrap()
}

#[test]
fn triage_multisource_consistent_conflict_target_and_cache_equivalence() {
    let tmp = TempDir::new("multisource");
    let schema = r#"
schema TriSch version 1 {
  entity Order "ord" {
    subtotal: Z "subtotal";
    discount: Z "discount";
    total: Z "total";
  }
}
"#;
    let law = r#"
law TriLaw using TriSch {
  invariant required balance_ok(o: Order) {
    o.subtotal - o.discount == o.total
  }
  invariant optional cap_ok(o: Order) {
    o.discount <= 25
  }
}
"#;
    let map = r#"
archmap TriMap using TriSch {
  origin o_obs observed via runtime_observation @ "tri.rs:10";
  origin o_llm proposed via llm_candidate @ "tri.rs:20";
  origin o_sta proposed via static_analysis @ "tri.rs:30";

  snapshot s_ok by o_obs {
    subject ord1: Order { subtotal = 100; discount = 10; total = 90; }
    candidate ord1.discount = 10 by o_llm;
  }

  snapshot s_conflict by o_obs {
    subject ord2: Order { subtotal = 100; total = 90; }
    candidate ord2.discount = 10 by o_llm;
    candidate ord2.discount = 30 by o_sta;
  }

  snapshot s_cap_miss by o_obs {
    subject ord3: Order { subtotal = 100; total = 90; }
    candidate ord3.discount = 10 by o_llm;
    candidate ord3.discount = 40 by o_sta;
  }
}
"#;
    let ir = compile_inline(schema, law, map);

    // 1. 整合多源 -> Established + exit 0 + BackendKind::Multisource + Stage-1 cache hit
    let req_ok = TriageRequest {
        snapshot: Some("s_ok".to_owned()),
        ..TriageRequest::default()
    };
    let (env_uncached, _) = run_triage(&ir, Some(&tmp.path), &req_ok, true);
    assert_eq!(env_uncached.verdict, Verdict::Established);
    assert_eq!(env_uncached.exit_code, 0);
    assert_eq!(
        env_uncached.proof_scope.as_ref().unwrap().backends_used,
        vec![BackendKind::Multisource]
    );
    let (env_cached, _) = run_triage(&ir, Some(&tmp.path), &req_ok, false);
    assert_eq!(
        env_uncached.to_wire_json().to_canonical_json_line(),
        env_cached.to_wire_json().to_canonical_json_line()
    );

    // 2. 候補間衝突 -> Refuted + exit 1 + FindingKind::Conflict
    let (env_con, ev_con) = run_triage(
        &ir,
        Some(&tmp.path),
        &TriageRequest {
            snapshot: Some("s_conflict".to_owned()),
            ..TriageRequest::default()
        },
        true,
    );
    assert_eq!(env_con.verdict, Verdict::Refuted);
    assert_eq!(env_con.exit_code, 1);
    assert!(
        env_con
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::Conflict && f.code == "multisource_conflict")
    );
    assert!(ev_con.certificates.contains_key("multisource"));

    // 3. --target 指定時の不等式評価 + minimal support candidate 抽出
    let (env_cap, _) = run_triage(
        &ir,
        Some(&tmp.path),
        &TriageRequest {
            snapshot: Some("s_cap_miss".to_owned()),
            targets: vec!["TriLaw.cap_ok".to_owned()],
            ..TriageRequest::default()
        },
        true,
    );
    assert_eq!(env_cap.verdict, Verdict::Refuted);
    assert!(
        env_cap
            .candidates
            .iter()
            .any(|c| c.kind == "minimal_support")
    );
}

#[test]
fn triage_aliases_sound_and_colliding_contexts() {
    let tmp = TempDir::new("aliases");
    let schema = r#"
schema AliasSch version 1 {
  entity Svc "svc" {
    tier: Z "tier";
    rate: Z "rate";
  }
}
"#;
    let law = r#"
law AliasLaw using AliasSch {
  expose public_api(s: Svc) {
    reads s.tier;
  }
  invariant required positive_rate(s: Svc) {
    s.rate >= 0
  }
}
"#;
    let map = r#"
archmap AliasMap using AliasSch {
  origin o observed via static_analysis @ "alias.rs:1";
  origin p proposed via llm_candidate @ "alias.rs:10";

  snapshot s_sound by o {
    subject s1: Svc { tier = 1; rate = 5; }
    subject s2: Svc { tier = 1; rate = 5; }
    candidate alias s1 == s2 by p;
  }

  snapshot s_collide by o {
    subject a1: Svc { tier = 1; rate = 5; }
    subject a2: Svc { tier = 2; rate = 5; }
    candidate alias a1 == a2 by p;
  }
}
"#;
    let ir = compile_inline(schema, law, map);

    // 1. 同値な別名候補 -> Established + BackendKind::Occurrence
    let (env_ok, ev_ok) = run_triage(
        &ir,
        Some(&tmp.path),
        &TriageRequest {
            snapshot: Some("s_sound".to_owned()),
            aliases: true,
            exposes: vec!["AliasLaw.public_api".to_owned()],
            ..TriageRequest::default()
        },
        true,
    );
    assert_eq!(env_ok.verdict, Verdict::Established);
    assert_eq!(
        env_ok.proof_scope.as_ref().unwrap().backends_used,
        vec![BackendKind::Occurrence]
    );
    assert!(ev_ok.certificates.contains_key("occurrence"));
    assert!(
        env_ok
            .candidates
            .iter()
            .any(|c| c.kind == "equivalence_classes")
    );

    // 2. expose 文脈が分離する別名候補 -> Refuted + Separating Context
    let (env_bad, _) = run_triage(
        &ir,
        Some(&tmp.path),
        &TriageRequest {
            snapshot: Some("s_collide".to_owned()),
            aliases: true,
            exposes: vec!["AliasLaw.public_api".to_owned()],
            context_closed: true,
            ..TriageRequest::default()
        },
        true,
    );
    assert_eq!(env_bad.verdict, Verdict::Refuted);
    assert_eq!(env_bad.exit_code, 1);
    assert!(
        env_bad
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::Counterexample || f.kind == FindingKind::Conflict)
    );
}

#[test]
fn rerun11_m1_m4_triage_unused_homonym_missing_and_duplicate_expose_args() {
    let tmp = TempDir::new("rerun11_triage");
    let schema = r#"
schema R11TriageSch version 1 {
  entity Parent "pa" {
    cap: Z "cap";
  }
  entity Child "ch" {
    k: Z "k";
    cap: Z "cap";
  }
}
"#;
    let law = r#"
law R11TriageLaw using R11TriageSch {
  invariant required ok(p: Parent) {
    forall c: Child . c.k <= p.cap
  }
  expose stats(c: Child) {
    reads c.k + 1;
  }
}
"#;
    let map = r#"
archmap R11TriageMap using R11TriageSch {
  origin o1 observed via runtime_observation @ "r11t.rs:10";
  origin llm proposed via llm_candidate @ "r11t.rs:20";

  snapshot s_miss_homonym by o1 {
    subject p1: Parent { cap = 10; }
    subject ch1: Child { k = 3; cap = missing; }
  }
  snapshot s_alias by o1 {
    subject ch1: Child { k = 3; cap = 1; }
    subject ch2: Child { k = 3; cap = 2; }
    candidate alias ch1 == ch2 by llm;
  }
}
"#;
    let ir = compile_inline(schema, law, map);

    // (a) Unused Child.cap = missing must not produce false UnobservedDependency
    let (e_hom, _) = run_triage(
        &ir,
        Some(&tmp.path),
        &TriageRequest {
            snapshot: Some("s_miss_homonym".to_owned()),
            targets: vec!["R11TriageLaw.ok".to_owned()],
            ..TriageRequest::default()
        },
        true,
    );
    assert_eq!(e_hom.verdict, Verdict::Established, "{e_hom:?}");
    assert!(e_hom.missing_slots.is_empty(), "{:?}", e_hom.missing_slots);

    // (b) Duplicate --expose arguments resolving to the same expose qname must be deduplicated
    let (e_dup, _) = run_triage(
        &ir,
        Some(&tmp.path),
        &TriageRequest {
            snapshot: Some("s_alias".to_owned()),
            aliases: true,
            exposes: vec!["stats".to_owned(), "R11TriageLaw.stats".to_owned()],
            ..TriageRequest::default()
        },
        true,
    );
    assert_eq!(e_dup.verdict, Verdict::Established, "{e_dup:?}");
    assert_eq!(e_dup.exit_code, 0);
}
