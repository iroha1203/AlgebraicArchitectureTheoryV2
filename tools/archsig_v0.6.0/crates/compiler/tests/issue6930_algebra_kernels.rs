//! Issue #6930: SHIGURE 高度代数核（複製余代数混合ソルバ・Fp-Gröbner・Hensel-Newton Z/Q）compiler E2E テスト。

use crate::common;

use archsig_common::control::Control;
use archsig_compiler::{
    CompileCtx, SolveRequest, VerifyRequest, compile_and_run_solve, compile_and_run_verify,
};
use archsig_ir::{SourceFreshness, UndeterminedCode, UnifiedIr, Verdict};
use common::{TempDir, compile_inline};
use std::path::Path;

fn run_solve(
    ir: &UnifiedIr,
    dir: &Path,
    change: &str,
    snap: &str,
) -> (archsig_ir::ResponseEnvelope, archsig_ir::EvidenceDoc) {
    let ctx = CompileCtx {
        ir,
        state_dir: Some(dir),
        control: &Control::unlimited(),
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
    compile_and_run_solve(
        &ctx,
        &SolveRequest {
            change: change.to_owned(),
            snapshot: Some(snap.to_owned()),
            max_candidates: Some(8),
            ..SolveRequest::default()
        },
    )
    .unwrap()
}

fn verify_cand(ir: &UnifiedIr, dir: &Path, snap: &str, handle: &str, idx: usize) -> Verdict {
    let ctx = CompileCtx {
        ir,
        state_dir: Some(dir),
        control: &Control::unlimited(),
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
    let (env, _) = compile_and_run_verify(
        &ctx,
        &VerifyRequest {
            snapshot: Some(snap.to_owned()),
            on_handle: Some(format!("{handle}#{idx}")),
            ..VerifyRequest::default()
        },
    )
    .unwrap();
    env.verdict
}

#[test]
fn issue6930_mixed_discrete_coalgebra_solve_verify_empty_and_nonfinite() {
    let tmp = TempDir::new("issue6930_mix");
    let schema = r#"
schema Hybrid version 1 {
  data Tier "プラン" { Basic "基本"; Pro "上位"; }
  entity Config "設定" {
    tier: Tier "プラン";
    active: Bool "有効";
    limit: Q "上限";
    note: Text "メモ";
  }
}
"#;
    let law = r#"
law HybridLaw using Hybrid {
  invariant required active_limit(c: Config) {
    if c.active then c.limit >= 10 else c.limit == 0
  }

  change tune(c: Config, t: Tier, k: Q) {
    allow c.tier = t cost 1;
    allow c.active = true cost 1;
    allow c.limit = if c.tier == Tier.Basic then (if t == Tier.Pro then k * 2 else k) else 99 cost 1;
    goal c.limit' == 10;
  }

  change mixed_unsat(c: Config, t: Tier, k: Q) {
    allow c.tier = t cost 1;
    allow c.limit = k cost 1;
    goal k == 1 and k == 2;
  }

  change bad_text(c: Config, s: Text, k: Q) {
    allow c.note = s cost 1;
    allow c.limit = k cost 1;
    goal c.limit' == 10;
  }
}
"#;
    let map = r#"
archmap HybridMap using Hybrid {
  origin s observed via static_analysis @ "cfg.rs:1";
  snapshot v0 by s {
    subject cfg: Config { tier = Tier.Basic; active = false; limit = 0; note = "ok"; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);

    // 1. Mixed discrete Tier + continuous Q solved cleanly and passes independent verify --on
    let (env_ok, ev_ok) = run_solve(&ir, &tmp.path, "HybridLaw.tune", "v0");
    assert_eq!(env_ok.verdict, Verdict::Established, "{env_ok:?}");
    assert_eq!(env_ok.candidates.len(), 2);
    assert!(ev_ok.certificates.contains_key("coalgebra_encoding"));
    let h = env_ok.handle.as_deref().unwrap();
    for i in 0..env_ok.candidates.len() {
        let label = &env_ok.candidates[i].label;
        assert!(
            !label.contains("__idem_"),
            "must hide internal indicators: {label}"
        );
        assert_eq!(
            verify_cand(&ir, &tmp.path, "v0", h, i),
            Verdict::Established
        );
    }

    // 2. Global emptiness across all discrete branches -> Refuted + coalgebra_empty_witness
    let (env_no, ev_no) = run_solve(&ir, &tmp.path, "HybridLaw.mixed_unsat", "v0");
    assert_eq!(env_no.verdict, Verdict::Refuted);
    assert!(ev_no.certificates.contains_key("coalgebra_empty_witness"));

    // 3. Mixing non-finite Text param with algebraic solver stays fail-closed Undetermined
    let (env_txt, _) = run_solve(&ir, &tmp.path, "HybridLaw.bad_text", "v0");
    assert_eq!(env_txt.verdict, Verdict::Undetermined);
}

#[test]
fn issue6930_fp_large_prime_groebner_established_and_refuted() {
    let tmp = TempDir::new("issue6930_fp");
    let schema = r#"
schema FpDom version 1 {
  entity Cell "c" {
    v: Fp(1000003) "val";
  }
}
"#;
    let law = r#"
law FpLaw using FpDom {
  change solve_quad(c: Cell, k: Fp(1000003)) {
    allow c.v = k cost 1;
    goal k^2 == (4 mod 1000003);
    invertible k - (2 mod 1000003);
  }

  change empty_quad(c: Cell, k: Fp(1000003)) {
    allow c.v = k cost 1;
    goal k^2 + (1 mod 1000003) == (0 mod 1000003);
  }
}
"#;
    let map = r#"
archmap FpMap using FpDom {
  origin s observed via static_analysis @ "fp.rs:1";
  snapshot v0 by s {
    subject c1: Cell { v = 0 mod 1000003; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);

    // 1. k^2 == 4 (mod 1000003), k - 2 != 0 => unique k = 1000001 mod 1000003
    let (env_ok, ev_ok) = run_solve(&ir, &tmp.path, "FpLaw.solve_quad", "v0");
    assert_eq!(env_ok.verdict, Verdict::Established, "{env_ok:?}");
    assert!(ev_ok.certificates.contains_key("fp_groebner"));
    assert_eq!(env_ok.candidates.len(), 1);
    assert!(env_ok.candidates[0].label.contains("1000001"));
    let h = env_ok.handle.as_deref().unwrap();
    assert_eq!(
        verify_cand(&ir, &tmp.path, "v0", h, 0),
        Verdict::Established
    );

    // 2. k^2 + 1 == 0 (mod 1000003, 1000003 ≡ 3 mod 4) => Refuted
    let (env_no, ev_no) = run_solve(&ir, &tmp.path, "FpLaw.empty_quad", "v0");
    assert_eq!(env_no.verdict, Verdict::Refuted);
    assert!(ev_no.certificates.contains_key("empty_witness"));
}

#[test]
fn issue6930_hensel_newton_z_and_q_soundness_and_refutation() {
    let tmp = TempDir::new("issue6930_hensel");
    let schema_z = r#"
schema ZDom version 1 {
  entity ZBox "zb" { x: Z "x"; }
}
"#;
    let law_z = r#"
law ZLaw using ZDom {
  change obst(b: ZBox, k: Z) {
    allow b.x = k cost 1;
    goal k^2 + 1 == 0;
  }

  change big_root(b: ZBox, k: Z) {
    allow b.x = k cost 1;
    goal k^2 == 123454321;
  }

  change hasse(b: ZBox, k: Z) {
    allow b.x = k cost 1;
    goal (k^2 - 17) * (k^2 - 13) * (k^2 - 221) == 0;
  }
}
"#;
    let map_z = r#"
archmap ZMap using ZDom {
  origin s observed via static_analysis @ "z.rs:1";
  snapshot v0 by s {
    subject b1: ZBox { x = 11100; }
  }
}
"#;
    let ir_z = compile_inline(schema_z, law_z, map_z);

    // 1. k^2 + 1 = 0 over Z => Refuted with hensel_local_obstruction finding + cert
    let (env_obs, ev_obs) = run_solve(&ir_z, &tmp.path, "ZLaw.obst", "v0");
    assert_eq!(env_obs.verdict, Verdict::Refuted, "{env_obs:?}");
    assert!(
        env_obs
            .findings
            .iter()
            .any(|f| f.code == "hensel_local_obstruction")
    );
    assert!(ev_obs.certificates.contains_key("empty_witness"));

    // 2. k^2 == 123454321 from baseline 11100 => Established (±11111) + hensel_newton_lift cert
    let (env_root, ev_root) = run_solve(&ir_z, &tmp.path, "ZLaw.big_root", "v0");
    assert_eq!(env_root.verdict, Verdict::Established, "{env_root:?}");
    assert!(ev_root.certificates.contains_key("hensel_newton_lift"));
    let hz = env_root.handle.as_deref().unwrap();
    assert_eq!(
        verify_cand(&ir_z, &tmp.path, "v0", hz, 0),
        Verdict::Established
    );

    // 3. Hasse counterexample stays fail-closed Undetermined(NonlinearPointExistenceOutOfScope)
    let (env_hasse, _) = run_solve(&ir_z, &tmp.path, "ZLaw.hasse", "v0");
    assert_eq!(env_hasse.verdict, Verdict::Undetermined);
    assert!(
        env_hasse
            .findings
            .iter()
            .any(|f| f.code == UndeterminedCode::NonlinearPointExistenceOutOfScope.as_str()),
        "env_hasse={env_hasse:?}"
    );

    // 4. Q soundness: 4*k^2 - 1 = 0 must NOT falsely refute over Q, instead lifts ±1/2
    let schema_q = r#"
schema QDom version 1 {
  entity QBox "qb" { x: Q "x"; }
}
"#;
    let law_q = r#"
law QLaw using QDom {
  change solve_half(b: QBox, k: Q) {
    allow b.x = k cost 1;
    goal 4 * k^2 == 1;
  }
}
"#;
    let map_q = r#"
archmap QMap using QDom {
  origin s observed via static_analysis @ "q.rs:1";
  snapshot v0 by s {
    subject b1: QBox { x = 0; }
  }
}
"#;
    let ir_q = compile_inline(schema_q, law_q, map_q);
    let (env_q, ev_q) = run_solve(&ir_q, &tmp.path, "QLaw.solve_half", "v0");
    assert_eq!(env_q.verdict, Verdict::Established, "{env_q:?}");
    assert!(ev_q.certificates.contains_key("hensel_newton_lift"));
    let hq = env_q.handle.as_deref().unwrap();
    assert_eq!(
        verify_cand(&ir_q, &tmp.path, "v0", hq, 0),
        Verdict::Established
    );
}
