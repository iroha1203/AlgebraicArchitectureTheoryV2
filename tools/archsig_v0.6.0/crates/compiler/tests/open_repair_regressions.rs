//! Rerun2 指摘 Finding [2]（`when` ガード可変フィールド依存・空パラメータ `when`）および `Fp(p)` `open_repair` 回帰テスト。

use archsig_common::control::Control;
use archsig_compiler::shigure_bridge::CompileCtx;
use archsig_compiler::{VerifyRequest, compile_and_run_verify};
use archsig_ir::{SourceFreshness, UndeterminedCode, UnifiedIr, Verdict, lower_bundle};
use archsig_lang::check::check_bundle;
use archsig_lang::parser::{
    archmap::parse_archmap_file, law::parse_law_file, schema::parse_schema_file,
    workspace::parse_workspace_file,
};
use archsig_lang::span::SourceFile;
use std::path::Path;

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

fn run_closed(
    ir: &UnifiedIr,
    snap: &str,
    target: &str,
    expose: &str,
    change: &str,
) -> archsig_ir::ResponseEnvelope {
    let ctx = CompileCtx {
        ir,
        state_dir: None::<&Path>,
        control: &Control::unlimited(),
        no_cache: true,
        no_fsync: false,
        source_freshness: SourceFreshness::Fresh,
    };
    compile_and_run_verify(
        &ctx,
        &VerifyRequest {
            snapshot: Some(snap.to_owned()),
            targets: vec![target.to_owned()],
            closed_scope: true,
            exposes: vec![expose.to_owned()],
            change: Some(change.to_owned()),
            ..VerifyRequest::default()
        },
    )
    .unwrap()
    .0
}

#[test]
fn finding2_open_repair_mutable_when_guard_and_ground_when_false() {
    let schema = r#"
schema S version 1 {
  entity Cell "セル" {
    a: Q "a";
    b: Q "b";
    k: Q "固定区分";
  }
}
"#;
    let law = r#"
law L using S {
  expose obs(c: Cell) {
    reads c.a, c.b, c.k;
  }
  // 変更可能フィールド c.a に依存する when ガード -> ApplicabilityConditionNotMet
  invariant required mutable_guard(c: Cell) when c.a == 0 {
    c.b == 2
  }
  // 変更不可フィールド c.k に依存し初期値で偽 -> 該当個体ゼロで EmptyInterpretationFiber
  invariant required fixed_guard_false(c: Cell) when c.k == 99 {
    c.b == 2
  }
  // entity_params 空 + when false -> EmptyInterpretationFiber（when 評価をスキップしない）
  invariant required ground_guard_false() when false {
    (0 : Q) == 1
  }
  change chg(c: Cell) cost 1 {
    allow c.a = 1 cost 1;
    fix c.b;
    fix c.k;
  }
}
"#;
    let map = r#"
archmap M using S {
  origin o observed via static_analysis @ "cell.rs:1-4";
  snapshot s1 by o {
    subject c1: Cell { a = 0; b = 0; k = 1; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);

    // 1. mutable_guard must return Undetermined(ApplicabilityConditionNotMet), NOT false Refuted
    let env_mut = run_closed(&ir, "s1", "L.mutable_guard", "L.obs", "L.chg");
    assert_eq!(env_mut.verdict, Verdict::Undetermined);
    assert_eq!(
        env_mut.findings[0].code,
        UndeterminedCode::ApplicabilityConditionNotMet.as_str()
    );
    assert!(!env_mut.proof_scope.as_ref().unwrap().reevaluation_verified);

    // 2. fixed_guard_false skips c1 cleanly -> EmptyInterpretationFiber
    let env_fg = run_closed(&ir, "s1", "L.fixed_guard_false", "L.obs", "L.chg");
    assert_eq!(env_fg.verdict, Verdict::Undetermined);
    assert_eq!(
        env_fg.findings[0].code,
        UndeterminedCode::EmptyInterpretationFiber.as_str()
    );

    // 3. ground_guard_false (no entity params, when false) evaluates when -> EmptyInterpretationFiber
    let env_gg = run_closed(&ir, "s1", "L.ground_guard_false", "L.obs", "L.chg");
    assert_eq!(env_gg.verdict, Verdict::Undetermined);
    assert_eq!(
        env_gg.findings[0].code,
        UndeterminedCode::EmptyInterpretationFiber.as_str()
    );
}

#[test]
fn open_repair_fp_prime_field_equations_refuted_and_established() {
    let schema = r#"
schema S version 1 {
  entity FpCell "Fpセル" {
    a: Fp(5) "a";
  }
}
"#;
    let law = r#"
law L using S {
  expose obs(c: FpCell) {
    reads c.a;
  }
  // 2*a == 2 and a == 2 in Fp(5) -> a == 1 and a == 2 -> Refuted
  invariant required fp_bad(c: FpCell) {
    (2 mod 5) * c.a == 2 mod 5 and c.a == 2 mod 5
  }
  // 2*a == 4 and a == 2 in Fp(5) -> a == 2 -> Established
  invariant required fp_ok(c: FpCell) {
    (2 mod 5) * c.a == 4 mod 5 and c.a == 2 mod 5
  }
  change chg(c: FpCell) cost 1 {
    allow c.a = 2 mod 5 cost 1;
  }
}
"#;
    let map = r#"
archmap M using S {
  origin o observed via static_analysis @ "fp.rs:1-4";
  snapshot s1 by o {
    subject c1: FpCell { a = 0 mod 5; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);

    let env_bad = run_closed(&ir, "s1", "L.fp_bad", "L.obs", "L.chg");
    assert_eq!(env_bad.verdict, Verdict::Refuted);
    assert!(env_bad.proof_scope.as_ref().unwrap().reevaluation_verified);

    let env_ok = run_closed(&ir, "s1", "L.fp_ok", "L.obs", "L.chg");
    assert_eq!(env_ok.verdict, Verdict::Established);
    assert!(env_ok.proof_scope.as_ref().unwrap().reevaluation_verified);
}
