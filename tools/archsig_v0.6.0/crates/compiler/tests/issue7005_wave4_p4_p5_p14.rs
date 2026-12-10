//! Issue #7005 Wave 4 (P-4・P-5・P-14) 統合・網羅回帰テスト:
//! - P-5: ワークスペース全クレート `src/` の `Finding { code: ... }` 発行箇所がすべて
//!   `FindingCode` 登録済みであり、動的 `format!(...)` のコード発行が残っていないことを静的に網羅検証する
//! - P-4: `compose --visibility` の偽一致反例が `false_match_counterexample` Finding を発行し
//!   `validate_finding_detail` を通ること、および旧 2 形状コードが単一形状で発行されること
//! - P-14: `verify` の既定 50 件上限・`--max-violations <N>`・`--all-violations`・
//!   違反総数/打ち切り明示・`--jobs 1` vs `--jobs 4` 決定論一致・不正/競合フラグ拒否（exit 64）

use crate::common;

use archsig_common::control::Control;
use archsig_compiler::{
    CompileCtx, ComposeRequest, VerifyMode, VerifyRequest, ViolationLimit, compile_and_run_compose,
    compile_and_run_verify_with_jobs,
};
use archsig_ir::{
    DomainFindingCode, FindingCode, SourceFreshness, Verdict, WireJson, WireJsonExt,
    validate_finding_detail,
};
use common::compile_inline;
use std::path::{Path, PathBuf};

fn walk_rs_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let p = entry.path();
        if p.is_dir() {
            walk_rs_files(&p, out);
        } else if p.extension().and_then(|e| e.to_str()) == Some("rs") {
            out.push(p);
        }
    }
}

#[test]
fn p5_all_workspace_finding_code_emissions_are_registered_and_non_dynamic() {
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let crates_dir = manifest_dir.parent().expect("crates dir");

    let mut rs_files = Vec::new();
    for entry in std::fs::read_dir(crates_dir).expect("read crates dir") {
        let p = entry.expect("entry").path();
        let src_dir = p.join("src");
        if src_dir.is_dir() {
            walk_rs_files(&src_dir, &mut rs_files);
        }
    }
    rs_files.sort();
    assert!(!rs_files.is_empty());

    let mut checked_literals = 0usize;
    let mut checked_typed = 0usize;
    for path in &rs_files {
        let content = std::fs::read_to_string(path).expect("read rs");
        let lines: Vec<&str> = content.lines().collect();
        let mut idx = 0usize;
        while idx < lines.len() {
            let trimmed = lines[idx].trim();
            if trimmed.starts_with("//") {
                idx += 1;
                continue;
            }
            // 直近 12 行以内に `Finding {` がある場合のみ `code:` を検査
            let lo = idx.saturating_sub(12);
            let in_finding = lines[lo..=idx].iter().any(|l| {
                let lt = l.trim();
                !lt.starts_with("//") && lt.contains("Finding {")
            });
            if !in_finding || !trimmed.starts_with("code:") {
                idx += 1;
                continue;
            }
            // 改行折返しを含めてカンマ `,` まで式を結合する
            let mut expr = trimmed.trim_start_matches("code:").trim().to_owned();
            let mut cur = idx;
            while !expr.contains(',') && cur + 1 < lines.len() {
                cur += 1;
                let cont = lines[cur].trim();
                if !cont.starts_with("//") {
                    if !expr.is_empty() {
                        expr.push(' ');
                    }
                    expr.push_str(cont);
                }
            }
            let expr_clean = expr.split(',').next().unwrap_or("").trim();
            assert!(
                !expr_clean.is_empty(),
                "empty Finding.code expression at {}:{}",
                path.display(),
                idx + 1
            );
            assert!(
                !expr_clean.contains("format!("),
                "dynamic format! Finding.code forbidden at {}:{}: {expr_clean}",
                path.display(),
                idx + 1
            );
            if let Some(after_quote) = expr_clean.strip_prefix('"')
                && let Some((lit, _)) = after_quote.split_once('"')
            {
                assert!(
                    FindingCode::parse(lit).is_some(),
                    "unregistered Finding.code `{lit}` at {}:{}",
                    path.display(),
                    idx + 1
                );
                checked_literals += 1;
            } else {
                // 非リテラル経路は型付き enum（`FindingCode` / `.as_str()` / `SilenceReason::code()`）のみ許可（fail-closed）
                let is_typed = expr_clean.contains(".as_str()")
                    || expr_clean.contains("reason.code()")
                    || expr_clean.contains("DomainFindingCode::")
                    || expr_clean.contains("UndeterminedCode::")
                    || expr_clean.contains("FindingCode::Domain(")
                    || expr_clean.contains("FindingCode::Undetermined(");
                assert!(
                    is_typed,
                    "untyped non-literal Finding.code `{expr_clean}` at {}:{}",
                    path.display(),
                    idx + 1
                );
                checked_typed += 1;
            }
            idx = cur + 1;
        }
    }
    assert!(
        checked_literals + checked_typed >= 100,
        "expected static workspace scan to verify >= 100 Finding.code emissions, got {} literals + {} typed",
        checked_literals,
        checked_typed
    );
}

#[test]
fn p4_visibility_emits_false_match_counterexample_finding_passing_validator() {
    // 2 パッチ（ModA.pub, ModB.pub）が共有座標 x を観測せず、各自の局所値（a=1, b=1）では
    // 共有座標 x の食い違いを検出できない偽一致反例を構成する。
    let schema = r#"
schema FmSch version 1 {
  entity Pair "pair" {
    x: Fp(2) "x";
    a: Fp(2) "a";
    b: Fp(2) "b";
  }
}
"#;
    let law = r#"
law FmLaw using FmSch {
  invariant required eq_a(p: Pair) { p.a == p.x }
  invariant required eq_b(p: Pair) { p.b == p.x }
  expose pub_a(p: Pair) {
    reads p.a;
    optional_reads p.x cost 1;
  }
  expose pub_b(p: Pair) {
    reads p.b;
    optional_reads p.x cost 1;
  }
  change ch(p: Pair, d_x: Fp(2), d_a: Fp(2), d_b: Fp(2)) {
    allow p.x = d_x;
    allow p.a = d_a;
    allow p.b = d_b;
  }
}
"#;
    let map = r#"
archmap FmMap using FmSch {
  origin o1 observed via static_analysis @ "fm.rs:1";
  snapshot s0 by o1 {
    subject p1: Pair { x = 0 mod 2; a = 0 mod 2; b = 0 mod 2; }
  }
}
"#;
    let ir = compile_inline(schema, law, map);
    let ctrl = Control::unlimited();
    let ctx = CompileCtx {
        ir: &ir,
        state_dir: None,
        control: &ctrl,
        no_cache: true,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };
    let req = ComposeRequest::Visibility {
        exposes: vec!["FmLaw.pub_a".to_owned(), "FmLaw.pub_b".to_owned()],
        snapshots: vec!["s0".to_owned()],
        change: Some("FmLaw.ch".to_owned()),
    };
    let (env, _ev) = compile_and_run_compose(&ctx, &req).unwrap();
    assert!(env.validate(true).is_ok());
    let fm = env
        .findings
        .iter()
        .find(|f| f.code == DomainFindingCode::FalseMatchCounterexample.as_str())
        .expect("expected false_match_counterexample finding from compose --visibility");
    validate_finding_detail(fm).unwrap();
    let obj = fm.detail.as_obj("fm.detail").unwrap();
    assert_eq!(obj.get("verified"), Some(&WireJson::Bool(true)));
}

fn build_n_violating_ir(n: usize) -> archsig_ir::UnifiedIr {
    let schema = r#"
schema MultiSch version 1 {
  entity Item "item" {
    v: Z "v";
  }
}
"#;
    let law = r#"
law MultiLaw using MultiSch {
  invariant required positive(it: Item) { it.v > 0 }
}
"#;
    let mut map = String::from(
        "archmap MultiMap using MultiSch {\n  origin o1 observed via static_analysis @ \"items.rs:1\";\n  snapshot s0 by o1 {\n",
    );
    for i in 0..n {
        map.push_str(&format!("    subject item_{i:03}: Item {{ v = -1; }}\n"));
    }
    map.push_str("    subject ok_item: Item { v = 10; }\n  }\n}\n");
    compile_inline(schema, law, &map)
}

#[test]
fn p14_verify_enumerates_50_by_default_supports_max_all_and_parallel_determinism() {
    // 1. 70 件違反: 既定 50 件 / `--max-violations 5` / `--all-violations`
    let ir70 = build_n_violating_ir(70);
    let ctrl = Control::unlimited();
    let ctx70 = CompileCtx {
        ir: &ir70,
        state_dir: None,
        control: &ctrl,
        no_cache: true,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };

    let (env_def, ev_def) = compile_and_run_verify_with_jobs(
        &ctx70,
        &VerifyRequest {
            snapshot: Some("s0".to_owned()),
            ..VerifyRequest::default()
        },
        1,
    )
    .unwrap();
    assert_eq!(env_def.verdict, Verdict::Refuted);
    assert_eq!(env_def.findings.len(), 50);
    assert!(env_def.summary.contains("50 of 70"));
    assert!(env_def.summary.contains("truncated"));
    let vv = ev_def
        .certificates
        .get("verify_violations")
        .expect("verify_violations cert")
        .as_obj("vv")
        .unwrap();
    assert_eq!(vv.get("reported_violations"), Some(&WireJson::Nat(50)));
    assert_eq!(vv.get("total_violations"), Some(&WireJson::Nat(70)));
    assert_eq!(vv.get("truncated"), Some(&WireJson::Bool(true)));
    assert_eq!(
        vv.get("max_violations_per_invariant"),
        Some(&WireJson::Nat(50))
    );
    for (idx, f) in env_def.findings.iter().enumerate() {
        validate_finding_detail(f).unwrap();
        let d = f.detail.as_obj("d").unwrap();
        assert_eq!(d.get("violation_index"), Some(&WireJson::Nat(idx as u64)));
        assert_eq!(d.get("total_violations"), Some(&WireJson::Nat(70)));
        assert_eq!(d.get("truncated"), Some(&WireJson::Bool(true)));
    }

    let (env_5, ev_5) = compile_and_run_verify_with_jobs(
        &ctx70,
        &VerifyRequest {
            snapshot: Some("s0".to_owned()),
            mode: VerifyMode::Invariants {
                violation_limit: Some(ViolationLimit::UpTo(5)),
            },
            ..VerifyRequest::default()
        },
        1,
    )
    .unwrap();
    assert_eq!(env_5.verdict, Verdict::Refuted);
    assert_eq!(env_5.findings.len(), 5);
    assert!(env_5.summary.contains("5 of 70"));
    let vv5 = ev_5.certificates["verify_violations"]
        .as_obj("vv5")
        .unwrap();
    assert_eq!(vv5.get("reported_violations"), Some(&WireJson::Nat(5)));
    assert_eq!(vv5.get("total_violations"), Some(&WireJson::Nat(70)));
    assert_eq!(vv5.get("truncated"), Some(&WireJson::Bool(true)));

    let (env_all, ev_all) = compile_and_run_verify_with_jobs(
        &ctx70,
        &VerifyRequest {
            snapshot: Some("s0".to_owned()),
            mode: VerifyMode::Invariants {
                violation_limit: Some(ViolationLimit::All),
            },
            ..VerifyRequest::default()
        },
        1,
    )
    .unwrap();
    assert_eq!(env_all.verdict, Verdict::Refuted);
    assert_eq!(env_all.findings.len(), 70);
    assert!(!env_all.summary.contains("truncated"));
    let vv_all = ev_all.certificates["verify_violations"]
        .as_obj("vv_all")
        .unwrap();
    assert_eq!(vv_all.get("reported_violations"), Some(&WireJson::Nat(70)));
    assert_eq!(vv_all.get("total_violations"), Some(&WireJson::Nat(70)));
    assert_eq!(vv_all.get("truncated"), Some(&WireJson::Bool(false)));
    assert_eq!(
        vv_all.get("max_violations_per_invariant"),
        Some(&WireJson::Null)
    );

    // 2. 300 件違反（並列閾値 256 超、`max_enum_points=1024`）で `--jobs 1` と `--jobs 4` がバイト完全一致すること
    let mut ir300 = build_n_violating_ir(300);
    ir300.limits.max_enum_points = 1024;
    let ctx300 = CompileCtx {
        ir: &ir300,
        state_dir: None,
        control: &ctrl,
        no_cache: true,
        no_fsync: true,
        source_freshness: SourceFreshness::Fresh,
    };
    for all_flag in [false, true] {
        let req = VerifyRequest {
            snapshot: Some("s0".to_owned()),
            mode: VerifyMode::Invariants {
                violation_limit: all_flag.then_some(archsig_compiler::ViolationLimit::All),
            },
            ..VerifyRequest::default()
        };
        let (e1, ev1) = compile_and_run_verify_with_jobs(&ctx300, &req, 1).unwrap();
        let (e4, ev4) = compile_and_run_verify_with_jobs(&ctx300, &req, 4).unwrap();
        let expected_len = if all_flag { 300 } else { 50 };
        assert_eq!(e1.findings.len(), expected_len);
        assert_eq!(
            e1.to_wire_json().to_canonical_json_line(),
            e4.to_wire_json().to_canonical_json_line(),
            "jobs=1 vs jobs=4 envelope diverged (all_violations={all_flag})"
        );
        assert_eq!(
            ev1.to_wire_json().to_canonical_json_line(),
            ev4.to_wire_json().to_canonical_json_line(),
            "jobs=1 vs jobs=4 evidence diverged (all_violations={all_flag})"
        );
    }

    // 3. 重複 `--target`（短縮名＋完全修飾名を含む）でも 1 回のみ評価され、件数・打ち切りが矛盾しないこと
    for jobs in [1usize, 4] {
        let (env_dup, ev_dup) = compile_and_run_verify_with_jobs(
            &ctx70,
            &VerifyRequest {
                snapshot: Some("s0".to_owned()),
                targets: vec![
                    "positive".to_owned(),
                    "MultiLaw.positive".to_owned(),
                    "MultiLaw.positive".to_owned(),
                ],
                ..VerifyRequest::default()
            },
            jobs,
        )
        .unwrap();
        assert_eq!(env_dup.findings.len(), 50);
        assert!(env_dup.summary.contains("50 of 70"));
        let vv_dup = ev_dup.certificates["verify_violations"]
            .as_obj("vv_dup")
            .unwrap();
        assert_eq!(vv_dup.get("reported_violations"), Some(&WireJson::Nat(50)));
        assert_eq!(vv_dup.get("total_violations"), Some(&WireJson::Nat(70)));
        assert_eq!(vv_dup.get("truncated"), Some(&WireJson::Bool(true)));
    }

    // 4. 不正値（`max_violations = 0`）は usage (exit 64) で拒否
    //    （`--max-violations` と `--all-violations` の同時指定は `ViolationLimit` により型レベルで表現不能、CLI 側は `issue7005_wave4_cli` で検証）
    assert!(
        compile_and_run_verify_with_jobs(
            &ctx70,
            &VerifyRequest {
                snapshot: Some("s0".to_owned()),
                mode: VerifyMode::Invariants {
                    violation_limit: Some(ViolationLimit::UpTo(0))
                },
                ..VerifyRequest::default()
            },
            1,
        )
        .is_err()
    );
}
