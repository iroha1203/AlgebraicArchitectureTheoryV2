//! v0.6.1 Group H2–H3（AC14）セルフホスティング自己検証テスト:
//! 追跡済み `tools/archsig/self_model/` を隔離一時ディレクトリへ複製し、
//! 実ソースルート `--root tools/archsig` に対して次を一気通貫で検証する:
//! 1. `fmt --check`（正規書式一致）
//! 2. `lock --check`（陳腐化・未ロック 0 件）
//! 3. `verify --no-cache`（全不変条件 `established`・`fresh`・欠測 0 件）
//! 4. `diff --impact --changed crates/cli/src/spec.rs`（`fixed_16_cli_commands` 等への影響検知）
//! 5. `plan-obs --test-cases`（Evaluator 検算済み Law テストケース導出）

use crate::common::{TRes, TempWs, cli, parse_env};
use archsig_ir::{DomainFindingCode, FindingCode, SourceFreshness, Verdict};
use std::fs;
use std::path::Path;

fn copy_dir_recursive(src: &Path, dst: &Path) -> TRes {
    fs::create_dir_all(dst)?;
    for entry in fs::read_dir(src)? {
        let entry = entry?;
        let name = entry.file_name();
        if name == ".archsig" {
            continue;
        }
        let from = entry.path();
        let to = dst.join(&name);
        if entry.file_type()?.is_dir() {
            copy_dir_recursive(&from, &to)?;
        } else {
            fs::copy(&from, &to)?;
        }
    }
    Ok(())
}

#[test]
fn h2_h3_self_model_lock_verify_diff_impact_and_test_cases() -> TRes {
    let archsig_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()?;
    let self_model_src = archsig_root.join("self_model");
    assert!(
        self_model_src.join("archsig.workspace").is_file(),
        "missing self_model workspace at {}",
        self_model_src.display()
    );

    let ws = TempWs::new("self_model_verify")?;
    copy_dir_recursive(&self_model_src, &ws.root)?;
    let root_str = archsig_root.to_string_lossy().to_string();

    // 1. `fmt --check`: セルフモデルの全 DSL が正規書式と一致すること。
    let fmt_out = cli(&ws, &["--root", &root_str, "fmt", "--check"]);
    assert_eq!(
        fmt_out.exit_code, 0,
        "self_model fmt --check failed:\n{}",
        fmt_out.stdout
    );

    // 2. `lock --check`: 実コードアンカーの陳腐化・未ロックが 0 件であること。
    let lock_out = cli(&ws, &["--root", &root_str, "lock", "--check"]);
    assert_eq!(
        lock_out.exit_code, 0,
        "self_model lock --check failed:\n{}",
        lock_out.stdout
    );
    let lock_env = parse_env(&lock_out)?;
    assert_eq!(lock_env.verdict, Verdict::Established);
    assert!(
        lock_env.findings.is_empty(),
        "expected 0 lock findings on self_model, got {:?}",
        lock_env.findings
    );

    // 3. `verify --no-cache`: 全不変条件が fresh かつ established（欠測・違反 0 件）であること。
    let ver_out = cli(&ws, &["--root", &root_str, "verify", "--no-cache"]);
    assert_eq!(
        ver_out.exit_code, 0,
        "self_model verify --no-cache failed:\n{}",
        ver_out.stdout
    );
    let ver_env = parse_env(&ver_out)?;
    assert_eq!(ver_env.verdict, Verdict::Established);
    assert!(ver_env.findings.is_empty());
    assert!(ver_env.missing_slots.is_empty());
    let scope = ver_env.proof_scope.as_ref().expect("verify proof_scope");
    assert_eq!(scope.source_freshness, SourceFreshness::Fresh);
    assert!(scope.reevaluation_verified);

    // 4. `diff --impact --changed crates/cli/src/spec.rs`: CLI 仕様変更が 16 コマンド不変条件へ影響すること。
    let diff_out = cli(
        &ws,
        &[
            "--root",
            &root_str,
            "diff",
            "--impact",
            "--changed",
            "crates/cli/src/spec.rs",
        ],
    );
    assert_eq!(
        diff_out.exit_code, 0,
        "self_model diff --impact failed:\n{}",
        diff_out.stdout
    );
    let diff_env = parse_env(&diff_out)?;
    assert_eq!(diff_env.verdict, Verdict::Established);
    assert!(
        diff_env.findings.iter().any(|f| {
            f.code == FindingCode::Domain(DomainFindingCode::ImpactedLawDecl)
                && f.title.contains("ArchSigDiscipline.fixed_16_cli_commands")
        }),
        "expected ArchSigDiscipline.fixed_16_cli_commands in diff --impact findings: {:?}",
        diff_env.findings
    );

    // 5. `plan-obs --test-cases`: 自身の規律 Law から Evaluator 検算済みテストケースを導出できること。
    let tc_out = cli(&ws, &["--root", &root_str, "plan-obs", "--test-cases"]);
    assert_eq!(
        tc_out.exit_code, 0,
        "self_model plan-obs --test-cases failed:\n{}",
        tc_out.stdout
    );
    let tc_env = parse_env(&tc_out)?;
    assert_eq!(tc_env.verdict, Verdict::Established);
    assert!(
        !tc_env.candidates.is_empty(),
        "expected non-empty Law-derived test cases for self_model"
    );
    assert!(
        tc_env
            .candidates
            .iter()
            .any(|c| c.label.contains("ArchSigDiscipline.fixed_16_cli_commands")),
        "expected test case for ArchSigDiscipline.fixed_16_cli_commands"
    );

    Ok(())
}
