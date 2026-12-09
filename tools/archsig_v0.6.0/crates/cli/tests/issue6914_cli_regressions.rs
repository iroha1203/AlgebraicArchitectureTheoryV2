//! Issue #6914 CLI 回帰テスト: `--no-fsync`・`--locked`・`--jobs 1` vs `--jobs 4` 決定性・`solve` / `triage`。

use crate::common;

use common::{TRes, TempWs, cli, parse_env};
use std::fs;

#[test]
fn cli_jobs_determinism_and_no_fsync_on_large_verify_and_triage() -> TRes {
    let ws = TempWs::new("jobs_nofsync")?;
    let schema = r#"
schema S version 1 {
  entity Svc "svc" {
    v: Z "v";
    cap: Z "cap";
  }
}
"#;
    let law = r#"
law L using S {
  invariant required bound(s: Svc) { s.v <= s.cap }
  change fix_cap(s: Svc) {
    allow s.v = 1 cost 1;
    allow s.v = 2 cost 1;
  }
}
"#;
    let mut map = String::from(
        "archmap M using S {\n  origin o0 observed via static_analysis @ \"src/a.rs:1-1\";\n  snapshot v0 by o0 {\n",
    );
    let mut candidates = String::new();
    for i in 0..320usize {
        let v = if i == 275 { 10 } else { 1 };
        map.push_str(&format!(
            "    subject s_{i:03}: Svc {{ v = {v}; cap = 5; }}\n"
        ));
        if i == 275 {
            candidates.push_str("    candidate s_275.v = 2 by o0;\n");
        }
    }
    map.push_str(&candidates);
    map.push_str("  }\n}\n");

    ws.write("src/a.rs", "pub fn svc() {}\n")?;
    ws.setup_ws(schema, law, &map)?;
    assert_eq!(cli(&ws, &["--no-fsync", "lock"]).exit_code, 0);

    // 1. 単一不変条件 >= 256 tuples の verify で --jobs 1 vs --jobs 4 の stdout + evidence.json 完全一致
    let v1 = cli(
        &ws,
        &[
            "--locked",
            "--no-cache",
            "--no-fsync",
            "--limit",
            "max_enum_points=10000",
            "--jobs",
            "1",
            "verify",
        ],
    );
    let env1 = parse_env(&v1)?;
    let ev1_path = ws.root.join(env1.evidence_ref.as_deref().unwrap());
    let ev1_bytes = fs::read(&ev1_path)?;

    let v4 = cli(
        &ws,
        &[
            "--locked",
            "--no-cache",
            "--no-fsync",
            "--limit",
            "max_enum_points=10000",
            "--jobs",
            "4",
            "verify",
        ],
    );
    assert_eq!(v1.exit_code, 1);
    assert_eq!(v4.exit_code, v1.exit_code);
    assert_eq!(v4.stdout, v1.stdout);
    let env4 = parse_env(&v4)?;
    let ev4_bytes = fs::read(ws.root.join(env4.evidence_ref.as_deref().unwrap()))?;
    assert_eq!(ev4_bytes, ev1_bytes);

    // 2. `--jobs 1` vs `--jobs 4` で triage の stdout + evidence.json 完全一致
    let t1 = cli(
        &ws,
        &[
            "--no-cache",
            "--no-fsync",
            "--limit",
            "max_enum_points=10000",
            "--jobs",
            "1",
            "triage",
        ],
    );
    let t4 = cli(
        &ws,
        &[
            "--no-cache",
            "--no-fsync",
            "--limit",
            "max_enum_points=10000",
            "--jobs",
            "4",
            "triage",
        ],
    );
    assert_eq!(t1.exit_code, t4.exit_code);
    assert_eq!(t1.stdout, t4.stdout);
    let et1 = parse_env(&t1)?;
    let et4 = parse_env(&t4)?;
    assert_eq!(
        fs::read(ws.root.join(et1.evidence_ref.as_deref().unwrap()))?,
        fs::read(ws.root.join(et4.evidence_ref.as_deref().unwrap()))?
    );

    // 3. ソース改変後は --locked が exit 65 (`lock_stale`) を返す
    ws.write("src/a.rs", "pub fn modified() {}\n")?;
    let stale_v = cli(&ws, &["--locked", "verify"]);
    assert_eq!(stale_v.exit_code, 65);
    let stale_s = cli(&ws, &["status", "--freshness"]);
    assert_eq!(stale_s.exit_code, 1);

    // 4. 320 個体（2^320 > max_enum_points=400）の solve --change L.fix_cap が成分分解で established を返す
    let solve_out = cli(
        &ws,
        &[
            "--no-fsync",
            "--limit",
            "max_enum_points=400",
            "solve",
            "--change",
            "L.fix_cap",
        ],
    );
    assert_eq!(solve_out.exit_code, 0, "solve failed: {}", solve_out.stdout);
    let solve_env = parse_env(&solve_out)?;
    assert_eq!(solve_env.verdict, archsig_ir::Verdict::Established);
    assert!(!solve_env.candidates.is_empty());
    Ok(())
}
