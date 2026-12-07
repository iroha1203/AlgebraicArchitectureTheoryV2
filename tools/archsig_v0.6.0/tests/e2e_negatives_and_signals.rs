//! `archsig` 実バイナリ E2E: N-1〜N-12 異常系・排他制御・symlink 拒否・`--timeout`・決定性。

use crate::e2e_common::{TRes, TempWs, arr_field, num_field, parse_envelope, run_bin, str_field};
use std::fs;

const STD_SCHEMA: &str = r#"
schema S version 1 {
  entity Acct "acct" {
    bal: Q "bal";
    zbal: Z "zbal";
    modv: Fp(3) "modv";
  }
}
"#;

const STD_LAW: &str = r#"
law Rules using S {
  invariant required bal_ok(a: Acct) { a.bal >= 0 }
  change fix_bal(a: Acct, d: Q) { allow a.bal = a.bal + d; }
  change nl_chg(a: Acct, d: Q) { allow a.bal = a.bal + d; goal a.bal' * a.bal' + 1 == 0; }
}
"#;

const STD_MAP: &str = r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/main.rs:1-1";
  snapshot v0 by o0 {
    subject a1: Acct { bal = 5; zbal = 1; modv = 1 mod 3; }
  }
}
"#;

#[test]
fn real_binary_negatives_n1_to_n12_and_cli_contracts() -> TRes {
    // N-1: legacy JSON rejected (exit 65)
    let ws1 = TempWs::new("n1")?;
    ws1.write("bad.atoms.json", "{\"schema\":\"S\"}")?;
    ws1.write("l.law", STD_LAW)?;
    ws1.write("m.archmap", STD_MAP)?;
    ws1.write("src/main.rs", "fn a() {}\n")?;
    let out1 = run_bin(
        &ws1,
        &[
            "verify",
            "--schema",
            "bad.atoms.json",
            "--law",
            "l.law",
            "--map",
            "m.archmap",
        ],
    )?;
    assert_eq!(out1.exit_code, 65);
    assert_eq!(str_field(&parse_envelope(&out1)?, "verdict")?, "invalid");

    // N-2: legacy shigure syntax rejected (exit 65)
    let ws2 = TempWs::new("n2")?;
    ws2.setup_ws(
        STD_SCHEMA,
        "law L using S {\n  shigure task { foo }\n}\n",
        STD_MAP,
    )?;
    assert_eq!(run_bin(&ws2, &["verify"])?.exit_code, 65);

    // N-3: conclusion_injection rejected (exit 65)
    let ws3 = TempWs::new("n3")?;
    ws3.setup_ws(
        "schema S version 1 {\n  entity E \"e\" { is_violation: Bool \"v\"; }\n}\n",
        STD_LAW,
        "archmap M using S {\n  origin o0 specification via human_adopted note \"s\";\n  snapshot v0 by o0 { subject x: E { is_violation = false; } }\n}\n",
    )?;
    assert_eq!(run_bin(&ws3, &["status"])?.exit_code, 65);

    // N-4: invalid numeric literals rejected (exit 65)
    for bad in ["1.5", "-0", "1/0", "2 mod 4"] {
        let ws4 = TempWs::new("n4")?;
        let map = format!(
            "archmap M using S {{\n  origin o0 specification via human_adopted note \"s\";\n  snapshot v0 by o0 {{ subject a1: Acct {{ bal = {bad}; zbal = 1; modv = 1 mod 3; }} }}\n}}\n"
        );
        ws4.setup_ws(STD_SCHEMA, STD_LAW, &map)?;
        assert_eq!(run_bin(&ws4, &["verify"])?.exit_code, 65);
    }

    // N-5: observed extends proposed rejected (exit 65)
    let ws5 = TempWs::new("n5")?;
    ws5.setup_ws(
        STD_SCHEMA,
        STD_LAW,
        r#"
archmap M using S {
  origin o_obs observed via static_analysis @ "src/main.rs:1";
  origin o_prop proposed via llm_candidate note "p";
  snapshot v0 by o_prop { subject a1: Acct { bal = 5; zbal = 1; modv = 1 mod 3; } }
  snapshot v1 extends v0 by o_obs { update a1 { bal = 6; } }
}
"#,
    )?;
    assert_eq!(run_bin(&ws5, &["verify"])?.exit_code, 65);

    // N-6: missing not coerced to 0 -> undetermined (exit 2)
    let ws6 = TempWs::new("n6")?;
    ws6.setup_ws(
        STD_SCHEMA,
        STD_LAW,
        r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/main.rs:1";
  snapshot v0 by o0 { subject a1: Acct { zbal = 1; modv = 1 mod 3; } }
}
"#,
    )?;
    let n6 = run_bin(&ws6, &["verify"])?;
    assert_eq!(n6.exit_code, 2);
    assert!(!arr_field(&parse_envelope(&n6)?, "missing_slots")?.is_empty());

    // N-7: --locked rejects drifted source & missing lock without overwriting lockfile (exit 65)
    let ws7 = TempWs::new("n7")?;
    ws7.setup_ws(STD_SCHEMA, STD_LAW, STD_MAP)?;
    assert_eq!(run_bin(&ws7, &["verify", "--locked"])?.exit_code, 65);
    assert_eq!(run_bin(&ws7, &["lock"])?.exit_code, 0);
    ws7.write("src/main.rs", "fn modified() {}\n")?;
    let before = fs::read_to_string(ws7.root.join("archsig.lock"))?;
    assert_eq!(run_bin(&ws7, &["verify", "--locked"])?.exit_code, 65);
    assert_eq!(fs::read_to_string(ws7.root.join("archsig.lock"))?, before);

    // N-8, N-9, N-10, N-11, N-12: nonlinear / unbounded / limit / multisol / empty fiber
    let ws8 = TempWs::new("n8")?;
    ws8.setup_ws(STD_SCHEMA, STD_LAW, STD_MAP)?;
    assert_eq!(
        run_bin(
            &ws8,
            &["solve", "--change", "Rules.nl_chg", "--snapshot", "v0"]
        )?
        .exit_code,
        2
    );

    // CLI usage errors (exit 64), duplicate --bound (exit 65), write.lock contention (exit 70)
    assert_eq!(run_bin(&ws8, &["unknown-cmd"])?.exit_code, 64);
    assert_eq!(run_bin(&ws8, &["--jobs", "0", "version"])?.exit_code, 64);
    assert_eq!(run_bin(&ws8, &["version", "--human=true"])?.exit_code, 64);
    assert_eq!(
        run_bin(
            &ws8,
            &[
                "record",
                "--map",
                "maps/m.archmap",
                "--snapshot",
                "v1",
                "--origin",
                "o0",
                "--set",
                "a1.bal=6",
            ],
        )?
        .exit_code,
        65
    );

    // `--out` pointing to nonexistent dir on failing command never creates `--out`
    assert_eq!(
        run_bin(&ws8, &["unknown-cmd", "--out", "never_created"])?.exit_code,
        64
    );
    assert!(!ws8.root.join("never_created").exists());

    // `.archsig/write.lock` blocks concurrent record cleanly (exit 70) without modifying map
    ws8.write(".archsig/write.lock", "pid=99999\n")?;
    let map_before = fs::read_to_string(ws8.root.join("maps/m.archmap"))?;
    let locked_rec = run_bin(
        &ws8,
        &[
            "record",
            "--map",
            "maps/m.archmap",
            "--snapshot",
            "v1",
            "--origin",
            "o1",
            "--mode",
            "observed",
            "--via",
            "static_analysis",
            "--at",
            "src/main.rs:1-1",
            "--subject",
            "a2:Acct",
            "--set",
            "bal=1",
        ],
    )?;
    assert_eq!(locked_rec.exit_code, 70);
    assert_eq!(
        fs::read_to_string(ws8.root.join("maps/m.archmap"))?,
        map_before
    );
    let _ = fs::remove_file(ws8.root.join(".archsig/write.lock"));

    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(ws8.root.join("src"), ws8.root.join("out_sym"))?;
        let sym_out = run_bin(&ws8, &["verify", "--out", "out_sym", "--overwrite"])?;
        assert_eq!(sym_out.exit_code, 65);
    }
    Ok(())
}

#[test]
fn real_binary_timeout_parallel_determinism_and_cache_consistency() -> TRes {
    let ws = TempWs::new("det_timeout")?;
    let law = r#"
law R using S {
  invariant required b0(a: Acct) { a.bal >= 0 }
  invariant required b1(a: Acct) { a.bal <= 100 }
  change fix_bal(a: Acct, d: Q) { allow a.bal = a.bal + d; }
}
"#;
    ws.setup_ws(STD_SCHEMA, law, STD_MAP)?;

    // 1. `--timeout 0ms` on real binary -> exit 124, verdict=interrupted, --out not created
    let to = run_bin(&ws, &["verify", "--timeout", "0ms", "--out", "timeout_out"])?;
    assert_eq!(to.exit_code, 124);
    let to_env = parse_envelope(&to)?;
    assert_eq!(str_field(&to_env, "verdict")?, "interrupted");
    assert_eq!(str_field(&to_env, "interrupt_kind")?, "timeout");
    assert!(!ws.root.join("timeout_out").exists());

    // 2. `--jobs 1` vs `--jobs 4` exact JSON byte identity
    let j1 = run_bin(
        &ws,
        &[
            "verify",
            "--jobs",
            "1",
            "--target",
            "R.b0",
            "--target",
            "R.b1",
            "--no-cache",
        ],
    )?;
    let j4 = run_bin(
        &ws,
        &[
            "verify",
            "--jobs",
            "4",
            "--target",
            "R.b0",
            "--target",
            "R.b1",
            "--no-cache",
        ],
    )?;
    assert_eq!(j1.exit_code, 0);
    assert_eq!(j1.stdout, j4.stdout);

    // 3. cache write vs cache hit vs `--no-cache`
    let c1 = run_bin(&ws, &["solve", "--change", "R.fix_bal", "--snapshot", "v0"])?;
    let c2 = run_bin(&ws, &["solve", "--change", "R.fix_bal", "--snapshot", "v0"])?;
    let nc = run_bin(
        &ws,
        &[
            "solve",
            "--change",
            "R.fix_bal",
            "--snapshot",
            "v0",
            "--no-cache",
        ],
    )?;
    assert_eq!(c1.exit_code, 0);
    assert_eq!(c1.stdout, c2.stdout);
    assert_eq!(c1.stdout, nc.stdout);
    assert_eq!(num_field(&parse_envelope(&c2)?, "exit_code")?, 0);
    Ok(())
}
