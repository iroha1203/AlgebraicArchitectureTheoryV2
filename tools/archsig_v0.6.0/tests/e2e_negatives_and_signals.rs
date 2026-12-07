//! `archsig` 実バイナリ E2E: N-1〜N-12 異常系・排他制御・symlink 拒否・`--timeout`・決定性。

use crate::e2e_common::{
    TRes, TempWs, arr_field, field, num_field, parse_envelope, run_bin, str_field,
};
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
    let n8 = run_bin(
        &ws8,
        &["solve", "--change", "Rules.nl_chg", "--snapshot", "v0"],
    )?;
    assert_eq!(n8.exit_code, 2);
    assert_eq!(str_field(&parse_envelope(&n8)?, "verdict")?, "undetermined");

    // N-9: unbounded migration without --max-steps -> undetermined (exit 2)
    let ws9 = TempWs::new("n9")?;
    ws9.setup_ws(
        STD_SCHEMA,
        r#"
law Rules using S {
  invariant required bal_ok(a: Acct) { a.bal >= 0 }
  migration m(a: Acct) {
    phase p0 resource 1;
    phase p1 resource 1;
    step s from p0 to p1 changes [a.bal] cost 1 width 1;
  }
}
"#,
        STD_MAP,
    )?;
    let n9 = run_bin(
        &ws9,
        &["compose", "--migrate", "Rules.m", "--snapshots", "v0"],
    )?;
    assert_eq!(n9.exit_code, 2);
    assert_eq!(str_field(&parse_envelope(&n9)?, "verdict")?, "undetermined");

    // N-10: resource_limit_exceeded via `--limit max_buchberger_pairs=1` -> undetermined (exit 2)
    let ws10 = TempWs::new("n10")?;
    ws10.setup_ws(
        r#"
schema LimS version 1 {
  entity Tri "tri" {
    x: Q "x";
    y: Q "y";
    w: Q "w";
  }
}
"#,
        r#"
law Lim using LimS {
  change c(t: Tri, dx: Q, dy: Q) {
    allow t.x = t.x + dx;
    allow t.y = t.y + dy;
    goal t.x' * t.y' == 0 and t.x' + t.y' == 1 and t.x' * t.x' + t.y' * t.y' == 0;
  }
}
"#,
        r#"
archmap LimM using LimS {
  origin o0 observed via static_analysis @ "src/main.rs:1-1";
  snapshot v0 by o0 { subject t1: Tri { x = 0; y = 0; w = 0; } }
}
"#,
    )?;
    let n10 = run_bin(
        &ws10,
        &[
            "solve",
            "--limit",
            "max_buchberger_pairs=1",
            "--change",
            "Lim.c",
            "--snapshot",
            "v0",
        ],
    )?;
    assert_eq!(n10.exit_code, 2);
    let e_n10 = parse_envelope(&n10)?;
    assert_eq!(str_field(&e_n10, "verdict")?, "undetermined");
    assert!(
        arr_field(&e_n10, "findings")?
            .iter()
            .any(|f| str_field(f, "code").ok() == Some("resource_limit_exceeded"))
    );

    // N-11: multi-solution solve -> established (exit 0) + >=2 candidates
    let ws11 = TempWs::new("n11")?;
    ws11.setup_ws(
        r#"
schema S11 version 1 {
  entity Rect "rect" {
    x: Q "x";
    y: Q "y";
  }
}
"#,
        r#"
law R11 using S11 {
  invariant required min_sum(r: Rect) { r.x + r.y >= 10 }
  invariant required min_x(r: Rect) { r.x >= 2 }
  invariant required min_y(r: Rect) { r.y >= 2 }
  change add_xy(r: Rect, dx: Q, dy: Q) {
    allow r.x = r.x + dx;
    allow r.y = r.y + dy;
  }
}
"#,
        r#"
archmap M11 using S11 {
  origin o0 observed via static_analysis @ "src/main.rs:1-1";
  snapshot v0 by o0 { subject r1: Rect { x = 0; y = 0; } }
}
"#,
    )?;
    let n11 = run_bin(
        &ws11,
        &["solve", "--change", "R11.add_xy", "--snapshot", "v0"],
    )?;
    assert_eq!(n11.exit_code, 0);
    let e_n11 = parse_envelope(&n11)?;
    assert_eq!(str_field(&e_n11, "verdict")?, "established");
    assert!(arr_field(&e_n11, "candidates")?.len() >= 2);

    // N-12: empty interpretation fiber -> undetermined (exit 2) + vacuously_true_empty_fiber = true
    let ws12 = TempWs::new("n12")?;
    ws12.setup_ws(
        r#"
schema S12 version 1 {
  entity Acct "acct" {
    bal: Q "bal";
  }
}
"#,
        r#"
law R12 using S12 {
  invariant required bal_ok(a: Acct) { a.bal >= 0 }
}
"#,
        r#"
archmap M using S12 {
  origin o_spec specification via human_adopted note "s";
  snapshot v0 by o_spec { subject a1: Acct { bal = 5; } }
  interpretation emp on v0 {
    branch b_mismatch by o_spec { a1.bal = 999; }
  }
}
"#,
    )?;
    let n12 = run_bin(
        &ws12,
        &[
            "plan-obs",
            "--interpretation",
            "emp",
            "--target",
            "R12.bal_ok",
        ],
    )?;
    assert_eq!(n12.exit_code, 2);
    let e_n12 = parse_envelope(&n12)?;
    assert_eq!(str_field(&e_n12, "verdict")?, "undetermined");
    assert!(n12.stdout.contains("\"vacuously_true_empty_fiber\":true"));

    // CLI usage errors (exit 64), duplicate --bound (exit 65), unknown_subject (exit 65), new origin missing --via (exit 64), non-UTF-8 arg (exit 64 stdout JSON)
    assert_eq!(run_bin(&ws8, &["unknown-cmd"])?.exit_code, 64);
    assert_eq!(run_bin(&ws8, &["--jobs", "0", "version"])?.exit_code, 64);
    assert_eq!(run_bin(&ws8, &["version", "--human=true"])?.exit_code, 64);
    let dup_bound = run_bin(
        &ws8,
        &[
            "tla",
            "export",
            "--law-module",
            "Rules",
            "--snapshot",
            "v0",
            "--bound",
            "zbal=0..3",
            "--bound",
            "zbal=0..5",
            "--out",
            "dup_bound_out",
        ],
    )?;
    assert_eq!(dup_bound.exit_code, 65);
    assert_eq!(
        str_field(&parse_envelope(&dup_bound)?, "verdict")?,
        "invalid"
    );
    assert!(!ws8.root.join("dup_bound_out").exists());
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
                "o_new_no_via",
                "--mode",
                "proposed",
                "--note",
                "missing via",
                "--set",
                "a1.bal=6",
            ],
        )?
        .exit_code,
        64
    );
    #[cfg(unix)]
    {
        use std::ffi::OsStr;
        use std::os::unix::ffi::OsStrExt;
        let bad_arg = OsStr::from_bytes(b"ver\xffify");
        let raw_out = std::process::Command::new(env!("CARGO_BIN_EXE_archsig"))
            .current_dir(&ws8.root)
            .arg(bad_arg)
            .output()?;
        assert_eq!(raw_out.status.code(), Some(64));
        assert!(
            raw_out.stderr.is_empty(),
            "unexpected stderr for non-UTF-8 arg: {}",
            String::from_utf8_lossy(&raw_out.stderr)
        );
        let parsed_out = crate::e2e_common::BinOutput {
            exit_code: 64,
            stdout: String::from_utf8(raw_out.stdout)?,
            stderr: String::from_utf8(raw_out.stderr)?,
        };
        let env_bad = parse_envelope(&parsed_out)?;
        assert_eq!(str_field(&env_bad, "verdict")?, "usage");
        assert_eq!(num_field(&env_bad, "exit_code")?, 64);
    }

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

    // 2. `--jobs 1` vs `--jobs 4` exact JSON & `evidence.json` byte identity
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
            "--out",
            "out_j1",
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
            "--out",
            "out_j4",
        ],
    )?;
    assert_eq!(j1.exit_code, 0);
    assert_eq!(j1.stdout, j4.stdout);
    let ev_j1 = fs::read(ws.root.join("out_j1/evidence.json"))?;
    let ev_j4 = fs::read(ws.root.join("out_j4/evidence.json"))?;
    assert_eq!(ev_j1, ev_j4);

    // 3. cache write vs cache hit vs `--no-cache` (including Fresh -> Stale, `--no-root` Unchecked, and `evidence.json`)
    assert_eq!(run_bin(&ws, &["lock"])?.exit_code, 0);
    let c1 = run_bin(
        &ws,
        &[
            "solve",
            "--change",
            "R.fix_bal",
            "--snapshot",
            "v0",
            "--out",
            "out_c1",
        ],
    )?;
    let c2 = run_bin(
        &ws,
        &[
            "solve",
            "--change",
            "R.fix_bal",
            "--snapshot",
            "v0",
            "--out",
            "out_c2",
        ],
    )?;
    let nc = run_bin(
        &ws,
        &[
            "solve",
            "--change",
            "R.fix_bal",
            "--snapshot",
            "v0",
            "--no-cache",
            "--out",
            "out_nc",
        ],
    )?;
    assert_eq!(c1.exit_code, 0);
    assert_eq!(c1.stdout, c2.stdout);
    assert_eq!(c1.stdout, nc.stdout);
    assert_eq!(
        fs::read(ws.root.join("out_c1/evidence.json"))?,
        fs::read(ws.root.join("out_c2/evidence.json"))?
    );
    assert_eq!(
        fs::read(ws.root.join("out_c1/evidence.json"))?,
        fs::read(ws.root.join("out_nc/evidence.json"))?
    );
    assert!(c1.stdout.contains("\"source_freshness\":\"fresh\""));
    assert_eq!(num_field(&parse_envelope(&c2)?, "exit_code")?, 0);

    // After source modification with unchanged line span, cached verify must match `--no-cache` (`stale`).
    let vf1 = run_bin(&ws, &["verify", "--snapshot", "v0"])?;
    assert_eq!(vf1.exit_code, 0);
    assert!(vf1.stdout.contains("\"source_freshness\":\"fresh\""));
    ws.write(
        "src/main.rs",
        "fn modified_body() {}\nfn b() {}\nfn c() {}\nfn d() {}\n",
    )?;
    let vs_cached = run_bin(
        &ws,
        &["verify", "--snapshot", "v0", "--out", "out_vs_cached"],
    )?;
    let vs_nocache = run_bin(
        &ws,
        &[
            "verify",
            "--snapshot",
            "v0",
            "--no-cache",
            "--out",
            "out_vs_nocache",
        ],
    )?;
    assert_eq!(vs_cached.exit_code, 0);
    assert_eq!(vs_cached.stdout, vs_nocache.stdout);
    assert_eq!(
        fs::read(ws.root.join("out_vs_cached/evidence.json"))?,
        fs::read(ws.root.join("out_vs_nocache/evidence.json"))?
    );
    assert!(vs_cached.stdout.contains("\"source_freshness\":\"stale\""));

    let vu_cached = run_bin(
        &ws,
        &[
            "verify",
            "--snapshot",
            "v0",
            "--no-root",
            "--out",
            "out_vu_cached",
        ],
    )?;
    let vu_nocache = run_bin(
        &ws,
        &[
            "verify",
            "--snapshot",
            "v0",
            "--no-root",
            "--no-cache",
            "--out",
            "out_vu_nocache",
        ],
    )?;
    assert_eq!(vu_cached.exit_code, 0);
    assert_eq!(vu_cached.stdout, vu_nocache.stdout);
    assert_eq!(
        fs::read(ws.root.join("out_vu_cached/evidence.json"))?,
        fs::read(ws.root.join("out_vu_nocache/evidence.json"))?
    );
    assert!(
        vu_cached
            .stdout
            .contains("\"source_freshness\":\"unchecked\"")
    );
    Ok(())
}

#[test]
fn real_binary_issue6912_end_to_end_regressions() -> TRes {
    let ws = TempWs::new("e2e_6912")?;
    ws.write("routes.rs", "pub fn pay() -> bool { true }\n")?;
    let schema = r#"
schema Web version 1 {
  entity Endpoint "Endpoint" {
    public_api: Bool "public";
    auth: Bool "auth";
    logging: Bool "logging";
  }
}
"#;
    let law = r#"
law Rules using Web {
  invariant required check_auth(e: Endpoint) when e.public_api {
    e.auth
  }
  change protect(e: Endpoint) {
    allow e.auth = true;
    observe_cost e.auth = 2;
    observe_cost e.logging = 10;
  }
}
"#;
    let map = r#"
archmap Api using Web {
  origin sa observed via static_analysis @ "routes.rs:1-1";
  snapshot v1 by sa {
    subject pay: Endpoint { auth = true; }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;

    // 1. Unlocked workspace -> `source_freshness: "unchecked"`, unobserved `when` -> exit 2 (`undetermined`)
    let v1 = run_bin(&ws, &["verify", "--snapshot", "v1"])?;
    assert_eq!(v1.exit_code, 2, "v1={}", v1.stdout);
    let e1 = parse_envelope(&v1)?;
    let ps1 = field(&e1, "proof_scope")?;
    assert_eq!(str_field(ps1, "source_freshness")?, "unchecked");
    let h1 = str_field(&e1, "handle")?;
    let act0 = &arr_field(&e1, "next_actions")?[0];
    let act_cmd = str_field(act0, "command")?;
    assert_eq!(act_cmd, format!("archsig plan-obs --from {h1}"));

    // 2. Execute exact next_action via real binary -> narrows to `pay.public_api` only
    let po = run_bin(&ws, &["plan-obs", "--from", h1])?;
    assert_eq!(po.exit_code, 0, "po={}", po.stdout);
    let po_env = parse_envelope(&po)?;
    let ms = arr_field(&po_env, "missing_slots")?;
    assert_eq!(ms.len(), 1);
    assert_eq!(str_field(&ms[0], "field")?, "public_api");

    // 3. Help and out-of-mode flag via real binary
    let h_out = run_bin(&ws, &["verify", "--help"])?;
    assert_eq!(h_out.exit_code, 0);
    let bad_mode = run_bin(&ws, &["verify", "--expose", "Rules.x"])?;
    assert_eq!(bad_mode.exit_code, 64);

    // 4. DSL error location via real binary
    ws.write(
        "laws/l.law",
        "law Rules using Web {\n  invariant required bad(e: Endpoint) {\n    e.auth == 1\n  }\n}\n",
    )?;
    let err_out = run_bin(&ws, &["verify"])?;
    assert_eq!(err_out.exit_code, 65);
    let err_env = parse_envelope(&err_out)?;
    let issue0 = &arr_field(&err_env, "issues")?[0];
    assert!(str_field(issue0, "path")?.ends_with("l.law"));
    assert_eq!(num_field(issue0, "line")?, 3);
    assert!(num_field(issue0, "col")? >= 1);
    Ok(())
}
