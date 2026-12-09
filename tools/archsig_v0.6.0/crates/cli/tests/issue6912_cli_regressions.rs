//! Issue #6912 回帰テスト群（`freshness`・エラー位置・`--help`/`-h`・モード排他・`show`・`-H`）。

use crate::common;

use archsig_ir::Verdict;
use common::{TRes, TempWs, cli, parse_env};

const BASE_SCHEMA: &str = r#"
schema S version 1 {
  entity Acct "acct" {
    bal: Q "bal";
  }
}
"#;

const BASE_LAW: &str = r#"
law R using S {
  invariant required b0(a: Acct) { a.bal >= 0 }
  invariant required b1(a: Acct) { a.bal <= 100 }
  change fix_bal(a: Acct, d: Q) { allow a.bal = a.bal + d; }
}
"#;

const BASE_MAP: &str = r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/main.rs:1-1";
  snapshot v0 by o0 {
    subject a1: Acct { bal = 5; }
  }
}
"#;

#[test]
fn issue6912_cli_freshness_error_locations_help_mode_flags_show_and_human() -> TRes {
    // 1. Unlocked workspace (missing archsig.lock) must report `unchecked`, never `fresh`
    let ws = TempWs::new("cli_6912")?;
    ws.setup_ws(BASE_SCHEMA, BASE_LAW, BASE_MAP)?;
    let v_unlocked = parse_env(&cli(&ws, &["verify", "--snapshot", "v0"]))?;
    assert_eq!(
        v_unlocked.proof_scope.as_ref().map(|p| p.source_freshness),
        Some(archsig_ir::SourceFreshness::Unchecked)
    );

    // 2. After `lock`, freshness becomes `fresh`; modifying source flips cache hit & store to `stale`
    assert_eq!(cli(&ws, &["lock"]).exit_code, 0);
    let v_fresh = parse_env(&cli(&ws, &["verify", "--snapshot", "v0"]))?;
    assert_eq!(
        v_fresh.proof_scope.as_ref().map(|p| p.source_freshness),
        Some(archsig_ir::SourceFreshness::Fresh)
    );
    let vh = v_fresh.handle.clone().ok_or("missing verify handle")?;
    ws.write("src/main.rs", "fn modified() {}\n")?;
    let v_stale = parse_env(&cli(&ws, &["verify", "--snapshot", "v0"]))?;
    assert_eq!(
        v_stale.proof_scope.as_ref().map(|p| p.source_freshness),
        Some(archsig_ir::SourceFreshness::Stale)
    );
    let stored = archsig_ir::store::load_handle(&ws.root.join(".archsig"), &vh)?;
    assert_eq!(
        stored.envelope.proof_scope.map(|p| p.source_freshness),
        Some(archsig_ir::SourceFreshness::Stale)
    );

    // 3. All 15 commands + `tla export` + `tla ingest` accept `--help` and `-h` with exit 0
    for cmd_help in [
        &["init", "--help"][..],
        &["fmt", "--help"][..],
        &["lock", "--help"][..],
        &["status", "--help"][..],
        &["record", "--help"][..],
        &["verify", "--help"][..],
        &["solve", "--help"][..],
        &["compose", "--help"][..],
        &["triage", "--help"][..],
        &["plan-obs", "--help"][..],
        &["diff", "--help"][..],
        &["show", "--help"][..],
        &["tla", "--help"][..],
        &["tla", "export", "--help"][..],
        &["tla", "ingest", "--help"][..],
        &["version", "--help"][..],
        &["help", "--help"][..],
        &["verify", "-h"][..],
        &["tla", "export", "-h"][..],
    ] {
        let out = cli(&ws, cmd_help);
        assert_eq!(
            out.exit_code, 0,
            "help failed for {cmd_help:?}: {}",
            out.stdout
        );
    }

    // 4. Out-of-mode flags must exit 64 (`conflicting_flags`)
    for bad_mode_args in [
        &["verify", "--expose", "R.api", "--change", "R.fix_bal"][..],
        &["verify", "--dual-probe"][..],
        &["verify", "--entity", "S.Acct"][..],
        &["verify", "--eval", "R.v", "--target", "R.b0"][..],
        &["verify", "--on", "h_sol_000000000000#0", "--all-words"][..],
        &["solve", "--change", "R.fix_bal", "--req-dir", "d=1"][..],
        &[
            "solve",
            "--change",
            "R.fix_bal",
            "--future-req",
            "R.b0",
            "--optimize",
            "cost",
        ][..],
        &["compose", "--assemble", "--before-law", "R"][..],
        &["compose", "--visibility", "--join", "a.x==b.y"][..],
        &["compose", "--visibility", "--correspondence", "R.c"][..],
        &["compose", "--migrate", "R.m", "--coarse", "R"][..],
        &["triage", "--expose", "R.api"][..],
        &["triage", "--correspondence", "R.c"][..],
        &["plan-obs", "--adaptive"][..],
        &["plan-obs", "--max-state-dim", "2"][..],
        &["plan-obs", "--expose", "R.api"][..],
        &["diff", "--changed", "src/main.rs", "v0", "v0"][..],
        &["diff", "--impact", "--snf-reuse"][..],
    ] {
        let out = cli(&ws, bad_mode_args);
        assert_eq!(
            out.exit_code, 64,
            "expected exit 64 for {bad_mode_args:?}, got {}: {}",
            out.exit_code, out.stdout
        );
    }

    // 5. `show <handle>#2` preserves index=2, stored findings, summary, and proof_scope
    let ws_show = TempWs::new("cli_6912_show")?;
    let show3_schema = r#"
schema S version 1 {
  data Mode "mode" { A "a"; B "b"; C "c"; D "d"; }
  entity Box "box" { m: Mode "m"; }
}
"#;
    let show3_law = r#"
law R using S {
  invariant required not_b(x: Box) { x.m != Mode.B }
  change pick(x: Box, nm: Mode) { allow x.m = nm; }
}
"#;
    let show_map = r#"
archmap M using S {
  origin o0 observed via static_analysis @ "src/main.rs:1-1";
  snapshot v0 by o0 {
    subject b1: Box { m = Mode.B; }
  }
}
"#;
    ws_show.setup_ws(show3_schema, show3_law, show_map)?;
    assert_eq!(cli(&ws_show, &["lock"]).exit_code, 0);
    let slv = parse_env(&cli(
        &ws_show,
        &["solve", "--change", "R.pick", "--snapshot", "v0"],
    ))?;
    assert_eq!(slv.verdict, Verdict::Established);
    assert!(slv.candidates.len() >= 3, "{:?}", slv.candidates);
    let sh_id = slv.handle.as_ref().ok_or("missing solve handle")?;
    let shown2 = parse_env(&cli(&ws_show, &["show", &format!("{sh_id}#2")]))?;
    assert_eq!(shown2.candidates.len(), 1);
    assert_eq!(shown2.candidates[0].index, 2);
    assert_eq!(shown2.proof_scope, slv.proof_scope);
    assert!(shown2.summary.contains(&slv.summary));

    // Also verify `show` on a refuted verify handle preserves stored findings
    let v_ref = parse_env(&cli(&ws_show, &["verify", "--snapshot", "v0"]))?;
    assert_eq!(v_ref.verdict, Verdict::Refuted);
    let vh_ref = v_ref.handle.as_ref().ok_or("missing verify handle")?;
    let shown_ref = parse_env(&cli(&ws_show, &["show", vh_ref]))?;
    assert!(
        shown_ref
            .findings
            .iter()
            .any(|f| f.code == "invariant_violated"),
        "expected preserved violation finding in {:?}",
        shown_ref.findings
    );

    // `-H` renders violation rule/subject and candidate changes
    let v_human = cli(&ws_show, &["-H", "verify", "--snapshot", "v0"]);
    assert_eq!(v_human.exit_code, 1);
    assert!(v_human.stdout.contains("R.not_b"), "{}", v_human.stdout);
    assert!(v_human.stdout.contains("x=@v0/b1"), "{}", v_human.stdout);
    let s_human = cli(
        &ws_show,
        &["-H", "solve", "--change", "R.pick", "--snapshot", "v0"],
    );
    assert_eq!(s_human.exit_code, 0);
    assert!(
        s_human.stdout.contains("changes: b1.m="),
        "{}",
        s_human.stdout
    );

    // 6. DSL error location (`path`, 1-based `line`, 1-based `col`) across all 4 input file types
    let ws_err = TempWs::new("cli_6912_errloc")?;
    ws_err.setup_ws(BASE_SCHEMA, BASE_LAW, BASE_MAP)?;

    // 6a. `.atoms` type/syntax error
    ws_err.write(
        "schemas/s.atoms",
        "schema S version 1 {\n  entity Acct \"acct\" {\n    bal: UnknownTy \"bal\";\n  }\n}\n",
    )?;
    let e_atom = parse_env(&cli(&ws_err, &["verify"]))?;
    assert_eq!(e_atom.exit_code, 65);
    assert!(
        e_atom.issues[0]
            .path
            .as_deref()
            .is_some_and(|p| p.ends_with("s.atoms"))
    );
    assert_eq!(e_atom.issues[0].line, Some(3));
    assert!(e_atom.issues[0].col.is_some_and(|c| c >= 1));

    // 6b. `.law` type error (never mistake dotted identifier `Acct.bal` as path)
    ws_err.write("schemas/s.atoms", BASE_SCHEMA)?;
    ws_err.write(
        "laws/l.law",
        "law R using S {\n  invariant required b0(a: Acct) {\n    a.bal == true\n  }\n}\n",
    )?;
    let e_law = parse_env(&cli(&ws_err, &["verify"]))?;
    assert_eq!(e_law.exit_code, 65);
    assert!(
        e_law.issues[0]
            .path
            .as_deref()
            .is_some_and(|p| p.ends_with("l.law"))
    );
    assert_eq!(e_law.issues[0].line, Some(3));
    assert!(e_law.issues[0].col.is_some_and(|c| c >= 1));

    // 6c. `.archmap` type/syntax error
    ws_err.write("laws/l.law", BASE_LAW)?;
    ws_err.write(
        "maps/m.archmap",
        "archmap M using S {\n  origin o0 observed via static_analysis @ \"src/main.rs:1-1\";\n  snapshot v0 by o0 {\n    subject a1: Acct { bal = true; }\n  }\n}\n",
    )?;
    let e_map = parse_env(&cli(&ws_err, &["verify"]))?;
    assert_eq!(e_map.exit_code, 65);
    assert!(
        e_map.issues[0]
            .path
            .as_deref()
            .is_some_and(|p| p.ends_with("m.archmap"))
    );
    assert_eq!(e_map.issues[0].line, Some(4));
    assert!(e_map.issues[0].col.is_some_and(|c| c >= 1));

    // 6d. `archsig.workspace` error (both syntax/limit error and unknown default_snapshot)
    ws_err.write("maps/m.archmap", BASE_MAP)?;
    ws_err.write(
        "archsig.workspace",
        "workspace T {\n  root \".\";\n  schemas [\"schemas/s.atoms\"];\n  laws [\"laws/l.law\"];\n  maps [\"maps/m.archmap\"];\n  default_snapshot missing_snap;\n}\n",
    )?;
    let e_ws = parse_env(&cli(&ws_err, &["verify"]))?;
    assert_eq!(e_ws.exit_code, 65);
    assert!(
        e_ws.issues[0]
            .path
            .as_deref()
            .is_some_and(|p| p.ends_with("archsig.workspace")),
        "{:?}",
        e_ws.issues
    );
    assert_eq!(e_ws.issues[0].line, Some(6));
    assert!(e_ws.issues[0].col.is_some_and(|c| c >= 1));

    Ok(())
}
