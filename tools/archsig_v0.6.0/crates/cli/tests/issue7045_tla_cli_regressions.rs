//! Issue #7045 CLI 回帰テスト: 分離ワークスペース `--workspace` + 相対 `--map` / 単一 map 省略、`tla ingest` ハンドルの `show`/`explain` 整合、`tla export` オフライン・変更後 `explain` での `observed_facts` 保持、`--max-file-bytes` 拒否。

use crate::common;

use archsig_cli::{CliOutput, run_cli};
use archsig_common::test_support::TempDir;
use archsig_ir::{Verdict, WireJson};
use common::{TRes, TempWs, cli, parse_env};
use std::fs;
use std::path::Path;

const SCHEMA: &str = r#"
schema ClaimSchema version 1 {
  entity Acct "bounded account" {
    bal: Z "current balance";
    open: Bool "open flag";
  }
}
"#;

const LAW: &str = r#"
law SafeRules using ClaimSchema {
  invariant required safe_cap(a: Acct) { a.bal <= 10 }
  operation inc(a: Acct, d: Z) when a.open and d >= 1 {
    a.bal' = a.bal + d;
  }
}
"#;

const MAP_CLAIM: &str = r#"
archmap ClaimMap using ClaimSchema {
  origin o0 observed via static_analysis @ "src/acct.rs:1";
  snapshot v0 by o0 {
    subject s_a: Acct { bal = 5; open = true; }
  }
}
"#;

fn run_in(cwd: &Path, args: &[&str]) -> CliOutput {
    let owned: Vec<String> = args.iter().map(|s| (*s).to_owned()).collect();
    run_cli(&owned, cwd)
}

#[test]
fn cli_separated_workspace_tla_roundtrip_show_explain_and_limits() -> TRes {
    let work = TempDir::try_new("cli_7045_sep")?;
    work.try_write("repo/src/acct.rs", "fn acct() {}\n")?;
    work.try_write(
        "ws/archsig.workspace",
        "workspace ClaimWs {\n  root \"../repo\";\n  schemas [\"schemas/s.atoms\"];\n  laws [\"laws/l.law\"];\n  maps [\"maps/claim.archmap\"];\n}\n",
    )?;
    work.try_write("ws/schemas/s.atoms", SCHEMA)?;
    work.try_write("ws/laws/l.law", LAW)?;
    work.try_write("ws/maps/claim.archmap", MAP_CLAIM)?;

    let repo_dir = work.path.join("repo");
    let ws_file = work.path.join("ws/archsig.workspace");
    let ws_str = ws_file.to_str().ok_or("utf8 ws path")?;
    let tla_out = work.path.join("ws/.archsig/tla/run1");
    let tla_out_str = tla_out.to_str().ok_or("utf8 out path")?;

    // 1. 分離ワークスペース構成（cwd = repo）で `tla export`
    let exp = run_in(
        &repo_dir,
        &[
            "tla",
            "export",
            "--workspace",
            ws_str,
            "--law-module",
            "SafeRules",
            "--snapshot",
            "v0",
            "--bound",
            "bal=0..12",
            "--param",
            "inc.d=1..4",
            "--out",
            tla_out_str,
            "--create-parents",
            "--overwrite",
        ],
    );
    assert_eq!(
        exp.exit_code, 0,
        "stderr={} stdout={}",
        exp.stderr, exp.stdout
    );
    let exp_env = parse_env(&exp)?;
    let exp_handle = exp_env.handle.clone().ok_or("missing export handle")?;

    // `--max-file-bytes` 小値指定時は export が超過入力を拒否すること
    let tiny_exp = run_in(
        &repo_dir,
        &[
            "--max-file-bytes",
            "16",
            "tla",
            "export",
            "--workspace",
            ws_str,
            "--law-module",
            "SafeRules",
            "--snapshot",
            "v0",
            "--bound",
            "bal=0..12",
            "--param",
            "inc.d=1..4",
            "--out",
            work.path
                .join("ws/.archsig/tla/tiny")
                .to_str()
                .unwrap_or(""),
            "--create-parents",
        ],
    );
    assert_eq!(tiny_exp.exit_code, 65, "stdout={}", tiny_exp.stdout);

    // 2. 分離ワークスペース + 相対 `--map maps/claim.archmap` で `tla ingest`
    let mapping_p = tla_out.join("tla-mapping.json");
    let log_p = tla_out.join("tlc.log");
    let ce_log = "\
TLC2 Version 2.18
Parsing file /tmp/SafeRules_v0.tla
Error: Invariant Inv_safe_cap is violated.
Error: The behavior up to this point is:
State 1: <Initial predicate>
/\\ bal = 5
/\\ open = TRUE

State 2: <Action_inc>
/\\ bal =
   11
/\\ open = TRUE

12 states generated, 7 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 2.
";
    fs::write(&log_p, ce_log)?;

    // `--max-file-bytes` 小値指定時は ingest も超過入力を拒否すること
    let tiny_ing = run_in(
        &repo_dir,
        &[
            "--max-file-bytes",
            "16",
            "tla",
            "ingest",
            "--workspace",
            ws_str,
            "--mapping",
            mapping_p.to_str().unwrap_or(""),
            "--tlc-log",
            log_p.to_str().unwrap_or(""),
            "--map",
            "maps/claim.archmap",
            "--snapshot",
            "tla_tiny",
        ],
    );
    assert_eq!(tiny_ing.exit_code, 65, "stdout={}", tiny_ing.stdout);

    let ing = run_in(
        &repo_dir,
        &[
            "tla",
            "ingest",
            "--workspace",
            ws_str,
            "--mapping",
            mapping_p.to_str().unwrap_or(""),
            "--tlc-log",
            log_p.to_str().unwrap_or(""),
            "--map",
            "maps/claim.archmap",
            "--snapshot",
            "tla_run1",
        ],
    );
    assert_eq!(
        ing.exit_code, 1,
        "stderr={} stdout={}",
        ing.stderr, ing.stdout
    );
    let ing_env = parse_env(&ing)?;
    assert_eq!(ing_env.verdict, Verdict::Refuted);
    let ing_handle = ing_env.handle.clone().ok_or("missing ingest handle")?;

    // 3. `tla ingest` 生成ハンドルに対して `show` と `explain`（`ir_sync == "matched"`, `observed_facts` 非空）が成功すること
    let show_out = run_in(&repo_dir, &["show", "--workspace", ws_str, &ing_handle]);
    assert_eq!(show_out.exit_code, 0, "stderr={}", show_out.stderr);
    let show_env = parse_env(&show_out)?;
    assert_eq!(show_env.verdict, Verdict::Established);

    let explain_ing = run_in(&repo_dir, &["explain", "--workspace", ws_str, &ing_handle]);
    assert_eq!(explain_ing.exit_code, 0, "stderr={}", explain_ing.stderr);
    let explain_ing_env = parse_env(&explain_ing)?;
    let obs_finding = explain_ing_env
        .findings
        .iter()
        .find(|f| f.code == "explain_observed_facts")
        .ok_or("missing explain_observed_facts")?;
    let WireJson::Obj(obs_detail) = &obs_finding.detail else {
        return Err("expected object detail".into());
    };
    assert_eq!(
        obs_detail.get("ir_sync"),
        Some(&WireJson::Str("matched".to_owned()))
    );
    let WireJson::Arr(ing_facts) = obs_detail
        .get("facts")
        .ok_or("missing facts in explain_observed_facts")?
    else {
        return Err("expected facts array".into());
    };
    assert!(
        !ing_facts.is_empty(),
        "explain facts for ingest handle must be non-empty"
    );

    // 4. 単一 map 構成で `--map` を省略した `tla ingest` が自動選択で成功すること
    let omit_map_ing = run_in(
        &repo_dir,
        &[
            "tla",
            "ingest",
            "--workspace",
            ws_str,
            "--mapping",
            mapping_p.to_str().unwrap_or(""),
            "--tlc-log",
            log_p.to_str().unwrap_or(""),
            "--snapshot",
            "tla_omit",
        ],
    );
    assert_eq!(omit_map_ing.exit_code, 1, "stdout={}", omit_map_ing.stdout);

    // 5. `tla export` 生成ハンドルに対してワークスペース変更後（drifted）およびオフライン相当で `explain` が `observed_facts` を保持すること
    // (`claim.archmap` は上記 ingest で既に変更済みなので `exp_handle` とは ir_sync == "drifted" になっている)
    let explain_exp_drifted = run_in(&repo_dir, &["explain", "--workspace", ws_str, &exp_handle]);
    assert_eq!(
        explain_exp_drifted.exit_code, 0,
        "stderr={}",
        explain_exp_drifted.stderr
    );
    let exp_drift_env = parse_env(&explain_exp_drifted)?;
    let exp_obs = exp_drift_env
        .findings
        .iter()
        .find(|f| f.code == "explain_observed_facts")
        .ok_or("missing export explain_observed_facts")?;
    let WireJson::Obj(exp_detail) = &exp_obs.detail else {
        return Err("expected export detail object".into());
    };
    assert_eq!(
        exp_detail.get("ir_sync"),
        Some(&WireJson::Str("drifted".to_owned()))
    );
    let WireJson::Arr(exp_facts) = exp_detail.get("facts").ok_or("missing export facts")? else {
        return Err("expected export facts array".into());
    };
    assert!(
        !exp_facts.is_empty(),
        "export handle explain must keep observed_facts after workspace mutation"
    );

    // ws ディレクトリ自体を cwd とし `--workspace` なし・一時的に `archsig.workspace` を別名退避して完全オフライン `explain <export_handle>` も確認
    let ws_dir = work.path.join("ws");
    let ws_bak = work.path.join("ws/archsig.workspace.bak");
    fs::rename(&ws_file, &ws_bak)?;
    let explain_exp_offline = run_in(&ws_dir, &["explain", &exp_handle]);
    fs::rename(&ws_bak, &ws_file)?;
    assert_eq!(
        explain_exp_offline.exit_code, 0,
        "stderr={}",
        explain_exp_offline.stderr
    );
    let off_env = parse_env(&explain_exp_offline)?;
    let off_obs = off_env
        .findings
        .iter()
        .find(|f| f.code == "explain_observed_facts")
        .ok_or("missing offline explain_observed_facts")?;
    let WireJson::Obj(off_detail) = &off_obs.detail else {
        return Err("expected offline detail object".into());
    };
    assert_eq!(
        off_detail.get("ir_sync"),
        Some(&WireJson::Str("offline".to_owned()))
    );
    let WireJson::Arr(off_facts) = off_detail.get("facts").ok_or("missing offline facts")? else {
        return Err("expected offline facts array".into());
    };
    assert!(
        !off_facts.is_empty(),
        "offline explain must keep observed_facts for export handle"
    );

    // 6. 複数 map 構成で `--map` を省略すると exit 64 (`ambiguous_map`) になること
    work.try_write(
        "ws/maps/extra.archmap",
        "archmap ExtraMap using ClaimSchema {\n  origin o_ext specification via human_adopted note \"extra\";\n  snapshot v_ext by o_ext { subject s_ext: Acct { bal = 1; open = true; } }\n}\n",
    )?;
    work.try_write(
        "ws/archsig.workspace",
        "workspace ClaimWs {\n  root \"../repo\";\n  schemas [\"schemas/s.atoms\"];\n  laws [\"laws/l.law\"];\n  maps [\"maps/claim.archmap\", \"maps/extra.archmap\"];\n}\n",
    )?;
    let amb_ing = run_in(
        &repo_dir,
        &[
            "tla",
            "ingest",
            "--workspace",
            ws_str,
            "--mapping",
            mapping_p.to_str().unwrap_or(""),
            "--tlc-log",
            log_p.to_str().unwrap_or(""),
            "--snapshot",
            "tla_amb",
        ],
    );
    assert_eq!(amb_ing.exit_code, 64, "stdout={}", amb_ing.stdout);
    let amb_env = parse_env(&amb_ing)?;
    assert_eq!(amb_env.issues[0].code, "ambiguous_map");
    Ok(())
}

#[test]
fn cli_omits_single_map_and_handles_standard_ws_ingest() -> TRes {
    let ws = TempWs::new("7045_std_ws")?;
    ws.write("src/acct.rs", "fn acct() {}\n")?;
    ws.setup_ws(SCHEMA, LAW, MAP_CLAIM)?;
    let tla_out = ws.root.join(".archsig/tla/std");
    let exp = cli(
        &ws,
        &[
            "tla",
            "export",
            "--law-module",
            "SafeRules",
            "--snapshot",
            "v0",
            "--bound",
            "bal=0..12",
            "--param",
            "inc.d=1..4",
            "--out",
            tla_out.to_str().unwrap_or(""),
            "--create-parents",
        ],
    );
    assert_eq!(exp.exit_code, 0, "stdout={}", exp.stdout);
    let mapping_p = tla_out.join("tla-mapping.json");
    let log_p = tla_out.join("tlc.log");
    fs::write(
        &log_p,
        "TLC2 Version 2.18\nParsing file /tmp/SafeRules_v0.tla\nModel checking completed. No error has been found.\n6 states generated, 3 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 1.\n",
    )?;
    let ing = cli(
        &ws,
        &[
            "tla",
            "ingest",
            "--mapping",
            mapping_p.to_str().unwrap_or(""),
            "--tlc-log",
            log_p.to_str().unwrap_or(""),
            "--snapshot",
            "tla_std",
        ],
    );
    assert_eq!(
        ing.exit_code, 0,
        "stderr={} stdout={}",
        ing.stderr, ing.stdout
    );
    let ing_env = parse_env(&ing)?;
    assert_eq!(ing_env.verdict, Verdict::Established);
    let h = ing_env.handle.ok_or("missing handle")?;
    let show = cli(&ws, &["show", &h]);
    assert_eq!(show.exit_code, 0, "stdout={}", show.stdout);
    Ok(())
}

#[test]
fn cli_limit_and_no_root_propagate_to_tla_ingest_handle_and_lock_skip() -> TRes {
    // 1. `--limit KEY=N` 付き `tla ingest` と同一 `--limit` 付き `explain` が `ir_sync == "matched"` になること
    let ws = TempWs::new("7045_limit_sync")?;
    ws.write("src/acct.rs", "fn acct() {}\n")?;
    ws.setup_ws(SCHEMA, LAW, MAP_CLAIM)?;
    let tla_out = ws.root.join(".archsig/tla/lim");
    let exp = cli(
        &ws,
        &[
            "tla",
            "export",
            "--law-module",
            "SafeRules",
            "--snapshot",
            "v0",
            "--bound",
            "bal=0..12",
            "--param",
            "inc.d=1..4",
            "--out",
            tla_out.to_str().unwrap_or(""),
            "--create-parents",
        ],
    );
    assert_eq!(exp.exit_code, 0, "stdout={}", exp.stdout);
    let mapping_p = tla_out.join("tla-mapping.json");
    let log_p = tla_out.join("tlc.log");
    fs::write(
        &log_p,
        "TLC2 Version 2.18\nParsing file /tmp/SafeRules_v0.tla\nModel checking completed. No error has been found.\n6 states generated, 3 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 1.\n",
    )?;
    let ing_lim = cli(
        &ws,
        &[
            "--limit",
            "max_buchberger_pairs=8192",
            "tla",
            "ingest",
            "--mapping",
            mapping_p.to_str().unwrap_or(""),
            "--tlc-log",
            log_p.to_str().unwrap_or(""),
            "--snapshot",
            "tla_lim",
        ],
    );
    assert_eq!(
        ing_lim.exit_code, 0,
        "stderr={} stdout={}",
        ing_lim.stderr, ing_lim.stdout
    );
    let h_lim = parse_env(&ing_lim)?.handle.ok_or("missing limit handle")?;
    let exp_lim = cli(
        &ws,
        &["--limit", "max_buchberger_pairs=8192", "explain", &h_lim],
    );
    assert_eq!(exp_lim.exit_code, 0, "stdout={}", exp_lim.stdout);
    let exp_lim_env = parse_env(&exp_lim)?;
    let lim_obs = exp_lim_env
        .findings
        .iter()
        .find(|f| f.code == "explain_observed_facts")
        .ok_or("missing explain_observed_facts")?;
    let WireJson::Obj(lim_detail) = &lim_obs.detail else {
        return Err("expected object detail".into());
    };
    assert_eq!(
        lim_detail.get("ir_sync"),
        Some(&WireJson::Str("matched".to_owned()))
    );

    // 2. `root "missing_root"` + `--no-root` で `tla ingest` が archsig.lock を作成せず成功し、`explain --no-root` で `ir_sync == "matched"`
    let nr = TempDir::try_new("cli_7045_noroot")?;
    nr.try_write(
        "archsig.workspace",
        "workspace NoRootWs {\n  root \"missing_root\";\n  schemas [\"schemas/s.atoms\"];\n  laws [\"laws/l.law\"];\n  maps [\"maps/claim.archmap\"];\n}\n",
    )?;
    nr.try_write("schemas/s.atoms", SCHEMA)?;
    nr.try_write("laws/l.law", LAW)?;
    nr.try_write("maps/claim.archmap", MAP_CLAIM)?;

    let nr_out = nr.path.join(".archsig/tla/nr");
    let nr_exp = run_in(
        &nr.path,
        &[
            "--no-root",
            "tla",
            "export",
            "--law-module",
            "SafeRules",
            "--snapshot",
            "v0",
            "--bound",
            "bal=0..12",
            "--param",
            "inc.d=1..4",
            "--out",
            nr_out.to_str().unwrap_or(""),
            "--create-parents",
        ],
    );
    assert_eq!(nr_exp.exit_code, 0, "stdout={}", nr_exp.stdout);
    let nr_map = nr_out.join("tla-mapping.json");
    let nr_log = nr_out.join("tlc.log");
    fs::write(
        &nr_log,
        "TLC2 Version 2.18\nParsing file /tmp/SafeRules_v0.tla\nModel checking completed. No error has been found.\n4 states generated, 2 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 1.\n",
    )?;
    let nr_ing = run_in(
        &nr.path,
        &[
            "--no-root",
            "tla",
            "ingest",
            "--mapping",
            nr_map.to_str().unwrap_or(""),
            "--tlc-log",
            nr_log.to_str().unwrap_or(""),
            "--snapshot",
            "tla_nr",
        ],
    );
    assert_eq!(
        nr_ing.exit_code, 0,
        "stderr={} stdout={}",
        nr_ing.stderr, nr_ing.stdout
    );
    assert!(
        !nr.path.join("archsig.lock").exists(),
        "--no-root must not create archsig.lock"
    );
    let h_nr = parse_env(&nr_ing)?.handle.ok_or("missing no-root handle")?;
    let nr_explain = run_in(&nr.path, &["--no-root", "explain", &h_nr]);
    assert_eq!(nr_explain.exit_code, 0, "stdout={}", nr_explain.stdout);
    let nr_exp_env = parse_env(&nr_explain)?;
    let nr_obs = nr_exp_env
        .findings
        .iter()
        .find(|f| f.code == "explain_observed_facts")
        .ok_or("missing explain_observed_facts")?;
    let WireJson::Obj(nr_detail) = &nr_obs.detail else {
        return Err("expected object detail".into());
    };
    assert_eq!(
        nr_detail.get("ir_sync"),
        Some(&WireJson::Str("matched".to_owned()))
    );
    Ok(())
}

#[cfg(unix)]
#[test]
fn cli_rejects_cwd_parent_symlink_dir_on_tla_ingest_map() -> TRes {
    let work = TempDir::try_new("cli_7045_sym_map")?;
    work.try_write("repo/src/acct.rs", "fn acct() {}\n")?;
    work.try_write(
        "ws/archsig.workspace",
        "workspace ClaimWs {\n  root \"../repo\";\n  schemas [\"schemas/s.atoms\"];\n  laws [\"laws/l.law\"];\n  maps [\"maps/claim.archmap\"];\n}\n",
    )?;
    work.try_write("ws/schemas/s.atoms", SCHEMA)?;
    work.try_write("ws/laws/l.law", LAW)?;
    work.try_write("ws/maps/claim.archmap", MAP_CLAIM)?;

    let repo_dir = work.path.join("repo");
    let ws_file = work.path.join("ws/archsig.workspace");
    let ws_str = ws_file.to_str().ok_or("utf8 ws path")?;
    let tla_out = work.path.join("ws/.archsig/tla/sym");
    let exp = run_in(
        &repo_dir,
        &[
            "tla",
            "export",
            "--workspace",
            ws_str,
            "--law-module",
            "SafeRules",
            "--snapshot",
            "v0",
            "--bound",
            "bal=0..12",
            "--param",
            "inc.d=1..4",
            "--out",
            tla_out.to_str().unwrap_or(""),
            "--create-parents",
        ],
    );
    assert_eq!(exp.exit_code, 0, "stdout={}", exp.stdout);

    let mapping_p = tla_out.join("tla-mapping.json");
    let log_p = tla_out.join("tlc.log");
    fs::write(
        &log_p,
        "TLC2 Version 2.18\nParsing file /tmp/SafeRules_v0.tla\nModel checking completed. No error has been found.\n4 states generated, 2 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 1.\n",
    )?;
    std::os::unix::fs::symlink(work.path.join("ws/maps"), repo_dir.join("evil_link"))?;

    let sym_ing = run_in(
        &repo_dir,
        &[
            "tla",
            "ingest",
            "--workspace",
            ws_str,
            "--mapping",
            mapping_p.to_str().unwrap_or(""),
            "--tlc-log",
            log_p.to_str().unwrap_or(""),
            "--map",
            "evil_link/claim.archmap",
            "--snapshot",
            "tla_sym",
        ],
    );
    assert_eq!(sym_ing.exit_code, 65, "stdout={}", sym_ing.stdout);
    let sym_env = parse_env(&sym_ing)?;
    assert_eq!(sym_env.issues[0].code, "symlink_rejected");

    // スタンドアロン (`ws_info == None`) 経路でも `cwd` 側親ディレクトリ symlink を拒否すること
    let sa = TempDir::try_new("cli_7045_sym_sa")?;
    sa.try_write("real_maps/m.archmap", MAP_CLAIM)?;
    std::os::unix::fs::symlink(sa.path.join("real_maps"), sa.path.join("sa_link"))?;
    let sa_sym = run_in(
        &sa.path,
        &[
            "tla",
            "ingest",
            "--mapping",
            mapping_p.to_str().unwrap_or(""),
            "--tlc-log",
            log_p.to_str().unwrap_or(""),
            "--map",
            "sa_link/m.archmap",
            "--snapshot",
            "tla_sym_sa",
        ],
    );
    assert_eq!(sa_sym.exit_code, 65, "stdout={}", sa_sym.stdout);
    let sa_sym_env = parse_env(&sa_sym)?;
    assert_eq!(sa_sym_env.issues[0].code, "symlink_rejected");
    Ok(())
}
