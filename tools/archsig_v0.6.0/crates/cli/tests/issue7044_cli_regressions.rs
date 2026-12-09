//! Issue #7044 CLI 回帰テスト: `--out DIR`/確定済みハンドル保持、`--no-root`→`--root` キャッシュ非汚染、`record --batch` 検証、`--locked`/exit code 統一、`lock --rehash --anchor path:file`。

use crate::common;

use archsig_cli::run_cli_with_control;
use archsig_common::control::{Checkpoint, Control, Signal};
use archsig_ir::{EvidenceDoc, RESPONSE_FORMAT, RESPONSE_SEMANTICS, ResponseEnvelope, Verdict};
use common::{TRes, TempWs, cli, parse_env};
use std::fs;

const SCHEMA: &str = r#"schema S version 1 {
  entity E "e" { x: Z "x"; y: Z "y"; }
}"#;
const LAW: &str = r#"law L using S {
  invariant required ok(e: E) { e.x >= 0 }
  operation bump(e: E) when e.x < 10 { e.x' = e.x + 1; }
}"#;
const MAP_INLINE_FILE_ANCHOR: &str = r#"archmap M using S {
  origin o specification via human_adopted note "no-anchor";
  snapshot s0 by o {
    subject e1: E by o @ "src/main.rs" { x = -1; y = 2; }
  }
}"#;

fn cli_ctrl(ws: &TempWs, args: &[&str], control: Control) -> archsig_cli::CliOutput {
    let owned: Vec<String> = args.iter().map(|s| (*s).to_owned()).collect();
    run_cli_with_control(&owned, &ws.root, control)
}

#[test]
fn cli_interrupted_preserves_out_dir_and_confirmed_handle() -> TRes {
    let ws = TempWs::new("cli_7044_out_keep")?;
    ws.setup_ws(
        SCHEMA,
        LAW,
        r#"archmap M using S {
  origin o observed via static_analysis @ "src/main.rs:1-1";
  snapshot s0 by o { subject e1: E { x = 1; y = 2; } }
}"#,
    )?;
    assert_eq!(cli(&ws, &["lock"]).exit_code, 0);

    // 1. 正常完了し --out bundle と store/evidence を作成
    let out_dir = ws.root.join("out_bundle");
    let ok = cli(
        &ws,
        &[
            "verify",
            "--snapshot",
            "s0",
            "--out",
            out_dir.to_str().unwrap(),
            "--create-parents",
        ],
    );
    assert_eq!(ok.exit_code, 0, "stderr={}", ok.stderr);
    let ok_env = parse_env(&ok)?;
    let handle = ok_env.handle.unwrap();
    let store_p = ws
        .root
        .join(".archsig/store")
        .join(format!("{handle}.json"));
    let ev_p = ws
        .root
        .join(".archsig/evidence")
        .join(format!("{handle}.json"));
    let resp_bundle_p = out_dir.join("response.json");
    let before_store = fs::read_to_string(&store_p)?;
    let before_ev = fs::read_to_string(&ev_p)?;
    let before_bundle = fs::read_to_string(&resp_bundle_p)?;

    // 2. 同じコマンド・同じ --out --overwrite を --no-cache + 中断で実行 -> store / evidence / --out すべて保持される
    let ctrl = Control::new(|cp| (cp == Checkpoint::Work).then_some(Signal::Int));
    let int_out = cli_ctrl(
        &ws,
        &[
            "verify",
            "--snapshot",
            "s0",
            "--no-cache",
            "--out",
            out_dir.to_str().unwrap(),
            "--overwrite",
        ],
        ctrl,
    );
    assert_eq!(int_out.exit_code, 130);
    let int_env = parse_env(&int_out)?;
    assert_eq!(int_env.verdict, Verdict::Interrupted);
    assert_eq!(fs::read_to_string(&store_p)?, before_store);
    assert_eq!(fs::read_to_string(&ev_p)?, before_ev);
    assert_eq!(fs::read_to_string(&resp_bundle_p)?, before_bundle);

    // 3. TLA export 中断でも既存 store/evidence/--out を壊さない
    let tla_out = ws.root.join("tla_out");
    let tla_ok = cli(
        &ws,
        &[
            "tla",
            "export",
            "--law-module",
            "L",
            "--snapshot",
            "s0",
            "--bound",
            "x=0..2",
            "--bound",
            "y=0..2",
            "--out",
            tla_out.to_str().unwrap(),
            "--create-parents",
        ],
    );
    assert_eq!(tla_ok.exit_code, 0, "tla_ok={}", tla_ok.stdout);
    let tla_h = parse_env(&tla_ok)?.handle.unwrap();
    let tla_store = ws.root.join(".archsig/store").join(format!("{tla_h}.json"));
    let before_tla_store = fs::read_to_string(&tla_store)?;

    let tla_ctrl = Control::new(|cp| (cp == Checkpoint::Work).then_some(Signal::Timeout));
    let tla_int = cli_ctrl(
        &ws,
        &[
            "tla",
            "export",
            "--law-module",
            "L",
            "--snapshot",
            "s0",
            "--bound",
            "x=0..2",
            "--bound",
            "y=0..2",
            "--out",
            tla_out.to_str().unwrap(),
            "--overwrite",
        ],
        tla_ctrl,
    );
    assert_eq!(tla_int.exit_code, 124);
    assert_eq!(fs::read_to_string(&tla_store)?, before_tla_store);
    Ok(())
}

#[test]
fn cli_no_root_missing_root_does_not_poison_root_dot_locations_cache() -> TRes {
    let ws = TempWs::new("cli_7044_noroot_cache")?;
    ws.write(
        "archsig.workspace",
        "workspace W {\n  root \"missing_root\";\n  schemas [\"schemas/s.atoms\"];\n  laws [\"laws/l.law\"];\n  maps [\"maps/m.archmap\"];\n}\n",
    )?;
    ws.write("schemas/s.atoms", SCHEMA)?;
    ws.write("laws/l.law", LAW)?;
    ws.write("maps/m.archmap", MAP_INLINE_FILE_ANCHOR)?;
    ws.write("src/main.rs", "fn a() {}\nfn b() {}\nfn c() {}\n")?;

    // 1. `--no-root` (default root = missing_root のため src/main.rs 不在 -> locations: [])
    let r1 = cli(&ws, &["verify", "--snapshot", "s0", "--no-root"]);
    assert_eq!(r1.exit_code, 1);
    let e1 = parse_env(&r1)?;
    assert!(!e1.findings.is_empty());
    assert!(
        e1.findings.iter().all(|f| f.locations.is_empty()),
        "e1={e1:?}"
    );

    // 2. `--root .` で再実行 -> 同一キャッシュを誤再利用せず、解決済み locations を返す
    let r2 = cli(&ws, &["verify", "--snapshot", "s0", "--root", "."]);
    assert_eq!(r2.exit_code, 1);
    let e2 = parse_env(&r2)?;
    assert_ne!(e1.handle, e2.handle);
    let locs = &e2.findings[0].locations;
    assert_eq!(locs.len(), 1);
    assert_eq!(locs[0].path, "src/main.rs");
    assert_eq!(locs[0].line_start, 1);
    assert_eq!(locs[0].line_end, 3);
    Ok(())
}

#[test]
fn cli_record_batch_validation_rejects_unknown_keys_bad_alias_mixed_modes_and_bad_subject_type()
-> TRes {
    let ws = TempWs::new("cli_7044_batch_val")?;
    ws.setup_ws(
        SCHEMA,
        LAW,
        r#"archmap M using S {
  origin o0 observed via static_analysis @ "src/main.rs:1-1";
  snapshot s0 by o0 { subject e1: E { x = 1; y = 2; } }
}"#,
    )?;

    let cases = [
        (
            "unknown_item_key",
            r#"{"snapshot":"s1","extends":"s0","origin":"o0","sets":{"e1.x":"2"}}"#,
        ),
        (
            "unknown_wrapper_key",
            r#"{"items":[{"snapshot":"s1","origin":"o0"}],"extra":1}"#,
        ),
        (
            "alias_without_candidate",
            r#"{"snapshot":"s1","extends":"s0","origin":"o0","alias":"e1==e1"}"#,
        ),
        (
            "mixed_interp_and_snapshot",
            r#"{"interpretation":"i1","on":"s0","branch":"b1","snapshot":"s1","origin":"o0"}"#,
        ),
        (
            "candidate_bad_subject_type",
            r#"{"snapshot":"s1","extends":"s0","origin":"o0","candidate":true,"subject":"e1:Missing<Type","set":{"x":"2"}}"#,
        ),
        (
            "unknown_set_nested_key",
            r#"{"snapshot":"s1","extends":"s0","origin":"o0","set":{"e1.x":{"value":"2","unknown_k":"v"}}}"#,
        ),
    ];

    for (label, json) in cases {
        let p = ws.write(&format!("batch_{label}.json"), json)?;
        let out = cli(&ws, &["record", "--batch", p.to_str().unwrap()]);
        assert_ne!(
            out.exit_code, 0,
            "expected failure for {label}: stdout={}",
            out.stdout
        );
        let env = ResponseEnvelope::from_json_bytes(out.stdout.trim_end_matches('\n').as_bytes())?;
        assert_eq!(env.format, RESPONSE_FORMAT);
        assert_eq!(env.semantics, RESPONSE_SEMANTICS);
    }
    Ok(())
}

#[test]
fn cli_locked_consistency_out_of_range_0_cand_and_rehash_file_filter() -> TRes {
    let ws = TempWs::new("cli_7044_locked_exit")?;
    ws.setup_ws(
        SCHEMA,
        LAW,
        r#"archmap M using S {
  origin o_file observed via static_analysis @ "src/main.rs";
  snapshot s0 by o_file { subject e1: E { x = -1; y = 2; } }
}"#,
    )?;
    assert_eq!(cli(&ws, &["fmt"]).exit_code, 0);
    assert_eq!(cli(&ws, &["lock"]).exit_code, 0);

    // 1. fmt --locked (非 --check) -> exit 65、fmt --check --locked -> exit 0
    let fmt_locked = cli(&ws, &["fmt", "--locked"]);
    assert_eq!(fmt_locked.exit_code, 65, "stdout={}", fmt_locked.stdout);
    assert_eq!(parse_env(&fmt_locked)?.issues[0].code, "lock_stale");
    assert_eq!(cli(&ws, &["fmt", "--check", "--locked"]).exit_code, 0);

    // 2. tla ingest --locked -> exit 65
    let tla_locked = cli(
        &ws,
        &[
            "tla",
            "ingest",
            "--locked",
            "--mapping",
            "m.json",
            "--tlc-log",
            "t.log",
        ],
    );
    assert_eq!(tla_locked.exit_code, 65, "stdout={}", tla_locked.stdout);
    assert_eq!(parse_env(&tla_locked)?.issues[0].code, "lock_stale");

    // 3. 0 候補ハンドルへの --on <h> (末尾 #0 省略) が #0 指定時と同じく exit 65
    let v_out = cli(&ws, &["verify", "--snapshot", "s0"]);
    assert_eq!(v_out.exit_code, 1);
    let zero_cand_h = parse_env(&v_out)?.handle.unwrap();
    let ev_path = ws
        .root
        .join(".archsig/evidence")
        .join(format!("{zero_cand_h}.json"));
    let _ev = EvidenceDoc::from_json_bytes(&fs::read(ev_path)?)?;
    let on_bare = cli(&ws, &["diff", "s0", "--on", &zero_cand_h]);
    let on_idx0 = cli(&ws, &["diff", "s0", "--on", &format!("{zero_cand_h}#0")]);
    assert_eq!(on_bare.exit_code, 65, "on_bare={}", on_bare.stdout);
    assert_eq!(on_idx0.exit_code, 65, "on_idx0={}", on_idx0.stdout);

    // 4. `archsig lock --rehash --anchor src/main.rs:file` の CLI エンドツーエンド
    ws.write("src/main.rs", "fn updated_whole_file() {}\n")?;
    let rehash = cli(&ws, &["lock", "--rehash", "--anchor", "src/main.rs:file"]);
    assert_eq!(rehash.exit_code, 0, "rehash={}", rehash.stdout);
    assert_eq!(cli(&ws, &["lock", "--check"]).exit_code, 0);
    Ok(())
}

#[test]
fn cli_tla_ingest_no_root_enforces_max_file_bytes_on_workspace_and_sibling_files() -> TRes {
    let ws = TempWs::new("cli_7044_tla_limit")?;
    ws.setup_ws(
        SCHEMA,
        LAW,
        r#"archmap M using S {
  origin o specification via human_adopted note "s";
  snapshot s0 by o { subject e1: E { x = 1; y = 2; } }
}"#,
    )?;
    let tla_out = ws.root.join("tla_exp");
    let exp = cli(
        &ws,
        &[
            "tla",
            "export",
            "--law-module",
            "L",
            "--snapshot",
            "s0",
            "--bound",
            "x=0..2",
            "--bound",
            "y=0..2",
            "--out",
            tla_out.to_str().unwrap(),
            "--create-parents",
        ],
    );
    assert_eq!(exp.exit_code, 0, "exp={}", exp.stdout);

    let log_path = ws.write(
        "tlc.log",
        concat!(
            "TLC2 Version 2.18 of Day Month 20?? (rev: abcdef0)\n",
            "Parsing file L_s0.tla\n",
            "Model checking completed. No error has been found.\n",
            "10 states generated, 5 distinct states found, 0 states left on queue.\n",
            "The depth of the complete state graph search is 1.\n",
            "Finished in 00s at (2026-12-07 00:00:00)\n",
        ),
    )?;
    let mapping_len = fs::metadata(tla_out.join("tla-mapping.json"))?.len();
    let log_len = fs::metadata(&log_path)?.len();
    let map_len = fs::metadata(ws.root.join("maps/m.archmap"))?.len();
    let limit = mapping_len.max(log_len).max(map_len) + 64;

    // ワークスペース内の schemas/s.atoms のみ limit 超過に肥大化させ、`--no-root --max-file-bytes` で拒否させる
    let padded_schema = format!("{SCHEMA}\n// {}\n", "p".repeat(limit as usize + 200));
    ws.write("schemas/s.atoms", &padded_schema)?;

    let lim_s = limit.to_string();
    let map_p = tla_out.join("tla-mapping.json");
    let ingest = cli(
        &ws,
        &[
            "tla",
            "ingest",
            "--no-root",
            "--max-file-bytes",
            &lim_s,
            "--mapping",
            map_p.to_str().unwrap(),
            "--tlc-log",
            log_path.to_str().unwrap(),
            "--map",
            "maps/m.archmap",
        ],
    );
    assert_eq!(ingest.exit_code, 65, "ingest={}", ingest.stdout);
    assert_eq!(parse_env(&ingest)?.issues[0].code, "input_too_large");
    Ok(())
}
