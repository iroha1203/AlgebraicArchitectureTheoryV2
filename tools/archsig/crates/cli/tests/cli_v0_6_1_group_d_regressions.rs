//! ArchSig v0.6.1 Group D（AC9・AC10）CLI 統合・回帰テスト。
//!
//! - AC9(1): Ariadne 不能証明書（定理 4.7）からの全 64 通り許可範囲再判定（論文 7.2 節相当）＋部分 `change` 照会
//! - AC9(2): 可動方向の像（命題 4.9）からの `--req-dir` 再判定（論文 7.3 節相当）＋部分スコープ組合せ
//! - AC9(3): 適用前提不一致（スナップショット名/値・Law 構造・非線形・係数域・非部分集合・不正ハンドル・フラグ競合）での非暗黙流用（明示フォールバック / fail-closed）
//! - AC10(1): 局所消去高速化・木キャッシュ・局所/全体自動切替の 2 / 8 / 64 パッチ `--no-cache` バイト完全一致および再評価一致

use crate::common::{TempWs, cli, parse_env};
use archsig_compiler::{EliminationStrategy, select_elimination_strategy};
use archsig_ir::{EvidenceDoc, IrResult, Verdict, WireJson, WireJsonExt};
use std::fmt::Write as _;

fn load_evidence(ws: &TempWs, handle: &str) -> IrResult<EvidenceDoc> {
    archsig_ir::store::load_evidence(&ws.root.join(".archsig"), handle)
}

fn build_sec72_workspace(c0: i64, g0: i64, v0: i64) -> (String, String, String) {
    // 論文 7.2 節（2 経路出金: G 経路 x = 7 + g * 42, x + c * 42 == 49; V 経路 y = 7 + v * 42, y + c * 42 == 49）
    // 2 パッチ（Gen / Val）に内部変数 x, y（cost 0）と 3 候補辺 c, g, v（cost 1）を配置する。
    let x0 = 7 + g0 * 42;
    let y0 = 7 + v0 * 42;
    let schema = r#"
schema Sec72 version 1 {
  entity Switches "sites" {
    c: Q "shared";
    g: Q "gen";
    v: Q "val";
  }
  entity GenPath "generation" {
    entry: Q "entry";
  }
  entity ValPath "validation" {
    entry: Q "entry";
  }
}
"#
    .to_owned();
    let law = r#"
law W72 using Sec72 {
  expose exp_gen(p: GenPath) { reads p.entry; }
  expose exp_val(p: ValPath) { reads p.entry; }

  invariant required gen_bal(s: Switches, p: GenPath) {
    p.entry == 7 + s.g * 42 and p.entry + s.c * 42 == 49
  }
  invariant required val_bal(s: Switches, p: ValPath) {
    p.entry == 7 + s.v * 42 and p.entry + s.c * 42 == 49
  }

  change place_all(s: Switches, gp: GenPath, vp: ValPath, vc: Q, vg: Q, vv: Q, vx: Q, vy: Q) {
    allow gp.entry = vx cost 0;
    allow vp.entry = vy cost 0;
    allow s.c = vc cost 1;
    allow s.g = vg cost 1;
    allow s.v = vv cost 1;
  }

  change place_gv_only(s: Switches, gp: GenPath, vp: ValPath, vg: Q, vv: Q, vx: Q, vy: Q) {
    allow gp.entry = vx cost 0;
    allow vp.entry = vy cost 0;
    allow s.g = vg cost 1;
    allow s.v = vv cost 1;
  }

  change place_c_only(s: Switches, gp: GenPath, vp: ValPath, vc: Q, vx: Q, vy: Q) {
    allow gp.entry = vx cost 0;
    allow vp.entry = vy cost 0;
    allow s.c = vc cost 1;
  }

  change place_none(gp: GenPath, vp: ValPath, vx: Q, vy: Q) {
    allow gp.entry = vx cost 0;
    allow vp.entry = vy cost 0;
  }
}
"#
    .to_owned();
    let map = format!(
        r#"
archmap M72 using Sec72 {{
  origin src observed via static_analysis @ "src/w.rs:1-1";
  snapshot v1 by src {{
    subject sw: Switches {{ c = {c0}/1; g = {g0}/1; v = {v0}/1; }}
    subject gp: GenPath {{ entry = {x0}/1; }}
    subject vp: ValPath {{ entry = {y0}/1; }}
  }}
}}
"#
    );
    (schema, law, map)
}

#[test]
fn ac9_1_ariadne_certificate_reuse_all_64_paper_sec_7_2_cases()
-> Result<(), Box<dyn std::error::Error>> {
    // 論文 7.2 節の 8 初期配置 × 8 許可範囲 = 全 64 通りを、8 回の初回 solve + 64 回の `--from` 再利用で検証
    let configs: [(&str, i64, i64, i64); 8] = [
        ("none", 0, 0, 0),
        ("c", 1, 0, 0),
        ("g", 0, 1, 0),
        ("v", 0, 0, 1),
        ("cg", 1, 1, 0),
        ("cv", 1, 0, 1),
        ("gv", 0, 1, 1),
        ("cgv", 1, 1, 1),
    ];
    let scopes: [(&str, bool, bool, bool); 8] = [
        ("none", false, false, false),
        ("sw.c", true, false, false),
        ("sw.g", false, true, false),
        ("sw.v", false, false, true),
        ("sw.c,sw.g", true, true, false),
        ("sw.c,sw.v", true, false, true),
        ("sw.g,sw.v", false, true, true),
        ("sw.c,sw.g,sw.v", true, true, true),
    ];

    let mut total_feasible = 0usize;
    let mut total_infeasible = 0usize;

    for (cfg_name, c0, g0, v0) in configs {
        let ws = TempWs::new(&format!("ac9_sec72_{cfg_name}"))?;
        ws.write("src/w.rs", "pub struct W;\n")?;
        let (sc, lw, mp) = build_sec72_workspace(c0, g0, v0);
        ws.setup_ws(&sc, &lw, &mp)?;

        // 初期配置ごとに 1 回だけ `solve --optimize scope` を実行
        let base_out = cli(
            &ws,
            &[
                "solve",
                "--change",
                "W72.place_all",
                "--snapshot",
                "v1",
                "--optimize",
                "scope",
            ],
        );
        assert_eq!(
            base_out.exit_code, 0,
            "base solve failed for {cfg_name}: {}",
            base_out.stdout
        );
        let base_env = parse_env(&base_out)?;
        let base_handle = base_env.handle.as_deref().expect("base handle");

        let base_ev = load_evidence(&ws, base_handle)?;
        assert!(
            base_ev.certificates["ariadne"]
                .as_obj("ariadne")?
                .contains_key("reusable_scope_structure"),
            "missing reusable_scope_structure for {cfg_name}"
        );

        // 全 8 許可範囲を `--from <handle> --allow-scope ...` で再判定
        for (scope_arg, allow_c, allow_g, allow_v) in scopes {
            // 数学的厳密オラクル: c + g = 1, c + v = 1 を禁止辺固定のもとで満たす有理点があるか
            // 各禁止辺は c を固定する: c 禁止 => c = c0, g 禁止 => c = 1 - g0, v 禁止 => c = 1 - v0
            let mut pins = std::collections::BTreeSet::new();
            if !allow_c {
                pins.insert(c0);
            }
            if !allow_g {
                pins.insert(1 - g0);
            }
            if !allow_v {
                pins.insert(1 - v0);
            }
            let expected_feasible = pins.len() <= 1;

            let reuse_out = cli(
                &ws,
                &[
                    "solve",
                    "--from",
                    base_handle,
                    "--allow-scope",
                    scope_arg,
                    "--no-cache",
                ],
            );
            let reuse_env = parse_env(&reuse_out)?;
            let expected_verdict = if expected_feasible {
                total_feasible += 1;
                Verdict::Established
            } else {
                total_infeasible += 1;
                Verdict::Refuted
            };
            assert_eq!(
                reuse_env.verdict, expected_verdict,
                "config={cfg_name} scope={scope_arg}: mismatch: {}",
                reuse_out.stdout
            );
            let reuse_h = reuse_env.handle.as_deref().expect("reuse handle");
            let reuse_ev = load_evidence(&ws, reuse_h)?;
            let sr = reuse_ev.certificates["structural_reuse"].as_obj("structural_reuse")?;
            assert_eq!(sr.get("reused"), Some(&WireJson::Bool(true)));
            assert_eq!(
                sr.get("theorem"),
                Some(&WireJson::Str("SHIGURE_Thm_4.7_AAT_Thm_11.8".to_owned()))
            );
            assert_eq!(sr.get("feasible"), Some(&WireJson::Bool(expected_feasible)));
            assert_eq!(
                sr.get("hitting_check"),
                Some(&WireJson::Bool(expected_feasible))
            );
            assert_eq!(
                sr.get("containment_check"),
                Some(&WireJson::Bool(expected_feasible))
            );
        }

        // `--freeze sw.c` が `--allow-scope sw.g,sw.v` および通常 `solve --change W72.place_gv_only` と完全一致
        let freeze_out = cli(&ws, &["solve", "--from", base_handle, "--freeze", "sw.c"]);
        let subset_reuse_out = cli(
            &ws,
            &[
                "solve",
                "--from",
                base_handle,
                "--change",
                "W72.place_gv_only",
            ],
        );
        let direct_out = cli(
            &ws,
            &[
                "solve",
                "--change",
                "W72.place_gv_only",
                "--snapshot",
                "v1",
                "--no-cache",
            ],
        );
        let freeze_env = parse_env(&freeze_out)?;
        let subset_reuse_env = parse_env(&subset_reuse_out)?;
        let direct_env = parse_env(&direct_out)?;
        assert_eq!(freeze_env.verdict, direct_env.verdict);
        assert_eq!(subset_reuse_env.verdict, direct_env.verdict);

        let sub_ev = load_evidence(&ws, subset_reuse_env.handle.as_deref().unwrap())?;
        assert_eq!(
            sub_ev.certificates["structural_reuse"]
                .as_obj("sr")?
                .get("reused"),
            Some(&WireJson::Bool(true)),
            "subset change must reuse Ariadne cert without fallback for {cfg_name}"
        );

        // `W72.place_c_only`・`W72.place_none` も通常 solve と 100% 一致
        for sub_ch in ["W72.place_c_only", "W72.place_none"] {
            let r_out = cli(&ws, &["solve", "--from", base_handle, "--change", sub_ch]);
            let d_out = cli(&ws, &["solve", "--change", sub_ch, "--snapshot", "v1"]);
            assert_eq!(
                parse_env(&r_out)?.verdict,
                parse_env(&d_out)?.verdict,
                "config={cfg_name} sub_ch={sub_ch} mismatch"
            );
        }
    }

    // 論文 7.2 節の厳密集計: 64 通り中 46 件 feasible・18 件 infeasible
    assert_eq!(total_feasible, 46);
    assert_eq!(total_infeasible, 18);
    Ok(())
}

#[test]
fn ac9_2_future_req_movable_image_reuse_paper_sec_7_3_and_subset_scopes()
-> Result<(), Box<dyn std::error::Error>> {
    // 論文 7.3 節（命題 4.9）: c + g == r, c + v == s の 2 要求方向 (r, s) と 3 内部変数 (c, g, v)
    let ws = TempWs::new("ac9_sec73_future_req")?;
    ws.write("src/f.rs", "pub struct S;\n")?;
    ws.setup_ws(
        r#"
schema S73 version 1 {
  entity Sites "sites" {
    c: Q "c";
    g: Q "g";
    v: Q "v";
  }
}
"#,
        r#"
law L73 using S73 {
  invariant optional req_paths(s: Sites, r: Q, t: Q) {
    s.c + s.g - r == 0 and s.c + s.v - t == 0
  }
  change adj_all(s: Sites, dc: Q, dg: Q, dv: Q) {
    allow s.c = dc cost 1;
    allow s.g = dg cost 1;
    allow s.v = dv cost 1;
  }
  change adj_c_only(s: Sites, dc: Q) {
    allow s.c = dc cost 1;
  }
  change adj_g_only(s: Sites, dg: Q) {
    allow s.g = dg cost 1;
  }
}
"#,
        r#"
archmap M73 using S73 {
  origin src observed via static_analysis @ "src/f.rs:1-1";
  snapshot v1 by src {
    subject sw: Sites { c = 0/1; g = 0/1; v = 0/1; }
  }
}
"#,
    )?;

    // 1. 基準 `--future-req` を 1 回だけ実行して可動方向の像・余核基底を保存
    let base_out = cli(
        &ws,
        &[
            "solve",
            "--change",
            "L73.adj_all",
            "--snapshot",
            "v1",
            "--future-req",
            "L73.req_paths",
            "--req-dir",
            "r=1,t=1",
        ],
    );
    assert_eq!(
        base_out.exit_code, 0,
        "base future-req: {}",
        base_out.stdout
    );
    let base_env = parse_env(&base_out)?;
    let base_h = base_env.handle.as_deref().expect("base handle");
    let base_ev = load_evidence(&ws, base_h)?;
    assert!(base_ev.certificates.contains_key("reusable_future_req"));
    let freq_obj = base_ev.certificates["future_req"].as_obj("future_req")?;
    assert_eq!(freq_obj.get("is_linear"), Some(&WireJson::Bool(true)));

    // 2. 論文 7.3 節の 5 要求比率 × 8 許可範囲 = 40 通りを `--from` で再判定し、厳密オラクルと 100% 一致確認
    let ratios: [(i64, i64); 5] = [(0, 0), (2, 2), (2, 0), (0, 1), (1, 2)];
    let scopes: [(&str, bool, bool, bool); 8] = [
        ("none", false, false, false),
        ("dc", true, false, false),
        ("dg", false, true, false),
        ("dv", false, false, true),
        ("dc,dg", true, true, false),
        ("dc,dv", true, false, true),
        ("dg,dv", false, true, true),
        ("dc,dg,dv", true, true, true),
    ];

    for (r_val, t_val) in ratios {
        for (sc_arg, ac, ag, av) in scopes {
            // 命題 4.9 の厳密判定: c + g = r, c + v = t を許可変数のみで解けるか
            let expected = match (ac, ag, av) {
                (false, false, false) => r_val == 0 && t_val == 0,
                (true, false, false) => r_val == t_val,
                (false, true, false) => t_val == 0,
                (false, false, true) => r_val == 0,
                _ => true,
            };
            let rd = format!("r={r_val},t={t_val}");
            let out = cli(
                &ws,
                &[
                    "solve",
                    "--from",
                    base_h,
                    "--req-dir",
                    &rd,
                    "--allow-scope",
                    sc_arg,
                    "--no-cache",
                ],
            );
            let env = parse_env(&out)?;
            assert_eq!(
                env.verdict,
                if expected {
                    Verdict::Established
                } else {
                    Verdict::Refuted
                },
                "ratio=({r_val},{t_val}) scope={sc_arg}: {}",
                out.stdout
            );
            let ev = load_evidence(&ws, env.handle.as_deref().unwrap())?;
            let sr = ev.certificates["structural_reuse"].as_obj("sr")?;
            assert_eq!(sr.get("reused"), Some(&WireJson::Bool(true)));
            assert_eq!(
                sr.get("theorem"),
                Some(&WireJson::Str("SHIGURE_Prop_4.9".to_owned()))
            );
            assert_eq!(sr.get("verified"), Some(&WireJson::Bool(true)));
        }
    }

    // 3. 通常 `solve --change L73.adj_c_only --future-req` からの `--from`（coker 次元 1）でも
    //    (r=2,t=2) -> Established, (r=2,t=0) -> Refuted が通常求解と完全一致
    let c_only_out = cli(
        &ws,
        &[
            "solve",
            "--change",
            "L73.adj_c_only",
            "--snapshot",
            "v1",
            "--future-req",
            "L73.req_paths",
            "--req-dir",
            "r=1,t=1",
        ],
    );
    assert_eq!(c_only_out.exit_code, 0);
    let c_only_h = parse_env(&c_only_out)?.handle.unwrap();

    for (rd, exp) in [
        ("r=2,t=2", Verdict::Established),
        ("r=2,t=0", Verdict::Refuted),
        ("r=0,t=1", Verdict::Refuted),
    ] {
        let reused = cli(&ws, &["solve", "--from", &c_only_h, "--req-dir", rd]);
        let direct = cli(
            &ws,
            &[
                "solve",
                "--change",
                "L73.adj_c_only",
                "--snapshot",
                "v1",
                "--future-req",
                "L73.req_paths",
                "--req-dir",
                rd,
            ],
        );
        assert_eq!(parse_env(&reused)?.verdict, exp);
        assert_eq!(parse_env(&reused)?.verdict, parse_env(&direct)?.verdict);
    }
    Ok(())
}

#[test]
fn ac9_3_strict_precondition_mismatch_never_silently_reuses()
-> Result<(), Box<dyn std::error::Error>> {
    let ws = TempWs::new("ac9_precond_mismatch")?;
    ws.write("src/p.rs", "pub struct P;\n")?;
    ws.setup_ws(
        r#"
schema S version 1 {
  entity Switches "sw" { c: Q "c"; g: Q "g"; v: Q "v"; }
  entity GenPath "gp" { entry: Q "e"; }
  entity ValPath "vp" { entry: Q "e"; }
  entity NonLin "nl" { x: Q "x"; }
}
"#,
        r#"
law L using S {
  expose exp_g(p: GenPath) { reads p.entry; }
  expose exp_v(p: ValPath) { reads p.entry; }
  invariant required gen_ok(s: Switches, p: GenPath) {
    p.entry == 7 + s.g * 42 and p.entry + s.c * 42 == 49
  }
  invariant required val_ok(s: Switches, p: ValPath) {
    p.entry == 7 + s.v * 42 and p.entry + s.c * 42 == 49
  }
  change place_all(s: Switches, gp: GenPath, vp: ValPath, vc: Q, vg: Q, vv: Q, vx: Q, vy: Q) {
    allow gp.entry = vx cost 0;
    allow vp.entry = vy cost 0;
    allow s.c = vc cost 1;
    allow s.g = vg cost 1;
    allow s.v = vv cost 1;
  }
  change place_gv(s: Switches, gp: GenPath, vp: ValPath, vg: Q, vv: Q, vx: Q, vy: Q) {
    allow gp.entry = vx cost 0;
    allow vp.entry = vy cost 0;
    allow s.g = vg cost 1;
    allow s.v = vv cost 1;
  }
}
law Lnl using S {
  invariant optional nl_req(n: NonLin, t: Q) {
    n.x * n.x - 1 - t == 0
  }
  change adj_nl(n: NonLin, dx: Q) {
    allow n.x = n.x + dx cost 1;
  }
}
"#,
        r#"
archmap M using S {
  origin src observed via static_analysis @ "src/p.rs:1-1";
  snapshot v1 by src {
    subject sw: Switches { c = 0/1; g = 0/1; v = 0/1; }
    subject gp: GenPath { entry = 7/1; }
    subject vp: ValPath { entry = 7/1; }
    subject nl: NonLin { x = 1/1; }
  }
  snapshot v2 by src {
    subject sw: Switches { c = 1/1; g = 0/1; v = 0/1; }
    subject gp: GenPath { entry = 7/1; }
    subject vp: ValPath { entry = 7/1; }
    subject nl: NonLin { x = 1/1; }
  }
}
"#,
    )?;

    // 1. Ariadne ハンドルを v1 で作成
    let base_out = cli(
        &ws,
        &[
            "solve",
            "--change",
            "L.place_all",
            "--snapshot",
            "v1",
            "--optimize",
            "scope",
        ],
    );
    assert_eq!(base_out.exit_code, 0, "{}", base_out.stdout);
    let a_handle = parse_env(&base_out)?.handle.unwrap();

    // 1a. スナップショット不一致 + `--allow-scope` -> fail-closed Undetermined (exit 2)
    let snap_undet = cli(
        &ws,
        &[
            "solve",
            "--from",
            &a_handle,
            "--snapshot",
            "v2",
            "--allow-scope",
            "sw.c",
        ],
    );
    assert_eq!(snap_undet.exit_code, 2, "{}", snap_undet.stdout);
    assert_eq!(parse_env(&snap_undet)?.verdict, Verdict::Undetermined);

    // 1b. スナップショット不一致 + 明示 `--change` -> 暗黙流用せず明示理由付き通常求解フォールバック
    let snap_fb = cli(
        &ws,
        &[
            "solve",
            "--from",
            &a_handle,
            "--snapshot",
            "v2",
            "--change",
            "L.place_gv",
        ],
    );
    assert_eq!(snap_fb.exit_code, 0, "{}", snap_fb.stdout);
    let fb_env = parse_env(&snap_fb)?;
    assert!(
        fb_env
            .proof_scope
            .as_ref()
            .unwrap()
            .caveat
            .contains("snapshot_mismatch"),
        "fallback caveat must disclose snapshot_mismatch: {:?}",
        fb_env.proof_scope
    );
    let fb_ev = load_evidence(&ws, fb_env.handle.as_deref().unwrap())?;
    let sr = fb_ev.certificates["structural_reuse"].as_obj("sr")?;
    assert_eq!(sr.get("reused"), Some(&WireJson::Bool(false)));
    assert_eq!(
        sr.get("fallback_reason"),
        Some(&WireJson::Str("snapshot_mismatch".to_owned()))
    );

    // 2. 非線形 `--future-req` ハンドルは `linear == false` として記録され、`--from` 再利用を拒否
    let nl_out = cli(
        &ws,
        &[
            "solve",
            "--change",
            "Lnl.adj_nl",
            "--snapshot",
            "v1",
            "--law-module",
            "Lnl",
            "--future-req",
            "Lnl.nl_req",
            "--req-dir",
            "t=1",
        ],
    );
    assert_eq!(nl_out.exit_code, 0, "{}", nl_out.stdout);
    let nl_handle = parse_env(&nl_out)?.handle.unwrap();
    let nl_ev = load_evidence(&ws, &nl_handle)?;
    assert_eq!(
        nl_ev.certificates["reusable_future_req"]
            .as_obj("rfr")?
            .get("linear"),
        Some(&WireJson::Bool(false))
    );
    // 暗黙 `--change` なしでの再利用 -> fail-closed Undetermined (exit 2)
    let nl_reuse_undet = cli(&ws, &["solve", "--from", &nl_handle, "--req-dir", "t=2"]);
    assert_eq!(nl_reuse_undet.exit_code, 2, "{}", nl_reuse_undet.stdout);
    assert_eq!(parse_env(&nl_reuse_undet)?.verdict, Verdict::Undetermined);
    // 明示 `--change` + `--future-req` 付き -> 明示理由付き通常求解フォールバック
    let nl_reuse_fb = cli(
        &ws,
        &[
            "solve",
            "--from",
            &nl_handle,
            "--change",
            "Lnl.adj_nl",
            "--snapshot",
            "v1",
            "--law-module",
            "Lnl",
            "--future-req",
            "Lnl.nl_req",
            "--req-dir",
            "t=2",
        ],
    );
    assert_eq!(nl_reuse_fb.exit_code, 0, "{}", nl_reuse_fb.stdout);
    let nl_fb_ev = load_evidence(&ws, parse_env(&nl_reuse_fb)?.handle.as_deref().unwrap())?;
    assert_eq!(
        nl_fb_ev.certificates["structural_reuse"]
            .as_obj("sr")?
            .get("fallback_reason"),
        Some(&WireJson::Str("non_linear_future_req".to_owned()))
    );

    // 3. ワークスペースのマップ値を後から変更すると `snapshot_values_mismatch` で再利用拒否
    ws.write(
        "maps/m.archmap",
        r#"
archmap M using S {
  origin src observed via static_analysis @ "src/p.rs:1-1";
  snapshot v1 by src {
    subject sw: Switches { c = 1/1; g = 0/1; v = 0/1; }
    subject gp: GenPath { entry = 7/1; }
    subject vp: ValPath { entry = 7/1; }
    subject nl: NonLin { x = 1/1; }
  }
  snapshot v2 by src {
    subject sw: Switches { c = 1/1; g = 0/1; v = 0/1; }
    subject gp: GenPath { entry = 7/1; }
    subject vp: ValPath { entry = 7/1; }
    subject nl: NonLin { x = 1/1; }
  }
}
"#,
    )?;
    let stale_val_out = cli(
        &ws,
        &["solve", "--from", &a_handle, "--allow-scope", "sw.c"],
    );
    assert_eq!(stale_val_out.exit_code, 2, "{}", stale_val_out.stdout);
    let stale_ev = load_evidence(&ws, parse_env(&stale_val_out)?.handle.as_deref().unwrap())?;
    assert_eq!(
        stale_ev.certificates["structural_reuse"]
            .as_obj("sr")?
            .get("fallback_reason"),
        Some(&WireJson::Str("snapshot_values_mismatch".to_owned()))
    );

    // 4. Usage error (exit 64): フラグ競合・未知スロット・verify ハンドル渡し
    let bad1 = cli(
        &ws,
        &["solve", "--change", "L.place_all", "--allow-scope", "sw.c"],
    );
    assert_eq!(bad1.exit_code, 64);
    let bad2 = cli(
        &ws,
        &[
            "solve",
            "--from",
            &a_handle,
            "--allow-scope",
            "sw.c",
            "--freeze",
            "sw.g",
        ],
    );
    assert_eq!(bad2.exit_code, 64);
    let ver_out = cli(&ws, &["verify", "--snapshot", "v1"]);
    let ver_h = parse_env(&ver_out)?.handle.unwrap();
    let bad3 = cli(&ws, &["solve", "--from", &ver_h]);
    assert_eq!(bad3.exit_code, 64);

    Ok(())
}

fn build_n_patch_chain(n: usize, target_g: i64) -> (String, String, String) {
    // 論文 7.5 節（models.py）と同構造の 2 / 8 / 64 パッチ 2 経路線形連鎖系
    let mut schema = String::from(
        "schema ChainD version 1 {\n  entity Switches \"sw\" {\n    c: Q \"c\";\n    g: Q \"g\";\n    v: Q \"v\";\n  }\n",
    );
    let mut law = String::from("law SettlementD using ChainD {\n");
    let mut map = String::from(
        "archmap PilotD using ChainD {\n  origin src observed via static_analysis @ \"src/c.rs:1-1\";\n  snapshot pilot by src {\n    subject switches: Switches { c = 0/1; g = 0/1; v = 0/1; }\n",
    );
    let mut params = vec![
        "p: Switches".to_owned(),
        "c: Q".to_owned(),
        "g: Q".to_owned(),
        "v: Q".to_owned(),
    ];
    let mut allows = vec![
        "    allow p.c = c cost 1;".to_owned(),
        "    allow p.g = g cost 1;".to_owned(),
        "    allow p.v = v cost 1;".to_owned(),
    ];

    let half = n / 2;
    for (offset, route) in ['g', 'v'].iter().enumerate() {
        let mut prev = String::from("7");
        let mut total = 0i64;
        for i in 0..half {
            let id = format!("{:02}", offset * half + i);
            let last = i + 1 == half;
            let stage = format!("Stage{id}");
            if last {
                let _ = writeln!(schema, "  entity {stage} \"s\" {{ x: Q \"x\"; }}");
                let _ = writeln!(map, "    subject node{id}: {stage} {{ x = 7/1; }}");
            } else {
                let _ = writeln!(
                    schema,
                    "  entity {stage} \"s\" {{ x: Q \"x\"; y: Q \"y\"; }}"
                );
                let _ = writeln!(map, "    subject node{id}: {stage} {{ x = 7/1; y = 7/1; }}");
            }
            params.push(format!("s{id}: {stage}"));
            params.push(format!("x{id}: Q"));
            allows.push(format!("    allow s{id}.x = x{id} cost 0;"));
            if !last {
                params.push(format!("y{id}: Q"));
                allows.push(format!("    allow s{id}.y = y{id} cost 0;"));
            }
            let _ = writeln!(law, "  expose step{id}(s: {stage}) {{ reads s.x; }}");
            let mut bindings = vec!["p: Switches".to_owned(), format!("s: {stage}")];
            if i > 0 {
                let prev_id = format!("{:02}", offset * half + i - 1);
                bindings.push(format!("u: Stage{prev_id}"));
            }
            let d_val = 10 + (i as i64 % 7);
            total += d_val;
            let out_expr = if last {
                let mult = if *route == 'g' { target_g } else { 1 };
                format!("{}", 7 + total * mult)
            } else {
                "s.y".to_owned()
            };
            let _ = writeln!(
                law,
                "  invariant required rec{id}({}) {{\n    s.x == {prev} + p.{route} * {d_val} and s.x + p.c * {d_val} == {out_expr}\n  }}",
                bindings.join(", ")
            );
            prev = "u.y".to_owned();
        }
    }
    schema.push_str("}\n");
    let _ = writeln!(
        law,
        "  change place({}) {{\n{}\n  }}\n}}",
        params.join(", "),
        allows.join("\n")
    );
    map.push_str("  }\n}\n");
    (schema, law, map)
}

#[test]
fn ac10_ariadne_auto_switch_and_2_8_64_byte_exact_determinism()
-> Result<(), Box<dyn std::error::Error>> {
    // 1. 決定論的な局所／全体自動切替ポリシーの検証
    assert_eq!(
        select_elimination_strategy(1, 2, 4, 4, true),
        EliminationStrategy::GlobalDirect
    );
    assert_eq!(
        select_elimination_strategy(2, 2, 6, 8, false),
        EliminationStrategy::GlobalDirect
    );
    assert_eq!(
        select_elimination_strategy(8, 1, 20, 20, true),
        EliminationStrategy::GlobalDirect
    );
    assert_eq!(
        select_elimination_strategy(8, 8, 17, 16, true),
        EliminationStrategy::LocalTree
    );
    assert_eq!(
        select_elimination_strategy(64, 64, 129, 128, true),
        EliminationStrategy::LocalTree
    );

    // 2. 2 / 8 / 64 パッチ代表規模入力でのキャッシュ実行 vs `--no-cache` バイト完全一致＋再評価一致
    for n in [2usize, 8, 64] {
        let ws = TempWs::new(&format!("ac10_chain_{n}"))?;
        ws.write("src/c.rs", "pub struct C;\n")?;
        let (s1, l1, m1) = build_n_patch_chain(n, 1);
        ws.setup_ws(&s1, &l1, &m1)?;

        let r1 = cli(
            &ws,
            &[
                "solve",
                "--change",
                "SettlementD.place",
                "--snapshot",
                "pilot",
                "--optimize",
                "scope",
            ],
        );
        assert_eq!(r1.exit_code, 0, "n={n} init failed: {}", r1.stdout);
        let e1 = parse_env(&r1)?;
        assert_eq!(e1.verdict, Verdict::Established);
        assert!(e1.proof_scope.as_ref().unwrap().reevaluation_verified);
        // target_g = 1 -> 極小範囲は {C}, {G,V} の 2 件
        assert_eq!(e1.candidates.len(), 2, "n={n} target=1 expected 2 scopes");

        // 要求を target_g = 2 に変更し、キャッシュ有効 vs `--no-cache` でバイト完全一致を検証
        let (s2, l2, m2) = build_n_patch_chain(n, 2);
        ws.write("schemas/s.atoms", &s2)?;
        ws.write("laws/l.law", &l2)?;
        ws.write("maps/m.archmap", &m2)?;

        let r2_cached = cli(
            &ws,
            &[
                "solve",
                "--change",
                "SettlementD.place",
                "--snapshot",
                "pilot",
                "--optimize",
                "scope",
                "--full-evidence",
            ],
        );
        let r2_nocache = cli(
            &ws,
            &[
                "solve",
                "--change",
                "SettlementD.place",
                "--snapshot",
                "pilot",
                "--optimize",
                "scope",
                "--full-evidence",
                "--no-cache",
            ],
        );
        assert_eq!(
            r2_cached.exit_code, 0,
            "n={n} chg failed: {}",
            r2_cached.stdout
        );
        assert_eq!(
            r2_cached.stdout, r2_nocache.stdout,
            "n={n}: cached vs --no-cache stdout must be byte-identical"
        );
        let e2 = parse_env(&r2_nocache)?;
        assert_eq!(e2.verdict, Verdict::Established);
        assert!(e2.proof_scope.as_ref().unwrap().reevaluation_verified);
        // target_g = 2 -> 極小範囲は {C,G}, {C,V}, {G,V} の 3 件
        assert_eq!(e2.candidates.len(), 3, "n={n} target=2 expected 3 scopes");
    }

    Ok(())
}
