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
        if subset_reuse_env.verdict == Verdict::Established {
            assert!(
                !subset_reuse_env.candidates.is_empty(),
                "SubsetChange reuse must emit restored candidates"
            );
            for cand in &subset_reuse_env.candidates {
                let p_obj = cand
                    .payload
                    .as_obj("payload")?
                    .get("param_assignments")
                    .and_then(|v| v.as_obj("param_assignments").ok())
                    .expect("candidate payload must include param_assignments");
                assert!(
                    !p_obj.contains_key("vc"),
                    "SubsetChange `place_gv_only` must NOT leak stale `vc` param: {p_obj:?}"
                );
                assert!(p_obj.contains_key("vg") && p_obj.contains_key("vv"));
            }
        }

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

/// R1 敵対監査回帰テスト（Major-1〜6・Minor-4・Fp(5) 構造再利用）。
#[test]
fn r1_audit_regressions_majors_1_to_6_and_fp() -> Result<(), Box<dyn std::error::Error>> {
    let ws = TempWs::new("group_d_r1_audit")?;
    let schema = r#"
schema S version 1 {
  entity Sw "switches" {
    c: Q "c";
    g: Q "g";
    v: Q "v";
  }
  entity St "stage" {
    x: Q "x";
    y: Q "y";
  }
  entity FpSw "fp switches" {
    c: Fp(5) "c";
    g: Fp(5) "g";
    v: Fp(5) "v";
  }
  entity FpSt "fp stage" {
    x: Fp(5) "x";
    y: Fp(5) "y";
  }
}
"#;
    let base_law = r#"
law L using S {
  view target_g(sw: Sw) : Q = 2;
  expose g_step(st: St) { reads st.x; }
  expose v_step(st: St) { reads st.y; }
  invariant required rec_g(sw: Sw, st: St) {
    st.x == 1 + sw.g and st.x + sw.c == 1 + target_g(sw)
  }
  invariant required rec_v(sw: Sw, st: St) {
    st.y == 1 + sw.v and st.y + sw.c == 2
  }
  change place_all(sw: Sw, st: St, vc: Q, vg: Q, vv: Q, vx: Q, vy: Q) {
    allow sw.c = vc cost 1;
    allow sw.g = vg cost 1;
    allow sw.v = vv cost 1;
    allow st.x = vx cost 0;
    allow st.y = vy cost 0;
  }
  change place_gv(sw: Sw, st: St, vg: Q, vv: Q, vx: Q, vy: Q) {
    allow sw.g = vg cost 1;
    allow sw.v = vv cost 1;
    allow st.x = vx cost 0;
    allow st.y = vy cost 0;
  }
  change place_shared_zero_pos(sw: Sw, st: St, vc: Q, vg: Q, vv: Q, vy: Q) {
    allow sw.c = vc cost 1;
    allow sw.g = vg cost 1;
    allow sw.v = vv cost 1;
    allow st.x = vc cost 0;
    allow st.y = vy cost 0;
  }
  change place_goal_a(sw: Sw, st: St, vc: Q, vg: Q, vv: Q, vx: Q, vy: Q) {
    allow sw.c = vc cost 1;
    allow sw.g = vg cost 1;
    allow sw.v = vv cost 1;
    allow st.x = vx cost 0;
    allow st.y = vy cost 0;
    goal vc == 0;
  }
  change place_goal_b(sw: Sw, st: St, vc: Q, vg: Q, vv: Q, vx: Q, vy: Q) {
    allow sw.c = vc + 10 cost 1;
    allow sw.g = vg cost 1;
    allow sw.v = vv cost 1;
    allow st.x = vx cost 0;
    allow st.y = vy cost 0;
    goal vc == 0;
  }
}

law Lfr using S {
  view shift_view(st: St) : Q = st.x;
  invariant required base_eq(sw: Sw, st: St) {
    shift_view(st) == sw.g + sw.c
  }
  invariant required req_lin(sw: Sw, st: St, t1: Q, t2: Q) {
    sw.g + sw.c == t1 and sw.v == t2
  }
  change adj(sw: Sw, st: St, dx1: Q, dx2: Q, dv: Q) {
    allow sw.g = sw.g + dx1 cost 1;
    allow sw.c = sw.c + dx2 cost 1;
    allow sw.v = sw.v + dv cost 1;
    allow st.x = st.x + dx1 + dx2 cost 0;
  }
  change adj_ambig(sw: Sw, st: St, da: Q, db: Q) {
    allow sw.g = sw.g + da + db cost 1;
    allow st.x = st.x + da + db cost 0;
  }
}

law Lcmp using S {
  invariant required cmp_req(sw: Sw) { sw.g == 0 }
  invariant optional cmp_opt(sw: Sw) { sw.v == 0 }
}

law Lfp using S {
  expose fp_g_step(st: FpSt) { reads st.x; }
  expose fp_v_step(st: FpSt) { reads st.y; }
  invariant required fp_g(sw: FpSw, st: FpSt) {
    st.x == 1 mod 5 + sw.g and st.x + sw.c == 3 mod 5
  }
  invariant required fp_v(sw: FpSw, st: FpSt) {
    st.y == 1 mod 5 + sw.v and st.y + sw.c == 2 mod 5
  }
  change fp_place(sw: FpSw, st: FpSt, vc: Fp(5), vg: Fp(5), vv: Fp(5), vx: Fp(5), vy: Fp(5)) {
    allow sw.c = vc cost 1;
    allow sw.g = vg cost 1;
    allow sw.v = vv cost 1;
    allow st.x = vx cost 0;
    allow st.y = vy cost 0;
  }
}
"#;
    let map = r#"
archmap M using S {
  origin o specification via human_adopted note "r1 audit";
  snapshot v1 by o {
    subject sw: Sw { c = 0; g = 0; v = 0; }
    subject st: St { x = 0; y = 0; }
    subject fsw: FpSw { c = 0 mod 5; g = 0 mod 5; v = 0 mod 5; }
    subject fst: FpSt { x = 1 mod 5; y = 1 mod 5; }
  }
  snapshot v2 by o {
    subject sw: Sw { c = 0; g = 0; v = 0; }
    subject st: St { x = 5; y = 5; }
    subject fsw: FpSw { c = 0 mod 5; g = 0 mod 5; v = 0 mod 5; }
    subject fst: FpSt { x = 1 mod 5; y = 1 mod 5; }
  }
}
"#;
    ws.setup_ws(schema, base_law, map)?;

    // --- Major-1: fallback は通常 solve のキャッシュ済み evidence.json を上書き汚染しない ---
    let std_v2_first = cli(
        &ws,
        &[
            "solve",
            "--change",
            "L.place_gv",
            "--snapshot",
            "v2",
            "--law-module",
            "L",
            "--full-evidence",
        ],
    );
    assert_eq!(std_v2_first.exit_code, 0, "{}", std_v2_first.stdout);
    let h_v1_out = cli(
        &ws,
        &[
            "solve",
            "--change",
            "L.place_all",
            "--snapshot",
            "v1",
            "--law-module",
            "L",
            "--optimize",
            "scope",
        ],
    );
    assert_eq!(h_v1_out.exit_code, 0, "{}", h_v1_out.stdout);
    let h_v1 = parse_env(&h_v1_out)?.handle.unwrap();

    // snapshot_mismatch による通常フォールバック実行
    let fb_out = cli(
        &ws,
        &[
            "solve",
            "--from",
            &h_v1,
            "--change",
            "L.place_gv",
            "--snapshot",
            "v2",
            "--law-module",
            "L",
        ],
    );
    assert_eq!(fb_out.exit_code, 0, "{}", fb_out.stdout);
    let fb_handle = parse_env(&fb_out)?.handle.unwrap();
    let std_v2_handle = parse_env(&std_v2_first)?.handle.unwrap();
    assert_ne!(
        fb_handle, std_v2_handle,
        "Major-1: fallback handle must be distinct from standard solve handle"
    );

    let std_v2_cached = cli(
        &ws,
        &[
            "solve",
            "--change",
            "L.place_gv",
            "--snapshot",
            "v2",
            "--law-module",
            "L",
            "--full-evidence",
        ],
    );
    let std_v2_nocache = cli(
        &ws,
        &[
            "solve",
            "--change",
            "L.place_gv",
            "--snapshot",
            "v2",
            "--law-module",
            "L",
            "--full-evidence",
            "--no-cache",
        ],
    );
    assert_eq!(
        std_v2_cached.stdout, std_v2_nocache.stdout,
        "Major-1: standard solve cached output must stay byte-identical to --no-cache after fallback"
    );
    assert!(
        !std_v2_cached.stdout.contains("structural_reuse"),
        "Major-1: standard solve evidence must not be polluted by structural_reuse"
    );

    // --- Major-5: 非 `--optimize scope` ハンドルからの再利用でも candidates が空にならない ---
    let plain_out = cli(
        &ws,
        &[
            "solve",
            "--change",
            "L.place_all",
            "--snapshot",
            "v1",
            "--law-module",
            "L",
        ],
    );
    assert_eq!(plain_out.exit_code, 0, "{}", plain_out.stdout);
    let plain_h = parse_env(&plain_out)?.handle.unwrap();
    let plain_reuse = cli(
        &ws,
        &[
            "solve",
            "--from",
            &plain_h,
            "--law-module",
            "L",
            "--allow-scope",
            "sw.g,sw.v",
        ],
    );
    assert_eq!(plain_reuse.exit_code, 0, "{}", plain_reuse.stdout);
    let plain_reuse_env = parse_env(&plain_reuse)?;
    assert_eq!(plain_reuse_env.verdict, Verdict::Established);
    assert!(
        !plain_reuse_env.candidates.is_empty(),
        "Major-5: reuse from non-optimize-scope handle must still return candidates"
    );

    // --- Major-3: パラメータ共有・goal スカラー参照・--target 不一致・view 変更で偽再利用しない ---
    let shared_fb = cli(
        &ws,
        &[
            "solve",
            "--from",
            &h_v1,
            "--change",
            "L.place_shared_zero_pos",
            "--snapshot",
            "v1",
            "--law-module",
            "L",
        ],
    );
    let shared_ev = load_evidence(&ws, parse_env(&shared_fb)?.handle.as_deref().unwrap())?;
    assert_eq!(
        shared_ev.certificates["structural_reuse"]
            .as_obj("sr")?
            .get("reused"),
        Some(&WireJson::Bool(false)),
        "Major-3: shared zero/pos allow param must NOT falsely reuse"
    );

    let goal_a_out = cli(
        &ws,
        &[
            "solve",
            "--change",
            "L.place_goal_a",
            "--snapshot",
            "v1",
            "--law-module",
            "L",
            "--optimize",
            "scope",
        ],
    );
    assert_eq!(goal_a_out.exit_code, 0, "{}", goal_a_out.stdout);
    let goal_a_h = parse_env(&goal_a_out)?.handle.unwrap();
    let goal_b_out = cli(
        &ws,
        &[
            "solve",
            "--from",
            &goal_a_h,
            "--change",
            "L.place_goal_b",
            "--snapshot",
            "v1",
            "--law-module",
            "L",
        ],
    );
    let goal_b_ev = load_evidence(&ws, parse_env(&goal_b_out)?.handle.as_deref().unwrap())?;
    assert_eq!(
        goal_b_ev.certificates["structural_reuse"]
            .as_obj("sr")?
            .get("reused"),
        Some(&WireJson::Bool(false)),
        "Major-3: goal referencing scalar param with different affine shift must NOT falsely reuse"
    );

    let target_mismatch = cli(
        &ws,
        &[
            "solve",
            "--from",
            &h_v1,
            "--law-module",
            "L",
            "--target",
            "L.rec_g",
            "--allow-scope",
            "sw.g,sw.v",
        ],
    );
    assert_eq!(target_mismatch.exit_code, 2, "{}", target_mismatch.stdout);
    assert_eq!(parse_env(&target_mismatch)?.verdict, Verdict::Undetermined);

    // --- Major-6 & Minor-4: 非互換モードと `--allow-scope sw.c,none` 拒否 ---
    let opt_cost_err = cli(&ws, &["solve", "--from", &h_v1, "--optimize", "cost"]);
    assert_eq!(opt_cost_err.exit_code, 64, "{}", opt_cost_err.stdout);
    let mixed_none_err = cli(
        &ws,
        &[
            "solve",
            "--from",
            &h_v1,
            "--allow-scope",
            "sw.c",
            "--allow-scope",
            "none",
        ],
    );
    assert_eq!(mixed_none_err.exit_code, 64, "{}", mixed_none_err.stdout);

    // --- Major-4 & Major-2 & Major-6 (Future-Req): optional付き compare-law、曖昧スロット拒否、coker 改ざん fail-closed ---
    let fr_cmp_out = cli(
        &ws,
        &[
            "solve",
            "--change",
            "Lfr.adj",
            "--snapshot",
            "v1",
            "--law-module",
            "Lfr",
            "--future-req",
            "Lfr.req_lin",
            "--compare-law",
            "Lcmp",
            "--req-dir",
            "t1=1,t2=0",
        ],
    );
    assert_eq!(fr_cmp_out.exit_code, 0, "{}", fr_cmp_out.stdout);
    let fr_cmp_h = parse_env(&fr_cmp_out)?.handle.unwrap();

    // Lcmp に `invariant optional` があっても再利用成功すること（Major-4 #3）
    let fr_cmp_reuse = cli(
        &ws,
        &[
            "solve",
            "--from",
            &fr_cmp_h,
            "--law-module",
            "Lfr",
            "--req-dir",
            "t1=2,t2=3",
        ],
    );
    assert_eq!(fr_cmp_reuse.exit_code, 0, "{}", fr_cmp_reuse.stdout);
    let fr_cmp_ev = load_evidence(&ws, parse_env(&fr_cmp_reuse)?.handle.as_deref().unwrap())?;
    assert_eq!(
        fr_cmp_ev.certificates["structural_reuse"]
            .as_obj("sr")?
            .get("reused"),
        Some(&WireJson::Bool(true))
    );

    // future-req ハンドルに対する `--optimize scope` は exit 64（Major-6）
    let fr_opt_err = cli(&ws, &["solve", "--from", &fr_cmp_h, "--optimize", "scope"]);
    assert_eq!(fr_opt_err.exit_code, 64, "{}", fr_opt_err.stdout);

    // 1 スロットに複数内部変数 (`da + db`) がある場合の `--allow-scope sw.g` は曖昧エラー (exit 64)（Major-4 #4）
    let fr_amb_out = cli(
        &ws,
        &[
            "solve",
            "--change",
            "Lfr.adj_ambig",
            "--snapshot",
            "v1",
            "--law-module",
            "Lfr",
            "--future-req",
            "Lfr.req_lin",
            "--req-dir",
            "t1=1,t2=0",
        ],
    );
    assert_eq!(fr_amb_out.exit_code, 0, "{}", fr_amb_out.stdout);
    let fr_amb_h = parse_env(&fr_amb_out)?.handle.unwrap();
    let amb_err = cli(
        &ws,
        &[
            "solve",
            "--from",
            &fr_amb_h,
            "--law-module",
            "Lfr",
            "--allow-scope",
            "sw.g",
            "--req-dir",
            "t1=1,t2=0",
        ],
    );
    assert_eq!(amb_err.exit_code, 64, "{}", amb_err.stdout);

    // Major-2: 保存済み coker_basis を改ざんした場合、`Refuted` ではなく fail-closed `Undetermined` (exit 2)
    let state_dir = ws.ws_path().parent().unwrap().join(".archsig");
    let orig_ev_doc = load_evidence(&ws, &fr_amb_h)?;
    let mut tampered_ev = orig_ev_doc.clone();
    if let Some(WireJson::Obj(freq)) = tampered_ev.certificates.get_mut("future_req")
        && let Some(WireJson::Arr(cands)) = freq.get_mut("candidates")
        && let Some(WireJson::Obj(c0)) = cands.first_mut()
    {
        c0.insert(
            "coker_basis".to_owned(),
            WireJson::Arr(vec![WireJson::Arr(vec![
                WireJson::Str("1".to_owned()),
                WireJson::Str("0".to_owned()),
                WireJson::Str("0".to_owned()),
            ])]),
        );
    }
    archsig_ir::store::save_evidence(&state_dir, &fr_amb_h, &tampered_ev)?;
    // #8543: ストアの evidence_digest と不整合な改ざん evidence は入口で fail-closed (exit 65: corrupted_evidence)
    let raw_tampered_res = cli(
        &ws,
        &[
            "solve",
            "--from",
            &fr_amb_h,
            "--law-module",
            "Lfr",
            "--req-dir",
            "t1=1,t2=0",
        ],
    );
    assert_eq!(
        raw_tampered_res.exit_code, 65,
        "#8543: raw tampered evidence must fail-closed to exit 65: {}",
        raw_tampered_res.stdout
    );
    // ストアの evidence_digest も再署名した場合でも、下流の coker_basis 検算で fail-closed (exit 2)
    let stored_orig = archsig_ir::store::load_handle(&state_dir, &fr_amb_h).ok();
    let tampered_digest = archsig_ir::store::compute_evidence_digest(&tampered_ev)?;
    let stored_raw = archsig_ir::parse_wire_json(&std::fs::read(
        state_dir.join("store").join(format!("{fr_amb_h}.json")),
    )?)?;
    let stored_handle = archsig_ir::StoredHandle::from_wire_json(&stored_raw)?;
    let _ = stored_orig;
    archsig_ir::store::save_handle_with_evidence_digest_opts(
        &state_dir,
        &stored_handle,
        Some(&tampered_digest),
        true,
    )?;
    let tampered_res = cli(
        &ws,
        &[
            "solve",
            "--from",
            &fr_amb_h,
            "--law-module",
            "Lfr",
            "--req-dir",
            "t1=1,t2=0",
        ],
    );
    assert_eq!(
        tampered_res.exit_code, 2,
        "Major-2: tampered coker_basis must fail-closed to exit 2: {}",
        tampered_res.stdout
    );
    assert_eq!(parse_env(&tampered_res)?.verdict, Verdict::Undetermined);
    archsig_ir::store::save_evidence(&state_dir, &fr_amb_h, &orig_ev_doc)?;
    let orig_digest = archsig_ir::store::compute_evidence_digest(&orig_ev_doc)?;
    archsig_ir::store::save_handle_with_evidence_digest_opts(
        &state_dir,
        &stored_handle,
        Some(&orig_digest),
        true,
    )?;

    // --- Fp(5) 係数体での Ariadne 再利用一致検証 ---
    let fp_base = cli(
        &ws,
        &[
            "solve",
            "--change",
            "Lfp.fp_place",
            "--snapshot",
            "v1",
            "--law-module",
            "Lfp",
            "--optimize",
            "scope",
        ],
    );
    assert_eq!(fp_base.exit_code, 0, "{}", fp_base.stdout);
    let fp_h = parse_env(&fp_base)?.handle.unwrap();
    let fp_reuse_ok = cli(
        &ws,
        &[
            "solve",
            "--from",
            &fp_h,
            "--law-module",
            "Lfp",
            "--allow-scope",
            "fsw.g,fsw.v",
        ],
    );
    assert_eq!(fp_reuse_ok.exit_code, 0, "{}", fp_reuse_ok.stdout);
    assert_eq!(parse_env(&fp_reuse_ok)?.verdict, Verdict::Established);
    let fp_reuse_no = cli(
        &ws,
        &[
            "solve",
            "--from",
            &fp_h,
            "--law-module",
            "Lfp",
            "--allow-scope",
            "fsw.c",
        ],
    );
    assert_eq!(fp_reuse_no.exit_code, 1, "{}", fp_reuse_no.stdout);
    assert_eq!(parse_env(&fp_reuse_no)?.verdict, Verdict::Refuted);

    // --- Major-3 & Major-4: `view` 本体変更後に偽再利用されないこと ---
    let mutated_law = base_law
        .replace(
            "view target_g(sw: Sw) : Q = 2;",
            "view target_g(sw: Sw) : Q = 1;",
        )
        .replace(
            "view shift_view(st: St) : Q = st.x;",
            "view shift_view(st: St) : Q = st.x + 1;",
        );
    ws.write("laws/l.law", &mutated_law)?;
    let ariadne_view_mut = cli(
        &ws,
        &[
            "solve",
            "--from",
            &h_v1,
            "--change",
            "L.place_gv",
            "--snapshot",
            "v1",
            "--law-module",
            "L",
        ],
    );
    let avm_ev = load_evidence(
        &ws,
        parse_env(&ariadne_view_mut)?.handle.as_deref().unwrap(),
    )?;
    assert_eq!(
        avm_ev.certificates["structural_reuse"]
            .as_obj("sr")?
            .get("reused"),
        Some(&WireJson::Bool(false)),
        "Major-3: view body change must invalidate Ariadne reuse"
    );
    let fr_view_mut = cli(
        &ws,
        &[
            "solve",
            "--from",
            &fr_cmp_h,
            "--law-module",
            "Lfr",
            "--req-dir",
            "t1=1,t2=0",
        ],
    );
    assert_eq!(fr_view_mut.exit_code, 2, "{}", fr_view_mut.stdout);
    assert_eq!(parse_env(&fr_view_mut)?.verdict, Verdict::Undetermined);

    Ok(())
}

/// R2 敵対監査回帰テスト（Major-1: targets 照合 & 連結成分整合、Major-2: goal スカラー参照部分 change、
/// Major-4: `--from --req-dir --optimize scope` 競合拒否）。
#[test]
fn r2_audit_regressions_majors_1_to_4() -> Result<(), Box<dyn std::error::Error>> {
    let ws = TempWs::new("group_d_r2_audit")?;
    let schema = r#"
schema S version 1 {
  entity Sw "switches" {
    c: Q "c";
    g: Q "g";
    v: Q "v";
  }
  entity St "stage" {
    x: Q "x";
    y: Q "y";
  }
  entity Other "unrelated integer entity" {
    k: Z "k";
  }
  entity FrSw "fr switches" {
    c: Q "c";
    g: Q "g";
  }
  entity FrSt "fr stage" {
    x: Q "x";
  }
}
"#;
    let law = r#"
law L using S {
  expose g_step(st: St) { reads st.x; }
  expose v_step(st: St) { reads st.y; }
  invariant required rec_g(sw: Sw, st: St) {
    st.x == 1 + sw.g and st.x + sw.c == 3
  }
  invariant required rec_v(sw: Sw, st: St) {
    st.y == 1 + sw.v and st.y + sw.c == 2
  }
  change place_all(sw: Sw, st: St, vc: Q, vg: Q, vv: Q, vx: Q, vy: Q) {
    allow sw.c = vc cost 1;
    allow sw.g = vg cost 1;
    allow sw.v = vv cost 1;
    allow st.x = vx cost 0;
    allow st.y = vy cost 0;
  }
  change ch_goal_a(sw: Sw, st: St, vc: Q, vg: Q, vv: Q, vx: Q, vy: Q) {
    allow sw.c = vc cost 1;
    allow sw.g = vg cost 1;
    allow sw.v = vv cost 1;
    allow st.x = vx cost 0;
    allow st.y = vy cost 0;
    goal vc == 5;
  }
  change ch_goal_b(sw: Sw, st: St, vc: Q, vg: Q, vv: Q, vx: Q, vy: Q) {
    allow sw.g = vg cost 1;
    allow sw.v = vv cost 1;
    allow st.x = vx cost 0;
    allow st.y = vy cost 0;
    goal vc == 5;
  }
}

law Lother using S {
  invariant required other_ok(o: Other) {
    o.k == 0
  }
}

law Lfr using S {
  invariant required base_eq(sw: FrSw, st: FrSt) {
    st.x == sw.g + sw.c
  }
  invariant required req_lin(sw: FrSw, st: FrSt, t1: Q) {
    sw.g + sw.c == t1
  }
  change adj(sw: FrSw, st: FrSt, dg: Q, dc: Q) {
    allow sw.g = sw.g + dg cost 1;
    allow sw.c = sw.c + dc cost 1;
    allow st.x = st.x + dg + dc cost 0;
  }
}
"#;
    let map = r#"
archmap M using S {
  origin o specification via human_adopted note "r2 audit";
  snapshot v1 by o {
    subject sw: Sw { c = 0; g = 0; v = 0; }
    subject st: St { x = 0; y = 0; }
    subject ot: Other { k = 0; }
    subject fsw: FrSw { c = 0; g = 0; }
    subject fst: FrSt { x = 0; }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;

    // --- Major-1a: 部分 `--target L.rec_g` ハンドルを `--change L.place_all` 経由で偽再利用しない ---
    let partial_out = cli(
        &ws,
        &[
            "solve",
            "--change",
            "L.place_all",
            "--snapshot",
            "v1",
            "--target",
            "L.rec_g",
            "--optimize",
            "scope",
        ],
    );
    assert_eq!(partial_out.exit_code, 0, "{}", partial_out.stdout);
    let partial_h = parse_env(&partial_out)?.handle.unwrap();
    // `--target` なしで `--change L.place_all --allow-scope sw.g` を呼ぶと targets_mismatch で exit 2
    let false_reuse_1 = cli(
        &ws,
        &[
            "solve",
            "--from",
            &partial_h,
            "--change",
            "L.place_all",
            "--allow-scope",
            "sw.g",
        ],
    );
    assert_eq!(
        false_reuse_1.exit_code, 2,
        "Major-1a: must NOT falsely reuse partial --target handle with --change + --allow-scope: {}",
        false_reuse_1.stdout
    );
    assert_eq!(parse_env(&false_reuse_1)?.verdict, Verdict::Undetermined);

    // `--target` なしで `--change L.place_all` のみのショートカットでも偽再利用せずフォールバックする
    let false_reuse_2 = cli(
        &ws,
        &["solve", "--from", &partial_h, "--change", "L.place_all"],
    );
    let fr2_ev = load_evidence(&ws, parse_env(&false_reuse_2)?.handle.as_deref().unwrap())?;
    assert_eq!(
        fr2_ev.certificates["structural_reuse"]
            .as_obj("sr")?
            .get("reused"),
        Some(&WireJson::Bool(false)),
        "Major-1a: shortcut must NOT reuse partial --target handle"
    );

    // --- Major-1b: 無関係な別エンティティ `Other` があっても連結成分一致により正当な再利用が成功する ---
    let full_out = cli(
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
    assert_eq!(full_out.exit_code, 0, "{}", full_out.stdout);
    let full_h = parse_env(&full_out)?.handle.unwrap();
    let cc_reuse = cli(
        &ws,
        &["solve", "--from", &full_h, "--allow-scope", "sw.g,sw.v"],
    );
    assert_eq!(
        cc_reuse.exit_code, 0,
        "Major-1b: unrelated Other entity must NOT cause spurious targets_mismatch: {}",
        cc_reuse.stdout
    );
    let cc_ev = load_evidence(&ws, parse_env(&cc_reuse)?.handle.as_deref().unwrap())?;
    assert_eq!(
        cc_ev.certificates["structural_reuse"]
            .as_obj("sr")?
            .get("reused"),
        Some(&WireJson::Bool(true))
    );

    // --- Major-2: `goal vc == 5` かつ `allow sw.c = vc` を削った `ch_goal_b` へ偽 `Refuted` を返さない ---
    let ga_out = cli(
        &ws,
        &[
            "solve",
            "--change",
            "L.ch_goal_a",
            "--snapshot",
            "v1",
            "--law-module",
            "L",
            "--optimize",
            "scope",
        ],
    );
    assert_eq!(ga_out.exit_code, 0, "{}", ga_out.stdout);
    let ga_h = parse_env(&ga_out)?.handle.unwrap();
    let gb_direct = cli(
        &ws,
        &[
            "solve",
            "--change",
            "L.ch_goal_b",
            "--snapshot",
            "v1",
            "--law-module",
            "L",
            "--no-cache",
        ],
    );
    assert_eq!(gb_direct.exit_code, 0, "{}", gb_direct.stdout);
    let gb_from = cli(
        &ws,
        &[
            "solve",
            "--from",
            &ga_h,
            "--change",
            "L.ch_goal_b",
            "--snapshot",
            "v1",
            "--law-module",
            "L",
        ],
    );
    assert_eq!(
        gb_from.exit_code, 0,
        "Major-2: ch_goal_b is satisfiable (vc=5 free) and must NOT be falsely refuted: {}",
        gb_from.stdout
    );
    let gb_env = parse_env(&gb_from)?;
    assert_eq!(gb_env.verdict, Verdict::Established);
    let gb_ev = load_evidence(&ws, gb_env.handle.as_deref().unwrap())?;
    assert_eq!(
        gb_ev.certificates["structural_reuse"]
            .as_obj("sr")?
            .get("reused"),
        Some(&WireJson::Bool(false))
    );

    // --- Major-4: `--from <H_fr> --req-dir t1=1 --optimize scope` は黙殺せず exit 64 拒否 ---
    let fr_out = cli(
        &ws,
        &[
            "solve",
            "--change",
            "Lfr.adj",
            "--snapshot",
            "v1",
            "--law-module",
            "Lfr",
            "--future-req",
            "Lfr.req_lin",
            "--req-dir",
            "t1=1",
        ],
    );
    assert_eq!(fr_out.exit_code, 0, "{}", fr_out.stdout);
    let fr_h = parse_env(&fr_out)?.handle.unwrap();
    let conflict_opt = cli(
        &ws,
        &[
            "solve",
            "--from",
            &fr_h,
            "--req-dir",
            "t1=2",
            "--optimize",
            "scope",
        ],
    );
    assert_eq!(
        conflict_opt.exit_code, 64,
        "Major-4: --from --req-dir --optimize scope must fail with exit 64: {}",
        conflict_opt.stdout
    );

    Ok(())
}
