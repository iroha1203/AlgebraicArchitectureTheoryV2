//! Tier 1 機能強化 Issues #8589–#8592（追跡 #8588）E2E 回帰テスト群。

use crate::common;

use archsig_ir::{DomainFindingCode, FindingCode, Severity, Verdict, WireJson, WireJsonExt};
use common::{TRes, TempWs, cli, parse_env};
use std::fs;

#[test]
fn issue_8589_diff_changed_diff_hunks_and_snapshot_header_fanout() -> TRes {
    let ws = TempWs::new("iss8589_diff_hunk")?;
    let mut lines = Vec::new();
    for i in 1..=40 {
        lines.push(format!("line_{i} = {i}"));
    }
    ws.write("src/multi.py", &(lines.join("\n") + "\n"))?;
    ws.write("src/header.py", "MANIFEST = 1\n")?;
    ws.write("src/only_a.py", "A = 10\n")?;

    let schema = r#"
schema S89 version 1 {
  entity PartA "first section" {
    a: Z "value a";
  }
  entity PartB "second section" {
    b: Z "value b";
  }
  entity WithMissing "entity with unobserved field" {
    known_v: Z "observed field";
    unobs_v: Z "missing field";
  }
}
"#;
    let law = r#"
law L89 using S89 {
  invariant required inv_a(x: PartA) { x.a >= 0 }
  invariant required inv_b(y: PartB) { y.b >= 0 }
  invariant required inv_m(m: WithMissing) { m.known_v >= 0 and m.unobs_v >= 0 }
}
"#;
    let map = r#"
archmap M89 using S89 {
  origin o_header observed via static_analysis @ "src/header.py:1-1";
  origin o_a observed via static_analysis @ "src/multi.py:1-5";
  origin o_b observed via static_analysis @ "src/multi.py:30-35";
  origin o_only_a observed via static_analysis @ "src/only_a.py:1-1";

  snapshot v1 by o_header {
    subject pa: PartA by o_a @ "src/multi.py:1-5" {
      a = 1;
    }
    subject pb: PartB by o_b @ "src/multi.py:30-35" {
      b = 2;
    }
    subject wm: WithMissing {
      known_v = 10 by o_only_a @ "src/only_a.py:1-1";
    }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;
    assert_eq!(parse_env(&cli(&ws, &["fmt"]))?.exit_code, 0);
    assert_eq!(parse_env(&cli(&ws, &["lock"]))?.exit_code, 0);

    // 1. 同一ファイル内で L30-35 のみ変更（-U3 コンテキスト付き Unified Diff） -> inv_b のみ影響・inv_a は影響外
    let patch_b = "\
diff --git a/src/multi.py b/src/multi.py
--- a/src/multi.py
+++ b/src/multi.py
@@ -29,7 +29,7 @@
 line_29 = 29
 line_30 = 30
 line_31 = 31
-line_32 = 32
+line_32 = 999
 line_33 = 33
 line_34 = 34
 line_35 = 35
";
    ws.write("b_only.patch", patch_b)?;
    let d_b = parse_env(&cli(
        &ws,
        &["diff", "--impact", "--changed-diff", "b_only.patch"],
    ))?;
    assert_eq!(d_b.exit_code, 0, "diff --changed-diff b_only: {d_b:?}");
    let impacted_b: Vec<&str> = d_b
        .candidates
        .iter()
        .filter(|c| c.kind == "impacted_declaration")
        .map(|c| c.label.as_str())
        .collect();
    assert!(
        impacted_b.contains(&"L89.inv_b"),
        "#8589 L32 hunk must impact L89.inv_b: {impacted_b:?}"
    );
    assert!(
        !impacted_b.contains(&"L89.inv_a"),
        "#8589 L32 hunk must NOT impact L89.inv_a (L1-5): {impacted_b:?}"
    );

    // diff ハンドルが verify --from-diff / plan-obs --test-cases --from-diff へ連鎖すること
    let diff_h = d_b.handle.as_deref().expect("diff handle");
    let base_v = parse_env(&cli(
        &ws,
        &[
            "verify",
            "--snapshot",
            "v1",
            "--target",
            "L89.inv_a",
            "--target",
            "L89.inv_b",
        ],
    ))?;
    assert_eq!(base_v.exit_code, 0);
    let inc_v = parse_env(&cli(
        &ws,
        &[
            "verify",
            "--snapshot",
            "v1",
            "--from-diff",
            diff_h,
            "--baseline",
            base_v.handle.as_deref().expect("base verify handle"),
            "--target",
            "L89.inv_a",
            "--target",
            "L89.inv_b",
        ],
    ))?;
    assert_eq!(inc_v.exit_code, 0, "verify --from-diff chain: {inc_v:?}");
    let tc_v = parse_env(&cli(
        &ws,
        &[
            "plan-obs",
            "--test-cases",
            "--from-diff",
            diff_h,
            "--snapshot",
            "v1",
        ],
    ))?;
    assert_eq!(tc_v.exit_code, 0, "plan-obs --from-diff chain: {tc_v:?}");

    // 2. 同一ファイル内のアンカー外行（L15）のみ変更 -> unmodeled_changed_path、影響宣言 0 件
    let patch_outside = "\
--- a/src/multi.py
+++ b/src/multi.py
@@ -15,1 +15,1 @@
-line_15 = 15
+line_15 = 150
";
    ws.write("outside.patch", patch_outside)?;
    let d_out = parse_env(&cli(
        &ws,
        &["diff", "--impact", "--changed-diff", "outside.patch"],
    ))?;
    assert_eq!(d_out.exit_code, 0);
    assert!(
        d_out.candidates.is_empty(),
        "#8589 outside-anchor hunk must have 0 impacted decls: {:?}",
        d_out.candidates
    );
    assert!(
        d_out
            .findings
            .iter()
            .any(|f| f.code == FindingCode::Domain(DomainFindingCode::UnmodeledChangedPath)),
        "#8589 outside-anchor hunk must emit unmodeled_changed_path: {:?}",
        d_out.findings
    );

    // 3. スナップショット起点 `o_header`（src/header.py）のみ変更しても、`wm` の欠測フィールドや他 subject へ過剰ファンアウトしない
    let d_hdr = parse_env(&cli(
        &ws,
        &["diff", "--impact", "--changed", "src/header.py"],
    ))?;
    assert_eq!(d_hdr.exit_code, 0);
    assert!(
        d_hdr.candidates.is_empty(),
        "#8589 snapshot header origin change must not fan out to subjects with own field origins: {:?}",
        d_hdr.candidates
    );

    // 4. 失敗ケース: --impact なし・重複 stdin・存在しないファイル・NUL バイト・ハンク欠如の不正 diff
    assert_eq!(
        parse_env(&cli(&ws, &["diff", "--changed-diff", "b_only.patch"]))?.exit_code,
        64
    );
    assert_eq!(
        parse_env(&cli(
            &ws,
            &[
                "diff",
                "--impact",
                "--changed-diff",
                "-",
                "--changed-diff",
                "-"
            ]
        ))?
        .exit_code,
        64
    );
    assert_eq!(
        parse_env(&cli(
            &ws,
            &["diff", "--impact", "--changed", "-", "--changed-diff", "-"]
        ))?
        .exit_code,
        64
    );
    assert_eq!(
        parse_env(&cli(
            &ws,
            &["diff", "--impact", "--changed-diff", "nonexistent.patch"]
        ))?
        .exit_code,
        65
    );
    fs::write(
        ws.root.join("nul.patch"),
        b"--- a/x\n+++ b/x\n@@ -1 +1 @@\n\0\n",
    )?;
    assert_eq!(
        parse_env(&cli(
            &ws,
            &["diff", "--impact", "--changed-diff", "nul.patch"]
        ))?
        .exit_code,
        65
    );
    ws.write(
        "no_hunk.patch",
        "diff --git a/src/multi.py b/src/multi.py\n--- a/src/multi.py\n+++ b/src/multi.py\n",
    )?;
    assert_eq!(
        parse_env(&cli(
            &ws,
            &["diff", "--impact", "--changed-diff", "no_hunk.patch"]
        ))?
        .exit_code,
        65
    );
    ws.write("garbage.patch", "just some random non-diff text\n")?;
    assert_eq!(
        parse_env(&cli(
            &ws,
            &["diff", "--impact", "--changed-diff", "garbage.patch"]
        ))?
        .exit_code,
        65
    );
    Ok(())
}

#[test]
fn issue_8590_triage_compare_record_adopt_and_text_candidates() -> TRes {
    let ws = TempWs::new("iss8590_triage_compare")?;
    ws.write("src/csrf.ts", "export const csrf = true;\n")?;
    ws.write("src/jwt.ts", "export const alg = 'RS256';\n")?;

    let schema = r#"
schema S90 version 1 {
  entity CsrfGuard "CSRF middleware behavior" {
    blocks_cross_site: Bool "blocks cross-site JSON POST";
    has_cors_header: Bool "static CORS header present";
  }
  entity JwtConfig "JWT verification config" {
    algo: Text "accepted JWT algorithm";
  }
}
"#;
    let law = r#"
law L90 using S90 {
  invariant required csrf_safe(g: CsrfGuard) {
    g.blocks_cross_site and g.has_cors_header
  }
  invariant required jwt_rs256(j: JwtConfig) {
    j.algo == "RS256"
  }
}
"#;
    let map = r#"
archmap M90 using S90 {
  origin sa_csrf observed via static_analysis @ "src/csrf.ts:1-1";
  origin llm_auditor observed via llm_candidate @ "src/csrf.ts:1-1";
  origin llm_arch observed via llm_candidate @ "src/csrf.ts:1-1";
  origin llm_qa observed via llm_candidate @ "src/csrf.ts:1-1";
  origin sa_jwt observed via static_analysis @ "src/jwt.ts:1-1";
  origin llm_jwt_bad proposed via llm_candidate @ "src/jwt.ts:1-1";

  snapshot obs_auditor by sa_csrf {
    subject g: CsrfGuard by sa_csrf @ "src/csrf.ts:1-1" {
      has_cors_header = true by sa_csrf @ "src/csrf.ts:1-1";
      blocks_cross_site = false by llm_auditor @ "src/csrf.ts:1-1";
    }
    subject j: JwtConfig by sa_jwt @ "src/jwt.ts:1-1" {
      algo = "RS256";
    }
    candidate j.algo = "none" by llm_jwt_bad;
  }

  snapshot obs_arch by sa_csrf {
    subject g: CsrfGuard by sa_csrf @ "src/csrf.ts:1-1" {
      has_cors_header = true by sa_csrf @ "src/csrf.ts:1-1";
      blocks_cross_site = true by llm_arch @ "src/csrf.ts:1-1";
    }
    subject j: JwtConfig by sa_jwt @ "src/jwt.ts:1-1" {
      algo = "RS256";
    }
  }

  snapshot obs_qa by sa_csrf {
    subject g: CsrfGuard by sa_csrf @ "src/csrf.ts:1-1" {
      has_cors_header = true by sa_csrf @ "src/csrf.ts:1-1";
      blocks_cross_site = false by llm_qa @ "src/csrf.ts:1-1";
    }
    subject j: JwtConfig by sa_jwt @ "src/jwt.ts:1-1" {
      algo = "RS256";
    }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;
    assert_eq!(parse_env(&cli(&ws, &["fmt"]))?.exit_code, 0);
    assert_eq!(parse_env(&cli(&ws, &["lock"]))?.exit_code, 0);

    // 1. 全員一致の 2 観測者比較 -> Established (exit 0)
    let cmp_ok = parse_env(&cli(&ws, &["triage", "--compare", "obs_auditor", "obs_qa"]))?;
    assert_eq!(
        cmp_ok.exit_code, 0,
        "agreed observers must pass: {cmp_ok:?}"
    );
    assert_eq!(cmp_ok.verdict, Verdict::Established);

    // 2. 判定反転を含む 3 観測者比較 -> Refuted (exit 1), flips_verdict=true, candidates あり
    let cmp_flip = parse_env(&cli(
        &ws,
        &["triage", "--compare", "obs_auditor", "obs_arch", "obs_qa"],
    ))?;
    assert_eq!(
        cmp_flip.exit_code, 1,
        "disputed observers must refute: {cmp_flip:?}"
    );
    assert_eq!(cmp_flip.verdict, Verdict::Refuted);
    let has_flip_finding = cmp_flip.findings.iter().any(|f| {
        f.detail
            .as_obj("d")
            .ok()
            .and_then(|o| o.get("flips_verdict"))
            == Some(&WireJson::Bool(true))
    });
    assert!(
        has_flip_finding,
        "#8590 triage --compare must flag verdict-flipping disputed slot: {:?}",
        cmp_flip.findings
    );
    assert!(
        !cmp_flip.candidates.is_empty(),
        "#8590 triage --compare must produce adoptable candidates"
    );
    let cmp_handle = cmp_flip.handle.as_deref().expect("triage compare handle");

    // 3. Text 型 candidate の MUS 分離（undetermined にならず Refuted + MUS 返却）
    let tri_text = parse_env(&cli(
        &ws,
        &[
            "triage",
            "--snapshot",
            "obs_auditor",
            "--target",
            "L90.jwt_rs256",
        ],
    ))?;
    assert_eq!(
        tri_text.exit_code, 1,
        "#8590 Text candidate conflict must triage cleanly (not undetermined): {tri_text:?}"
    );
    assert_eq!(tri_text.verdict, Verdict::Refuted);
    assert!(
        tri_text
            .findings
            .iter()
            .any(|f| f.code == FindingCode::Domain(DomainFindingCode::MultisourceConflict)),
        "#8590 Text candidate triage must report MUS conflict: {:?}",
        tri_text.findings
    );

    // 4. record --adopt で人間採択候補を `observed via human_adopted` へ昇格記録 → fmt/lock/verify 整合
    let adopt_out = parse_env(&cli(
        &ws,
        &[
            "record",
            "--map",
            "maps/m.archmap",
            "--adopt",
            &format!("{cmp_handle}#0"),
            "--snapshot",
            "v_adopted",
            "--extends",
            "obs_arch",
            "--origin",
            "human_decided",
        ],
    ))?;
    assert_eq!(
        adopt_out.exit_code, 0,
        "record --adopt failed: {adopt_out:?}"
    );
    assert_eq!(parse_env(&cli(&ws, &["fmt", "--check"]))?.exit_code, 0);
    assert_eq!(parse_env(&cli(&ws, &["lock", "--check"]))?.exit_code, 0);
    // 採択候補 #0 は obs_auditor (blocks_cross_site = false) なので v_adopted は REFUTED へ収束する
    let ver_adopted = parse_env(&cli(&ws, &["verify", "--snapshot", "v_adopted"]))?;
    assert_eq!(ver_adopted.exit_code, 1);
    let map_text = fs::read_to_string(ws.root.join("maps/m.archmap"))?;
    assert!(
        map_text.contains("via human_adopted"),
        "#8590 record --adopt must record `via human_adopted` provenance"
    );

    // 5. 失敗ケース（1 スナップショット・未存在・--aliases 競合・非 triage ハンドル・範囲外 index・改ざん）
    assert_eq!(
        parse_env(&cli(&ws, &["triage", "--compare", "obs_auditor"]))?.exit_code,
        64
    );
    assert_eq!(
        parse_env(&cli(
            &ws,
            &["triage", "--compare", "obs_auditor", "no_such_snap"]
        ))?
        .exit_code,
        65
    );
    assert_eq!(
        parse_env(&cli(
            &ws,
            &[
                "triage",
                "--compare",
                "obs_auditor",
                "obs_arch",
                "--aliases"
            ]
        ))?
        .exit_code,
        64
    );
    let ver_h = ver_adopted.handle.as_deref().expect("verify handle");
    assert_eq!(
        parse_env(&cli(
            &ws,
            &[
                "record",
                "--map",
                "maps/m.archmap",
                "--adopt",
                ver_h,
                "--snapshot",
                "v_bad_adopt",
            ]
        ))?
        .exit_code,
        65
    );
    assert_eq!(
        parse_env(&cli(
            &ws,
            &[
                "record",
                "--map",
                "maps/m.archmap",
                "--adopt",
                &format!("{cmp_handle}#99"),
                "--snapshot",
                "v_bad_adopt2",
            ]
        ))?
        .exit_code,
        65
    );
    // 改ざんされた triage ハンドルを --adopt へ渡した場合は exit 65 で fail-closed 拒否
    let handle_file = ws.root.join(format!(".archsig/store/{cmp_handle}.json"));
    let orig_handle_json = fs::read_to_string(&handle_file)?;
    fs::write(
        &handle_file,
        orig_handle_json.replace("obs_auditor", "tampered_obs"),
    )?;
    assert_eq!(
        parse_env(&cli(
            &ws,
            &[
                "record",
                "--map",
                "maps/m.archmap",
                "--adopt",
                &format!("{cmp_handle}#0"),
                "--snapshot",
                "v_bad_adopt_tampered",
            ]
        ))?
        .exit_code,
        65
    );
    fs::write(&handle_file, orig_handle_json)?;
    Ok(())
}

#[test]
fn issue_8591_verify_include_optional_and_cache_isolation() -> TRes {
    let ws = TempWs::new("iss8591_verify_opt")?;
    ws.write("src/web.py", "HTTP_ONLY = True\nSECURE = False\n")?;

    let schema = r#"
schema S91 version 1 {
  entity WebCfg "web settings" {
    http_only: Bool "HttpOnly cookie flag";
    secure: Bool "Secure cookie flag";
  }
}
"#;
    let law = r#"
law L91 using S91 {
  invariant required req_http_only(w: WebCfg) { w.http_only }
  invariant optional opt_secure(w: WebCfg) { w.secure }
}
"#;
    let map = r#"
archmap M91 using S91 {
  origin sa observed via static_analysis @ "src/web.py:1-2";
  snapshot v_dev by sa {
    subject w1: WebCfg by sa @ "src/web.py:1-2" {
      http_only = true;
      secure = false;
    }
  }
  snapshot v_bad by sa {
    subject w1: WebCfg by sa @ "src/web.py:1-2" {
      http_only = false;
      secure = false;
    }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;
    assert_eq!(parse_env(&cli(&ws, &["fmt"]))?.exit_code, 0);
    assert_eq!(parse_env(&cli(&ws, &["lock"]))?.exit_code, 0);

    // 1. フラグなし: required 全通過 -> exit 0・findings 0 件
    let v_plain = parse_env(&cli(&ws, &["verify", "--snapshot", "v_dev"]))?;
    assert_eq!(v_plain.exit_code, 0);
    assert_eq!(v_plain.verdict, Verdict::Established);
    assert!(v_plain.findings.is_empty());

    // 2. --include-optional: required 全通過＋optional 違反 -> exit 0 維持 + warning finding (role=optional)
    let v_opt = parse_env(&cli(
        &ws,
        &["verify", "--snapshot", "v_dev", "--include-optional"],
    ))?;
    assert_eq!(
        v_opt.exit_code, 0,
        "optional violation must not block exit 0: {v_opt:?}"
    );
    assert_eq!(v_opt.verdict, Verdict::Established);
    assert_eq!(v_opt.findings.len(), 1);
    assert_eq!(v_opt.findings[0].severity, Severity::Warning);
    assert_eq!(
        v_opt.findings[0].detail.as_obj("d")?.get("role"),
        Some(&WireJson::Str("optional".to_owned()))
    );

    // キャッシュ非汚染: 再度フラグなしで実行しても warning が漏れない
    let v_plain_cached = parse_env(&cli(&ws, &["verify", "--snapshot", "v_dev"]))?;
    assert_eq!(v_plain_cached.exit_code, 0);
    assert!(v_plain_cached.findings.is_empty());

    // 3. required 違反 + optional 違反併存 -> exit 1 (Refuted), blocking + warning 両方報告
    let v_both = parse_env(&cli(
        &ws,
        &["verify", "--snapshot", "v_bad", "--include-optional"],
    ))?;
    assert_eq!(v_both.exit_code, 1);
    assert_eq!(v_both.verdict, Verdict::Refuted);
    assert!(
        v_both
            .findings
            .iter()
            .any(|f| f.severity == Severity::Blocking)
    );
    assert!(
        v_both
            .findings
            .iter()
            .any(|f| f.severity == Severity::Warning)
    );

    // 4. --jobs 1 vs --jobs 4 バイト完全決定論
    let j1 = cli(
        &ws,
        &[
            "verify",
            "--snapshot",
            "v_dev",
            "--include-optional",
            "--jobs",
            "1",
            "--no-cache",
        ],
    );
    let j4 = cli(
        &ws,
        &[
            "verify",
            "--snapshot",
            "v_dev",
            "--include-optional",
            "--jobs",
            "4",
            "--no-cache",
        ],
    );
    assert_eq!(j1.exit_code, 0);
    assert_eq!(j1.stdout, j4.stdout);

    // 5. 競合フラグ fail-closed (exit 64)
    assert_eq!(
        parse_env(&cli(&ws, &["verify", "--all-words", "--include-optional"]))?.exit_code,
        64
    );
    assert_eq!(
        parse_env(&cli(
            &ws,
            &["verify", "--closed-scope", "--include-optional"]
        ))?
        .exit_code,
        64
    );
    Ok(())
}

#[test]
fn issue_8592_solve_each_violating_and_minimal_delta_ranking() -> TRes {
    // Part A: 5 サービス中 3 個体同時違反を `--each-violating` で 1 発独立修復 → verify --on / record --on / jobs 決定論
    let ws = TempWs::new("iss8592_each_viol")?;
    ws.write("src/fleet.py", "SERVICES = 5\n")?;
    let schema = r#"
schema Fleet version 1 {
  entity Svc "microservice timeout settings" {
    timeout_ms: Z "timeout budget";
    retries: Z "retry count";
  }
}
"#;
    let law = r#"
law FleetLaw using Fleet {
  invariant required within_sla(s: Svc) {
    s.timeout_ms >= 50 and s.timeout_ms <= 100 and s.retries >= 1 and s.retries <= 3
  }
  change fix_svc(s: Svc, dt: Z, dr: Z) {
    allow s.timeout_ms = s.timeout_ms + dt cost 1;
    allow s.retries = s.retries + dr cost 1;
  }
}
"#;
    let map = r#"
archmap FleetMap using Fleet {
  origin sa observed via static_analysis @ "src/fleet.py:1-1";
  snapshot v1 by sa {
    subject svc_01: Svc by sa @ "src/fleet.py:1-1" { timeout_ms = 80; retries = 2; }
    subject svc_02: Svc by sa @ "src/fleet.py:1-1" { timeout_ms = 200; retries = 2; }
    subject svc_03: Svc by sa @ "src/fleet.py:1-1" { timeout_ms = 60; retries = 1; }
    subject svc_04: Svc by sa @ "src/fleet.py:1-1" { timeout_ms = 10; retries = 5; }
    subject svc_05: Svc by sa @ "src/fleet.py:1-1" { timeout_ms = 90; retries = 0; }
  }
}
"#;
    ws.setup_ws(schema, law, map)?;
    assert_eq!(parse_env(&cli(&ws, &["fmt"]))?.exit_code, 0);
    assert_eq!(parse_env(&cli(&ws, &["lock"]))?.exit_code, 0);

    let s1 = cli(
        &ws,
        &[
            "solve",
            "--change",
            "FleetLaw.fix_svc",
            "--snapshot",
            "v1",
            "--each-violating",
            "--jobs",
            "1",
            "--no-cache",
        ],
    );
    let s4 = cli(
        &ws,
        &[
            "solve",
            "--change",
            "FleetLaw.fix_svc",
            "--snapshot",
            "v1",
            "--each-violating",
            "--jobs",
            "4",
            "--no-cache",
        ],
    );
    let env_s = parse_env(&s1)?;
    assert_eq!(
        env_s.exit_code, 0,
        "--each-violating solve failed: {env_s:?}"
    );
    assert_eq!(env_s.verdict, Verdict::Established);
    assert_eq!(
        s1.stdout, s4.stdout,
        "#8592 --jobs 1 vs 4 must be byte-identical"
    );

    let h = env_s.handle.as_deref().expect("solve handle");
    let exp = parse_env(&cli(&ws, &["explain", &format!("{h}#0")]))?;
    assert_eq!(
        exp.exit_code, 0,
        "explain <h>#0 for --each-violating handle failed: {exp:?}"
    );
    let exp_h = cli(&ws, &["explain", &format!("{h}#0"), "-H"]);
    assert_eq!(exp_h.exit_code, 0);
    assert!(
        exp_h.stdout.contains("svc_02")
            && exp_h.stdout.contains("svc_04")
            && exp_h.stdout.contains("svc_05"),
        "#8592 explain <h>#0 must cover all repaired violating subjects: {}",
        exp_h.stdout
    );

    let v_on = parse_env(&cli(&ws, &["verify", "--on", &format!("{h}#0")]))?;
    assert_eq!(
        v_on.exit_code, 0,
        "verify --on composed handle must pass: {v_on:?}"
    );

    let rec_on = parse_env(&cli(
        &ws,
        &[
            "record",
            "--map",
            "maps/m.archmap",
            "--on",
            &format!("{h}#0"),
            "--snapshot",
            "v_repaired",
        ],
    ))?;
    assert_eq!(
        rec_on.exit_code, 0,
        "record --on composed handle failed: {rec_on:?}"
    );
    assert_eq!(
        parse_env(&cli(&ws, &["verify", "--snapshot", "v_repaired"]))?.exit_code,
        0
    );

    // 競合フラグ（--bind / --why-not / --optimize）および非単一エンティティ change は fail-closed (exit 64)
    assert_eq!(
        parse_env(&cli(
            &ws,
            &[
                "solve",
                "--change",
                "FleetLaw.fix_svc",
                "--snapshot",
                "v1",
                "--each-violating",
                "--bind",
                "s=@v1/svc_02",
            ]
        ))?
        .exit_code,
        64
    );
    assert_eq!(
        parse_env(&cli(
            &ws,
            &[
                "solve",
                "--change",
                "FleetLaw.fix_svc",
                "--snapshot",
                "v1",
                "--each-violating",
                "--optimize",
                "cost",
            ]
        ))?
        .exit_code,
        64
    );
    assert_eq!(
        parse_env(&cli(
            &ws,
            &[
                "solve",
                "--change",
                "FleetLaw.fix_svc",
                "--snapshot",
                "v1",
                "--each-violating",
                "--why-not",
                "svc_02.timeout_ms=80",
            ]
        ))?
        .exit_code,
        64
    );

    // Part B: 結合不変条件がある場合は独立修復後のフル再評価で fail-closed (Refuted, 偽 Established 禁止)
    let ws_coupled = TempWs::new("iss8592_coupled")?;
    ws_coupled.write("src/c.py", "X = 1\n")?;
    let c_schema = r#"
schema Coupled version 1 {
  entity Node "node quota" {
    quota: Z "allocated quota";
  }
}
"#;
    let c_law = r#"
law CoupledLaw using Coupled {
  invariant required min_quota(n: Node) { n.quota >= 60 and n.quota <= 80 }
  invariant required global_cap(a: Node, b: Node) {
    a == b or a.quota + b.quota <= 100
  }
  change bump_quota(n: Node, dq: Z) {
    allow n.quota = n.quota + dq cost 1;
  }
}
"#;
    let c_map = r#"
archmap CoupledMap using Coupled {
  origin sa observed via static_analysis @ "src/c.py:1-1";
  snapshot v1 by sa {
    subject n1: Node by sa @ "src/c.py:1-1" { quota = 40; }
    subject n2: Node by sa @ "src/c.py:1-1" { quota = 40; }
  }
}
"#;
    ws_coupled.setup_ws(c_schema, c_law, c_map)?;
    assert_eq!(parse_env(&cli(&ws_coupled, &["lock"]))?.exit_code, 0);
    let c_res = parse_env(&cli(
        &ws_coupled,
        &[
            "solve",
            "--change",
            "CoupledLaw.bump_quota",
            "--snapshot",
            "v1",
            "--each-violating",
        ],
    ))?;
    assert_eq!(
        c_res.exit_code, 1,
        "#8592 coupled cross-subject violation must be Refuted (not false Established): {c_res:?}"
    );
    assert_eq!(c_res.verdict, Verdict::Refuted);

    // Part C: 混合離散+整数修復の最小デルタ優先ランキング + -H 表示の未変更スロット除外
    let ws_delta = TempWs::new("iss8592_min_delta")?;
    ws_delta.write("src/saas.py", "BILL = 78\n")?;
    let d_schema = r#"
schema Saas version 1 {
  data SubState "subscription state" {
    Trial "trial subscription";
    Active "active paid subscription";
    PastDue "past-due subscription";
  }
  entity Tenant "tenant billing" {
    base_price: Z "base price";
    discount: Z "discount";
    billed: Z "billed total";
    sub_state: SubState "subscription state";
    export_on: Bool "export enabled";
  }
}
"#;
    let d_law = r#"
law SaasLaw using Saas {
  invariant required bill_eq(t: Tenant) {
    t.billed == t.base_price - t.discount and t.discount >= 0 and t.discount <= 25
  }
  invariant required export_active(t: Tenant) {
    (not t.export_on) or (t.sub_state == SubState.Active)
  }
  change repair_tenant(t: Tenant, new_disc: Z, new_billed: Z, new_state: SubState, new_exp: Bool) {
    fix t.base_price;
    allow t.discount = new_disc cost 2;
    allow t.billed = new_billed cost 1;
    allow t.sub_state = new_state cost 2;
    allow t.export_on = new_exp cost 1;
  }
}
"#;
    let d_map = r#"
archmap SaasMap using Saas {
  origin sa observed via static_analysis @ "src/saas.py:1-1";
  snapshot v1 by sa {
    subject acme: Tenant by sa @ "src/saas.py:1-1" {
      base_price = 100;
      discount = 20;
      billed = 78;
      sub_state = SubState.PastDue;
      export_on = true;
    }
  }
}
"#;
    ws_delta.setup_ws(d_schema, d_law, d_map)?;
    let d_lock = parse_env(&cli(&ws_delta, &["lock"]))?;
    assert_eq!(d_lock.exit_code, 0, "d_lock failed: {d_lock:?}");
    let d_sol = parse_env(&cli(
        &ws_delta,
        &[
            "solve",
            "--change",
            "SaasLaw.repair_tenant",
            "--snapshot",
            "v1",
        ],
    ))?;
    assert_eq!(d_sol.exit_code, 0, "minimal delta solve failed: {d_sol:?}");
    let best = &d_sol.candidates[0];
    assert_eq!(
        best.cost.as_deref(),
        Some("2"),
        "#8592 candidate #0 must pick minimal-delta repair (cost 2: billed=80, export_on=false, preserving discount=20 & sub_state=PastDue), got: {best:?}"
    );
    let d_human = cli(
        &ws_delta,
        &[
            "solve",
            "--change",
            "SaasLaw.repair_tenant",
            "--snapshot",
            "v1",
            "-H",
        ],
    );
    assert_eq!(d_human.exit_code, 0);
    let first_changes_line = d_human
        .stdout
        .lines()
        .find(|l| l.contains("changes:"))
        .expect("human output must contain changes: line");
    assert!(
        !first_changes_line.contains("acme.discount="),
        "#8592 -H changes: must omit unchanged allow slot `acme.discount`: {first_changes_line}"
    );
    assert!(
        !first_changes_line.contains("acme.sub_state="),
        "#8592 -H changes: must omit unchanged allow slot `acme.sub_state`: {first_changes_line}"
    );
    Ok(())
}
