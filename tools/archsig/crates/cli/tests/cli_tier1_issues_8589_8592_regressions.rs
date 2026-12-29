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

    // 5. Major-4 回帰: ハンク本文内に `--- ` / `+++ ` を含む削除・追加行があってもヘッダ誤認せず抽出できる
    let patch_triple_dash = "\
--- a/src/multi.py
+++ b/src/multi.py
@@ -31,2 +31,2 @@
--- comment line deleted
+++ comment line added
 line_32 = 32
";
    ws.write("triple_dash.patch", patch_triple_dash)?;
    let d_td = parse_env(&cli(
        &ws,
        &["diff", "--impact", "--changed-diff", "triple_dash.patch"],
    ))?;
    assert_eq!(
        d_td.exit_code, 0,
        "Major-4 hunk body starting with `--- `/`+++ ` must parse cleanly: {d_td:?}"
    );
    let impacted_td: Vec<&str> = d_td
        .candidates
        .iter()
        .filter(|c| c.kind == "impacted_declaration")
        .map(|c| c.label.as_str())
        .collect();
    assert!(impacted_td.contains(&"L89.inv_b"), "{impacted_td:?}");
    assert!(!impacted_td.contains(&"L89.inv_a"), "{impacted_td:?}");

    // 6. ファイル削除ハンク (`+++ /dev/null`) はファイル全体影響として L89.inv_a / inv_b 両方を拾う
    let patch_del = "\
--- a/src/multi.py
+++ /dev/null
@@ -1,2 +0,0 @@
-line_1 = 1
-line_2 = 2
";
    ws.write("delete_file.patch", patch_del)?;
    let d_del = parse_env(&cli(
        &ws,
        &["diff", "--impact", "--changed-diff", "delete_file.patch"],
    ))?;
    assert_eq!(d_del.exit_code, 0, "file deletion diff failed: {d_del:?}");
    let impacted_del: Vec<&str> = d_del
        .candidates
        .iter()
        .filter(|c| c.kind == "impacted_declaration")
        .map(|c| c.label.as_str())
        .collect();
    assert!(
        impacted_del.contains(&"L89.inv_a") && impacted_del.contains(&"L89.inv_b"),
        "file deletion must impact all declarations anchored in deleted file: {impacted_del:?}"
    );
    assert!(
        !d_del
            .findings
            .iter()
            .any(|f| f.code == FindingCode::Domain(DomainFindingCode::UnmodeledChangedPath)),
        "R4 Major-1 file deletion must NOT emit phantom unmodeled_changed_path (`:1-2`): {:?}",
        d_del.findings
    );

    // 7. Major-4 回帰: plain diff で 1 ファイル目にハンク欠如＋2 ファイル目ありの不正入力を fail-closed 拒否
    ws.write(
        "plain_hunkless_first.patch",
        "--- a/src/header.py\n+++ b/src/header.py\n--- a/src/multi.py\n+++ b/src/multi.py\n@@ -32,1 +32,1 @@\n-line_32 = 32\n+line_32 = 33\n",
    )?;
    assert_eq!(
        parse_env(&cli(
            &ws,
            &[
                "diff",
                "--impact",
                "--changed-diff",
                "plain_hunkless_first.patch"
            ]
        ))?
        .exit_code,
        65
    );

    // 8. Major-3 回帰: 同一ファイルに重なりアンカー (1-20, 15-35) や `:file` アンカーが併存しても推移展開で非重なり宣言へ誤波及しない
    let ws_ov = TempWs::new("iss8589_non_transitive")?;
    let mut ov_lines = Vec::new();
    for i in 1..=40 {
        ov_lines.push(format!("v{i} = {i}"));
    }
    ws_ov.write("src/ov.py", &(ov_lines.join("\n") + "\n"))?;
    let ov_schema = r#"
schema OvSch version 1 {
  entity SegA "1-20" { a: Z "a"; }
  entity SegB "15-35" { b: Z "b"; }
  entity SegFile "whole file" { f: Z "f"; }
}
"#;
    let ov_law = r#"
law OvLaw using OvSch {
  invariant required inv_a(x: SegA) { x.a >= 0 }
  invariant required inv_b(y: SegB) { y.b >= 0 }
  invariant required inv_f(z: SegFile) { z.f >= 0 }
}
"#;
    let ov_map = r#"
archmap OvMap using OvSch {
  origin oa observed via static_analysis @ "src/ov.py:1-20";
  origin ob observed via static_analysis @ "src/ov.py:15-35";
  origin ofile observed via static_analysis @ "src/ov.py";
  snapshot v1 by ofile {
    subject sa: SegA by oa @ "src/ov.py:1-20" { a = 1; }
    subject sb: SegB by ob @ "src/ov.py:15-35" { b = 2; }
    subject sf: SegFile by ofile @ "src/ov.py" { f = 3; }
  }
}
"#;
    ws_ov.setup_ws(ov_schema, ov_law, ov_map)?;
    assert_eq!(parse_env(&cli(&ws_ov, &["lock"]))?.exit_code, 0);
    ws_ov.write(
        "line30.patch",
        "--- a/src/ov.py\n+++ b/src/ov.py\n@@ -30,1 +30,1 @@\n-v30 = 30\n+v30 = 300\n",
    )?;
    let d_ov = parse_env(&cli(
        &ws_ov,
        &["diff", "--impact", "--changed-diff", "line30.patch"],
    ))?;
    assert_eq!(d_ov.exit_code, 0);
    let impacted_ov: Vec<&str> = d_ov
        .candidates
        .iter()
        .filter(|c| c.kind == "impacted_declaration")
        .map(|c| c.label.as_str())
        .collect();
    assert!(
        impacted_ov.contains(&"OvLaw.inv_b") && impacted_ov.contains(&"OvLaw.inv_f"),
        "line 30 must impact 15-35 and :file anchors: {impacted_ov:?}"
    );
    assert!(
        !impacted_ov.contains(&"OvLaw.inv_a"),
        "Major-3 non-transitive check: line 30 must NOT leak transitively into 1-20 anchor OvLaw.inv_a: {impacted_ov:?}"
    );

    // 9. R2 Major-1 回帰: 前半の行数挿入シフト後に旧 32 行目へ純挿入した diff でも変更前ロック済みアンカー L30-35 を取りこぼさない
    let patch_shifted_ins = "\
--- a/src/multi.py
+++ b/src/multi.py
@@ -15,0 +16,10 @@
+ins1 = 1
+ins2 = 2
+ins3 = 3
+ins4 = 4
+ins5 = 5
+ins6 = 6
+ins7 = 7
+ins8 = 8
+ins9 = 9
+ins10 = 10
@@ -32,0 +43,1 @@
+ins_in_b = 42
";
    ws.write("shifted_ins.patch", patch_shifted_ins)?;
    let d_si = parse_env(&cli(
        &ws,
        &["diff", "--impact", "--changed-diff", "shifted_ins.patch"],
    ))?;
    assert_eq!(d_si.exit_code, 0, "shifted insertion diff failed: {d_si:?}");
    let impacted_si: Vec<&str> = d_si
        .candidates
        .iter()
        .filter(|c| c.kind == "impacted_declaration")
        .map(|c| c.label.as_str())
        .collect();
    assert!(
        impacted_si.contains(&"L89.inv_b"),
        "R2 Major-1 shifted pure insertion must still impact pre-edit anchor L89.inv_b (30-35): {impacted_si:?}"
    );
    assert!(
        !impacted_si.contains(&"L89.inv_a"),
        "R2 Major-1 shifted pure insertion must NOT impact L89.inv_a (1-5): {impacted_si:?}"
    );

    // 10. R2 Major-2 回帰: (a) リネーム＋編集 diff で旧パスアンカーを取りこぼさない、(b) `+++` 欠落 diff を exit 65 で拒否
    let patch_rename = "\
diff --git a/src/multi.py b/src/multi_renamed.py
similarity index 90%
rename from src/multi.py
rename to src/multi_renamed.py
--- a/src/multi.py
+++ b/src/multi_renamed.py
@@ -32,1 +32,1 @@
-line_32 = 32
+line_32 = 999
";
    ws.write("rename.patch", patch_rename)?;
    let d_ren = parse_env(&cli(
        &ws,
        &["diff", "--impact", "--changed-diff", "rename.patch"],
    ))?;
    assert_eq!(d_ren.exit_code, 0, "rename diff failed: {d_ren:?}");
    let impacted_ren: Vec<&str> = d_ren
        .candidates
        .iter()
        .filter(|c| c.kind == "impacted_declaration")
        .map(|c| c.label.as_str())
        .collect();
    assert!(
        impacted_ren.contains(&"L89.inv_a") && impacted_ren.contains(&"L89.inv_b"),
        "R2 Major-2 rename diff must impact declarations anchored on old path: {impacted_ren:?}"
    );
    ws.write(
        "missing_plus_header.patch",
        "--- a/src/multi.py\n@@ -32,1 +32,1 @@\n-line_32 = 32\n+line_32 = 999\n",
    )?;
    assert_eq!(
        parse_env(&cli(
            &ws,
            &[
                "diff",
                "--impact",
                "--changed-diff",
                "missing_plus_header.patch"
            ]
        ))?
        .exit_code,
        65,
        "R2 Major-2 diff missing `+++` header must fail-closed with exit 65"
    );

    // 11. R7 Minor-2 回帰: `v2 extends v1 by o_h2 { update wm { known_v = 20 by o_a; } }` で
    // 親ヘッダ起点 `o_h1` のファイル変更が `v2.wm` の Missing スロットへ過剰ファンアウトしない
    let ws_ext = TempWs::new("iss8589_r7_extends_fanout")?;
    ws_ext.write("src/h1.py", "H1 = 1\n")?;
    ws_ext.write("src/h2.py", "H2 = 2\n")?;
    ws_ext.write("src/field_a.py", "FA = 10\n")?;
    let ext_schema = r#"
schema ExtSch version 1 {
  entity WithMissing "entity with missing slot" {
    known_v: Z "known field";
    miss_v: Z "missing field";
  }
}
"#;
    let ext_law = r#"
law ExtLaw using ExtSch {
  invariant required inv_miss(w: WithMissing) { w.miss_v >= 0 }
}
"#;
    let ext_map = r#"
archmap ExtMap using ExtSch {
  origin o_h1 observed via static_analysis @ "src/h1.py:1-1";
  origin o_h2 observed via static_analysis @ "src/h2.py:1-1";
  origin o_a observed via static_analysis @ "src/field_a.py:1-1";
  snapshot v1 by o_h1 {
    subject wm: WithMissing {
      known_v = 10 by o_a;
    }
  }
  snapshot v2 extends v1 by o_h2 {
    update wm {
      known_v = 20 by o_a;
    }
  }
}
"#;
    ws_ext.setup_ws(ext_schema, ext_law, ext_map)?;
    assert_eq!(parse_env(&cli(&ws_ext, &["lock"]))?.exit_code, 0);
    let d_h1 = parse_env(&cli(
        &ws_ext,
        &["diff", "--impact", "--changed", "src/h1.py"],
    ))?;
    assert_eq!(d_h1.exit_code, 0);
    let impacted_h1: Vec<&str> = d_h1
        .candidates
        .iter()
        .filter(|c| c.kind == "impacted_declaration")
        .map(|c| c.label.as_str())
        .collect();
    assert!(
        !impacted_h1.contains(&"ExtLaw.inv_miss"),
        "R7 Minor-2 parent header `src/h1.py` must NOT fanout to updated child subject Missing slot: {impacted_h1:?}"
    );
    let d_fa = parse_env(&cli(
        &ws_ext,
        &["diff", "--impact", "--changed", "src/field_a.py"],
    ))?;
    assert_eq!(d_fa.exit_code, 0);
    let impacted_fa: Vec<&str> = d_fa
        .candidates
        .iter()
        .filter(|c| c.kind == "impacted_declaration")
        .map(|c| c.label.as_str())
        .collect();
    assert!(
        impacted_fa.contains(&"ExtLaw.inv_miss"),
        "R7 Minor-2 explicit field anchor `src/field_a.py` must impact ExtLaw.inv_miss: {impacted_fa:?}"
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

    // 6. Minor-1 回帰: 通常 triage（非 --compare）ハンドルから `--extends` 省略で record --adopt でき、競合 candidate が除去される
    let tri_text_fresh = parse_env(&cli(
        &ws,
        &[
            "triage",
            "--snapshot",
            "obs_auditor",
            "--target",
            "L90.jwt_rs256",
        ],
    ))?;
    assert_eq!(tri_text_fresh.exit_code, 1);
    let tri_text_h = tri_text_fresh
        .handle
        .as_deref()
        .expect("triage text handle");
    let adopt_normal = parse_env(&cli(
        &ws,
        &[
            "record",
            "--map",
            "maps/m.archmap",
            "--adopt",
            &format!("{tri_text_h}#0"),
            "--snapshot",
            "v_text_adopted",
            "--origin",
            "human_jwt_ok",
        ],
    ))?;
    assert_eq!(
        adopt_normal.exit_code, 0,
        "Minor-1 record --adopt without --extends must inherit base snapshot: {adopt_normal:?}"
    );
    assert_eq!(parse_env(&cli(&ws, &["fmt", "--check"]))?.exit_code, 0);
    assert_eq!(parse_env(&cli(&ws, &["lock", "--check"]))?.exit_code, 0);
    assert_eq!(
        parse_env(&cli(
            &ws,
            &[
                "verify",
                "--snapshot",
                "v_text_adopted",
                "--target",
                "L90.jwt_rs256"
            ]
        ))?
        .exit_code,
        0
    );

    // 7. Major-2 回帰: 同一 subject 上の 2 つの Text 候補フィールド比較 `c.primary == c.backup` で
    //    座標別 text_codecs のインデックス番号誤等置（偽 Established / 偽 Refuted）を起こさないこと
    let ws_t2 = TempWs::new("iss8590_two_text_eq")?;
    ws_t2.write("src/pair.ts", "export const P = 'beta';\n")?;
    let t2_schema = r#"
schema TwoText version 1 {
  entity Pair "two text fields" {
    primary: Text "primary alg";
    backup: Text "backup alg";
  }
}
"#;
    let t2_law = r#"
law TwoTextLaw using TwoText {
  invariant required same_alg(p: Pair) { p.primary == p.backup }
}
"#;
    let t2_map = r#"
archmap TwoTextMap using TwoText {
  origin sa observed via static_analysis @ "src/pair.ts:1-1";
  origin llm1 proposed via llm_candidate @ "src/pair.ts:1-1";
  origin llm2 proposed via llm_candidate @ "src/pair.ts:1-1";
  snapshot s_mismatch by sa {
    subject p: Pair by sa @ "src/pair.ts:1-1" {
      primary = "alpha";
      backup = "beta";
    }
    candidate p.primary = "beta" by llm1;
    candidate p.backup = "gamma" by llm2;
  }
}
"#;
    ws_t2.setup_ws(t2_schema, t2_law, t2_map)?;
    assert_eq!(parse_env(&cli(&ws_t2, &["lock"]))?.exit_code, 0);
    // primary codec: ["alpha"->0, "beta"->1], backup codec: ["beta"->0, "gamma"->1]
    // もしインデックス 0==0 を誤等置すると (alpha, beta) が偽 Established になるが、正しくは Refuted (conflict) でなければならない
    let tri_t2 = parse_env(&cli(&ws_t2, &["triage", "--snapshot", "s_mismatch"]))?;
    assert_eq!(
        tri_t2.exit_code, 1,
        "Major-2 two-Text equality must NOT falsely establish (alpha[0] == beta[0]): {tri_t2:?}"
    );
    assert_eq!(tri_t2.verdict, Verdict::Refuted);

    // 8. Major-5 回帰: `triage --compare S1 S2 --locked` で 2 番目スナップショットのソースが陳腐化していれば exit 65 で拒否
    let ws_lk = TempWs::new("iss8590_compare_locked")?;
    ws_lk.write("src/a.ts", "export const A = 1;\n")?;
    ws_lk.write("src/b.ts", "export const B = 1;\n")?;
    let lk_schema = r#"
schema LkSch version 1 {
  entity Flag "flag" { ok: Bool "ok"; }
}
"#;
    let lk_law = r#"
law LkLaw using LkSch {
  invariant required is_ok(f: Flag) { f.ok }
}
"#;
    let lk_map = r#"
archmap LkMap using LkSch {
  origin oa observed via static_analysis @ "src/a.ts:1-1";
  origin ob observed via static_analysis @ "src/b.ts:1-1";
  snapshot s1 by oa {
    subject f: Flag by oa @ "src/a.ts:1-1" { ok = true; }
  }
  snapshot s2 by ob {
    subject f: Flag by ob @ "src/b.ts:1-1" { ok = true; }
  }
  snapshot s_missing by oa {
    subject f: Flag by oa @ "src/a.ts:1-1" {}
  }
}
"#;
    ws_lk.setup_ws(lk_schema, lk_law, lk_map)?;
    assert_eq!(parse_env(&cli(&ws_lk, &["lock"]))?.exit_code, 0);
    // Minor-2 回帰: Established (s1) vs Undetermined (s_missing) でも flips_verdict=true を検出する
    let cmp_eu = parse_env(&cli(&ws_lk, &["triage", "--compare", "s1", "s_missing"]))?;
    assert_eq!(
        cmp_eu.exit_code, 1,
        "Established vs Undetermined must refute"
    );
    assert!(
        cmp_eu.findings.iter().any(|f| {
            f.detail
                .as_obj("d")
                .ok()
                .and_then(|o| o.get("flips_verdict"))
                == Some(&WireJson::Bool(true))
        }),
        "Minor-2 Established vs Undetermined must set flips_verdict=true: {:?}",
        cmp_eu.findings
    );
    // s2 側の src/b.ts のみを改変して --locked 実行 -> exit 65
    ws_lk.write("src/b.ts", "export const B = 999;\n")?;
    assert_eq!(
        parse_env(&cli(
            &ws_lk,
            &["--locked", "triage", "--compare", "s1", "s2"]
        ))?
        .exit_code,
        65,
        "Major-5 --locked must detect staleness in second compared snapshot"
    );

    // 9. R2 Minor-4 回帰: 3 観測者でスロット別多数決が単一観測者と異なる合成多数決候補を生成するケース
    let ws_maj3 = TempWs::new("iss8590_majority_synth")?;
    ws_maj3.write("src/m3.ts", "export const M3 = 1;\n")?;
    let maj3_schema = r#"
schema Maj3 version 1 {
  entity Tri "three slots" {
    a: Bool "a";
    b: Bool "b";
    c: Bool "c";
  }
}
"#;
    let maj3_law = r#"
law Maj3Law using Maj3 {
  invariant required all_ok(t: Tri) { t.a and t.b and t.c }
}
"#;
    let maj3_map = r#"
archmap Maj3Map using Maj3 {
  origin o1 observed via llm_candidate @ "src/m3.ts:1-1";
  origin o2 observed via llm_candidate @ "src/m3.ts:1-1";
  origin o3 observed via llm_candidate @ "src/m3.ts:1-1";
  snapshot obs1 by o1 { subject t: Tri by o1 @ "src/m3.ts:1-1" { a = true; b = true; c = false; } }
  snapshot obs2 by o2 { subject t: Tri by o2 @ "src/m3.ts:1-1" { a = true; b = false; c = true; } }
  snapshot obs3 by o3 { subject t: Tri by o3 @ "src/m3.ts:1-1" { a = false; b = true; c = true; } }
}
"#;
    ws_maj3.setup_ws(maj3_schema, maj3_law, maj3_map)?;
    assert_eq!(parse_env(&cli(&ws_maj3, &["lock"]))?.exit_code, 0);
    // 多数決は (T, T, T) で、どの単一観測者 (T,T,F)/(T,F,T)/(F,T,T) とも異なる合成多数決候補が生成される
    let cmp_m3 = parse_env(&cli(
        &ws_maj3,
        &["triage", "--compare", "obs1", "obs2", "obs3"],
    ))?;
    assert_eq!(cmp_m3.exit_code, 1);
    assert!(
        cmp_m3
            .candidates
            .iter()
            .any(|c| c.label.contains("majority")),
        "R2 Minor-4 3-observer synthesized majority candidate must be emitted: {:?}",
        cmp_m3.candidates
    );
    // R3 Minor-6 回帰: `-H` 出力に triage --compare の `WireJson::Obj` 形式 `assignments:` が表示される
    let cmp_m3_h = cli(
        &ws_maj3,
        &["triage", "--compare", "obs1", "obs2", "obs3", "-H"],
    );
    assert_eq!(cmp_m3_h.exit_code, 1);
    assert!(
        cmp_m3_h.stdout.contains("assignments:") && cmp_m3_h.stdout.contains("t.a=true"),
        "R3 Minor-6 -H must display triage --compare assignments: {}",
        cmp_m3_h.stdout
    );

    // 10. R3 Major-1 回帰: open_domain の `complete` 宣言差で verify 判定が反転するスナップショット比較で
    //     偽 Established を返さず Refuted + observer_completeness_disagreement を報告すること
    let ws_od = TempWs::new("iss8590_compare_open_domain")?;
    ws_od.write("src/od.ts", "export const OK = true;\n")?;
    let od_schema = r#"
schema Od90 version 1 {
  entity Node "node" { ok: Bool "ok"; }
}
"#;
    let od_law = r#"
law Od90Law using Od90 {
  invariant required all_nodes_ok() { forall n: Node . n.ok }
}
"#;
    let od_map = r#"
archmap Od90Map using Od90 {
  origin sa observed via static_analysis @ "src/od.ts:1-1";
  snapshot s_complete by sa {
    subject n1: Node by sa @ "src/od.ts:1-1" { ok = true; }
    complete Node by sa;
  }
  snapshot s_incomplete by sa {
    subject n1: Node by sa @ "src/od.ts:1-1" { ok = true; }
  }
}
"#;
    ws_od.setup_ws(od_schema, od_law, od_map)?;
    assert_eq!(parse_env(&cli(&ws_od, &["lock"]))?.exit_code, 0);
    let cmp_od = parse_env(&cli(
        &ws_od,
        &["triage", "--compare", "s_complete", "s_incomplete"],
    ))?;
    assert_eq!(
        cmp_od.exit_code, 1,
        "R3 Major-1 open_domain complete divergence must NOT return false Established: {cmp_od:?}"
    );
    assert!(
        !cmp_od.findings.is_empty(),
        "R3 Major-1 Refuted compare must always emit diagnostic findings: {cmp_od:?}"
    );

    // 11. R4 Major-2 回帰: verify_outcomes (`invariants[*].qname`) の正確な読み取りにより、
    //     inv_a は両スナップショット Established・inv_b のみ Undetermined↔Established のとき
    //     inv_a 側分裂スロットが偽 `flips_verdict: true` にならず、inv_b 側のみ `true` となること
    let ws_fv = TempWs::new("iss8590_flips_verdict_precision")?;
    ws_fv.write("src/fv.ts", "export const X = 1;\n")?;
    let fv_schema = r#"
schema Fv90 version 1 {
  entity Alpha "alpha" { a: Z "a"; }
  entity Beta "beta" { b: Bool "b"; }
}
"#;
    let fv_law = r#"
law Fv90Law using Fv90 {
  invariant required inv_a(x: Alpha) { x.a >= 0 }
  invariant required inv_b(y: Beta) { y.b }
}
"#;
    let fv_map = r#"
archmap Fv90Map using Fv90 {
  origin sa observed via static_analysis @ "src/fv.ts:1-1";
  snapshot s_undef by sa {
    subject ax: Alpha by sa @ "src/fv.ts:1-1" { a = 1; }
    subject by_: Beta by sa @ "src/fv.ts:1-1" {}
  }
  snapshot s_ok by sa {
    subject ax: Alpha by sa @ "src/fv.ts:1-1" { a = 2; }
    subject by_: Beta by sa @ "src/fv.ts:1-1" { b = true; }
  }
}
"#;
    ws_fv.setup_ws(fv_schema, fv_law, fv_map)?;
    assert_eq!(parse_env(&cli(&ws_fv, &["lock"]))?.exit_code, 0);
    let cmp_fv = parse_env(&cli(&ws_fv, &["triage", "--compare", "s_undef", "s_ok"]))?;
    assert_eq!(cmp_fv.exit_code, 1);
    let fv_for = |field: &str| -> Option<bool> {
        cmp_fv.findings.iter().find_map(|f| {
            let obj = f.detail.as_obj("d").ok()?;
            if obj.get("field") == Some(&WireJson::Str(field.to_owned())) {
                match obj.get("flips_verdict") {
                    Some(WireJson::Bool(b)) => Some(*b),
                    _ => None,
                }
            } else {
                None
            }
        })
    };
    assert_eq!(
        fv_for("b"),
        Some(true),
        "R4 Major-2 Beta.b causes Undetermined↔Established flip and must be flips_verdict=true: {:?}",
        cmp_fv.findings
    );
    assert_eq!(
        fv_for("a"),
        Some(false),
        "R4 Major-2 Alpha.a is Established in both snapshots and must NOT be false flips_verdict=true: {:?}",
        cmp_fv.findings
    );

    // 12. R5 Major-1 回帰: `--target` で絞り込んだ triage の minimal_support.payload.assignments に
    //     非対象スロットの候補が混入せず、record --adopt が未審査の llm_candidate 既知値を昇格しないこと
    let ws_scope = TempWs::new("iss8590_triage_target_scope")?;
    ws_scope.write("src/sc.ts", "export const X = 1;\n")?;
    let sc_schema = r#"
schema Sc90 version 1 {
  entity Jwt "jwt" { algo: Text "alg"; }
  entity Port "port" { num: Z "port number"; }
}
"#;
    let sc_law = r#"
law Sc90Law using Sc90 {
  invariant required jwt_ok(j: Jwt) { j.algo == "RS256" }
  invariant required port_ok(p: Port) { p.num == 443 }
}
"#;
    let sc_map = r#"
archmap Sc90Map using Sc90 {
  origin sa observed via static_analysis @ "src/sc.ts:1-1";
  origin llm_obs observed via llm_candidate @ "src/sc.ts:1-1";
  origin llm_prop proposed via llm_candidate @ "src/sc.ts:1-1";
  origin sa_prop proposed via static_analysis @ "src/sc.ts:1-1";
  snapshot v1 by sa {
    subject j: Jwt by sa @ "src/sc.ts:1-1" { algo = "RS256"; }
    subject p: Port by llm_obs @ "src/sc.ts:1-1" { num = 80; }
    candidate j.algo = "none" by llm_prop;
    candidate p.num = 443 by sa_prop;
  }
}
"#;
    ws_scope.setup_ws(sc_schema, sc_law, sc_map)?;
    assert_eq!(parse_env(&cli(&ws_scope, &["fmt"]))?.exit_code, 0);
    assert_eq!(parse_env(&cli(&ws_scope, &["lock"]))?.exit_code, 0);
    let sc_tri = parse_env(&cli(
        &ws_scope,
        &["triage", "--snapshot", "v1", "--target", "Sc90Law.jwt_ok"],
    ))?;
    assert_eq!(sc_tri.exit_code, 1);
    let sc_assigns = sc_tri.candidates[0]
        .payload
        .as_obj("p")?
        .get("assignments")
        .and_then(|v| v.as_obj("a").ok())
        .expect("assignments obj");
    assert!(
        sc_assigns.contains_key("j.algo"),
        "target slot j.algo must be present: {sc_assigns:?}"
    );
    assert!(
        !sc_assigns.contains_key("p.num"),
        "R5 Major-1 non-target slot p.num must NOT leak into minimal_support assignments: {sc_assigns:?}"
    );

    // 13. R8 Major-1 回帰:
    //     (a) `@obs1/s1` vs `@obs2/s1`（自己スナップショット Ref）と Set 要素順違いは意味同値で Established (exit 0)
    //     (b) 3 観測者 Ref 多数決（`@obs1/s1`, `@obs2/s1`, `@obs3/s2`）が 2 対 1 で過半数候補を生成する
    //     (c) `record --adopt` で採用した新スナップショット `v_adopted` に旧スナップショット `@obs1/s1` 参照が漏洩しない
    let ws_r8 = TempWs::new("iss8590_r8_ref_set_semantic_compare")?;
    ws_r8.write("src/r8.ts", "export const R8 = 1;\n")?;
    let r8_schema = r#"
schema R8Sch version 1 {
  entity Node "target node" {
    healthy: Bool "node healthy";
  }
  entity Router "router" {
    target: Ref<Node> "active backend";
    tags: Set<Text> "routing tags";
    weight: Z "weight";
  }
}
"#;
    let r8_law = r#"
law R8Law using R8Sch {
  invariant required route_healthy(r: Router) {
    r.target.healthy and r.weight >= 1
  }
}
"#;
    let r8_map = r#"
archmap R8Map using R8Sch {
  origin sa observed via static_analysis @ "src/r8.ts:1-1";
  snapshot obs1 by sa {
    subject s1: Node by sa @ "src/r8.ts:1-1" { healthy = true; }
    subject s2: Node by sa @ "src/r8.ts:1-1" { healthy = false; }
    subject rt: Router by sa @ "src/r8.ts:1-1" {
      target = @obs1/s1;
      tags = {"a", "b"};
      weight = 1;
    }
  }
  snapshot obs2 by sa {
    subject s1: Node by sa @ "src/r8.ts:1-1" { healthy = true; }
    subject s2: Node by sa @ "src/r8.ts:1-1" { healthy = false; }
    subject rt: Router by sa @ "src/r8.ts:1-1" {
      target = @obs2/s1;
      tags = {"b", "a"};
      weight = 1;
    }
  }
  snapshot obs3 by sa {
    subject s1: Node by sa @ "src/r8.ts:1-1" { healthy = true; }
    subject s2: Node by sa @ "src/r8.ts:1-1" { healthy = false; }
    subject rt: Router by sa @ "src/r8.ts:1-1" {
      target = @obs3/s2;
      tags = {"a", "b"};
      weight = 1;
    }
  }
  snapshot obs4 by sa {
    subject s1: Node by sa @ "src/r8.ts:1-1" { healthy = true; }
    subject s2: Node by sa @ "src/r8.ts:1-1" { healthy = false; }
    subject rt: Router by sa @ "src/r8.ts:1-1" {
      target = @obs4/s1;
      tags = {"only_x"};
      weight = 1;
    }
  }
  snapshot obs5 by sa {
    subject s1: Node by sa @ "src/r8.ts:1-1" { healthy = true; }
    subject s2: Node by sa @ "src/r8.ts:1-1" { healthy = false; }
    subject rt: Router by sa @ "src/r8.ts:1-1" {
      target = @obs5/s1;
      tags = {"b", "a"};
      weight = 2;
    }
  }
}
"#;
    ws_r8.setup_ws(r8_schema, r8_law, r8_map)?;
    assert_eq!(parse_env(&cli(&ws_r8, &["lock"]))?.exit_code, 0);
    // (a) obs1 vs obs2: `@obs1/s1` == `@obs2/s1` かつ `{"a","b"}` == `{"b","a"}` -> Established (exit 0)
    let cmp_eq = parse_env(&cli(&ws_r8, &["triage", "--compare", "obs1", "obs2"]))?;
    assert_eq!(
        cmp_eq.exit_code, 0,
        "R8 Major-1 self-snapshot Ref and Set order must be semantically equal (exit 0): {cmp_eq:?}"
    );
    assert_eq!(cmp_eq.verdict, Verdict::Established);

    // (b) 意味重複排除: obs1 (`@obs1/s1`) + obs2 (`@obs2/s1`) vs obs3 (`@obs3/s2`) -> 2 候補
    let cmp_dedup = parse_env(&cli(
        &ws_r8,
        &["triage", "--compare", "obs1", "obs2", "obs3"],
    ))?;
    assert_eq!(cmp_dedup.exit_code, 1);
    assert_eq!(
        cmp_dedup.candidates.len(),
        2,
        "obs1 & obs2 must deduplicate as semantically identical Ref candidate, leaving 2 candidates: {:?}",
        cmp_dedup.candidates
    );
    // (c) 3 観測者多数決合成: obs4=(s1,{"only_x"},1), obs5=(s1,{"b","a"},2), obs3=(s2,{"a","b"},1)
    //     -> majority_vote=(s1,{"a","b"},1) が既存 3 観測者のいずれとも異なる第 4 候補として生成される
    let cmp_maj = parse_env(&cli(
        &ws_r8,
        &["triage", "--compare", "obs4", "obs5", "obs3"],
    ))?;
    assert_eq!(cmp_maj.exit_code, 1);
    assert!(
        cmp_maj.candidates.iter().any(|c| {
            c.payload.as_obj("p").ok().and_then(|p| p.get("consensus"))
                == Some(&WireJson::Str("majority_vote".to_owned()))
        }),
        "R8 Major-1 3-observer Ref+Set majority_vote candidate must be synthesized: {:?}",
        cmp_maj.candidates
    );
    let r8_maj_idx = cmp_maj
        .candidates
        .iter()
        .position(|c| {
            c.payload.as_obj("p").ok().and_then(|p| p.get("consensus"))
                == Some(&WireJson::Str("majority_vote".to_owned()))
        })
        .expect("majority_vote index");
    let r8_h = cmp_maj
        .handle
        .as_deref()
        .expect("r8 triage compare majority handle");

    // (d) `record --adopt` 時に旧スナップショット `@obs4/s1` ではなく自己参照 `s1` として記録される
    let adopt_r8 = parse_env(&cli(
        &ws_r8,
        &[
            "record",
            "--map",
            "maps/m.archmap",
            "--adopt",
            &format!("{r8_h}#{r8_maj_idx}"),
            "--snapshot",
            "v_adopted",
            "--extends",
            "obs3",
            "--origin",
            "human_r8",
        ],
    ))?;
    assert_eq!(
        adopt_r8.exit_code, 0,
        "record --adopt for Ref candidate failed: {adopt_r8:?}"
    );
    let map_after_r8 = fs::read_to_string(ws_r8.root.join("maps/m.archmap"))?;
    let adopted_section = map_after_r8
        .split("snapshot v_adopted")
        .nth(1)
        .expect("v_adopted section must exist");
    assert!(
        !adopted_section.contains("@obs4/")
            && !adopted_section.contains("@obs5/")
            && !adopted_section.contains("@obs3/")
            && adopted_section.contains("target = s1"),
        "R8 Major-1 record --adopt must write self-snapshot ref `target = s1` without leaking `@obs*/`:\n{adopted_section}"
    );
    let ver_r8_adopted = parse_env(&cli(&ws_r8, &["verify", "--snapshot", "v_adopted"]))?;
    assert_eq!(
        ver_r8_adopted.exit_code, 0,
        "verify on v_adopted must pass: {ver_r8_adopted:?}"
    );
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

    // 6. Major-1 回帰: 欠測あり partial 経路での `--include-optional` が
    //    (a) required 全補完成立時に偽 Undetermined / 偽 Refuted に化けず Established + warning を返すこと
    //    (b) required 欠測で Undetermined のときも optional warning を保持すること
    let ws_p = TempWs::new("iss8591_partial_opt")?;
    ws_p.write("src/p.py", "X = 1\n")?;
    let p_schema = r#"
schema P91 version 1 {
  entity Cfg "partial config" {
    a: Bool "tautology var";
    b: Bool "required flag";
    opt_flag: Bool "optional hardening flag";
  }
}
"#;
    let p_law = r#"
law P91Law using P91 {
  invariant required taut_req(c: Cfg) { c.a or (not c.a) }
  invariant required need_b(c: Cfg) { c.b }
  invariant optional opt_hard(c: Cfg) { c.opt_flag }
}
"#;
    let p_map = r#"
archmap P91Map using P91 {
  origin sa observed via static_analysis @ "src/p.py:1-1";
  snapshot s_partial_ok by sa {
    subject c1: Cfg by sa @ "src/p.py:1-1" {
      b = true;
      opt_flag = false;
    }
  }
  snapshot s_partial_ref by sa {
    subject c1: Cfg by sa @ "src/p.py:1-1" {
      b = false;
      opt_flag = false;
    }
  }
}
"#;
    ws_p.setup_ws(p_schema, p_law, p_map)?;
    assert_eq!(parse_env(&cli(&ws_p, &["lock"]))?.exit_code, 0);
    // (a) `a` が欠測なので partial 経路に入るが、taut_req は全補完成立・need_b は既知成立・opt_hard のみ違反 -> Established (exit 0) + 1 warning
    let p_ok = parse_env(&cli(
        &ws_p,
        &["verify", "--snapshot", "s_partial_ok", "--include-optional"],
    ))?;
    assert_eq!(
        p_ok.exit_code, 0,
        "Major-1 partial + --include-optional must remain Established (exit 0), not false Undetermined/Refuted: {p_ok:?}"
    );
    assert_eq!(p_ok.verdict, Verdict::Established);
    assert_eq!(p_ok.findings.len(), 1);
    assert_eq!(p_ok.findings[0].severity, Severity::Warning);
    assert_eq!(
        p_ok.findings[0].detail.as_obj("d")?.get("role"),
        Some(&WireJson::Str("optional".to_owned()))
    );
    // (b) required 違反 + 欠測 + optional 違反 -> Refuted (exit 1) かつ blocking + warning 両方保持
    let p_ref = parse_env(&cli(
        &ws_p,
        &[
            "verify",
            "--snapshot",
            "s_partial_ref",
            "--include-optional",
        ],
    ))?;
    assert_eq!(p_ref.exit_code, 1);
    assert!(
        p_ref
            .findings
            .iter()
            .any(|f| f.severity == Severity::Blocking)
    );
    assert!(
        p_ref
            .findings
            .iter()
            .any(|f| f.severity == Severity::Warning)
    );

    // 7. `--from-diff` と `--include-optional` の併用
    let d_h = parse_env(&cli(&ws, &["diff", "--impact", "--changed", "src/web.py"]))?;
    assert_eq!(d_h.exit_code, 0);
    let v_from_diff = parse_env(&cli(
        &ws,
        &[
            "verify",
            "--snapshot",
            "v_dev",
            "--from-diff",
            d_h.handle.as_deref().expect("diff handle"),
            "--include-optional",
        ],
    ))?;
    assert_eq!(v_from_diff.exit_code, 0);
    assert_eq!(v_from_diff.findings.len(), 1);
    assert_eq!(v_from_diff.findings[0].severity, Severity::Warning);

    // 8. R2 Major-4 & Minor-4 回帰:
    //    (a) optional 不変条件が未観測 (Undetermined) でも封筒検証を通過し exit 0 + warning で返すこと
    //    (b) `--eval --include-optional` は exit 64 で拒否されること
    let ws_ou = TempWs::new("iss8591_opt_undet")?;
    ws_ou.write("src/u.py", "U = 1\n")?;
    let ou_schema = r#"
schema OU91 version 1 {
  entity Svc "svc" {
    req_ok: Bool "required";
    opt_unobs: Bool "unobserved optional";
  }
}
"#;
    let ou_law = r#"
law OU91Law using OU91 {
  invariant required r_ok(s: Svc) { s.req_ok }
  invariant optional o_ok(s: Svc) { s.opt_unobs }
  view v_req(s: Svc) : Bool = s.req_ok;
}
"#;
    let ou_map = r#"
archmap OU91Map using OU91 {
  origin sa observed via static_analysis @ "src/u.py:1-1";
  snapshot v1 by sa {
    subject s1: Svc by sa @ "src/u.py:1-1" {
      req_ok = true;
    }
  }
}
"#;
    ws_ou.setup_ws(ou_schema, ou_law, ou_map)?;
    assert_eq!(parse_env(&cli(&ws_ou, &["lock"]))?.exit_code, 0);
    let ou_res = parse_env(&cli(
        &ws_ou,
        &["verify", "--snapshot", "v1", "--include-optional"],
    ))?;
    assert_eq!(
        ou_res.exit_code, 0,
        "R2 Major-4 unobserved optional invariant must remain Established (exit 0) and pass envelope validation: {ou_res:?}"
    );
    assert_eq!(ou_res.findings.len(), 1);
    assert_eq!(ou_res.findings[0].severity, Severity::Warning);
    assert_eq!(
        ou_res.findings[0].detail.as_obj("d")?.get("role"),
        Some(&WireJson::Str("optional".to_owned()))
    );
    assert_eq!(
        parse_env(&cli(
            &ws_ou,
            &[
                "verify",
                "--eval",
                "OU91Law.v_req",
                "--bind",
                "s=@v1/s1",
                "--include-optional"
            ]
        ))?
        .exit_code,
        64,
        "--eval --include-optional must fail-closed with exit 64"
    );

    // 9. R3 Minor-3 回帰: required の open_domain 未網羅に optional 警告が併存しても `applicability_satisfied` が誤反転しないこと、
    //    および optional 内未網羅型全体 forall が warning_undetermined になること
    let ws_od91 = TempWs::new("iss8591_open_domain_opt")?;
    ws_od91.write("src/od91.py", "OK = True\n")?;
    let od91_schema = r#"
schema Od91 version 1 {
  entity Svc "svc" {
    req_ok: Bool "req";
    opt_ok: Bool "opt";
  }
}
"#;
    let od91_law = r#"
law Od91Law using Od91 {
  invariant required all_req() { forall s: Svc . s.req_ok }
  invariant optional opt_check(s: Svc) { s.opt_ok }
}
"#;
    let od91_map = r#"
archmap Od91Map using Od91 {
  origin sa observed via static_analysis @ "src/od91.py:1-1";
  snapshot v_open by sa {
    subject s1: Svc by sa @ "src/od91.py:1-1" {
      req_ok = true;
      opt_ok = false;
    }
  }
}
"#;
    ws_od91.setup_ws(od91_schema, od91_law, od91_map)?;
    assert_eq!(parse_env(&cli(&ws_od91, &["lock"]))?.exit_code, 0);
    let v_open_plain = parse_env(&cli(&ws_od91, &["verify", "--snapshot", "v_open"]))?;
    let v_open_opt = parse_env(&cli(
        &ws_od91,
        &["verify", "--snapshot", "v_open", "--include-optional"],
    ))?;
    assert_eq!(v_open_plain.exit_code, 2);
    assert_eq!(v_open_opt.exit_code, 2);
    assert_eq!(
        v_open_opt
            .proof_scope
            .as_ref()
            .map(|p| p.applicability_satisfied),
        v_open_plain
            .proof_scope
            .as_ref()
            .map(|p| p.applicability_satisfied),
        "R3 Minor-3 optional warning must NOT flip open_domain applicability_satisfied"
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

    // Part D (Minor-5 & Minor-7 回帰):
    // 1. 0 個体違反の `--each-violating` は exit 0 (noop) を返し、`-H` で未変更スロットをノイズ表示しない
    let noop_s = parse_env(&cli(
        &ws,
        &[
            "solve",
            "--change",
            "FleetLaw.fix_svc",
            "--snapshot",
            "v_repaired",
            "--each-violating",
        ],
    ))?;
    assert_eq!(
        noop_s.exit_code, 0,
        "0-violation --each-violating must succeed as noop: {noop_s:?}"
    );
    let noop_h = cli(
        &ws,
        &[
            "solve",
            "--change",
            "FleetLaw.fix_svc",
            "--snapshot",
            "v_repaired",
            "--each-violating",
            "-H",
        ],
    );
    assert_eq!(noop_h.exit_code, 0);
    assert!(
        !noop_h.stdout.contains("changes:"),
        "Minor-5 empty changed_scope noop must not dump unchanged allow slots in -H: {}",
        noop_h.stdout
    );

    // 2. 非単一エンティティ change への `--each-violating` は exit 64、1 個体修復不能時は Refuted (exit 1)
    let ws_e2 = TempWs::new("iss8592_edge")?;
    ws_e2.write("src/e.py", "E = 1\n")?;
    let e2_schema = r#"
schema Edge92 version 1 {
  entity Box "box" {
    val: Z "val";
    locked_v: Z "locked";
  }
}
"#;
    let e2_law = r#"
law Edge92Law using Edge92 {
  invariant required ok_box(b: Box) { b.val >= 10 and b.val <= 20 and b.locked_v >= 1 }
  change fix_val(b: Box, dv: Z) {
    fix b.locked_v;
    allow b.val = b.val + dv cost 1;
  }
  change fix_pair(a: Box, b: Box, dv: Z) {
    allow a.val = a.val + dv cost 1;
    allow b.val = b.val + dv cost 1;
  }
}
"#;
    let e2_map = r#"
archmap Edge92Map using Edge92 {
  origin sa observed via static_analysis @ "src/e.py:1-1";
  snapshot v1 by sa {
    subject b1: Box by sa @ "src/e.py:1-1" { val = 5; locked_v = 1; }
    subject b2: Box by sa @ "src/e.py:1-1" { val = 5; locked_v = 0; }
  }
}
"#;
    ws_e2.setup_ws(e2_schema, e2_law, e2_map)?;
    assert_eq!(parse_env(&cli(&ws_e2, &["lock"]))?.exit_code, 0);
    // 非単一エンティティ change -> exit 64
    assert_eq!(
        parse_env(&cli(
            &ws_e2,
            &[
                "solve",
                "--change",
                "Edge92Law.fix_pair",
                "--snapshot",
                "v1",
                "--each-violating",
            ]
        ))?
        .exit_code,
        64
    );
    // b2 は fix された locked_v=0 のため修復不能 -> Refuted (exit 1)
    let unfix = parse_env(&cli(
        &ws_e2,
        &[
            "solve",
            "--change",
            "Edge92Law.fix_val",
            "--snapshot",
            "v1",
            "--each-violating",
        ],
    ))?;
    assert_eq!(
        unfix.exit_code, 1,
        "unfixable subject under --each-violating must return Refuted (exit 1): {unfix:?}"
    );
    assert_eq!(unfix.verdict, Verdict::Refuted);

    // 3. R2 Major-3 回帰: 他個体が Ref<Svc> で違反個体を持つ場合、ダングリング参照による exit 64 を起こさず
    //    fail-closed の Refuted (exit 1) で停止すること
    let ws_ref = TempWs::new("iss8592_ref_coupled")?;
    ws_ref.write("src/r.py", "R = 1\n")?;
    let ref_schema = r#"
schema Ref92 version 1 {
  entity Svc "service" {
    timeout_ms: Z "timeout";
  }
  entity Router "router" {
    primary: Ref<Svc> "primary service";
  }
}
"#;
    let ref_law = r#"
law Ref92Law using Ref92 {
  invariant required svc_sla(s: Svc) { s.timeout_ms >= 50 and s.timeout_ms <= 100 }
  invariant required router_sla(r: Router) { r.primary.timeout_ms >= 50 }
  change fix_svc(s: Svc, dt: Z) {
    allow s.timeout_ms = s.timeout_ms + dt cost 1;
  }
}
"#;
    let ref_map = r#"
archmap Ref92Map using Ref92 {
  origin sa observed via static_analysis @ "src/r.py:1-1";
  snapshot v1 by sa {
    subject s1: Svc by sa @ "src/r.py:1-1" { timeout_ms = 200; }
    subject s2: Svc by sa @ "src/r.py:1-1" { timeout_ms = 200; }
    subject rt: Router by sa @ "src/r.py:1-1" { primary = @v1/s2; }
  }
}
"#;
    ws_ref.setup_ws(ref_schema, ref_law, ref_map)?;
    assert_eq!(parse_env(&cli(&ws_ref, &["lock"]))?.exit_code, 0);
    let ref_res = parse_env(&cli(
        &ws_ref,
        &[
            "solve",
            "--change",
            "Ref92Law.fix_svc",
            "--snapshot",
            "v1",
            "--each-violating",
        ],
    ))?;
    assert_eq!(
        ref_res.exit_code, 1,
        "R2 Major-3 Ref-coupled violating subjects must fail-closed with Refuted (exit 1), NOT usage exit 64: {ref_res:?}"
    );
    assert_eq!(ref_res.verdict, Verdict::Refuted);

    // 4. R6 Major-1 回帰:
    //    (a) `goal` を持つ change に対する `--each-violating` は 0 違反スナップショットでも偽 noop Established にせず
    //        Undetermined (exit 2, applicability_condition_not_met) で fail-closed 停止する
    //    (b) `fix <optional_invariant>` を持つ change に対する `--each-violating` は optional 違反も見逃さず修復する
    let ws_r6 = TempWs::new("iss8592_r6_fixed_and_goal")?;
    ws_r6.write("src/g.py", "G = 1\n")?;
    let r6_schema = r#"
schema R6Sch version 1 {
  entity Svc "svc" {
    val: Z "value";
  }
}
"#;
    let r6_law = r#"
law R6Law using R6Sch {
  invariant required req_ok(s: Svc) { s.val >= 0 and s.val <= 100 }
  invariant optional opt_tight(s: Svc) { s.val >= 50 }
  change with_goal(s: Svc, dv: Z) {
    allow s.val = s.val + dv cost 1;
    goal s.val' >= 80;
  }
  change with_fix_opt(s: Svc, dv: Z) {
    fix R6Law.opt_tight;
    allow s.val = s.val + dv cost 1;
  }
}
"#;
    let r6_map = r#"
archmap R6Map using R6Sch {
  origin sa observed via static_analysis @ "src/g.py:1-1";
  snapshot v1 by sa {
    subject s1: Svc by sa @ "src/g.py:1-1" { val = 10; }
    subject s2: Svc by sa @ "src/g.py:1-1" { val = 20; }
  }
}
"#;
    ws_r6.setup_ws(r6_schema, r6_law, r6_map)?;
    assert_eq!(parse_env(&cli(&ws_r6, &["lock"]))?.exit_code, 0);
    // (a) goal 付き change -> 偽 noop Established 禁止、Undetermined (exit 2)
    let goal_res = parse_env(&cli(
        &ws_r6,
        &[
            "solve",
            "--change",
            "R6Law.with_goal",
            "--snapshot",
            "v1",
            "--each-violating",
        ],
    ))?;
    assert_eq!(
        goal_res.exit_code, 2,
        "R6 Major-1 --each-violating on goal change must return Undetermined (exit 2), NOT false noop Established: {goal_res:?}"
    );
    assert_eq!(goal_res.verdict, Verdict::Undetermined);
    // (b) fix <optional_invariant> 付き change -> s1, s2 の opt_tight 違反を両方修復する（noop に逃げない）
    let fix_opt_res = parse_env(&cli(
        &ws_r6,
        &[
            "solve",
            "--change",
            "R6Law.with_fix_opt",
            "--snapshot",
            "v1",
            "--each-violating",
        ],
    ))?;
    assert_eq!(
        fix_opt_res.exit_code, 0,
        "R6 Major-1 --each-violating with fix <optional_inv> must repair optional violations: {fix_opt_res:?}"
    );
    let fix_opt_h = fix_opt_res.handle.as_deref().expect("fix_opt handle");
    let ver_opt_after = parse_env(&cli(
        &ws_r6,
        &[
            "verify",
            "--on",
            &format!("{fix_opt_h}#0"),
            "--target",
            "R6Law.opt_tight",
        ],
    ))?;
    assert_eq!(
        ver_opt_after.exit_code, 0,
        "R6 Major-1 repaired overlay must satisfy fixed optional invariant R6Law.opt_tight: {ver_opt_after:?}"
    );

    // 9. R7 Major-1 回帰: `--law-module ModA` に required 不変条件が 0 件のとき、
    // 別モジュール `ModB` の違反 required 不変条件が `--each-violating` へ漏洩しない
    let ws_r7 = TempWs::new("iss8592_r7_empty_law_module")?;
    ws_r7.write("src/m.py", "M = 1\n")?;
    let r7_schema = r#"
schema R7Sch version 1 {
  entity Svc "svc" {
    val: Z "value";
  }
}
"#;
    let r7_law_a = r#"
law ModA using R7Sch {
  invariant optional opt_only(s: Svc) { s.val >= 50 }
  change fix_svc(s: Svc, dv: Z) {
    allow s.val = s.val + dv cost 1;
  }
}
"#;
    let r7_law_b = r#"
law ModB using R7Sch {
  invariant required b_strict(s: Svc) { s.val >= 100 }
}
"#;
    let r7_map = r#"
archmap R7Map using R7Sch {
  origin sa observed via static_analysis @ "src/m.py:1-1";
  snapshot v1 by sa {
    subject s1: Svc by sa @ "src/m.py:1-1" { val = 10; }
  }
}
"#;
    ws_r7.write("schemas/s.atoms", r7_schema)?;
    ws_r7.write("laws/mod_a.law", r7_law_a)?;
    ws_r7.write("laws/mod_b.law", r7_law_b)?;
    ws_r7.write("maps/m.archmap", r7_map)?;
    ws_r7.write(
        "archsig.workspace",
        "workspace R7Ws {\n  root \".\";\n  schemas [\"schemas/s.atoms\"];\n  laws [\"laws/mod_a.law\", \"laws/mod_b.law\"];\n  maps [\"maps/m.archmap\"];\n}\n",
    )?;
    assert_eq!(parse_env(&cli(&ws_r7, &["lock"]))?.exit_code, 0);
    let r7_res = parse_env(&cli(
        &ws_r7,
        &[
            "solve",
            "--change",
            "ModA.fix_svc",
            "--law-module",
            "ModA",
            "--snapshot",
            "v1",
            "--each-violating",
        ],
    ))?;
    assert_eq!(
        r7_res.exit_code, 0,
        "R7 Major-1 `--law-module ModA` with 0 required invariants must NOT leak ModB.b_strict violation: {r7_res:?}"
    );
    assert_eq!(r7_res.verdict, Verdict::Established);
    Ok(())
}
