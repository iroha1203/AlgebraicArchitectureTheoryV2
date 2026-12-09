//! Issue #7047 DSL 回帰テスト: `////`・ブロック内 `///`・UTF-8 境界・`(-x)^2`・`fmt/lock`・`Owned` 型注釈・`use` `operation`・`bridge`・重複 `match`。

use archsig_lang::ast::lock::{LockAnchorEntry, LockFile, LockSchemaEntry, LockSourceEntry};
use archsig_lang::check::check_bundle;
use archsig_lang::fmt::law::format_law_file;
use archsig_lang::fmt::lock::format_lock_file;
use archsig_lang::lexer::lex_source;
use archsig_lang::parser::archmap::parse_archmap_file;
use archsig_lang::parser::law::parse_law_file;
use archsig_lang::parser::schema::parse_schema_file;
use archsig_lang::parser::workspace::parse_workspace_file;
use archsig_lang::span::{SourceFile, Span};

fn check_inline_multi(
    schema: &str,
    laws: &[(&str, &str)],
    archmap: &str,
) -> Result<archsig_lang::check::CheckedBundle, archsig_lang::error::LangError> {
    let law_list: Vec<String> = laws.iter().map(|(n, _)| format!("\"{n}\"")).collect();
    let ws = format!(
        "workspace T {{\n  root \".\";\n  schemas [\"a.atoms\"];\n  laws [{}];\n  maps [\"a.archmap\"];\n}}\n",
        law_list.join(", ")
    );
    let mut files = vec![
        SourceFile::new(0, "archsig.workspace", ws),
        SourceFile::new(1, "a.atoms", schema.to_owned()),
    ];
    let w = parse_workspace_file(&files[0])?;
    let s = parse_schema_file(&files[1])?;
    let mut parsed_laws = Vec::with_capacity(laws.len());
    for (i, (name, src)) in laws.iter().enumerate() {
        let sf = SourceFile::new(2 + i, *name, (*src).to_owned());
        parsed_laws.push(parse_law_file(&sf)?);
        files.push(sf);
    }
    let m_sf = SourceFile::new(2 + laws.len(), "a.archmap", archmap.to_owned());
    let m = parse_archmap_file(&m_sf)?;
    files.push(m_sf);
    check_bundle(files, &w, &[s], &parsed_laws, &[m], None)
}

#[test]
fn issue7047_fmt_comments_pow_paren_lock_and_utf8_lexer() {
    // 1. `////` 区切り線・ブロック内 `///`・`(-x)^2` の fmt 冪等性
    let law_src = r#"law FmtTest using S {
  //// top delimiter should not become doc comment
  invariant required first(a: A) {
    /// inner comment inside block must NOT drift to `second`
    a.x >= 0
  }

  /// top doc directly on second
  invariant required second(a: A) {
    (-a.x)^2 >= 0 and -(a.x^2) <= 0 and a.x^2 >= 0
  }
}
"#;
    let ast1 = parse_law_file(&SourceFile::new(0, "fmt.law", law_src.to_owned())).unwrap();
    let fmt1 = format_law_file(&ast1);
    assert!(
        !fmt1.contains("delimiter should not become doc comment"),
        "`////` must not become doc comment: {fmt1}"
    );
    assert!(
        !fmt1.contains("inner comment inside block"),
        "in-block `///` must not drift onto `second`: {fmt1}"
    );
    assert!(fmt1.contains("/// top doc directly on second"), "{fmt1}");
    assert!(fmt1.contains("(-a.x)^2"), "{fmt1}");
    assert!(fmt1.contains("-(a.x^2)"), "{fmt1}");
    assert!(fmt1.contains("a.x^2"), "{fmt1}");

    let ast2 = parse_law_file(&SourceFile::new(0, "fmt.law", fmt1.clone())).unwrap();
    let fmt2 = format_law_file(&ast2);
    assert_eq!(fmt1, fmt2);

    // 2. マルチバイト UTF-8 エラー時もパニックせず正しい Unicode 文字と位置を返すこと
    let bad_esc = SourceFile::new(0, "esc.law", "\"\\あ\"".to_owned());
    let err_esc = lex_source(&bad_esc).unwrap_err();
    assert_eq!(err_esc.code, "invalid_escape");
    assert!(err_esc.message.contains("\\あ"), "{}", err_esc.message);

    let bad_ch = SourceFile::new(0, "ch.law", "あい".to_owned());
    let err_ch = lex_source(&bad_ch).unwrap_err();
    assert_eq!(err_ch.code, "unexpected_char");
    assert!(err_ch.message.contains('あ'), "{}", err_ch.message);
    assert_eq!(err_ch.line, Some(1));
    // 非文字境界オフセットを与えても line_col がパニックしないこと
    let mid_lc = bad_ch.line_col(1);
    assert_eq!(mid_lc.line, 1);

    // 3. fmt/lock: schema 0 件 + source 2 件で `lock version 1 {` 直後に空行を入れないこと
    let lock = LockFile {
        version: 1,
        schemas: Vec::<LockSchemaEntry>::new(),
        sources: vec![
            LockSourceEntry {
                path: "a.rs".to_owned(),
                digest: "sha256:aa".to_owned(),
                bytes: 10,
                anchors: vec![LockAnchorEntry {
                    range_label: "1-2".to_owned(),
                    start: 0,
                    end: 5,
                    excerpt_digest: "sha256:bb".to_owned(),
                    span: Span::new(0, 0, 0),
                }],
                span: Span::new(0, 0, 0),
            },
            LockSourceEntry {
                path: "b.rs".to_owned(),
                digest: "sha256:cc".to_owned(),
                bytes: 20,
                anchors: Vec::new(),
                span: Span::new(0, 0, 0),
            },
        ],
        span: Span::new(0, 0, 0),
    };
    let locked = format_lock_file(&lock);
    assert!(
        locked.starts_with("lock version 1 {\n  source \"a.rs\""),
        "unexpected leading blank line in lock format:\n{locked}"
    );
    assert!(locked.contains("  }\n\n  source \"b.rs\""), "{locked}");
}

#[test]
fn issue7047_archmap_owned_annotation_use_op_bridge_and_match_duplicates() {
    let schema = r#"
schema S47 version 1 {
  entity Account "acc" {
    entries: Set<Owned<Entry, self>> "entries";
  }
  entity Entry owned by acc: Account "entry" {
    amount: Z "amt";
  }
}
"#;
    // 1. `.archmap` の `(e : Owned<Entry, acc1>)` と `(e : Owned<Entry, self>)` が通ること
    let ok_law = r#"law L47 using S47 {
  invariant required pos(e: Entry) { e.amount >= 0 }
}
"#;
    let ok_map = r#"archmap M47 using S47 {
  origin o1 observed via static_analysis @ "src/a.rs:1";
  snapshot s0 by o1 {
    subject acc1: Account {
      entries = { (e1 : Owned<Entry, self>) };
    }
    subject acc2: Account {
      entries = { (e2 : Owned<Entry, acc2>) };
    }
    subject e1: Entry owned by acc1 { amount = 1; }
    subject e2: Entry owned by acc2 { amount = 2; }
  }
}
"#;
    check_inline_multi(schema, &[("l47.law", ok_law)], ok_map).unwrap();

    // 不正な所有者 `(e1 : Owned<Entry, acc2>)` は引き続き拒否
    let bad_owner_map = r#"archmap M47 using S47 {
  origin o1 observed via static_analysis @ "src/a.rs:1";
  snapshot s0 by o1 {
    subject acc1: Account {
      entries = { (e1 : Owned<Entry, acc2>) };
    }
    subject acc2: Account { entries = {}; }
    subject e1: Entry owned by acc1 { amount = 1; }
  }
}
"#;
    assert_eq!(
        check_inline_multi(schema, &[("l47.law", ok_law)], bad_owner_map)
            .unwrap_err()
            .code,
        "type_mismatch"
    );

    // 2. `use` インポート済み `operation` が `correspondence` で解決でき、曖昧時は拒否されること
    let base_a = r#"law BaseA using S47 {
  operation credit(e: Entry, d: Z) { e.amount' = e.amount + d; }
}
"#;
    let base_b = r#"law BaseB using S47 {
  operation credit(e: Entry, d: Z) { e.amount' = e.amount + d; }
}
"#;
    let child_ok = r#"law ChildOk using S47 {
  use BaseA;
  invariant required credit(e: Entry) { e.amount >= 0 }
  operation debit(e: Entry, d: Z) { e.amount' = e.amount - d; }
  correspondence corr_imp(l: Entry -> r: Entry) {
    map l.amount -> r.amount;
    translate credit -> [debit];
    check_word w1() [credit(l, 1)];
    transition credit;
  }
}
"#;
    check_inline_multi(
        schema,
        &[
            ("base_a.law", base_a),
            ("base_b.law", base_b),
            ("child_ok.law", child_ok),
        ],
        "archmap M using S47 {}",
    )
    .unwrap();

    // 別名付き `use BaseA as A;` は非修飾 `credit` をインポートしないこと
    let child_aliased = r#"law ChildAlias using S47 {
  use BaseA as A;
  correspondence corr_alias(l: Entry -> r: Entry) {
    map l.amount -> r.amount;
    translate credit -> [credit];
  }
}
"#;
    assert_eq!(
        check_inline_multi(
            schema,
            &[("base_a.law", base_a), ("child_alias.law", child_aliased)],
            "archmap M using S47 {}",
        )
        .unwrap_err()
        .code,
        "unknown_operation"
    );

    let child_ambig = r#"law ChildAmb using S47 {
  use BaseA;
  use BaseB;
  correspondence corr_amb(l: Entry -> r: Entry) {
    map l.amount -> r.amount;
    transition credit;
  }
}
"#;
    assert_eq!(
        check_inline_multi(
            schema,
            &[
                ("base_a.law", base_a),
                ("base_b.law", base_b),
                ("child_amb.law", child_ambig),
            ],
            "archmap M using S47 {}",
        )
        .unwrap_err()
        .code,
        "ambiguous_operation"
    );

    // 3. `migration` `bridge` が存在しない端点を拒否し、`step`/`phase` 両方を受け入れること
    let mig_bad = r#"law MigBad using S47 {
  migration m(e: Entry) {
    phase p0;
    bridge bad between p0 and missing_ep;
  }
}
"#;
    assert_eq!(
        check_inline_multi(
            schema,
            &[("mig_bad.law", mig_bad)],
            "archmap M using S47 {}"
        )
        .unwrap_err()
        .code,
        "unknown_bridge_endpoint"
    );

    let mig_ok = r#"law MigOk using S47 {
  migration m(e: Entry) {
    phase p0;
    step s1 changes [e.amount];
    bridge ok between p0 and s1;
  }
}
"#;
    check_inline_multi(schema, &[("mig_ok.law", mig_ok)], "archmap M using S47 {}").unwrap();

    // 4. `match` 重複リテラルアーム（Z / Text / Q 正規化 / Fp 正規化 / nested some）が検出されること
    let dup_z = r#"law DupZ using S47 {
  view f(n: Z): Z = match n { 1 => 10; 1 => 20; _ => 0; };
}
"#;
    assert_eq!(
        check_inline_multi(schema, &[("dup_z.law", dup_z)], "archmap M using S47 {}")
            .unwrap_err()
            .code,
        "unreachable_match_arm"
    );

    let dup_q = r#"law DupQ using S47 {
  view f(n: Q): Z = match n { 1 => 10; 1/1 => 20; _ => 0; };
}
"#;
    assert_eq!(
        check_inline_multi(schema, &[("dup_q.law", dup_q)], "archmap M using S47 {}")
            .unwrap_err()
            .code,
        "unreachable_match_arm"
    );

    let dup_fp = r#"law DupFp using S47 {
  view f(n: Fp(5)): Z = match n { 1 mod 5 => 10; 6 mod 5 => 20; _ => 0; };
}
"#;
    assert_eq!(
        check_inline_multi(schema, &[("dup_fp.law", dup_fp)], "archmap M using S47 {}")
            .unwrap_err()
            .code,
        "unreachable_match_arm"
    );

    let dup_opt = r#"law DupOpt using S47 {
  view f(x: Option<Text>): Z = match x {
    some("hi") => 1;
    some("hi") => 2;
    _ => 0;
  };
}
"#;
    assert_eq!(
        check_inline_multi(
            schema,
            &[("dup_opt.law", dup_opt)],
            "archmap M using S47 {}"
        )
        .unwrap_err()
        .code,
        "unreachable_match_arm"
    );
}
