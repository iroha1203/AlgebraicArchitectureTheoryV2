//! 言語構文・字句解析・整形・文脈キーワード・ネスト深さ上限・診断検査の回帰テスト。

use archsig_common::test_support::TempDir;
use archsig_lang::ast::archmap::ValueExpr;
use archsig_lang::ast::archmap::ValueExprKind;
use archsig_lang::ast::expr::Expr;
use archsig_lang::ast::lock::LockAnchorEntry;
use archsig_lang::ast::lock::LockFile;
use archsig_lang::ast::lock::LockSchemaEntry;
use archsig_lang::ast::lock::LockSourceEntry;
use archsig_lang::ast::types::PrimitiveType;
use archsig_lang::ast::types::TypeExpr;
use archsig_lang::ast::types::TypeExprKind;
use archsig_lang::check::load_workspace;
use archsig_lang::check::schema::CheckedSchemaCatalog;
use archsig_lang::check::schema::ResolvedType;
use archsig_lang::check::schema::check_schema_files;
use archsig_lang::check::schema::resolve_type_in_schemas;
use archsig_lang::check::value_type::ValueTypeCtx;
use archsig_lang::check::value_type::check_value_expr;
use archsig_lang::error::LangError;
use archsig_lang::error::LangExitKind;
use archsig_lang::fmt::archmap::format_archmap_file;
use archsig_lang::fmt::law::format_law_file;
use archsig_lang::fmt::lock::format_lock_file;
use archsig_lang::fmt::schema::format_schema_file;
use archsig_lang::lexer::lex_source;
use archsig_lang::lock::AnchorStatus;
use archsig_lang::lock::check_lock;
use archsig_lang::lock::relocate_lock;
use archsig_lang::lock::update_lock_safe;
use archsig_lang::parser::MAX_NESTING_DEPTH;
use archsig_lang::parser::archmap::parse_archmap_file;
use archsig_lang::parser::law::parse_law_file;
use archsig_lang::parser::schema::parse_schema_file;
use archsig_lang::span::SourceFile;
use archsig_lang::span::Span;
use archsig_lang::test_support::check_inline_multi;
use std::collections::BTreeMap;
use std::collections::HashMap;
use std::fs;
use std::path::PathBuf;

// --- merged from issue6913_regressions ---

fn check_inline_in(
    td: &TempDir,
    schema: &str,
    law: &str,
    archmap: &str,
) -> Result<(PathBuf, archsig_lang::check::CheckedBundle), LangError> {
    let ws = "workspace Inline {\n  root \".\";\n  schemas [\"a.atoms\"];\n  laws [\"a.law\"];\n  maps [\"a.archmap\"];\n}\n";
    let ws_path = td.write("archsig.workspace", ws);
    td.write("a.atoms", schema);
    td.write("a.law", law);
    td.write("a.archmap", archmap);
    let bundle = archsig_lang::test_support::check_inline_result(schema, law, archmap)?;
    Ok((ws_path, bundle))
}

#[test]
fn fact_level_anchors_parse_fmt_check_and_relocate() {
    let td = TempDir::new("fact_anchors");
    td.write(
        "src/app.rs",
        "fn item_one() {}\nfn item_two() {}\nfn item_three() {}\nfn item_four() {}\nfn item_five() {}\nfn item_six() {}\nfn item_seven() {}\n",
    );

    let schema = r#"schema S version 1 {
  data State {
    Open "open";
    Closed "closed";
  }
  entity Item {
    state: State "item state";
    count: Z "item count";
  }
}
"#;
    let law = r#"law L using S {
  invariant required nonneg(x: Item) { x.count >= 0 }
}
"#;
    let map = r#"archmap M using S {
  origin sa_obs observed via static_analysis;
  origin llm_prop proposed via llm_candidate note "candidate review";

  snapshot s1 by llm_prop {
    subject a: Item by sa_obs @ "src/app.rs:1-1" {
      state = State.Open;
      count = 3 @ "src/app.rs:2-2";
    }
    subject b: Item by llm_prop {
      state = State.Closed;
      count = 1;
    }
    candidate b.count = 2 by sa_obs @ "src/app.rs:3-3";
    candidate alias a == b by llm_prop @ "src/app.rs:4-4";
  }

  interpretation interp1 on s1 {
    branch br(v: Z) where v >= 0 by llm_prop @ "src/app.rs:5-5" {
      a.count = v @ "src/app.rs:6-6";
    }
  }

  trace tr on Item subject a observing Z by sa_obs @ "src/app.rs:7-7" {
    [bump()] => 3;
  }
}
"#;

    // 1. fmt 2-pass 冪等性
    let sf = SourceFile::new(0, "a.archmap", map.to_owned());
    let ast = parse_archmap_file(&sf).expect("parse fact-level anchors");
    let pass1 = format_archmap_file(&ast);
    let ast2 = parse_archmap_file(&SourceFile::new(0, "a.archmap", pass1.clone()))
        .expect("reparse formatted");
    let pass2 = format_archmap_file(&ast2);
    assert_eq!(pass1, pass2, "fmt pass1/pass2 mismatch");
    assert!(pass1.contains("subject a: Item by sa_obs @ \"src/app.rs:1-1\""));
    assert!(pass1.contains("count = 3 @ \"src/app.rs:2-2\";"));
    assert!(pass1.contains("candidate b.count = 2 by sa_obs @ \"src/app.rs:3-3\";"));
    assert!(pass1.contains("candidate alias a == b by llm_prop @ \"src/app.rs:4-4\";"));
    assert!(pass1.contains("branch br(v: Z) where v >= 0 by llm_prop @ \"src/app.rs:5-5\""));
    assert!(pass1.contains("a.count = v @ \"src/app.rs:6-6\";"));
    assert!(
        pass1.contains("trace tr on Item subject a observing Z by sa_obs @ \"src/app.rs:7-7\"")
    );

    // 2. observed 由来が事実側アンカーのみで受理される
    let (ws_path, _) =
        check_inline_in(&td, schema, law, &pass1).expect("fact-anchored observed origin passes");
    let lock = update_lock_safe(&ws_path).expect("lock initial");
    assert_eq!(lock.sources[0].anchors.len(), 7);
    let locked_bundle = load_workspace(&ws_path).expect("load_workspace after lock");
    let rep_before = check_lock(&ws_path, &locked_bundle).expect("check_lock");
    assert!(rep_before.is_all_fresh(), "not fresh: {rep_before:?}");

    // 3. src/app.rs の先頭に 2 行挿入して relocate_lock
    td.write(
        "src/app.rs",
        "// pad1\n// pad2\nfn item_one() {}\nfn item_two() {}\nfn item_three() {}\nfn item_four() {}\nfn item_five() {}\nfn item_six() {}\nfn item_seven() {}\n",
    );
    let rep_shifted = check_lock(&ws_path, &locked_bundle).expect("check_lock shifted");
    assert!(
        rep_shifted
            .anchors
            .iter()
            .all(|a| matches!(a.status, AnchorStatus::LineShifted { .. }))
    );

    let rep_relocated = relocate_lock(&ws_path).expect("relocate_lock");
    assert_eq!(rep_relocated.relocated.len(), 7);
    assert!(rep_relocated.skipped.is_empty());
    let updated_map = fs::read_to_string(td.path.join("a.archmap")).expect("read relocated map");
    assert!(updated_map.contains("subject a: Item by sa_obs @ \"src/app.rs:3-3\""));
    assert!(updated_map.contains("count = 3 @ \"src/app.rs:4-4\";"));
    assert!(updated_map.contains("candidate b.count = 2 by sa_obs @ \"src/app.rs:5-5\";"));
    assert!(updated_map.contains("candidate alias a == b by llm_prop @ \"src/app.rs:6-6\";"));
    assert!(
        updated_map
            .contains("trace tr on Item subject a observing Z by sa_obs @ \"src/app.rs:9-9\"")
    );
    let reloaded_bundle = load_workspace(&ws_path).expect("recheck relocated");
    assert!(
        check_lock(&ws_path, &reloaded_bundle)
            .expect("check_lock after")
            .is_all_fresh()
    );

    // 4. 負例: observed の事実にアンカーが無い場合 / 未使用 observed にアンカーが無い場合は拒否
    let unanchored_fact_map = r#"archmap M using S {
  origin sa_obs observed via static_analysis;
  snapshot s1 by sa_obs {
    subject a: Item by sa_obs {
      state = State.Open;
      count = 3;
    }
  }
}
"#;
    let err_fact = check_inline_in(&td, schema, law, unanchored_fact_map).unwrap_err();
    assert_eq!(err_fact.code, "observed_requires_anchor");

    let unused_unanchored_map = r#"archmap M using S {
  origin sa_obs observed via static_analysis;
  origin seed_o proposed via human_adopted note "seed";
  snapshot s1 by seed_o {}
}
"#;
    let err_unused = check_inline_in(&td, schema, law, unused_unanchored_map).unwrap_err();
    assert_eq!(err_unused.code, "observed_requires_anchor");

    // 5. 異種 origin のフィールドアンカーが subject 側の unanchored observed を救済しないこと
    let cross_origin_leak_map = r#"archmap M using S {
  origin o_a observed via static_analysis;
  origin o_b observed via static_analysis @ "src/app.rs:1-1";
  origin seed_o observed via static_analysis @ "src/app.rs:2-2";
  snapshot s1 by seed_o {
    subject a: Item by o_a {
      state = State.Open by o_b @ "src/app.rs:1-1";
    }
  }
}
"#;
    let err_cross = check_inline_in(&td, schema, law, cross_origin_leak_map).unwrap_err();
    assert_eq!(err_cross.code, "observed_requires_anchor");
}

#[test]
fn contextual_keywords_in_field_positions_and_negative_controls() {
    let td = TempDir::new("ctx_keywords");
    td.write("src/mod.rs", "struct Node;\n");

    let schema = r#"schema CtxSchema version 1 {
  entity Entry {
    version: Z "v";
    count: Z "cnt";
    cost: Z "cst";
    domain: Z "dom";
    origin: Z "orig";
    phase: Z "ph";
    resource: Z "res";
    step: Z "st";
    root: Z "rt";
    update: Z "upd";
    note: Z "nt";
    limit: Z "lim";
    data: Z "dt";
    map: Z "mp";
    view: Z "vw";
    change: Z "chg";
    width: Z "wd";
    goal: Z "gl";
    branch: Z "br";
    trace: Z "tr";
    alias: Z "al";
    bridge: Z "bd";
    subject: Z "sub";
    snapshot: Z "sn";
    lock: Z "lk";
    schema: Z "sc";
  }
  entity Holder {
    items: Set<Ref<Entry>> "items";
  }
}
"#;

    let law = r#"law CtxLaw using CtxSchema {
  view total_cost(e: Entry) : Z = e.version + e.count + e.cost;
  invariant required all_nonneg(h: Holder) {
    forall x in h.items. not (x.version < 0)
  }
  invariant required domain_ok(e: Entry) {
    e.domain >= 0 and e.origin >= 0 and e.phase >= 0 and e.resource >= 0 and e.step >= 0
      and e.root >= 0 and e.update >= 0 and e.note >= 0 and e.limit >= 0 and e.data >= 0
      and e.map >= 0 and e.view >= 0 and e.change >= 0 and e.width >= 0 and e.goal >= 0
      and e.branch >= 0 and e.trace >= 0 and e.alias >= 0 and e.bridge >= 0
      and e.subject >= 0 and e.snapshot >= 0 and e.lock >= 0 and e.schema >= 0
  }
  operation bump(e: Entry) when e.version >= 0 {
    e.version' = e.version + 1;
  }
  change mig_step(e: Entry) {
    fix e.version;
    allow e.count = e.count + 1 cost 1;
    allow e.cost = e.cost + 1 cost 1;
    goal e.version >= 0;
  }
}
"#;

    let map = r#"archmap CtxMap using CtxSchema {
  origin sa observed via static_analysis @ "src/mod.rs:1-1";
  snapshot s1 by sa {
    subject e1: Entry by sa {
      version = 1;
      count = 2;
      cost = 3;
      domain = 0;
      origin = 0;
      phase = 0;
      resource = 0;
      step = 0;
      root = 0;
      update = 0;
      note = 0;
      limit = 0;
      data = 0;
      map = 0;
      view = 0;
      change = 0;
      width = 0;
      goal = 0;
      branch = 0;
      trace = 0;
      alias = 0;
      bridge = 0;
      subject = 0;
      snapshot = 0;
      lock = 0;
      schema = 0;
    }
    candidate e1.version = 2 by sa;
  }
  interpretation i1 on s1 {
    branch alt(x: Z) where x >= 0 by sa {
      e1.version = x;
    }
  }
}
"#;

    let (_, _) = check_inline_in(&td, schema, law, map).expect("contextual field keywords check");

    // 2-pass fmt idempotence across schema/law/archmap
    let s1 = format_schema_file(
        &parse_schema_file(&SourceFile::new(0, "a.atoms", schema.to_owned())).unwrap(),
    );
    let s2 =
        format_schema_file(&parse_schema_file(&SourceFile::new(0, "a.atoms", s1.clone())).unwrap());
    assert_eq!(s1, s2);

    let l1 =
        format_law_file(&parse_law_file(&SourceFile::new(1, "a.law", law.to_owned())).unwrap());
    let l2 = format_law_file(&parse_law_file(&SourceFile::new(1, "a.law", l1.clone())).unwrap());
    assert_eq!(l1, l2);

    let m1 = format_archmap_file(
        &parse_archmap_file(&SourceFile::new(2, "a.archmap", map.to_owned())).unwrap(),
    );
    let m2 = format_archmap_file(
        &parse_archmap_file(&SourceFile::new(2, "a.archmap", m1.clone())).unwrap(),
    );
    assert_eq!(m1, m2);

    // 予約語制御: from/to や式コアキーワード (true, and, if, let) は field 宣言名に使えない
    for bad in [
        "from", "to", "true", "false", "and", "or", "not", "if", "let",
    ] {
        let bad_schema =
            format!("schema Bad version 1 {{\n  entity E {{\n    {bad}: Z \"bad\";\n  }}\n}}\n");
        let res = parse_schema_file(&SourceFile::new(0, "bad.atoms", bad_schema));
        assert!(res.is_err(), "`{bad}` must remain rejected as field name");
    }
}

#[test]
fn conclusion_injection_precision_and_archmap_scope() {
    let td = TempDir::new("conclusion_inj");
    td.write("src/lib.rs", "pub struct Order;\n");

    // ドメイン妥当な識別子は .atoms / .archmap で受理され、.law 内の識別子は検査対象外
    let ok_schema = r#"schema Biz version 1 {
  entity Token {
    is_valid: Bool "v";
    has_valid_license: Bool "l";
    has_valid_token: Bool "t";
    has_validation: Bool "va";
    is_validator: Bool "vr";
    type_ok_violated: Bool "to";
  }
}
"#;
    let ok_law = r#"law BizLaw using Biz {
  invariant required is_valid_order(t: Token) { t.is_valid }
  invariant required violation_flag(t: Token) { t.has_validation }
}
"#;
    let ok_map = r#"archmap BizMap using Biz {
  origin sa_run observed via static_analysis @ "src/lib.rs:1-1";
  snapshot s1 by sa_run {
    subject t1: Token by sa_run {
      is_valid = true;
      has_valid_license = true;
      has_valid_token = true;
      has_validation = true;
      is_validator = false;
      type_ok_violated = false;
    }
  }
}
"#;
    let (_, _) = check_inline_in(&td, ok_schema, ok_law, ok_map)
        .expect("business valid identifiers allowed");

    // 結論注入に該当する識別子は .atoms と .archmap で exit 65 (`conclusion_injection`)
    for bad_field in [
        "violation_flag",
        "verdict",
        "is_obstruction",
        "is_violated",
        "has_mismatch",
    ] {
        let bad_schema = format!(
            "schema Bad version 1 {{\n  entity E {{\n    {bad_field}: Bool \"bad\";\n  }}\n}}\n"
        );
        let err = check_inline_in(
            &td,
            &bad_schema,
            "law L using Bad {}\n",
            "archmap M using Bad {}\n",
        )
        .unwrap_err();
        assert_eq!(err.exit, LangExitKind::Invalid);
        assert_eq!(err.code, "conclusion_injection", "field `{bad_field}`");
    }

    // CamelCase の型名でも結論注入が検出されること
    let camel_bad =
        "schema Bad version 1 {\n  entity CheckViolationFlag {\n    ok: Bool \"ok\";\n  }\n}\n";
    let err_camel = check_inline_in(
        &td,
        camel_bad,
        "law L using Bad {}\n",
        "archmap M using Bad {}\n",
    )
    .unwrap_err();
    assert_eq!(err_camel.code, "conclusion_injection");

    let bad_origin_map = r#"archmap BadMap using Biz {
  origin o_tlc_verdict observed via runtime_observation @ "src/lib.rs:1-1";
  snapshot s1 by o_tlc_verdict {}
}
"#;
    let err_orig = check_inline_in(&td, ok_schema, ok_law, bad_origin_map).unwrap_err();
    assert_eq!(err_orig.code, "conclusion_injection");

    let bad_mod_map = r#"archmap VerdictMap using Biz {
}
"#;
    let err_mod = check_inline_in(&td, ok_schema, ok_law, bad_mod_map).unwrap_err();
    assert_eq!(err_mod.code, "conclusion_injection");
}

// --- merged from issue7047_dsl_lexer_fmt_check_regressions ---

#[test]
fn issue7047_fmt_comments_pow_paren_lock_and_utf8_lexer() {
    // 1. `////` 区切り線・`(-x)^2` の fmt 冪等性、およびブロック内 `///` の明示拒否（#7069 P-2）
    let law_src = r#"law FmtTest using S {
  //// top delimiter should not become doc comment
  invariant required first(a: A) {
    // inner line comment is non-retained trivia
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
        !fmt1.contains("inner line comment"),
        "`//` line comment must not drift onto `second`: {fmt1}"
    );
    assert!(fmt1.contains("/// top doc directly on second"), "{fmt1}");
    assert!(fmt1.contains("(-a.x)^2"), "{fmt1}");
    assert!(fmt1.contains("-(a.x^2)"), "{fmt1}");
    assert!(fmt1.contains("a.x^2"), "{fmt1}");

    let law_with_inner_doc = r#"law FmtTest using S {
  invariant required first(a: A) {
    /// inner doc comment inside block must be rejected (no silent loss or drift)
    a.x >= 0
  }
}
"#;
    let err_inner = parse_law_file(&SourceFile::new(
        0,
        "fmt_inner.law",
        law_with_inner_doc.to_owned(),
    ))
    .expect_err("in-block `///` must be rejected with misplaced_doc_comment");
    assert_eq!(err_inner.code, "misplaced_doc_comment");
    assert_eq!(err_inner.exit, LangExitKind::Invalid);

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

// --- merged from issue7005_wave3_depth ---

fn assert_depth_err<T: std::fmt::Debug>(res: Result<T, LangError>, label: &str) {
    let err = res.expect_err(&format!("{label}: expected nesting_depth_exceeded error"));
    assert_eq!(
        err.code, "nesting_depth_exceeded",
        "{label}: unexpected code: {err:?}"
    );
    assert_eq!(
        err.exit,
        LangExitKind::Invalid,
        "{label}: expected exit Invalid (65), got {err:?}"
    );
    assert!(err.span.is_some(), "{label}: missing span: {err:?}");
    assert!(err.line.is_some(), "{label}: missing line: {err:?}");
    assert!(err.col.is_some(), "{label}: missing col: {err:?}");
}

#[test]
fn s3_parser_rejects_350_deep_parens_exprs_types_patterns_and_values_with_span() {
    let depth = 350usize;
    assert!(depth > MAX_NESTING_DEPTH);

    // 1. 350 段の括弧入れ子 Law
    let parens_law = format!(
        "law L using S {{\n  invariant required ok() {{ {}true{} }}\n}}\n",
        "(".repeat(depth),
        ")".repeat(depth),
    );
    let f1 = SourceFile::new(0, "parens.law", parens_law);
    assert_depth_err(parse_law_file(&f1), "350 parens");

    // 2. 350 段の単項 `not` 入れ子 Law
    let unary_law = format!(
        "law L using S {{\n  invariant required ok() {{ {}true }}\n}}\n",
        "not ".repeat(depth),
    );
    let f2 = SourceFile::new(1, "unary.law", unary_law);
    assert_depth_err(parse_law_file(&f2), "350 unary");

    // 3. 350 段の右結合 `implies` 入れ子 Law
    let implies_law = format!(
        "law L using S {{\n  invariant required ok() {{ {}true }}\n}}\n",
        "true implies ".repeat(depth),
    );
    let f3 = SourceFile::new(2, "implies.law", implies_law);
    assert_depth_err(parse_law_file(&f3), "350 implies");

    // 4. 350 段の `if ... then ... else` 入れ子 Law
    let if_law = format!(
        "law L using S {{\n  invariant required ok() {{ {}true{} }}\n}}\n",
        "if true then ".repeat(depth),
        " else false".repeat(depth),
    );
    let f4 = SourceFile::new(3, "if.law", if_law);
    assert_depth_err(parse_law_file(&f4), "350 if");

    // 5. 350 段の型入れ子 Schema (`Option<Option<...Bool...>>`)
    let deep_type_schema = format!(
        "schema S version 1 {{\n  entity E \"e\" {{\n    x: {}Bool{} \"x\";\n  }}\n}}\n",
        "Option<".repeat(depth),
        ">".repeat(depth),
    );
    let f5 = SourceFile::new(4, "deep_type.schema", deep_type_schema);
    assert_depth_err(parse_schema_file(&f5), "350 nested type");

    // 6. 350 段のパターン入れ子 Law (`match x { some(some(...none...)) => true; _ => false; }`)
    let deep_pat_law = format!(
        "law L using S {{\n  invariant required ok(x: Option<Bool>) {{\n    match x {{ {}none{} => true; _ => false; }}\n  }}\n}}\n",
        "some(".repeat(depth),
        ")".repeat(depth),
    );
    let f6 = SourceFile::new(5, "deep_pat.law", deep_pat_law);
    assert_depth_err(parse_law_file(&f6), "350 nested pattern");

    // 7. 350 段の値式入れ子 ArchMap (`some(some(...none...))`)
    let deep_val_map = format!(
        "archmap M using S {{\n  origin o1 observed via static_analysis @ \"a.rs:1\";\n  snapshot s0 by o1 {{\n    subject e1: E {{ x = {}none{}; }}\n  }}\n}}\n",
        "some(".repeat(depth),
        ")".repeat(depth),
    );
    let f7 = SourceFile::new(6, "deep_val.archmap", deep_val_map);
    assert_depth_err(parse_archmap_file(&f7), "350 nested value");

    // 8. 350 段の左結合連鎖（`and` / `+` / `*` / `.x`）もパーサ上限で位置付き拒否される
    let deep_and_law = format!(
        "law L using S {{\n  invariant required ok() {{ true{} }}\n}}\n",
        " and true".repeat(depth),
    );
    let f8 = SourceFile::new(7, "deep_and.law", deep_and_law);
    assert_depth_err(parse_law_file(&f8), "350 left-assoc and");

    let deep_add_law = format!(
        "law L using S {{\n  invariant required ok() {{ (0{}) == 0 }}\n}}\n",
        " + 1".repeat(depth),
    );
    let f9 = SourceFile::new(8, "deep_add.law", deep_add_law);
    assert_depth_err(parse_law_file(&f9), "350 left-assoc add");

    let deep_postfix_law = format!(
        "law L using S {{\n  invariant required ok(e: E) {{ e{} == true }}\n}}\n",
        ".x".repeat(depth),
    );
    let f10 = SourceFile::new(9, "deep_postfix.law", deep_postfix_law);
    assert_depth_err(parse_law_file(&f10), "350 postfix chain");
}

#[test]
fn s3_type_checker_guards_synthetic_deep_expr_type_pattern_and_value_asts() {
    let sf = SourceFile::new(
        0,
        "synthetic.law",
        "schema S version 1 { entity E \"e\" { x: Bool \"x\"; } }".to_owned(),
    );
    let sch = parse_schema_file(&sf).unwrap();
    let files = vec![sf];
    let catalog: CheckedSchemaCatalog = check_schema_files(&[sch], &files).unwrap();
    let sp = Span::new(0, 0, 1);

    // 1. 合成深層 Expr をフォーマッタへ渡してもスタックオーバーフローせず整形できる
    //    （`check_expr` / `check_pattern` 自体の深さ制限回帰はクレート内単体テストに移設）
    let sp_expr = Span::new(0, 0, 1);
    let mut deep_expr = Expr {
        kind: archsig_lang::ast::expr::ExprKind::Bool(true),
        span: sp_expr,
    };
    for _ in 0..200 {
        deep_expr = Expr {
            kind: archsig_lang::ast::expr::ExprKind::Unary {
                op: archsig_lang::ast::expr::UnaryOp::Not,
                expr: Box::new(deep_expr),
            },
            span: sp_expr,
        };
    }
    let formatted = archsig_lang::fmt::expr::format_expr(&deep_expr);
    assert!(formatted.contains("true"));

    // 2. 合成深層 TypeExpr (200 段の Option<...>)
    let using_schemas = vec!["S".to_owned()];
    let mut te = TypeExpr {
        kind: TypeExprKind::Primitive(PrimitiveType::Bool),
        span: sp,
    };
    for _ in 0..200 {
        te = TypeExpr {
            kind: TypeExprKind::Option(Box::new(te)),
            span: sp,
        };
    }
    let owners = HashMap::new();
    assert_depth_err(
        resolve_type_in_schemas(&te, &using_schemas, &catalog, &owners, true, &files),
        "synthetic resolve_type_expr 200",
    );

    // 3. 合成深層 ValueExpr (200 段の some(...))
    let mut rty = ResolvedType::Option(Box::new(ResolvedType::Bool));
    for _ in 0..200 {
        rty = ResolvedType::Option(Box::new(rty));
    }
    let mut ve = ValueExpr {
        kind: ValueExprKind::None,
        span: sp,
    };
    for _ in 0..200 {
        ve = ValueExpr {
            kind: ValueExprKind::Some(Box::new(ve)),
            span: sp,
        };
    }
    let snap_subjs = BTreeMap::new();
    let all_subjs = HashMap::new();
    let bparams = HashMap::new();
    let owners_map = BTreeMap::new();
    let all_owners = HashMap::new();
    let vctx = ValueTypeCtx {
        snapshot_id: None,
        using_schemas: &using_schemas,
        catalog: &catalog,
        snapshot_subjects: &snap_subjs,
        all_snapshot_subjects: &all_subjs,
        branch_params: &bparams,
        subject_owners: &owners_map,
        all_snapshot_owners: &all_owners,
        expected_owner_subject: None,
    };
    assert_depth_err(
        check_value_expr(&ve, &rty, &vctx, &files),
        "synthetic check_value_expr 200",
    );
}

#[test]
fn issue7069_p2_doc_comments_preserved_on_subject_and_rejected_elsewhere() {
    // 1. `///` before `subject` in `.archmap` survives `archsig fmt` idempotently.
    let map_src = r#"/// module doc
archmap M using S {
  /// origin doc
  origin o1 observed via static_analysis @ "src/a.rs:1-2";

  /// snapshot doc
  snapshot v1 by o1 {
    /// subject doc line 1
    /// subject doc line 2
    subject e1: E {
      x = 1;
    }
  }
}
"#;
    let sf = SourceFile::new(0, "maps/m.archmap", map_src.to_owned());
    let parsed = parse_archmap_file(&sf).expect("subject doc comment must parse");
    let formatted = format_archmap_file(&parsed);
    assert!(formatted.contains("/// subject doc line 1\n"));
    assert!(formatted.contains("/// subject doc line 2\n"));
    let reparsed = parse_archmap_file(&SourceFile::new(1, "maps/m.archmap", formatted.clone()))
        .expect("formatted archmap must reparse");
    assert_eq!(format_archmap_file(&reparsed), formatted);

    // 2. `///` before non-declaration items (e.g. `allow` in `.law`, field assign in `subject`, trailing `}`)
    //    must be rejected with `misplaced_doc_comment` (exit 65) — zero silent loss.
    let bad_law = r#"law L using S {
  change c(e: E, k: Z) {
    /// misplaced before allow
    allow e.x = e.x + k;
  }
}
"#;
    let err_law = parse_law_file(&SourceFile::new(2, "laws/l.law", bad_law.to_owned()))
        .expect_err("/// before allow must be rejected");
    assert_eq!(err_law.code, "misplaced_doc_comment");
    assert_eq!(err_law.exit, LangExitKind::Invalid);

    let bad_assign = r#"archmap M using S {
  origin o1 observed via static_analysis @ "src/a.rs:1-2";
  snapshot v1 by o1 {
    subject e1: E {
      /// misplaced before field assign
      x = 1;
    }
  }
}
"#;
    let err_assign =
        parse_archmap_file(&SourceFile::new(3, "maps/m.archmap", bad_assign.to_owned()))
            .expect_err("/// before field assign must be rejected");
    assert_eq!(err_assign.code, "misplaced_doc_comment");
    assert_eq!(err_assign.exit, LangExitKind::Invalid);

    let bad_trailing = r#"archmap M using S {
  origin o1 observed via static_analysis @ "src/a.rs:1-2";
  snapshot v1 by o1 {
    subject e1: E {
      x = 1;
    }
    /// trailing doc before closing brace
  }
}
"#;
    let err_trailing = parse_archmap_file(&SourceFile::new(
        4,
        "maps/m.archmap",
        bad_trailing.to_owned(),
    ))
    .expect_err("trailing /// before `}` must be rejected");
    assert_eq!(err_trailing.code, "misplaced_doc_comment");
    assert_eq!(err_trailing.exit, LangExitKind::Invalid);
}
