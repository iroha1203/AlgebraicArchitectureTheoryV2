//! Issue #6913 言語層回帰テスト:
//! - Area 1: 事実単位 `@ SourceAnchor` の構文解析・整形冪等・由来検査・`lock --relocate`
//! - Area 2: フィールド位置の文脈キーワード許容（`.atoms`/`.archmap`/`.law`）と予約境界
//! - Area 3: 結論注入判定の単語トークン精度化・`.archmap` 拡張・`.law` 適用外

use archsig_lang::check::{check_bundle, load_workspace};
use archsig_lang::error::{LangError, LangExitKind};
use archsig_lang::fmt::archmap::format_archmap_file;
use archsig_lang::fmt::law::format_law_file;
use archsig_lang::fmt::schema::format_schema_file;
use archsig_lang::lock::{AnchorStatus, check_lock, relocate_lock, update_lock_safe};
use archsig_lang::parser::archmap::parse_archmap_file;
use archsig_lang::parser::law::parse_law_file;
use archsig_lang::parser::schema::parse_schema_file;
use archsig_lang::parser::workspace::parse_workspace_file;
use archsig_lang::span::SourceFile;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

static TEST_COUNTER: AtomicU64 = AtomicU64::new(1);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(prefix: &str) -> Self {
        let id = TEST_COUNTER.fetch_add(1, Ordering::Relaxed);
        let p = std::env::temp_dir().join(format!(
            "archsig_lang_6913_{prefix}_{}_{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&p);
        fs::create_dir_all(&p).expect("create temp dir");
        Self { path: p }
    }

    fn write(&self, rel: &str, contents: &str) -> PathBuf {
        let p = self.path.join(rel);
        if let Some(parent) = p.parent() {
            fs::create_dir_all(parent).expect("create parent");
        }
        fs::write(&p, contents).expect("write test file");
        p
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn check_inline_in(
    td: &TempDir,
    schema: &str,
    law: &str,
    archmap: &str,
) -> Result<(PathBuf, archsig_lang::check::CheckedBundle), LangError> {
    let ws = r#"workspace Inline {
  root ".";
  schemas ["a.atoms"];
  laws ["a.law"];
  maps ["a.archmap"];
}
"#;
    let ws_path = td.write("archsig.workspace", ws);
    td.write("a.atoms", schema);
    td.write("a.law", law);
    td.write("a.archmap", archmap);

    let ws_file = SourceFile::new(0, "archsig.workspace", ws.to_owned());
    let ws_ast = parse_workspace_file(&ws_file)?;
    let s_file = SourceFile::new(1, "a.atoms", schema.to_owned());
    let s_ast = parse_schema_file(&s_file)?;
    let l_file = SourceFile::new(2, "a.law", law.to_owned());
    let l_ast = parse_law_file(&l_file)?;
    let m_file = SourceFile::new(3, "a.archmap", archmap.to_owned());
    let m_ast = parse_archmap_file(&m_file)?;

    let bundle = check_bundle(
        vec![ws_file, s_file, l_file, m_file],
        &ws_ast,
        &[s_ast],
        &[l_ast],
        &[m_ast],
        None,
    )?;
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
    assert!(pass1.contains("trace tr on Item subject a observing Z by sa_obs @ \"src/app.rs:7-7\""));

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
    assert!(updated_map.contains("trace tr on Item subject a observing Z by sa_obs @ \"src/app.rs:9-9\""));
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
    let s1 = format_schema_file(&parse_schema_file(&SourceFile::new(0, "a.atoms", schema.to_owned())).unwrap());
    let s2 = format_schema_file(&parse_schema_file(&SourceFile::new(0, "a.atoms", s1.clone())).unwrap());
    assert_eq!(s1, s2);

    let l1 = format_law_file(&parse_law_file(&SourceFile::new(1, "a.law", law.to_owned())).unwrap());
    let l2 = format_law_file(&parse_law_file(&SourceFile::new(1, "a.law", l1.clone())).unwrap());
    assert_eq!(l1, l2);

    let m1 = format_archmap_file(&parse_archmap_file(&SourceFile::new(2, "a.archmap", map.to_owned())).unwrap());
    let m2 = format_archmap_file(&parse_archmap_file(&SourceFile::new(2, "a.archmap", m1.clone())).unwrap());
    assert_eq!(m1, m2);

    // 予約語制御: from/to や式コアキーワード (true, and, if, let) は field 宣言名に使えない
    for bad in ["from", "to", "true", "false", "and", "or", "not", "if", "let"] {
        let bad_schema = format!(
            "schema Bad version 1 {{\n  entity E {{\n    {bad}: Z \"bad\";\n  }}\n}}\n"
        );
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
    let (_, _) =
        check_inline_in(&td, ok_schema, ok_law, ok_map).expect("business valid identifiers allowed");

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
    let camel_bad = "schema Bad version 1 {\n  entity CheckViolationFlag {\n    ok: Bool \"ok\";\n  }\n}\n";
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
