//! Issue #7005 Wave 3 (S-3): 深い入れ子（300 段超の括弧・式・単項/含意・型・パターン・値式および
//! 合成 AST の型検査）がスタックオーバーフローで abort せず、位置つき `LangError`（exit 65）で返る回帰テスト。

use archsig_lang::ast::archmap::{ValueExpr, ValueExprKind};
use archsig_lang::ast::expr::{Expr, ExprKind, Pattern, PatternKind, UnaryOp};
use archsig_lang::ast::types::{PrimitiveType, TypeExpr, TypeExprKind};
use archsig_lang::check::expr_type::{ExprCheckEnv, check_expr};
use archsig_lang::check::pattern::check_pattern;
use archsig_lang::check::schema::{CheckedSchemaCatalog, ResolvedType, check_schema_files};
use archsig_lang::check::type_resolve::resolve_type_in_schemas;
use archsig_lang::check::value_type::{ValueTypeCtx, check_value_expr};
use archsig_lang::error::{LangError, LangExitKind};
use archsig_lang::parser::MAX_NESTING_DEPTH;
use archsig_lang::parser::archmap::parse_archmap_file;
use archsig_lang::parser::law::parse_law_file;
use archsig_lang::parser::schema::parse_schema_file;
use archsig_lang::span::{SourceFile, Span};
use std::collections::{BTreeMap, HashMap};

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

    // 1. 合成深層 Expr (200 段の Unary Not)
    let mut expr = Expr {
        kind: ExprKind::Bool(true),
        span: sp,
    };
    for _ in 0..200 {
        expr = Expr {
            kind: ExprKind::Unary {
                op: UnaryOp::Not,
                expr: Box::new(expr),
            },
            span: sp,
        };
    }
    let views = HashMap::new();
    let aliases = HashMap::new();
    let using_schemas = vec!["S".to_owned()];
    let mut env = ExprCheckEnv {
        using_schemas: &using_schemas,
        catalog: &catalog,
        vars: HashMap::new(),
        bound_owners: HashMap::new(),
        views: &views,
        view_aliases: &aliases,
        allow_prime: false,
        allow_views: false,
        next_anon_owner: 0,
        depth: 0,
    };
    assert_depth_err(
        check_expr(&expr, Some(&ResolvedType::Bool), &mut env, &files),
        "synthetic check_expr 200",
    );
    // 合成深層 Expr をフォーマッタへ渡してもスタックオーバーフローせず整形できる
    let formatted = archsig_lang::fmt::expr::format_expr(&expr);
    assert!(formatted.contains("true"));

    // 2. 合成深層 TypeExpr (200 段の Option<...>)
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

    // 3. 合成深層 Pattern (200 段の some(...)) & 対応する ResolvedType
    let mut pat = Pattern {
        kind: PatternKind::None,
        span: sp,
    };
    let mut rty = ResolvedType::Option(Box::new(ResolvedType::Bool));
    for _ in 0..200 {
        pat = Pattern {
            kind: PatternKind::Some(Box::new(pat)),
            span: sp,
        };
        rty = ResolvedType::Option(Box::new(rty));
    }
    let outer = HashMap::new();
    let mut arm_vars = HashMap::new();
    assert_depth_err(
        check_pattern(
            &pat,
            &rty,
            &using_schemas,
            &catalog,
            &outer,
            &mut arm_vars,
            &files,
        ),
        "synthetic check_pattern 200",
    );

    // 4. 合成深層 ValueExpr (200 段の some(...))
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
