//! Schema DSL（`*.atoms`）パーサ（`definitions.md §3`）。

use crate::ast::schema::{
    AlignDecl, ArrowDecl, CtorDecl, DataDecl, EntityDecl, FieldDecl, OwnerClause, SchemaDecl,
    SchemaFile, SchemaItem, SchemaUse,
};
use crate::error::LangResult;
use crate::lexer::{TokenKind, lex_source};
use crate::parser::Parser;
use crate::parser::types::{
    parse_field_decl_name, parse_field_path, parse_pos_u64, parse_type_expr, parse_type_ref,
};
use crate::span::SourceFile;

pub fn parse_schema_file(file: &SourceFile) -> LangResult<SchemaFile> {
    let lex = lex_source(file)?;
    let mut p = Parser::new(file, &lex.tokens, &lex.doc_comments);
    let mut schemas = Vec::new();
    while !p.at_eof() {
        schemas.push(parse_schema_decl(&mut p)?);
    }
    if schemas.is_empty() {
        return Err(p.err_here(
            "syntax_error",
            "schema file must contain at least one `schema` declaration",
        ));
    }
    p.expect_eof()?;
    Ok(SchemaFile { schemas })
}

fn parse_schema_decl(p: &mut Parser<'_>) -> LangResult<SchemaDecl> {
    let doc_comments = p.take_doc_comments()?;
    let start = p.peek().span.start;
    p.expect_kw("schema")?;
    let (name, _) = p.expect_upper()?;
    p.expect_kw("version")?;
    let (version, _) = parse_pos_u64(p)?;
    p.expect(&TokenKind::LBrace)?;

    let mut uses = Vec::new();
    while p.at_kw("use") {
        let u_start = p.peek().span.start;
        p.bump();
        let (target, _) = p.expect_upper()?;
        let alias = if p.eat_kw("as") {
            Some(p.expect_upper()?.0)
        } else {
            None
        };
        p.expect(&TokenKind::Semi)?;
        uses.push(SchemaUse {
            target,
            alias,
            span: p.span_from(u_start),
        });
    }

    let mut items = Vec::new();
    while *p.peek_kind() != TokenKind::RBrace {
        items.push(parse_schema_item(p)?);
    }
    p.reject_unattached_doc_comments_before_current()?;
    p.expect(&TokenKind::RBrace)?;
    Ok(SchemaDecl {
        doc_comments,
        name,
        version,
        uses,
        items,
        span: p.span_from(start),
    })
}

fn parse_schema_item(p: &mut Parser<'_>) -> LangResult<SchemaItem> {
    let doc_comments = p.take_doc_comments()?;
    if p.at_kw("entity") {
        Ok(SchemaItem::Entity(parse_entity_decl(p, doc_comments)?))
    } else if p.at_kw("arrow") {
        Ok(SchemaItem::Arrow(parse_arrow_decl(p, doc_comments)?))
    } else if p.at_kw("data") {
        Ok(SchemaItem::Data(parse_data_decl(p, doc_comments)?))
    } else if p.at_kw("align") {
        Ok(SchemaItem::Align(parse_align_decl(p, doc_comments)?))
    } else {
        Err(p.err_here(
            "syntax_error",
            format!(
                "expected `entity`, `arrow`, `data`, or `align`, found {}",
                p.peek_kind().describe()
            ),
        ))
    }
}

fn parse_owner_clause(p: &mut Parser<'_>) -> LangResult<OwnerClause> {
    let start = p.peek().span.start;
    p.expect_kw("owned")?;
    p.expect_kw("by")?;
    let (param_name, _) = p.expect_lower()?;
    p.expect(&TokenKind::Colon)?;
    let owner_type = parse_type_ref(p)?;
    Ok(OwnerClause {
        param_name,
        owner_type,
        span: p.span_from(start),
    })
}

fn parse_opt_meaning(p: &mut Parser<'_>) -> LangResult<Option<String>> {
    if matches!(p.peek_kind(), TokenKind::StringLit(_)) {
        Ok(Some(p.expect_string()?.0))
    } else {
        Ok(None)
    }
}

fn parse_field_decl(p: &mut Parser<'_>) -> LangResult<FieldDecl> {
    let doc_comments = p.take_doc_comments()?;
    let start = p.peek().span.start;
    let (name, _) = parse_field_decl_name(p)?;
    p.expect(&TokenKind::Colon)?;
    let ty = parse_type_expr(p)?;
    let (meaning, _) = p.expect_string()?;
    p.expect(&TokenKind::Semi)?;
    Ok(FieldDecl {
        doc_comments,
        name,
        ty,
        meaning,
        span: p.span_from(start),
    })
}

fn parse_entity_decl(p: &mut Parser<'_>, doc_comments: Vec<String>) -> LangResult<EntityDecl> {
    let start = p.peek().span.start;
    p.expect_kw("entity")?;
    let (name, _) = p.expect_upper()?;
    let owned_by = if p.at_kw("owned") {
        Some(parse_owner_clause(p)?)
    } else {
        None
    };
    let meaning = parse_opt_meaning(p)?;
    p.expect(&TokenKind::LBrace)?;
    let mut fields = Vec::new();
    while *p.peek_kind() != TokenKind::RBrace {
        fields.push(parse_field_decl(p)?);
    }
    p.reject_unattached_doc_comments_before_current()?;
    p.expect(&TokenKind::RBrace)?;
    Ok(EntityDecl {
        doc_comments,
        name,
        owned_by,
        meaning,
        fields,
        span: p.span_from(start),
    })
}

fn parse_arrow_decl(p: &mut Parser<'_>, doc_comments: Vec<String>) -> LangResult<ArrowDecl> {
    let start = p.peek().span.start;
    p.expect_kw("arrow")?;
    let (name, _) = p.expect_upper()?;
    let owned_by = parse_owner_clause(p)?;
    let meaning = parse_opt_meaning(p)?;
    p.expect(&TokenKind::LBrace)?;
    p.expect_kw("from")?;
    p.expect(&TokenKind::Colon)?;
    let from = parse_type_ref(p)?;
    p.expect(&TokenKind::Semi)?;
    p.expect_kw("to")?;
    p.expect(&TokenKind::Colon)?;
    let to = parse_type_ref(p)?;
    p.expect(&TokenKind::Semi)?;
    let mut fields = Vec::new();
    while *p.peek_kind() != TokenKind::RBrace {
        fields.push(parse_field_decl(p)?);
    }
    p.reject_unattached_doc_comments_before_current()?;
    p.expect(&TokenKind::RBrace)?;
    Ok(ArrowDecl {
        doc_comments,
        name,
        owned_by,
        meaning,
        from,
        to,
        fields,
        span: p.span_from(start),
    })
}

fn parse_data_decl(p: &mut Parser<'_>, doc_comments: Vec<String>) -> LangResult<DataDecl> {
    let start = p.peek().span.start;
    p.expect_kw("data")?;
    let (name, _) = p.expect_upper()?;
    let meaning = parse_opt_meaning(p)?;
    p.expect(&TokenKind::LBrace)?;
    let mut ctors = Vec::new();
    while *p.peek_kind() != TokenKind::RBrace {
        let c_docs = p.take_doc_comments()?;
        let c_start = p.peek().span.start;
        let (c_name, _) = p.expect_upper()?;
        let mut args = Vec::new();
        if p.eat(&TokenKind::LParen) {
            args.push(parse_type_expr(p)?);
            while p.eat(&TokenKind::Comma) {
                args.push(parse_type_expr(p)?);
            }
            p.expect(&TokenKind::RParen)?;
        }
        let (c_meaning, _) = p.expect_string()?;
        p.expect(&TokenKind::Semi)?;
        ctors.push(CtorDecl {
            doc_comments: c_docs,
            name: c_name,
            args,
            meaning: c_meaning,
            span: p.span_from(c_start),
        });
    }
    if ctors.is_empty() {
        return Err(p.err_here(
            "syntax_error",
            format!("`data {name}` must declare at least one constructor"),
        ));
    }
    p.reject_unattached_doc_comments_before_current()?;
    p.expect(&TokenKind::RBrace)?;
    Ok(DataDecl {
        doc_comments,
        name,
        meaning,
        ctors,
        span: p.span_from(start),
    })
}

fn parse_align_decl(p: &mut Parser<'_>, doc_comments: Vec<String>) -> LangResult<AlignDecl> {
    let start = p.peek().span.start;
    p.expect_kw("align")?;
    let from = parse_field_path(p)?;
    p.expect(&TokenKind::Arrow)?;
    let to = parse_field_path(p)?;
    let (meaning, _) = p.expect_string()?;
    p.expect(&TokenKind::Semi)?;
    Ok(AlignDecl {
        doc_comments,
        from,
        to,
        meaning,
        span: p.span_from(start),
    })
}
