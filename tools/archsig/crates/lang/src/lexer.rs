//! 統一 DSL 全書式共通の字句解析器（`definitions.md §1` 準拠）。

use crate::error::{LangError, LangResult};
use crate::span::{SourceFile, Span};
use num_bigint::BigInt;
use num_traits::Zero;
use std::collections::HashSet;
use std::sync::LazyLock;

/// `definitions.md §1.4` で定められた小文字予約語一覧。
pub const LOWER_KEYWORDS: &[&str] = &[
    "after",
    "alias",
    "align",
    "allow",
    "allow_symmetry",
    "and",
    "archmap",
    "arrow",
    "as",
    "between",
    "branch",
    "bridge",
    "by",
    "candidate",
    "change",
    "changes",
    "check_word",
    "correspondence",
    "cost",
    "count",
    "data",
    "default_snapshot",
    "domain",
    "else",
    "entity",
    "exists",
    "expose",
    "extends",
    "false",
    "fix",
    "fn",
    "forall",
    "from",
    "goal",
    "human_adopted",
    "if",
    "implies",
    "in",
    "interpretation",
    "invariant",
    "invertible",
    "law",
    "laws",
    "let",
    "lift",
    "lift_word",
    "limit",
    "llm_candidate",
    "lock",
    "map",
    "maps",
    "match",
    "max_concurrent_changes",
    "max_length",
    "max_steps",
    "max_temporary_bridges",
    "migration",
    "missing",
    "mod",
    "none",
    "not",
    "note",
    "observe_cost",
    "observed",
    "observing",
    "on",
    "operation",
    "optional",
    "optional_reads",
    "or",
    "origin",
    "owned",
    "phase",
    "preserve",
    "proposed",
    "reads",
    "rem",
    "remove",
    "required",
    "resource",
    "root",
    "runtime_observation",
    "schema",
    "schemas",
    "self",
    "snapshot",
    "some",
    "specification",
    "static_analysis",
    "step",
    "subject",
    "sum",
    "symmetry",
    "then",
    "to",
    "trace",
    "transition",
    "translate",
    "true",
    "unit",
    "update",
    "use",
    "using",
    "version",
    "via",
    "view",
    "when",
    "where",
    "width",
    "workspace",
];

/// `definitions.md §1.4` で定められた組み込み型名（`UpperIdent` 予約語）。
pub const BUILTIN_TYPE_NAMES: &[&str] = &[
    "Unit", "Bool", "Text", "Z", "Q", "Fp", "Ref", "Owned", "List", "Set", "Option", "Map", "Fn",
];

static LOWER_KW_SET: LazyLock<HashSet<&'static str>> =
    LazyLock::new(|| LOWER_KEYWORDS.iter().copied().collect());

static BUILTIN_TYPE_SET: LazyLock<HashSet<&'static str>> =
    LazyLock::new(|| BUILTIN_TYPE_NAMES.iter().copied().collect());

pub fn is_lower_keyword(s: &str) -> bool {
    LOWER_KW_SET.contains(s)
}

/// フィールド名位置（`.atoms` 宣言・`.archmap` 代入・`.law` フィールドアクセス等）で
/// エスケープなしに識別子として使用できる文脈キーワードか判定する（式・値語彙と端点 `from`/`to` は除外）。
pub fn is_field_contextual_keyword(s: &str) -> bool {
    is_lower_keyword(s)
        && !matches!(
            s,
            "true"
                | "false"
                | "unit"
                | "none"
                | "some"
                | "missing"
                | "self"
                | "and"
                | "or"
                | "not"
                | "implies"
                | "in"
                | "mod"
                | "rem"
                | "if"
                | "then"
                | "else"
                | "let"
                | "match"
                | "fn"
                | "forall"
                | "exists"
                | "from"
                | "to"
        )
}

/// `.atoms` のエンティティ・アロー配下のフィールド宣言名として受理できる識別子か判定する。
pub fn is_valid_field_decl_name(s: &str) -> bool {
    let mut bytes = s.bytes();
    let Some(first) = bytes.next() else {
        return false;
    };
    first.is_ascii_lowercase()
        && bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_')
        && (!is_lower_keyword(s) || is_field_contextual_keyword(s))
}

/// フィールド参照・代入・制約位置（`FieldKey`：`from`/`to` を含む）として受理できる識別子か判定する。
pub fn is_valid_field_key(s: &str) -> bool {
    is_valid_field_decl_name(s) || matches!(s, "from" | "to")
}

pub fn is_builtin_type_name(s: &str) -> bool {
    BUILTIN_TYPE_SET.contains(s)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TokenKind {
    UpperIdent(String),
    LowerIdent(String),
    Keyword(String),
    BuiltinType(String),
    Underscore,
    SnapRef { snapshot: String, subject: String },
    StringLit(String),
    IntLit(BigInt),
    RatLit { num: BigInt, den: BigInt },
    LBrace,
    RBrace,
    LParen,
    RParen,
    LBracket,
    RBracket,
    Comma,
    Semi,
    Colon,
    Dot,
    DotDot,
    Prime,
    At,
    FatArrow,
    Arrow,
    EqEq,
    NotEq,
    LtEq,
    GtEq,
    Lt,
    Gt,
    Eq,
    Plus,
    Minus,
    Star,
    Caret,
    Pipe,
    Eof,
}

impl TokenKind {
    pub fn describe(&self) -> String {
        match self {
            TokenKind::UpperIdent(s) => format!("UpperIdent `{s}`"),
            TokenKind::LowerIdent(s) => format!("LowerIdent `{s}`"),
            TokenKind::Keyword(s) => format!("keyword `{s}`"),
            TokenKind::BuiltinType(s) => format!("builtin type `{s}`"),
            TokenKind::Underscore => "`_`".to_owned(),
            TokenKind::SnapRef { snapshot, subject } => format!("`@{snapshot}/{subject}`"),
            TokenKind::StringLit(s) => format!("string literal \"{s}\""),
            TokenKind::IntLit(n) => format!("integer `{n}`"),
            TokenKind::RatLit { num, den } => format!("rational `{num}/{den}`"),
            TokenKind::LBrace => "`{`".to_owned(),
            TokenKind::RBrace => "`}`".to_owned(),
            TokenKind::LParen => "`(`".to_owned(),
            TokenKind::RParen => "`)`".to_owned(),
            TokenKind::LBracket => "`[`".to_owned(),
            TokenKind::RBracket => "`]`".to_owned(),
            TokenKind::Comma => "`,`".to_owned(),
            TokenKind::Semi => "`;`".to_owned(),
            TokenKind::Colon => "`:`".to_owned(),
            TokenKind::Dot => "`.`".to_owned(),
            TokenKind::DotDot => "`..`".to_owned(),
            TokenKind::Prime => "`'`".to_owned(),
            TokenKind::At => "`@`".to_owned(),
            TokenKind::FatArrow => "`=>`".to_owned(),
            TokenKind::Arrow => "`->`".to_owned(),
            TokenKind::EqEq => "`==`".to_owned(),
            TokenKind::NotEq => "`!=`".to_owned(),
            TokenKind::LtEq => "`<=`".to_owned(),
            TokenKind::GtEq => "`>=`".to_owned(),
            TokenKind::Lt => "`<`".to_owned(),
            TokenKind::Gt => "`>`".to_owned(),
            TokenKind::Eq => "`=`".to_owned(),
            TokenKind::Plus => "`+`".to_owned(),
            TokenKind::Minus => "`-`".to_owned(),
            TokenKind::Star => "`*`".to_owned(),
            TokenKind::Caret => "`^`".to_owned(),
            TokenKind::Pipe => "`|`".to_owned(),
            TokenKind::Eof => "EOF".to_owned(),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DocComment {
    pub span: Span,
    pub text: String,
}

#[derive(Clone, Debug)]
pub struct LexOutput {
    pub tokens: Vec<Token>,
    pub doc_comments: Vec<DocComment>,
}

/// 入力ソース全体の UTF-8 文字規律を検査し、トークン列へ変換する。
pub fn lex_source(file: &SourceFile) -> LangResult<LexOutput> {
    validate_unicode_discipline(file)?;
    let bytes = file.text.as_bytes();
    let len = bytes.len();
    let mut pos = 0usize;
    let mut tokens = Vec::new();
    let mut doc_comments = Vec::new();

    while pos < len {
        let b = bytes[pos];
        if matches!(b, b' ' | b'\t' | b'\n' | b'\r') {
            pos += 1;
            continue;
        }
        if b == b'/' {
            if pos + 1 < len && bytes[pos + 1] == b'/' {
                let start = pos;
                let is_doc = pos + 2 < len
                    && bytes[pos + 2] == b'/'
                    && !(pos + 3 < len && bytes[pos + 3] == b'/');
                pos += if is_doc { 3 } else { 2 };
                let content_start = pos;
                while pos < len && bytes[pos] != b'\n' {
                    pos += 1;
                }
                if is_doc {
                    let raw = file.text[content_start..pos].trim_end_matches('\r');
                    let trimmed = raw.strip_prefix(' ').unwrap_or(raw).to_owned();
                    doc_comments.push(DocComment {
                        span: Span::new(file.id, start, pos),
                        text: trimmed,
                    });
                }
                continue;
            }
            if pos + 1 < len && bytes[pos + 1] == b'*' {
                return Err(lex_err(
                    file,
                    pos,
                    pos + 2,
                    "block_comment_forbidden",
                    "block comments `/* ... */` are not supported; use `//` line comments",
                ));
            }
            return Err(lex_err(
                file,
                pos,
                pos + 1,
                "unexpected_char",
                "unexpected `/` (variable division is forbidden; use rational literals like `3/2` without spaces)",
            ));
        }

        if b == b'"' {
            let (s, next_pos) = scan_string(file, pos)?;
            tokens.push(Token {
                kind: TokenKind::StringLit(s),
                span: Span::new(file.id, pos, next_pos),
            });
            pos = next_pos;
            continue;
        }

        if b.is_ascii_digit() {
            let (kind, next_pos) = scan_number(file, pos)?;
            tokens.push(Token {
                kind,
                span: Span::new(file.id, pos, next_pos),
            });
            pos = next_pos;
            continue;
        }

        if b == b'@' {
            if pos + 1 < len && bytes[pos + 1].is_ascii_lowercase() {
                let (kind, next_pos) = scan_snap_ref(file, pos)?;
                tokens.push(Token {
                    kind,
                    span: Span::new(file.id, pos, next_pos),
                });
                pos = next_pos;
                continue;
            }
            if pos + 1 < len && bytes[pos + 1].is_ascii_uppercase() {
                return Err(lex_err(
                    file,
                    pos,
                    pos + 2,
                    "invalid_snap_ref",
                    "snapshot reference `@snapshot/subject` must use lowercase identifiers",
                ));
            }
            tokens.push(Token {
                kind: TokenKind::At,
                span: Span::new(file.id, pos, pos + 1),
            });
            pos += 1;
            continue;
        }

        if b == b'_' {
            let next = pos + 1;
            if next < len && is_ident_continue(bytes[next]) {
                return Err(lex_err(
                    file,
                    pos,
                    next + 1,
                    "invalid_identifier",
                    "identifiers cannot start with `_`; standalone `_` is reserved as wildcard",
                ));
            }
            tokens.push(Token {
                kind: TokenKind::Underscore,
                span: Span::new(file.id, pos, next),
            });
            pos = next;
            continue;
        }

        if b.is_ascii_alphabetic() {
            let start = pos;
            pos += 1;
            while pos < len && is_ident_continue(bytes[pos]) {
                pos += 1;
            }
            let ident = &file.text[start..pos];
            let kind = if b.is_ascii_uppercase() {
                if is_builtin_type_name(ident) {
                    TokenKind::BuiltinType(ident.to_owned())
                } else {
                    TokenKind::UpperIdent(ident.to_owned())
                }
            } else if is_lower_keyword(ident) {
                TokenKind::Keyword(ident.to_owned())
            } else {
                TokenKind::LowerIdent(ident.to_owned())
            };
            tokens.push(Token {
                kind,
                span: Span::new(file.id, start, pos),
            });
            continue;
        }

        let (kind, width) = scan_punct(file, pos)?;
        tokens.push(Token {
            kind,
            span: Span::new(file.id, pos, pos + width),
        });
        pos += width;
    }

    tokens.push(Token {
        kind: TokenKind::Eof,
        span: Span::new(file.id, len, len),
    });

    Ok(LexOutput {
        tokens,
        doc_comments,
    })
}

fn validate_unicode_discipline(file: &SourceFile) -> LangResult<()> {
    if file.text.starts_with('\u{FEFF}') {
        return Err(lex_err(
            file,
            0,
            '\u{FEFF}'.len_utf8(),
            "utf8_bom_forbidden",
            "UTF-8 BOM is forbidden in ArchSig DSL files",
        ));
    }
    for (idx, ch) in file.text.char_indices() {
        let end = idx + ch.len_utf8();
        if is_forbidden_invisible_unicode(ch) {
            return Err(lex_err(
                file,
                idx,
                end,
                "invisible_unicode_forbidden",
                format!(
                    "invisible or bidirectional Unicode character U+{:04X} is forbidden",
                    ch as u32
                ),
            ));
        }
        if (('\u{0000}'..='\u{001F}').contains(&ch) && !matches!(ch, '\t' | '\n' | '\r'))
            || ch == '\u{007F}'
        {
            return Err(lex_err(
                file,
                idx,
                end,
                "control_char_forbidden",
                format!("control character U+{:04X} is forbidden", ch as u32),
            ));
        }
    }
    Ok(())
}

fn is_forbidden_invisible_unicode(ch: char) -> bool {
    matches!(
        ch,
        '\u{00AD}'
            | '\u{034F}'
            | '\u{061C}'
            | '\u{115F}'..='\u{1160}'
            | '\u{17B4}'..='\u{17B5}'
            | '\u{180E}'
            | '\u{200B}'..='\u{200F}'
            | '\u{202A}'..='\u{202E}'
            | '\u{2060}'..='\u{206F}'
            | '\u{3164}'
            | '\u{FE00}'..='\u{FE0F}'
            | '\u{FEFF}'
            | '\u{FFA0}'
            | '\u{FFF9}'..='\u{FFFB}'
            | '\u{E0000}'..='\u{E007F}'
            | '\u{E0100}'..='\u{E01EF}'
    )
}

fn is_ident_continue(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn scan_string(file: &SourceFile, start: usize) -> LangResult<(String, usize)> {
    let bytes = file.text.as_bytes();
    let len = bytes.len();
    let mut pos = start + 1;
    let mut out = String::new();

    while pos < len {
        let b = bytes[pos];
        if b == b'"' {
            return Ok((out, pos + 1));
        }
        if b == b'\n' || b == b'\r' {
            return Err(lex_err(
                file,
                start,
                pos,
                "unterminated_string",
                "raw newline inside string literal is forbidden; use `\\n`",
            ));
        }
        if b == b'\\' {
            if pos + 1 >= len {
                return Err(lex_err(
                    file,
                    start,
                    pos + 1,
                    "unterminated_string",
                    "unterminated escape sequence in string literal",
                ));
            }
            let esc = bytes[pos + 1];
            match esc {
                b'"' => out.push('"'),
                b'\\' => out.push('\\'),
                b'n' => out.push('\n'),
                b't' => out.push('\t'),
                _ => {
                    let ch = file.text[pos + 1..].chars().next().unwrap_or('\u{FFFD}');
                    return Err(lex_err(
                        file,
                        pos,
                        pos + 1 + ch.len_utf8(),
                        "invalid_escape",
                        format!(
                            "unsupported escape `\\{ch}` in string literal (allowed: \\\", \\\\, \\n, \\t)"
                        ),
                    ));
                }
            }
            pos += 2;
            continue;
        }
        let ch = file.text[pos..]
            .chars()
            .next()
            .expect("pos is on valid char boundary");
        out.push(ch);
        pos += ch.len_utf8();
    }

    Err(lex_err(
        file,
        start,
        len,
        "unterminated_string",
        "unterminated string literal",
    ))
}

fn scan_digits(bytes: &[u8], start: usize) -> usize {
    let mut pos = start;
    while pos < bytes.len() && bytes[pos].is_ascii_digit() {
        pos += 1;
    }
    pos
}

fn check_no_leading_zero(file: &SourceFile, start: usize, end: usize) -> LangResult<()> {
    let s = &file.text[start..end];
    if s.len() > 1 && s.starts_with('0') {
        return Err(lex_err(
            file,
            start,
            end,
            "leading_zero_forbidden",
            format!("leading zero in integer literal `{s}` is forbidden"),
        ));
    }
    Ok(())
}

fn scan_number(file: &SourceFile, start: usize) -> LangResult<(TokenKind, usize)> {
    let bytes = file.text.as_bytes();
    let len = bytes.len();
    let num_end = scan_digits(bytes, start);
    check_no_leading_zero(file, start, num_end)?;

    if num_end < len {
        let next = bytes[num_end];
        if next == b'.' && num_end + 1 < len && bytes[num_end + 1].is_ascii_digit() {
            let frac_end = scan_digits(bytes, num_end + 1);
            return Err(lex_err(
                file,
                start,
                frac_end,
                "floating_point_forbidden",
                format!(
                    "floating-point literal `{}` is forbidden; use exact rational `a/b` or integer",
                    &file.text[start..frac_end]
                ),
            ));
        }
        if matches!(next, b'e' | b'E') {
            let mut exp_pos = num_end + 1;
            if exp_pos < len && matches!(bytes[exp_pos], b'+' | b'-') {
                exp_pos += 1;
            }
            if exp_pos < len && bytes[exp_pos].is_ascii_digit() {
                let exp_end = scan_digits(bytes, exp_pos);
                return Err(lex_err(
                    file,
                    start,
                    exp_end,
                    "floating_point_forbidden",
                    format!(
                        "scientific/floating-point literal `{}` is forbidden; use exact integer or rational",
                        &file.text[start..exp_end]
                    ),
                ));
            }
        }
        if next == b'/' && num_end + 1 < len && bytes[num_end + 1].is_ascii_digit() {
            let den_start = num_end + 1;
            let den_end = scan_digits(bytes, den_start);
            check_no_leading_zero(file, den_start, den_end)?;
            if den_end < len && bytes[den_end] == b'.' {
                return Err(lex_err(
                    file,
                    start,
                    den_end + 1,
                    "floating_point_forbidden",
                    "floating-point literal is forbidden",
                ));
            }
            let num: BigInt = file.text[start..num_end]
                .parse()
                .map_err(|_| lex_err(file, start, num_end, "invalid_number", "invalid integer"))?;
            let den: BigInt = file.text[den_start..den_end].parse().map_err(|_| {
                lex_err(
                    file,
                    den_start,
                    den_end,
                    "invalid_number",
                    "invalid integer",
                )
            })?;
            if den.is_zero() {
                return Err(lex_err(
                    file,
                    start,
                    den_end,
                    "zero_denominator",
                    format!(
                        "rational literal `{}` has zero denominator",
                        &file.text[start..den_end]
                    ),
                ));
            }
            return Ok((TokenKind::RatLit { num, den }, den_end));
        }
    }

    let num: BigInt = file.text[start..num_end]
        .parse()
        .map_err(|_| lex_err(file, start, num_end, "invalid_number", "invalid integer"))?;
    Ok((TokenKind::IntLit(num), num_end))
}

fn scan_snap_ref(file: &SourceFile, start: usize) -> LangResult<(TokenKind, usize)> {
    let bytes = file.text.as_bytes();
    let len = bytes.len();
    let snap_start = start + 1;
    let mut pos = snap_start + 1;
    while pos < len && is_ident_continue(bytes[pos]) {
        pos += 1;
    }
    let snapshot = &file.text[snap_start..pos];
    if pos >= len || bytes[pos] != b'/' {
        return Err(lex_err(
            file,
            start,
            pos,
            "invalid_snap_ref",
            format!("expected `@<snapshot>/<subject>`, found `@{snapshot}`"),
        ));
    }
    pos += 1;
    if pos >= len || !bytes[pos].is_ascii_lowercase() {
        return Err(lex_err(
            file,
            start,
            pos.min(len),
            "invalid_snap_ref",
            "subject ID in `@<snapshot>/<subject>` must start with lowercase ASCII letter",
        ));
    }
    let subj_start = pos;
    pos += 1;
    while pos < len && is_ident_continue(bytes[pos]) {
        pos += 1;
    }
    let subject = &file.text[subj_start..pos];
    Ok((
        TokenKind::SnapRef {
            snapshot: snapshot.to_owned(),
            subject: subject.to_owned(),
        },
        pos,
    ))
}

fn scan_punct(file: &SourceFile, pos: usize) -> LangResult<(TokenKind, usize)> {
    let bytes = file.text.as_bytes();
    let next = bytes.get(pos + 1).copied();
    let pair = match (bytes[pos], next) {
        (b'=', Some(b'>')) => Some((TokenKind::FatArrow, 2)),
        (b'-', Some(b'>')) => Some((TokenKind::Arrow, 2)),
        (b'=', Some(b'=')) => Some((TokenKind::EqEq, 2)),
        (b'!', Some(b'=')) => Some((TokenKind::NotEq, 2)),
        (b'<', Some(b'=')) => Some((TokenKind::LtEq, 2)),
        (b'>', Some(b'=')) => Some((TokenKind::GtEq, 2)),
        (b'.', Some(b'.')) => Some((TokenKind::DotDot, 2)),
        _ => None,
    };
    if let Some(res) = pair {
        return Ok(res);
    }

    let single = match bytes[pos] {
        b'{' => TokenKind::LBrace,
        b'}' => TokenKind::RBrace,
        b'(' => TokenKind::LParen,
        b')' => TokenKind::RParen,
        b'[' => TokenKind::LBracket,
        b']' => TokenKind::RBracket,
        b',' => TokenKind::Comma,
        b';' => TokenKind::Semi,
        b':' => TokenKind::Colon,
        b'.' => TokenKind::Dot,
        b'\'' => TokenKind::Prime,
        b'=' => TokenKind::Eq,
        b'<' => TokenKind::Lt,
        b'>' => TokenKind::Gt,
        b'+' => TokenKind::Plus,
        b'-' => TokenKind::Minus,
        b'*' => TokenKind::Star,
        b'^' => TokenKind::Caret,
        b'|' => TokenKind::Pipe,
        _ => {
            let ch = file.text[pos..].chars().next().unwrap_or('\u{FFFD}');
            return Err(lex_err(
                file,
                pos,
                pos + ch.len_utf8(),
                "unexpected_char",
                format!("unexpected character `{ch}`"),
            ));
        }
    };
    Ok((single, 1))
}

fn lex_err(
    file: &SourceFile,
    start: usize,
    end: usize,
    code: &str,
    message: impl Into<String>,
) -> LangError {
    let lc = file.line_col(start);
    LangError::invalid(code, message)
        .with_span(Span::new(file.id, start, end))
        .with_location(file.path.clone(), lc.line, lc.col)
}

/// 統一 DSL の `LowerIdent`（`[a-z][A-Za-z0-9_]*` かつ小文字予約語でない）を満たすか検査する。
pub fn is_valid_lower_ident(id: &str) -> bool {
    let mut bytes = id.bytes();
    let Some(first) = bytes.next() else {
        return false;
    };
    first.is_ascii_lowercase()
        && bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_')
        && !is_lower_keyword(id)
}

/// 統一 DSL の `UpperIdent`（`[A-Z][A-Za-z0-9_]*` かつ組み込み型名でない）を満たすか検査する。
pub fn is_valid_upper_ident(seg: &str) -> bool {
    let mut bytes = seg.bytes();
    let Some(first) = bytes.next() else {
        return false;
    };
    first.is_ascii_uppercase()
        && bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_')
        && !is_builtin_type_name(seg)
}

/// 統一 DSL のエンティティ修飾名 `Schema.Entity`（`UpperIdent(.UpperIdent)+`、最低 2 セグメント）を検査する。
pub fn is_valid_entity_qname(qname: &str) -> bool {
    let mut count = 0usize;
    for seg in qname.split('.') {
        if !is_valid_upper_ident(seg) {
            return false;
        }
        count += 1;
    }
    count >= 2
}

/// 統一 DSL の `TypeRef`（単名 `UpperIdent` または修飾名 `UpperIdent(.UpperIdent)+`）を検査する。
pub fn is_valid_type_ref(tref: &str) -> bool {
    let mut count = 0usize;
    for seg in tref.split('.') {
        if !is_valid_upper_ident(seg) {
            return false;
        }
        count += 1;
    }
    count >= 1
}

/// 統一 DSL のフィールド修飾名 `Schema.Entity.field`（`UpperIdent(.UpperIdent)+.FieldKey`、最低 3 セグメント）を検査する。
pub fn is_valid_field_qname(qname: &str) -> bool {
    let segs: Vec<&str> = qname.split('.').collect();
    let Some((last, prefix)) = segs.split_last() else {
        return false;
    };
    prefix.len() >= 2 && prefix.iter().all(|s| is_valid_upper_ident(s)) && is_valid_field_key(last)
}

/// 統一 DSL の法宣言修飾名 `Law.decl`（`UpperIdent(.UpperIdent)*.LowerIdent`、最低 2 セグメント）を検査する。
pub fn is_valid_member_qname(qname: &str) -> bool {
    let segs: Vec<&str> = qname.split('.').collect();
    let Some((last, prefix)) = segs.split_last() else {
        return false;
    };
    !prefix.is_empty()
        && prefix.iter().all(|s| is_valid_upper_ident(s))
        && is_valid_lower_ident(last)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unified_dsl_ident_validators_work() {
        assert!(is_valid_lower_ident("tla_cand_a"));
        assert!(!is_valid_lower_ident("snap-1"));
        assert!(!is_valid_lower_ident("BadId"));
        assert!(!is_valid_lower_ident("snapshot"));
        assert!(!is_valid_lower_ident("bad/id"));
        assert!(is_valid_upper_ident("SafeRules"));
        assert!(!is_valid_upper_ident("safeRules"));
        assert!(!is_valid_upper_ident("Z"));
        assert!(!is_valid_upper_ident("Bool"));
        assert!(!is_valid_upper_ident("Option"));
        assert!(is_valid_entity_qname("S.Acct"));
        assert!(!is_valid_entity_qname("s.acct"));
        assert!(!is_valid_entity_qname("S.Option"));
        assert!(!is_valid_entity_qname("Acct"));
        assert!(is_valid_type_ref("TlcCheckRecord"));
        assert!(is_valid_type_ref("S.TlcCheckRecord"));
        assert!(!is_valid_type_ref("Z"));
        assert!(!is_valid_type_ref("S.Bool"));
        assert!(!is_valid_type_ref("s.acct"));
        assert!(!is_valid_type_ref("ClaimModel..Bad"));
        assert!(is_valid_field_qname("S.Acct.bal"));
        assert!(!is_valid_field_qname("s.acct.bal"));
        assert!(!is_valid_field_qname("S.Z.bal"));
        assert!(!is_valid_field_qname("S.Acct"));
        assert!(is_valid_member_qname("Rules.inc"));
        assert!(!is_valid_member_qname("rules.inc"));
        assert!(!is_valid_member_qname("Map.inc"));
    }
}
