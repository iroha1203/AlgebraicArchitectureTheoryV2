//! 統一 DSL 再帰下降パーサ基盤。

pub mod archmap;
pub mod expr;
pub mod fragment;
pub mod law;
pub mod lock;
pub mod schema;
pub mod types;
pub mod workspace;

pub use fragment::*;

use crate::error::{LangError, LangResult};
use crate::lexer::{DocComment, Token, TokenKind};
use crate::span::{SourceFile, Span};

/// 式・型・パターン・値式の最大ネスト深度上限（S-3: スタックオーバーフロー防止）。
pub const MAX_NESTING_DEPTH: usize = 128;

pub struct Parser<'a> {
    pub file: &'a SourceFile,
    tokens: &'a [Token],
    doc_comments: &'a [DocComment],
    pos: usize,
    next_doc_idx: usize,
    depth: usize,
    pub(crate) suppress_in_op: bool,
    pub(crate) in_quant_domain: bool,
    pub(crate) quant_stop_dot_pos: Option<usize>,
}

impl<'a> Parser<'a> {
    pub fn new(file: &'a SourceFile, tokens: &'a [Token], doc_comments: &'a [DocComment]) -> Self {
        Self {
            file,
            tokens,
            doc_comments,
            pos: 0,
            next_doc_idx: 0,
            depth: 0,
            suppress_in_op: false,
            in_quant_domain: false,
            quant_stop_dot_pos: None,
        }
    }

    pub(crate) fn with_depth<T>(
        &mut self,
        f: impl FnOnce(&mut Self) -> LangResult<T>,
    ) -> LangResult<T> {
        if self.depth >= MAX_NESTING_DEPTH {
            return Err(self.err_here(
                "nesting_depth_exceeded",
                format!("nesting depth exceeds maximum allowed ({MAX_NESTING_DEPTH})"),
            ));
        }
        self.depth += 1;
        let res = archsig_common::maybe_grow_stack(|| f(self));
        self.depth -= 1;
        res
    }

    pub(crate) fn check_chain_depth(&self, chain_steps: usize) -> LangResult<()> {
        if self.depth.saturating_add(chain_steps) >= MAX_NESTING_DEPTH {
            return Err(self.err_here(
                "nesting_depth_exceeded",
                format!("nesting depth exceeds maximum allowed ({MAX_NESTING_DEPTH})"),
            ));
        }
        Ok(())
    }

    pub(crate) fn pos(&self) -> usize {
        self.pos
    }

    pub(crate) fn set_pos(&mut self, pos: usize) {
        self.pos = pos;
    }

    pub(crate) fn token_at(&self, idx: usize) -> Option<&'a Token> {
        self.tokens.get(idx)
    }

    pub fn peek(&self) -> &'a Token {
        self.tokens
            .get(self.pos)
            .unwrap_or_else(|| self.tokens.last().expect("lexer always emits Eof"))
    }

    pub fn peek_n(&self, n: usize) -> &'a Token {
        self.tokens
            .get(self.pos + n)
            .unwrap_or_else(|| self.tokens.last().expect("lexer always emits Eof"))
    }

    pub fn peek_kind(&self) -> &'a TokenKind {
        &self.peek().kind
    }

    pub fn at_eof(&self) -> bool {
        matches!(self.peek_kind(), TokenKind::Eof)
    }

    pub fn bump(&mut self) -> &'a Token {
        let tok = self.peek();
        if !matches!(tok.kind, TokenKind::Eof) {
            self.pos += 1;
        }
        tok
    }

    pub fn checkpoint(&self) -> (usize, usize) {
        (self.pos, self.next_doc_idx)
    }

    pub fn restore(&mut self, cp: (usize, usize)) {
        self.pos = cp.0;
        self.next_doc_idx = cp.1;
    }

    pub fn prev_end(&self) -> usize {
        if self.pos == 0 {
            0
        } else {
            self.tokens[self.pos - 1].span.end
        }
    }

    pub fn span_from(&self, start: usize) -> Span {
        let end = self.prev_end().max(start);
        Span::new(self.file.id, start, end)
    }

    /// 現在のトークン直前の空白隙間に現れた未回収の `///` ドキュメントコメントを取得する。
    ///
    /// 直前トークンより前（非対応位置）に未回収の `///` が残っている場合は `misplaced_doc_comment`
    /// エラー（exit 65）を返し、無言消失を防ぐ。
    pub fn take_doc_comments(&mut self) -> LangResult<Vec<String>> {
        let prev_end = self.prev_end();
        let cur_start = self.peek().span.start;
        if let Some(doc) = self.doc_comments.get(self.next_doc_idx)
            && doc.span.start < prev_end
        {
            return Err(self.err_at(
                doc.span,
                "misplaced_doc_comment",
                "doc comment `///` is only allowed immediately before a declaration; use `//` for inline or non-declaration comments",
            ));
        }
        let mut docs = Vec::new();
        while self.next_doc_idx < self.doc_comments.len()
            && self.doc_comments[self.next_doc_idx].span.end <= cur_start
        {
            docs.push(self.doc_comments[self.next_doc_idx].text.clone());
            self.next_doc_idx += 1;
        }
        Ok(docs)
    }

    /// 現在のトークン以前に未回収の `///` ドキュメントコメントが存在しないことを検証する。
    pub fn reject_unattached_doc_comments_before_current(&self) -> LangResult<()> {
        let cur_start = self.peek().span.start;
        if let Some(doc) = self.doc_comments.get(self.next_doc_idx)
            && doc.span.end <= cur_start
        {
            return Err(self.err_at(
                doc.span,
                "misplaced_doc_comment",
                "doc comment `///` is only allowed immediately before a declaration; use `//` for inline or non-declaration comments",
            ));
        }
        Ok(())
    }

    pub fn err_at(&self, span: Span, code: &str, message: impl Into<String>) -> LangError {
        let lc = self.file.line_col(span.start);
        LangError::invalid(code, message)
            .with_span(span)
            .with_location(self.file.path.clone(), lc.line, lc.col)
    }

    pub fn err_here(&self, code: &str, message: impl Into<String>) -> LangError {
        self.err_at(self.peek().span, code, message)
    }

    pub fn at_kw(&self, kw: &str) -> bool {
        matches!(self.peek_kind(), TokenKind::Keyword(s) if s == kw)
    }

    pub fn at_kw_n(&self, n: usize, kw: &str) -> bool {
        matches!(&self.peek_n(n).kind, TokenKind::Keyword(s) if s == kw)
    }

    pub fn eat_kw(&mut self, kw: &str) -> bool {
        if self.at_kw(kw) {
            self.bump();
            true
        } else {
            false
        }
    }

    pub fn expect_kw(&mut self, kw: &str) -> LangResult<Span> {
        if self.at_kw(kw) {
            Ok(self.bump().span)
        } else {
            Err(self.err_here(
                "syntax_error",
                format!(
                    "expected keyword `{kw}`, found {}",
                    self.peek_kind().describe()
                ),
            ))
        }
    }

    pub fn eat(&mut self, kind: &TokenKind) -> bool {
        if self.peek_kind() == kind {
            self.bump();
            true
        } else {
            false
        }
    }

    pub fn expect(&mut self, kind: &TokenKind) -> LangResult<Span> {
        if self.peek_kind() == kind {
            Ok(self.bump().span)
        } else {
            Err(self.err_here(
                "syntax_error",
                format!(
                    "expected {}, found {}",
                    kind.describe(),
                    self.peek_kind().describe()
                ),
            ))
        }
    }

    pub fn expect_lower(&mut self) -> LangResult<(String, Span)> {
        let tok = self.peek().clone();
        match tok.kind {
            TokenKind::LowerIdent(name) => {
                self.bump();
                Ok((name, tok.span))
            }
            _ => Err(self.err_here(
                "syntax_error",
                format!(
                    "expected lowercase identifier, found {}",
                    self.peek_kind().describe()
                ),
            )),
        }
    }

    pub fn expect_upper(&mut self) -> LangResult<(String, Span)> {
        let tok = self.peek().clone();
        match tok.kind {
            TokenKind::UpperIdent(name) => {
                self.bump();
                Ok((name, tok.span))
            }
            _ => Err(self.err_here(
                "syntax_error",
                format!(
                    "expected uppercase identifier, found {}",
                    self.peek_kind().describe()
                ),
            )),
        }
    }

    pub fn expect_string(&mut self) -> LangResult<(String, Span)> {
        let tok = self.peek().clone();
        match tok.kind {
            TokenKind::StringLit(val) => {
                self.bump();
                Ok((val, tok.span))
            }
            _ => Err(self.err_here(
                "syntax_error",
                format!(
                    "expected string literal, found {}",
                    self.peek_kind().describe()
                ),
            )),
        }
    }

    pub fn expect_eof(&self) -> LangResult<()> {
        if !self.at_eof() {
            return Err(self.err_here(
                "syntax_error",
                format!("unexpected trailing token {}", self.peek_kind().describe()),
            ));
        }
        if let Some(doc) = self.doc_comments.get(self.next_doc_idx) {
            return Err(self.err_at(
                doc.span,
                "misplaced_doc_comment",
                "doc comment `///` is only allowed immediately before a declaration; use `//` for inline or non-declaration comments",
            ));
        }
        Ok(())
    }
}
