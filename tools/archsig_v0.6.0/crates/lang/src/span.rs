//! ソース位置スパンと 1-based 行・列番号解決。

use std::fmt;

/// 入力バイト列上の 0-based 半開スパン `[start, end)`。
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Span {
    pub file_id: usize,
    pub start: usize,
    pub end: usize,
}

impl Span {
    pub const fn new(file_id: usize, start: usize, end: usize) -> Self {
        Self {
            file_id,
            start,
            end,
        }
    }
}

/// 1-based 行・列位置。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LineCol {
    pub line: usize,
    pub col: usize,
}

impl fmt::Display for LineCol {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}", self.line, self.col)
    }
}

/// 1 つの入力ソースファイル（UTF-8 検証済み）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SourceFile {
    pub id: usize,
    pub path: String,
    pub text: String,
    line_starts: Vec<usize>,
}

impl SourceFile {
    pub fn new(id: usize, path: impl Into<String>, text: String) -> Self {
        let mut line_starts = vec![0usize];
        for (idx, b) in text.bytes().enumerate() {
            if b == b'\n' {
                line_starts.push(idx + 1);
            }
        }
        Self {
            id,
            path: path.into(),
            text,
            line_starts,
        }
    }

    /// 1-based 実効行数（`inputs.md §4.1` 準拠: 末尾 `\n` 直後の空要素は幽霊行として数えない）。
    pub fn line_count(&self) -> usize {
        if self.text.is_empty() {
            0
        } else if self.text.ends_with('\n') {
            self.line_starts.len() - 1
        } else {
            self.line_starts.len()
        }
    }

    /// バイトオフセットから 1-based 行・列を返す。
    pub fn line_col(&self, offset: usize) -> LineCol {
        let mut clamped = offset.min(self.text.len());
        while clamped > 0 && !self.text.is_char_boundary(clamped) {
            clamped -= 1;
        }
        let line_idx = match self.line_starts.binary_search(&clamped) {
            Ok(i) => i,
            Err(i) => i.saturating_sub(1),
        };
        let line_start = self.line_starts[line_idx];
        let col = self.text[line_start..clamped].chars().count() + 1;
        LineCol {
            line: line_idx + 1,
            col,
        }
    }

    /// 1-based 閉区間 `L1..=L2` の UTF-8 バイト範囲 `[start, end)` を算出する（`inputs.md §4.1`）。
    ///
    /// `end` は `L2` 行目の末尾改行（`\n` または `\r\n`）の直前（最終行で改行なしなら EOF）。
    pub fn line_range_byte_span(&self, l1: usize, l2: usize) -> Result<(usize, usize), String> {
        let total = self.line_count();
        if l1 < 1 || l1 > l2 || l2 > total {
            return Err(format!(
                "invalid line range {l1}-{l2} for `{}` (total lines: {total})",
                self.path
            ));
        }
        let start = self.line_starts[l1 - 1];
        let raw_end = if l2 < total {
            self.line_starts[l2]
        } else {
            self.text.len()
        };
        let bytes = self.text.as_bytes();
        let mut end = raw_end;
        if end > start && bytes[end - 1] == b'\n' {
            end -= 1;
            if end > start && bytes[end - 1] == b'\r' {
                end -= 1;
            }
        }
        Ok((start, end))
    }
}
