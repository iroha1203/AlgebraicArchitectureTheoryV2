//! canonical JSON(入力仕様 §4)と SHA-256 digest。

use crate::control::{Checkpoint, Control};
use crate::json::InputError;
use sha2::{Digest, Sha256};
mod object;
pub use object::JsonObject;

/// 結果と manifest に使う JSON 値。object の key は `JsonObject` が UTF-8 byte 順に保つ。
/// UTF-8 の byte 順は Unicode scalar 順と一致する。
#[derive(Debug, Eq)]
pub enum Json {
    Null,
    Bool(bool),
    Int(i64),
    Nat(u64),
    Str(String),
    Arr(Vec<Json>),
    Obj(JsonObject),
}

const _: () = assert!(std::mem::size_of::<Json>() == 32);

impl Json {
    pub fn str(s: impl Into<String>) -> Json {
        Json::Str(s.into())
    }

    pub fn obj(entries: impl IntoIterator<Item = (impl Into<String>, Json)>) -> Json {
        Json::Obj(entries.into_iter().map(|(k, v)| (k.into(), v)).collect())
    }

    /// 空白なし、key は Unicode scalar 順、非 ASCII は UTF-8 のまま出力する。
    pub fn canonical(&self) -> String {
        self.try_canonical().expect("通常の表示は中断しない")
    }

    /// 既定深度上限（256）を超えた場合にエラーを返す正規 1 行 JSON 出力。
    pub fn try_canonical(&self) -> Result<String, Box<crate::issue::Issue>> {
        self.try_canonical_with_max_depth(crate::limits::DEFAULT_MAX_JSON_DEPTH)
    }

    pub fn try_canonical_with_max_depth(
        &self,
        max_depth: usize,
    ) -> Result<String, Box<crate::issue::Issue>> {
        self.canonical_controlled_with_max_depth::<Box<crate::issue::Issue>>(
            max_depth,
            &Control::unlimited(),
            Checkpoint::Expression,
        )
    }

    /// 検査中のcanonical encodingは、子構造と文字列の区切りにも同じ停止制御を渡す。
    pub fn canonical_controlled<E: InputError>(
        &self,
        control: &Control,
        point: Checkpoint,
    ) -> Result<String, E> {
        self.canonical_controlled_with_max_depth(
            crate::limits::DEFAULT_MAX_JSON_DEPTH,
            control,
            point,
        )
    }

    pub fn canonical_controlled_with_max_depth<E: InputError>(
        &self,
        max_depth: usize,
        control: &Control,
        point: Checkpoint,
    ) -> Result<String, E> {
        E::checkpoint(control, point)?;
        let mut out = String::new();
        self.write_controlled(
            0,
            max_depth,
            &mut |text| {
                out.push_str(text);
                Ok(())
            },
            &mut || E::checkpoint(control, point),
            &mut |limit| {
                Box::new(crate::issue::Issue {
                    code: crate::issue::Code::Syntax,
                    message: format!("JSON nesting depth exceeds limit ({limit})"),
                    location: crate::issue::Location::ArchMap {
                        pointer: String::new(),
                        span: None,
                    },
                    details: crate::issue::Details::Empty,
                })
                .into()
            },
        )?;
        E::checkpoint(control, point)?;
        Ok(out)
    }

    /// 確定済みの表示を全文Stringなしで配送する。計算の停止制御は再導入しない。
    /// flushと公開の確定は呼出し側が担う。
    pub fn write_canonical(&self, out: &mut (impl std::io::Write + ?Sized)) -> std::io::Result<()> {
        self.write_canonical_with_max_depth(out, crate::limits::DEFAULT_MAX_JSON_DEPTH)
    }

    pub fn write_canonical_with_max_depth(
        &self,
        out: &mut (impl std::io::Write + ?Sized),
        max_depth: usize,
    ) -> std::io::Result<()> {
        self.write_controlled(
            0,
            max_depth,
            &mut |text| out.write_all(text.as_bytes()),
            &mut || Ok(()),
            &mut |limit| {
                std::io::Error::new(
                    std::io::ErrorKind::InvalidData,
                    format!("JSON nesting depth exceeds limit ({limit})"),
                )
            },
        )
    }

    /// 2 スペース字下げの整形済み canonical JSON を生成する。
    pub fn pretty(&self) -> String {
        self.try_pretty()
            .expect("通常の整形表示は深度上限を超えない")
    }

    /// 既定深度上限（256）を超えた場合にエラーを返す整形 canonical JSON 出力。
    pub fn try_pretty(&self) -> Result<String, Box<crate::issue::Issue>> {
        self.try_pretty_with_max_depth(crate::limits::DEFAULT_MAX_JSON_DEPTH)
    }

    pub fn try_pretty_with_max_depth(
        &self,
        max_depth: usize,
    ) -> Result<String, Box<crate::issue::Issue>> {
        let mut out = String::new();
        self.write_pretty_controlled(
            0,
            max_depth,
            &mut |text| {
                out.push_str(text);
                Ok(())
            },
            &mut || Ok(()),
            &mut |limit| {
                Box::new(crate::issue::Issue {
                    code: crate::issue::Code::Syntax,
                    message: format!("JSON nesting depth exceeds limit ({limit})"),
                    location: crate::issue::Location::ArchMap {
                        pointer: String::new(),
                        span: None,
                    },
                    details: crate::issue::Details::Empty,
                })
            },
        )?;
        Ok(out)
    }

    /// 2 スペース字下げの整形済み canonical JSON をストリーム出力する。
    pub fn write_pretty(&self, out: &mut impl std::io::Write) -> std::io::Result<()> {
        self.write_pretty_with_max_depth(out, crate::limits::DEFAULT_MAX_JSON_DEPTH)
    }

    pub fn write_pretty_with_max_depth(
        &self,
        out: &mut impl std::io::Write,
        max_depth: usize,
    ) -> std::io::Result<()> {
        self.write_pretty_controlled(
            0,
            max_depth,
            &mut |text| out.write_all(text.as_bytes()),
            &mut || Ok(()),
            &mut |limit| {
                std::io::Error::new(
                    std::io::ErrorKind::InvalidData,
                    format!("JSON nesting depth exceeds limit ({limit})"),
                )
            },
        )
    }

    fn write_pretty_controlled<E>(
        &self,
        depth: usize,
        max_depth: usize,
        emit: &mut impl FnMut(&str) -> Result<(), E>,
        checkpoint: &mut impl FnMut() -> Result<(), E>,
        on_depth_exceeded: &mut impl FnMut(usize) -> E,
    ) -> Result<(), E> {
        fn emit_indent<E>(
            depth: usize,
            emit: &mut impl FnMut(&str) -> Result<(), E>,
        ) -> Result<(), E> {
            for _ in 0..depth {
                emit("  ")?;
            }
            Ok(())
        }
        stacker::maybe_grow(64 * 1024, 1024 * 1024, || {
            checkpoint()?;
            match self {
                Json::Null => emit("null")?,
                Json::Bool(b) => emit(if *b { "true" } else { "false" })?,
                Json::Int(n) => emit(&n.to_string())?,
                Json::Nat(n) => emit(&n.to_string())?,
                Json::Str(s) => emit_string(s, emit, checkpoint)?,
                Json::Arr(items) => {
                    if depth >= max_depth {
                        return Err(on_depth_exceeded(max_depth));
                    }
                    if items.is_empty() {
                        emit("[]")?;
                    } else {
                        emit("[\n")?;
                        for (i, item) in items.iter().enumerate() {
                            if i > 0 {
                                emit(",\n")?;
                            }
                            emit_indent(depth + 1, emit)?;
                            item.write_pretty_controlled(
                                depth + 1,
                                max_depth,
                                emit,
                                checkpoint,
                                on_depth_exceeded,
                            )?;
                        }
                        emit("\n")?;
                        emit_indent(depth, emit)?;
                        emit("]")?;
                    }
                }
                Json::Obj(entries) => {
                    if depth >= max_depth {
                        return Err(on_depth_exceeded(max_depth));
                    }
                    if entries.is_empty() {
                        emit("{}")?;
                    } else {
                        emit("{\n")?;
                        for (i, (k, v)) in entries.iter().enumerate() {
                            if i > 0 {
                                emit(",\n")?;
                            }
                            emit_indent(depth + 1, emit)?;
                            emit_string(k, emit, checkpoint)?;
                            emit(": ")?;
                            v.write_pretty_controlled(
                                depth + 1,
                                max_depth,
                                emit,
                                checkpoint,
                                on_depth_exceeded,
                            )?;
                        }
                        emit("\n")?;
                        emit_indent(depth, emit)?;
                        emit("}")?;
                    }
                }
            }
            checkpoint()?;
            Ok(())
        })
    }

    fn write_controlled<E>(
        &self,
        depth: usize,
        max_depth: usize,
        emit: &mut impl FnMut(&str) -> Result<(), E>,
        checkpoint: &mut impl FnMut() -> Result<(), E>,
        on_depth_exceeded: &mut impl FnMut(usize) -> E,
    ) -> Result<(), E> {
        stacker::maybe_grow(64 * 1024, 1024 * 1024, || {
            checkpoint()?;
            match self {
                Json::Null => emit("null")?,
                Json::Bool(b) => emit(if *b { "true" } else { "false" })?,
                Json::Int(n) => emit(&n.to_string())?,
                Json::Nat(n) => emit(&n.to_string())?,
                Json::Str(s) => emit_string(s, emit, checkpoint)?,
                Json::Arr(items) => {
                    if depth >= max_depth {
                        return Err(on_depth_exceeded(max_depth));
                    }
                    emit("[")?;
                    for (i, item) in items.iter().enumerate() {
                        checkpoint()?;
                        if i > 0 {
                            emit(",")?;
                        }
                        item.write_controlled(
                            depth + 1,
                            max_depth,
                            emit,
                            checkpoint,
                            on_depth_exceeded,
                        )?;
                        checkpoint()?;
                    }
                    emit("]")?;
                }
                Json::Obj(entries) => {
                    if depth >= max_depth {
                        return Err(on_depth_exceeded(max_depth));
                    }
                    emit("{")?;
                    for (i, (k, v)) in entries.iter().enumerate() {
                        checkpoint()?;
                        if i > 0 {
                            emit(",")?;
                        }
                        emit_string(k, emit, checkpoint)?;
                        emit(":")?;
                        v.write_controlled(
                            depth + 1,
                            max_depth,
                            emit,
                            checkpoint,
                            on_depth_exceeded,
                        )?;
                        checkpoint()?;
                    }
                    emit("}")?;
                }
            }
            checkpoint()?;
            Ok(())
        })
    }
}

/// Canonical escaping keeps the original UTF-8 bytes and checks bounded chunks of scalars.
fn emit_string<E>(
    s: &str,
    emit: &mut impl FnMut(&str) -> Result<(), E>,
    checkpoint: &mut impl FnMut() -> Result<(), E>,
) -> Result<(), E> {
    checkpoint()?;
    emit("\"")?;
    let bytes = s.as_bytes();
    let (mut start, mut offset, mut scalars) = (0, 0, 0usize);
    while offset < bytes.len() {
        let byte = bytes[offset];
        // A str is valid UTF-8: each non-continuation byte starts a scalar.
        // Slice only at these boundaries; escapes are single-byte ASCII.
        if byte & 0xc0 != 0x80 {
            if scalars % 256 == 0 {
                emit(&s[start..offset])?;
                start = offset;
                checkpoint()?;
            }
            scalars += 1;
            if byte == b'"' || byte == b'\\' || byte < 0x20 {
                emit(&s[start..offset])?;
                match byte {
                    b'"' => emit("\\\"")?,
                    b'\\' => emit("\\\\")?,
                    _ => {
                        const HEX: &[u8; 16] = b"0123456789abcdef";
                        let escaped = [
                            b'\\',
                            b'u',
                            b'0',
                            b'0',
                            HEX[(byte >> 4) as usize],
                            HEX[(byte & 15) as usize],
                        ];
                        emit(std::str::from_utf8(&escaped).expect("ASCII escape"))?;
                    }
                }
                start = offset + 1;
            }
        }
        offset += 1;
    }
    emit(&s[start..])?;
    emit("\"")?;
    checkpoint()?;
    Ok(())
}

#[cfg(test)]
fn write_string_controlled<E: InputError>(
    s: &str,
    out: &mut String,
    control: &Control,
    point: Checkpoint,
) -> Result<(), E> {
    emit_string(
        s,
        &mut |text| {
            out.push_str(text);
            Ok(())
        },
        &mut || E::checkpoint(control, point),
    )
}

/// `sha256:` と小文字16進64桁。
pub fn sha256_digest(bytes: &[u8]) -> String {
    format_sha256_hash(Sha256::digest(bytes).as_slice())
}

fn format_sha256_hash(hash: &[u8]) -> String {
    use std::fmt::Write as _;
    let mut out = String::with_capacity(7 + 64);
    out.push_str("sha256:");
    for b in hash {
        let _ = write!(&mut out, "{b:02x}");
    }
    out
}

const HASHER_BUF_SIZE: usize = 4096;

/// 中間 `Json` ツリーや単一巨大 `String` をアロケートせずに、正規 JSON バイト列を直接 SHA-256 へ流し込むハッシャ。
///
/// 呼出し側はオブジェクトキーを昇順（`BTreeMap` と同順）で書き込む責務を持つ。
pub struct CanonicalJsonHasher {
    hasher: Sha256,
    buf: [u8; HASHER_BUF_SIZE],
    len: usize,
}

impl Default for CanonicalJsonHasher {
    fn default() -> Self {
        Self::new()
    }
}

impl CanonicalJsonHasher {
    pub fn new() -> Self {
        Self {
            hasher: Sha256::new(),
            buf: [0u8; HASHER_BUF_SIZE],
            len: 0,
        }
    }

    #[inline(never)]
    fn flush(&mut self) {
        if self.len > 0 {
            self.hasher.update(&self.buf[..self.len]);
            self.len = 0;
        }
    }

    #[inline]
    pub fn write_byte(&mut self, b: u8) {
        if self.len == HASHER_BUF_SIZE {
            self.flush();
        }
        self.buf[self.len] = b;
        self.len += 1;
    }

    #[inline]
    pub fn write_raw(&mut self, bytes: &[u8]) {
        if self.len + bytes.len() <= HASHER_BUF_SIZE {
            self.buf[self.len..self.len + bytes.len()].copy_from_slice(bytes);
            self.len += bytes.len();
        } else {
            self.flush();
            if bytes.len() <= HASHER_BUF_SIZE {
                self.buf[..bytes.len()].copy_from_slice(bytes);
                self.len = bytes.len();
            } else {
                self.hasher.update(bytes);
            }
        }
    }

    /// JSON 文字列リテラル全体（前後の `"` とエスケープを含む）を書き込む。
    #[inline]
    pub fn write_json_str(&mut self, s: &str) {
        self.write_byte(b'"');
        self.write_json_str_body(s);
        self.write_byte(b'"');
    }

    /// JSON 文字列リテラルの開始 `"` を書き込む（複数断片を 1 文字列として流す用途）。
    #[inline]
    pub fn begin_json_str(&mut self) {
        self.write_byte(b'"');
    }

    /// JSON 文字列リテラルの終了 `"` を書き込む。
    #[inline]
    pub fn end_json_str(&mut self) {
        self.write_byte(b'"');
    }

    /// JSON 文字列リテラルの中身（エスケープ適用・引用符なし）を書き込む。
    pub fn write_json_str_body(&mut self, s: &str) {
        let bytes = s.as_bytes();
        let mut start = 0usize;
        for (i, &byte) in bytes.iter().enumerate() {
            if byte == b'"' || byte == b'\\' || byte < 0x20 {
                if start < i {
                    self.write_raw(&bytes[start..i]);
                }
                match byte {
                    b'"' => self.write_raw(b"\\\""),
                    b'\\' => self.write_raw(b"\\\\"),
                    _ => {
                        const HEX: &[u8; 16] = b"0123456789abcdef";
                        let escaped = [
                            b'\\',
                            b'u',
                            b'0',
                            b'0',
                            HEX[(byte >> 4) as usize],
                            HEX[(byte & 15) as usize],
                        ];
                        self.write_raw(&escaped);
                    }
                }
                start = i + 1;
            }
        }
        if start < bytes.len() {
            self.write_raw(&bytes[start..]);
        }
    }

    #[inline]
    pub fn write_bool(&mut self, b: bool) {
        self.write_raw(if b {
            b"true".as_slice()
        } else {
            b"false".as_slice()
        });
    }

    #[inline]
    pub fn write_null(&mut self) {
        self.write_raw(b"null");
    }

    #[inline]
    pub fn write_u64(&mut self, mut n: u64) {
        if n == 0 {
            self.write_byte(b'0');
            return;
        }
        let mut buf = [0u8; 20];
        let mut i = buf.len();
        while n > 0 {
            i -= 1;
            buf[i] = b'0' + (n % 10) as u8;
            n /= 10;
        }
        self.write_raw(&buf[i..]);
    }

    #[inline]
    pub fn write_i64(&mut self, n: i64) {
        if n < 0 {
            self.write_byte(b'-');
            self.write_u64(n.unsigned_abs());
        } else {
            self.write_u64(n as u64);
        }
    }

    #[inline]
    pub fn write_field_key(&mut self, first: &mut bool, key: &str) {
        if !*first {
            self.write_byte(b',');
        }
        *first = false;
        self.write_json_str(key);
        self.write_byte(b':');
    }

    #[inline]
    pub fn write_elem_sep(&mut self, first: &mut bool) {
        if !*first {
            self.write_byte(b',');
        }
        *first = false;
    }

    /// `Json` 値を正規 JSON バイト列として直接ハッシュへ書き込む。
    pub fn write_json_value(&mut self, value: &Json) {
        let mut adapter = HasherIoWriter(self);
        let _ = value.write_canonical(&mut adapter);
    }

    /// 既定深度上限を検査しつつ `Json` 値を正規 JSON バイト列として直接ハッシュへ書き込む。
    pub fn try_write_json_value(&mut self, value: &Json) -> Result<(), Box<crate::issue::Issue>> {
        self.try_write_json_value_at_depth(value, 0)
    }

    /// 開始深度 `start_depth` から既定深度上限を検査しつつ `Json` 値を正規 JSON バイト列として直接ハッシュへ書き込む。
    pub fn try_write_json_value_at_depth(
        &mut self,
        value: &Json,
        start_depth: usize,
    ) -> Result<(), Box<crate::issue::Issue>> {
        value.write_controlled(
            start_depth,
            crate::limits::DEFAULT_MAX_JSON_DEPTH,
            &mut |text| {
                self.write_raw(text.as_bytes());
                Ok(())
            },
            &mut || Ok(()),
            &mut |limit| {
                Box::new(crate::issue::Issue {
                    code: crate::issue::Code::Syntax,
                    message: format!("JSON nesting depth exceeds limit ({limit})"),
                    location: crate::issue::Location::ArchMap {
                        pointer: String::new(),
                        span: None,
                    },
                    details: crate::issue::Details::Empty,
                })
            },
        )
    }

    pub fn finish(mut self) -> String {
        self.flush();
        format_sha256_hash(self.hasher.finalize().as_slice())
    }
}

struct HasherIoWriter<'a>(&'a mut CanonicalJsonHasher);

impl std::io::Write for HasherIoWriter<'_> {
    fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
        self.0.write_raw(buf);
        Ok(buf.len())
    }

    fn flush(&mut self) -> std::io::Result<()> {
        self.0.flush();
        Ok(())
    }
}

/// 深い入れ子の JSON を、呼出し側のスタックの深さによらず解放する。
impl Drop for Json {
    fn drop(&mut self) {
        let mut stack = Vec::new();
        take_children(self, &mut stack);
        while let Some(mut j) = stack.pop() {
            take_children(&mut j, &mut stack);
        }
    }
}

fn take_children(j: &mut Json, stack: &mut Vec<Json>) {
    match j {
        Json::Arr(items) => stack.append(items),
        Json::Obj(entries) => stack.extend(std::mem::take(entries).into_values()),
        _ => {}
    }
}

impl Clone for Json {
    fn clone(&self) -> Json {
        stacker::maybe_grow(64 * 1024, 1024 * 1024, || match self {
            Json::Null => Json::Null,
            Json::Bool(b) => Json::Bool(*b),
            Json::Int(n) => Json::Int(*n),
            Json::Nat(n) => Json::Nat(*n),
            Json::Str(s) => Json::Str(s.clone()),
            Json::Arr(items) => Json::Arr(items.clone()),
            Json::Obj(entries) => Json::Obj(entries.clone()),
        })
    }
}

impl PartialEq for Json {
    fn eq(&self, other: &Json) -> bool {
        stacker::maybe_grow(64 * 1024, 1024 * 1024, || match (self, other) {
            (Json::Null, Json::Null) => true,
            (Json::Bool(a), Json::Bool(b)) => a == b,
            (Json::Int(a), Json::Int(b)) => a == b,
            (Json::Nat(a), Json::Nat(b)) => a == b,
            (Json::Str(a), Json::Str(b)) => a == b,
            (Json::Arr(a), Json::Arr(b)) => a == b,
            (Json::Obj(a), Json::Obj(b)) => a == b,
            _ => false,
        })
    }
}

#[cfg(test)]
mod controlled_tests {
    use super::*;
    use crate::control::CheckFailure;
    use crate::control::Signal;
    use crate::issue::Issue;
    use std::{cell::Cell, rc::Rc};

    type Failure = CheckFailure<Box<Issue>>;

    fn example() -> Json {
        Json::obj([
            ("z", Json::Arr(vec![Json::Bool(false), Json::Nat(7)])),
            ("é", Json::str("\"\\\n/雪")),
            ("a", Json::obj([("empty", Json::Arr(vec![]))])),
        ])
    }

    #[test]
    fn controlled_encoding_keeps_canonical_order_and_exact_escaping() {
        let value = example();
        let expected = r#"{"a":{"empty":[]},"z":[false,7],"é":"\"\\\u000a/雪"}"#;
        let result = value
            .canonical_controlled::<Failure>(&Control::unlimited(), Checkpoint::Expression)
            .unwrap();
        assert_eq!(result, expected);
        assert_eq!(value.canonical(), expected);
        let expected_pretty = "{\n  \"a\": {\n    \"empty\": []\n  },\n  \"z\": [\n    false,\n    7\n  ],\n  \"é\": \"\\\"\\\\\\u000a/雪\"\n}";
        assert_eq!(value.pretty(), expected_pretty);
        let mut buf = Vec::new();
        value.write_pretty(&mut buf).unwrap();
        assert_eq!(String::from_utf8(buf).unwrap(), expected_pretty);
        assert!(example().try_pretty_with_max_depth(2).is_err());
    }

    #[test]
    fn string_chunks_preserve_every_control_escape_at_utf8_boundaries() {
        for count in [0, 255, 256, 257] {
            let prefix = "雪".repeat(count);
            for byte in 0u8..0x20 {
                let text = format!("{prefix}{}\"\\終", char::from(byte));
                let expected = format!("\"{prefix}\\u{byte:04x}\\\"\\\\終\"");
                assert_eq!(Json::str(text).canonical(), expected);
            }
        }
    }

    #[test]
    fn long_unicode_string_checks_bounded_chunks_and_preserves_escaping() {
        let text = "雪\n\"\\".repeat(300);
        let calls = Rc::new(Cell::new(0));
        let seen = calls.clone();
        let control = Control::new(move |_| {
            seen.set(seen.get() + 1);
            None
        });
        let mut output = String::new();
        write_string_controlled::<Failure>(&text, &mut output, &control, Checkpoint::Expression)
            .unwrap();
        assert_eq!(output, format!("\"{}\"", "雪\\u000a\\\"\\\\".repeat(300)));
        assert_eq!(calls.get(), 2 + 1200usize.div_ceil(256));
        let mut visits = 0;
        let control = Control::new(move |_| {
            visits += 1;
            (visits == 3).then_some(Signal::Int)
        });
        let mut partial = String::new();
        assert!(matches!(
            write_string_controlled::<Failure>(
                &text,
                &mut partial,
                &control,
                Checkpoint::Expression
            ),
            Err(Failure::Stopped(Signal::Int))
        ));
        assert!(partial.len() < output.len());
    }

    #[test]
    fn nested_json_and_string_chunks_stop_at_every_boundary() {
        let value = example();
        let count = Rc::new(Cell::new(0));
        let seen = count.clone();
        let control = Control::new(move |point| {
            assert_eq!(point, Checkpoint::Expression);
            seen.set(seen.get() + 1);
            None
        });
        value
            .canonical_controlled::<Failure>(&control, Checkpoint::Expression)
            .unwrap();
        let total = count.get();
        assert_eq!(total, 43, "preserve the original encoder checkpoint count");
        for at in 1..=total {
            let mut visits = 0;
            let control = Control::new(move |_| {
                visits += 1;
                (visits == at).then_some(Signal::Term)
            });
            let expected = Signal::Term;
            assert!(
                matches!(value.canonical_controlled::<Failure>(&control, Checkpoint::Expression), Err(Failure::Stopped(reason)) if reason == expected)
            );
            assert_eq!(control.stop_reason(), Some(expected));
        }
    }

    #[test]
    fn try_canonical_and_try_pretty_enforce_default_depth_limit_and_control_escapes() {
        use crate::limits::DEFAULT_MAX_JSON_DEPTH;

        let mut deep = Json::Int(1);
        for _ in 0..DEFAULT_MAX_JSON_DEPTH {
            deep = Json::Arr(vec![deep]);
        }
        assert!(deep.try_canonical().is_ok());
        assert!(deep.try_pretty().is_ok());

        let too_deep = Json::Arr(vec![deep]);
        assert!(too_deep.try_canonical().is_err());
        assert!(too_deep.try_pretty().is_err());

        let ctrl = Json::Str("\x01\x1f".to_owned());
        assert_eq!(ctrl.try_canonical().unwrap(), "\"\\u0001\\u001f\"");
        assert_eq!(ctrl.try_pretty().unwrap(), "\"\\u0001\\u001f\"");
    }

    #[test]
    fn canonical_json_hasher_matches_wire_json_canonical_digest() {
        use std::collections::BTreeMap;
        let mut inner = BTreeMap::new();
        inner.insert("esc".to_owned(), Json::Str("a\"b\\c\n\t\x01".to_owned()));
        inner.insert("flag".to_owned(), Json::Bool(false));
        inner.insert("nil".to_owned(), Json::Null);
        let mut root = BTreeMap::new();
        root.insert(
            "arr".to_owned(),
            Json::Arr(vec![Json::Str("p:q".to_owned()), Json::Bool(true)]),
        );
        root.insert("nested".to_owned(), Json::Obj(inner.clone().into()));
        let expected = sha256_digest(Json::Obj(root.into()).canonical().as_bytes());

        let mut h = CanonicalJsonHasher::new();
        h.write_raw(b"{");
        let mut f = true;
        h.write_field_key(&mut f, "arr");
        h.write_raw(b"[");
        let mut fe = true;
        h.write_elem_sep(&mut fe);
        h.begin_json_str();
        h.write_json_str_body("p");
        h.write_json_str_body(":");
        h.write_json_str_body("q");
        h.end_json_str();
        h.write_elem_sep(&mut fe);
        h.write_bool(true);
        h.write_raw(b"]");
        h.write_field_key(&mut f, "nested");
        h.write_json_value(&Json::Obj(inner.into()));
        h.write_raw(b"}");
        assert_eq!(h.finish(), expected);
    }
}

#[cfg(test)]
mod stream_tests;
