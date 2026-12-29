//! ゼロ外部依存の正規 JSON 読み書き基盤（`archsig.response/1`・`evidence.json`・`.archsig/store/`・`.archsig/cache/`）。

use crate::error::{IrError, IrResult};
pub use archsig_common::canonical::{Json as WireJson, JsonObject as WireJsonObject};
use archsig_common::json::{JNode, JValue, parse as parse_strict_json};

/// `archsig-ir` の正規 JSON 出力規約（`common::canonical` 準拠の `\u00xx` 制御文字エスケープ・深度制限・pretty 末尾 `\n`・型検査付き参照）を提供する拡張トレイト。
pub trait WireJsonExt {
    fn to_canonical_json_line(&self) -> String;
    fn try_to_canonical_json_line(&self) -> IrResult<String>;
    fn to_pretty_json(&self) -> String;
    fn try_to_pretty_json(&self) -> IrResult<String>;
    fn as_obj(&self, ctx: &str) -> IrResult<&WireJsonObject>;
    fn as_str(&self, ctx: &str) -> IrResult<&str>;
    fn as_bool(&self, ctx: &str) -> IrResult<bool>;
    fn as_u64(&self, ctx: &str) -> IrResult<u64>;
    fn as_usize(&self, ctx: &str) -> IrResult<usize>;
    fn as_arr(&self, ctx: &str) -> IrResult<&[WireJson]>;
}

impl WireJsonExt for WireJson {
    /// 空白・改行なしの 1 行正規 JSON へ直列化する（`common::canonical` に一元化）。
    fn to_canonical_json_line(&self) -> String {
        self.canonical()
    }

    /// 既定深度上限を超えた場合に `IrError::invalid` を返す 1 行正規 JSON 出力。
    fn try_to_canonical_json_line(&self) -> IrResult<String> {
        self.try_canonical()
            .map_err(|iss| IrError::invalid("json_depth_exceeded", iss.message))
    }

    /// 2 スペース字下げの整形正規 JSON（末尾単一 LF 付き）へ直列化する。
    fn to_pretty_json(&self) -> String {
        let mut out = self.pretty();
        out.push('\n');
        out
    }

    /// 既定深度上限を超えた場合に `IrError::invalid` を返す整形正規 JSON 出力（末尾単一 LF 付き）。
    fn try_to_pretty_json(&self) -> IrResult<String> {
        let mut out = self
            .try_pretty()
            .map_err(|iss| IrError::invalid("json_depth_exceeded", iss.message))?;
        out.push('\n');
        Ok(out)
    }

    fn as_obj(&self, ctx: &str) -> IrResult<&WireJsonObject> {
        match self {
            WireJson::Obj(m) => Ok(m),
            _ => Err(IrError::invalid(
                "invalid_json",
                format!("expected JSON object at {ctx}"),
            )),
        }
    }

    fn as_str(&self, ctx: &str) -> IrResult<&str> {
        match self {
            WireJson::Str(s) => Ok(s.as_str()),
            _ => Err(IrError::invalid(
                "invalid_json",
                format!("expected JSON string at {ctx}"),
            )),
        }
    }

    fn as_bool(&self, ctx: &str) -> IrResult<bool> {
        match self {
            WireJson::Bool(b) => Ok(*b),
            _ => Err(IrError::invalid(
                "invalid_json",
                format!("expected JSON boolean at {ctx}"),
            )),
        }
    }

    fn as_u64(&self, ctx: &str) -> IrResult<u64> {
        match self {
            WireJson::Nat(n) => Ok(*n),
            WireJson::Int(n) if *n >= 0 => Ok(*n as u64),
            _ => Err(IrError::invalid(
                "invalid_json",
                format!("expected non-negative JSON integer at {ctx}"),
            )),
        }
    }

    fn as_usize(&self, ctx: &str) -> IrResult<usize> {
        let v = self.as_u64(ctx)?;
        usize::try_from(v).map_err(|_| {
            IrError::invalid(
                "invalid_json",
                format!("JSON integer `{v}` exceeds usize at {ctx}"),
            )
        })
    }

    fn as_arr(&self, ctx: &str) -> IrResult<&[WireJson]> {
        match self {
            WireJson::Arr(items) => Ok(items.as_slice()),
            _ => Err(IrError::invalid(
                "invalid_json",
                format!("expected JSON array at {ctx}"),
            )),
        }
    }
}

pub fn req_field<'a>(obj: &'a WireJsonObject, key: &str, ctx: &str) -> IrResult<&'a WireJson> {
    obj.get(key).ok_or_else(|| {
        IrError::invalid(
            "invalid_json",
            format!("missing required JSON field `{key}` at {ctx}"),
        )
    })
}

pub fn opt_str_field(obj: &WireJsonObject, key: &str, ctx: &str) -> IrResult<Option<String>> {
    match obj.get(key) {
        None | Some(WireJson::Null) => Ok(None),
        Some(WireJson::Str(s)) => Ok(Some(s.clone())),
        Some(_) => Err(IrError::invalid(
            "invalid_json",
            format!("expected string or null for `{key}` at {ctx}"),
        )),
    }
}

pub fn opt_u64_field(obj: &WireJsonObject, key: &str, ctx: &str) -> IrResult<Option<u64>> {
    match obj.get(key) {
        None | Some(WireJson::Null) => Ok(None),
        Some(v) => Ok(Some(v.as_u64(ctx)?)),
    }
}

/// 厳格 UTF-8・BOM 禁止・重複キー禁止・深度制限つき JSON パーサで読み込む。
pub fn parse_wire_json(bytes: &[u8]) -> IrResult<WireJson> {
    let node = parse_strict_json(bytes)
        .map_err(|issue| IrError::invalid("invalid_json", issue.message.clone()))?;
    jnode_to_wire_owned(node)
}

pub(crate) fn jnode_to_wire_owned(mut node: JNode) -> IrResult<WireJson> {
    match std::mem::replace(&mut node.value, JValue::Null) {
        JValue::Null => Ok(WireJson::Null),
        JValue::Bool(b) => Ok(WireJson::Bool(b)),
        JValue::Str(s) => Ok(WireJson::Str(s)),
        JValue::Num(raw) => {
            if let Ok(u) = raw.parse::<u64>() {
                Ok(WireJson::Nat(u))
            } else if let Ok(i) = raw.parse::<i64>() {
                Ok(WireJson::Int(i))
            } else {
                Err(IrError::invalid(
                    "invalid_json",
                    format!("unsupported JSON number `{raw}`"),
                ))
            }
        }
        JValue::Arr(items) => {
            let mut out = Vec::with_capacity(items.len());
            for item in items {
                out.push(jnode_to_wire_owned(item)?);
            }
            Ok(WireJson::Arr(out))
        }
        JValue::Obj(entries) => {
            let mut map = WireJsonObject::new();
            for (k, v) in entries {
                map.insert(k, jnode_to_wire_owned(v)?);
            }
            Ok(WireJson::Obj(map))
        }
    }
}

/// `JNode` を中間 `WireJson` 構築・文字列クローンなしで正規 JSON バイト列として直接ハッシュする。
pub(crate) fn hash_jnode_canonical(
    node: &JNode,
    hasher: &mut archsig_common::canonical::CanonicalJsonHasher,
) -> IrResult<()> {
    hash_jnode_canonical_depth(
        node,
        hasher,
        0,
        archsig_common::limits::DEFAULT_MAX_JSON_DEPTH,
    )
}

fn hash_jnode_canonical_depth(
    node: &JNode,
    hasher: &mut archsig_common::canonical::CanonicalJsonHasher,
    depth: usize,
    max_depth: usize,
) -> IrResult<()> {
    match &node.value {
        JValue::Null => {
            hasher.write_null();
            Ok(())
        }
        JValue::Bool(b) => {
            hasher.write_bool(*b);
            Ok(())
        }
        JValue::Str(s) => {
            hasher.write_json_str(s);
            Ok(())
        }
        JValue::Num(raw) => {
            if let Ok(u) = raw.parse::<u64>() {
                hasher.write_u64(u);
                Ok(())
            } else if let Ok(i) = raw.parse::<i64>() {
                hasher.write_i64(i);
                Ok(())
            } else {
                Err(IrError::invalid(
                    "invalid_json",
                    format!("unsupported JSON number `{raw}`"),
                ))
            }
        }
        JValue::Arr(items) => {
            if depth >= max_depth {
                return Err(IrError::invalid(
                    "json_depth_exceeded",
                    format!("JSON nesting depth exceeds limit ({max_depth})"),
                ));
            }
            hasher.write_raw(b"[");
            for (i, item) in items.iter().enumerate() {
                if i > 0 {
                    hasher.write_raw(b",");
                }
                hash_jnode_canonical_depth(item, hasher, depth + 1, max_depth)?;
            }
            hasher.write_raw(b"]");
            Ok(())
        }
        JValue::Obj(entries) => {
            if depth >= max_depth {
                return Err(IrError::invalid(
                    "json_depth_exceeded",
                    format!("JSON nesting depth exceeds limit ({max_depth})"),
                ));
            }
            hasher.write_raw(b"{");
            let already_sorted = entries.windows(2).all(|w| w[0].0 < w[1].0);
            if already_sorted {
                for (i, (k, v)) in entries.iter().enumerate() {
                    if i > 0 {
                        hasher.write_raw(b",");
                    }
                    hasher.write_json_str(k);
                    hasher.write_raw(b":");
                    hash_jnode_canonical_depth(v, hasher, depth + 1, max_depth)?;
                }
            } else {
                let mut indices: Vec<usize> = (0..entries.len()).collect();
                indices.sort_by(|&a, &b| entries[a].0.cmp(&entries[b].0));
                for (pos, idx) in indices.into_iter().enumerate() {
                    if pos > 0 {
                        hasher.write_raw(b",");
                    }
                    let (k, v) = &entries[idx];
                    hasher.write_json_str(k);
                    hasher.write_raw(b":");
                    hash_jnode_canonical_depth(v, hasher, depth + 1, max_depth)?;
                }
            }
            hasher.write_raw(b"}");
            Ok(())
        }
    }
}

/// 昇順キーの `EvidenceDoc` JSON を単一パスで厳格構文検証＋正規 SHA-256 ハッシュしつつ、
/// 必要な `ir_digest`・全証明書キー一覧・（要求時のみ）指定証明書キーの `WireJson` を抽出する高速経路。
///
/// 以下のいずれかに該当する場合は `None` を返し、呼出し側が従来の `parse_strict_json` 全量経路へフォールバックする:
/// - BOM・非 UTF-8・構文不正・重複キー・未ソートキー・深度上限超過・非整数・`-0`
/// - `EvidenceDoc` の 5 キー順が昇順でない、または期待型と異なる
pub(crate) fn try_stream_verify_evidence_json(
    bytes: &[u8],
    only_cert_key: Option<&str>,
    project_fields: Option<&[&str]>,
) -> Option<(String, String, Option<WireJson>, Vec<String>)> {
    if bytes.starts_with(&[0xEF, 0xBB, 0xBF]) {
        return None;
    }
    let text = std::str::from_utf8(bytes).ok()?;
    let mut scanner = StreamEvidenceScanner {
        text,
        bytes: text.as_bytes(),
        pos: 0,
        hasher: archsig_common::canonical::CanonicalJsonHasher::new(),
    };
    let (ir_digest, cert_val, cert_keys) =
        scanner.parse_evidence_root(only_cert_key, project_fields)?;
    scanner.skip_ws();
    if scanner.pos != scanner.bytes.len() {
        return None;
    }
    Some((scanner.hasher.finish(), ir_digest, cert_val, cert_keys))
}

struct StreamEvidenceScanner<'a> {
    text: &'a str,
    bytes: &'a [u8],
    pos: usize,
    hasher: archsig_common::canonical::CanonicalJsonHasher,
}

impl<'a> StreamEvidenceScanner<'a> {
    #[inline]
    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() {
            match self.bytes[self.pos] {
                b' ' | b'\t' | b'\r' | b'\n' => self.pos += 1,
                _ => break,
            }
        }
    }

    #[inline]
    fn eat(&mut self, expected: u8) -> Option<()> {
        if self.pos < self.bytes.len() && self.bytes[self.pos] == expected {
            self.pos += 1;
            Some(())
        } else {
            None
        }
    }

    /// 厳格 JSON 文字列を 1 つ読み取り、正規 JSON 表現を `self.hasher` へ流しつつデコード結果を返す。
    /// エスケープを含まない通常の文字列は検証済み `self.text` の O(1) スライス（ヒープ確保・再 UTF-8 検査ゼロ）を返す。
    #[inline]
    fn read_string_and_hash(&mut self) -> Option<std::borrow::Cow<'a, str>> {
        let start_quote = self.pos;
        self.eat(b'"')?;
        let content_start = self.pos;
        let bytes = self.bytes;
        let mut p = self.pos;
        while p < bytes.len() {
            let b = bytes[p];
            if b >= 0x20 && b != b'"' && b != b'\\' {
                p += 1;
                continue;
            }
            if b == b'"' {
                let s = &self.text[content_start..p];
                self.pos = p + 1;
                // エスケープ不要かつ制御文字なし: 元の `"..."` スライスがそのまま正規 JSON 表現。
                self.hasher.write_raw(&bytes[start_quote..self.pos]);
                return Some(std::borrow::Cow::Borrowed(s));
            }
            if b == b'\\' {
                self.pos = p;
                return self.read_escaped_string_and_hash(content_start);
            }
            return None;
        }
        None
    }

    /// エスケープを含む文字列をデコードし、`CanonicalJsonHasher::write_json_str` で正規再エンコードしてハッシュする。
    fn read_escaped_string_and_hash(
        &mut self,
        content_start: usize,
    ) -> Option<std::borrow::Cow<'a, str>> {
        let prefix = &self.text[content_start..self.pos];
        let mut out = String::with_capacity(prefix.len() + 16);
        out.push_str(prefix);
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b == b'"' {
                self.pos += 1;
                self.hasher.write_json_str(&out);
                return Some(std::borrow::Cow::Owned(out));
            }
            if b == b'\\' {
                self.pos += 1;
                let esc = *self.bytes.get(self.pos)?;
                self.pos += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'b' => out.push('\u{0008}'),
                    b'f' => out.push('\u{000C}'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        let code = self.read_hex4()?;
                        if (0xD800..=0xDBFF).contains(&code) {
                            if self.bytes.get(self.pos..self.pos + 2) != Some(b"\\u") {
                                return None;
                            }
                            self.pos += 2;
                            let low = self.read_hex4()?;
                            if !(0xDC00..=0xDFFF).contains(&low) {
                                return None;
                            }
                            let cp =
                                0x10000 + (((code as u32 - 0xD800) << 10) | (low as u32 - 0xDC00));
                            out.push(char::from_u32(cp)?);
                        } else if (0xDC00..=0xDFFF).contains(&code) {
                            return None;
                        } else {
                            out.push(char::from_u32(code as u32)?);
                        }
                    }
                    _ => return None,
                }
            } else if b < 0x20 {
                return None;
            } else {
                let seg_start = self.pos;
                self.pos += 1;
                while self.pos < self.bytes.len() {
                    let c = self.bytes[self.pos];
                    if c == b'"' || c == b'\\' || c < 0x20 {
                        break;
                    }
                    self.pos += 1;
                }
                out.push_str(&self.text[seg_start..self.pos]);
            }
        }
        None
    }

    fn read_hex4(&mut self) -> Option<u16> {
        if self.pos + 4 > self.bytes.len() {
            return None;
        }
        let mut val = 0u16;
        for &b in &self.bytes[self.pos..self.pos + 4] {
            let d = match b {
                b'0'..=b'9' => (b - b'0') as u16,
                b'a'..=b'f' => (b - b'a' + 10) as u16,
                b'A'..=b'F' => (b - b'A' + 10) as u16,
                _ => return None,
            };
            val = (val << 4) | d;
        }
        self.pos += 4;
        Some(val)
    }

    /// 整数 JSON リテラルを読み取り正規ハッシュしつつ `WireJson::Nat` / `WireJson::Int` 相当を返す。
    #[inline]
    fn read_int_and_hash(&mut self) -> Option<WireJson> {
        let start = self.pos;
        let neg = if self.bytes.get(self.pos) == Some(&b'-') {
            self.pos += 1;
            true
        } else {
            false
        };
        let first = *self.bytes.get(self.pos)?;
        if first == b'0' {
            self.pos += 1;
            if self.bytes.get(self.pos).is_some_and(|b| b.is_ascii_digit()) {
                return None;
            }
        } else if first.is_ascii_digit() {
            self.pos += 1;
            while self.bytes.get(self.pos).is_some_and(|b| b.is_ascii_digit()) {
                self.pos += 1;
            }
        } else {
            return None;
        }
        if self
            .bytes
            .get(self.pos)
            .is_some_and(|&b| b == b'.' || b == b'e' || b == b'E')
        {
            return None;
        }
        let raw = &self.text[start..self.pos];
        if neg {
            if raw == "-0" {
                return None;
            }
            let i = raw.parse::<i64>().ok()?;
            self.hasher.write_i64(i);
            Some(WireJson::Int(i))
        } else {
            let u = raw.parse::<u64>().ok()?;
            self.hasher.write_u64(u);
            Some(WireJson::Nat(u))
        }
    }

    /// 任意の JSON 値をヒープ確保なしで厳格検証＋正規ハッシュする（オブジェクトキー厳密昇順時のみ成功）。
    fn scan_value_and_hash(&mut self, depth: usize) -> Option<()> {
        self.skip_ws();
        let b = *self.bytes.get(self.pos)?;
        match b {
            b'"' => {
                let _ = self.read_string_and_hash()?;
                Some(())
            }
            b'{' => self.scan_object_and_hash(depth),
            b'[' => self.scan_array_and_hash(depth),
            b't' => {
                if self.bytes.get(self.pos..self.pos + 4) == Some(b"true") {
                    self.pos += 4;
                    self.hasher.write_bool(true);
                    Some(())
                } else {
                    None
                }
            }
            b'f' => {
                if self.bytes.get(self.pos..self.pos + 5) == Some(b"false") {
                    self.pos += 5;
                    self.hasher.write_bool(false);
                    Some(())
                } else {
                    None
                }
            }
            b'n' => {
                if self.bytes.get(self.pos..self.pos + 4) == Some(b"null") {
                    self.pos += 4;
                    self.hasher.write_null();
                    Some(())
                } else {
                    None
                }
            }
            b'-' | b'0'..=b'9' => {
                let _ = self.read_int_and_hash()?;
                Some(())
            }
            _ => None,
        }
    }

    fn scan_array_and_hash(&mut self, depth: usize) -> Option<()> {
        if depth >= archsig_common::limits::DEFAULT_MAX_JSON_DEPTH {
            return None;
        }
        self.eat(b'[')?;
        self.hasher.write_byte(b'[');
        self.skip_ws();
        if self.bytes.get(self.pos) == Some(&b']') {
            self.pos += 1;
            self.hasher.write_byte(b']');
            return Some(());
        }
        let mut first = true;
        loop {
            if !first {
                self.hasher.write_byte(b',');
            }
            first = false;
            self.scan_value_and_hash(depth + 1)?;
            self.skip_ws();
            match *self.bytes.get(self.pos)? {
                b',' => {
                    self.pos += 1;
                }
                b']' => {
                    self.pos += 1;
                    self.hasher.write_byte(b']');
                    return Some(());
                }
                _ => return None,
            }
        }
    }

    fn scan_object_and_hash(&mut self, depth: usize) -> Option<()> {
        if depth >= archsig_common::limits::DEFAULT_MAX_JSON_DEPTH {
            return None;
        }
        self.eat(b'{')?;
        self.hasher.write_byte(b'{');
        self.skip_ws();
        if self.bytes.get(self.pos) == Some(&b'}') {
            self.pos += 1;
            self.hasher.write_byte(b'}');
            return Some(());
        }
        let mut prev_key: Option<std::borrow::Cow<'a, str>> = None;
        loop {
            self.skip_ws();
            if prev_key.is_some() {
                self.hasher.write_byte(b',');
            }
            let key = self.read_string_and_hash()?;
            if let Some(prev) = &prev_key
                && prev.as_ref() >= key.as_ref()
            {
                return None;
            }
            prev_key = Some(key);
            self.skip_ws();
            self.eat(b':')?;
            self.hasher.write_byte(b':');
            self.scan_value_and_hash(depth + 1)?;
            self.skip_ws();
            match *self.bytes.get(self.pos)? {
                b',' => {
                    self.pos += 1;
                }
                b'}' => {
                    self.pos += 1;
                    self.hasher.write_byte(b'}');
                    return Some(());
                }
                _ => return None,
            }
        }
    }

    /// 指定フィールド集合のみを `WireJson` へ投影しつつ、オブジェクト全フィールドを厳格検証＋正規ハッシュする。
    fn parse_projected_object_and_hash(
        &mut self,
        depth: usize,
        project_fields: &[&str],
    ) -> Option<WireJson> {
        if depth >= archsig_common::limits::DEFAULT_MAX_JSON_DEPTH {
            return None;
        }
        self.skip_ws();
        self.eat(b'{')?;
        self.hasher.write_byte(b'{');
        self.skip_ws();
        let mut map = WireJsonObject::new();
        if self.bytes.get(self.pos) == Some(&b'}') {
            self.pos += 1;
            self.hasher.write_byte(b'}');
            return Some(WireJson::Obj(map));
        }
        let mut prev_key: Option<std::borrow::Cow<'a, str>> = None;
        loop {
            self.skip_ws();
            if prev_key.is_some() {
                self.hasher.write_byte(b',');
            }
            let key = self.read_string_and_hash()?;
            if let Some(prev) = &prev_key
                && prev.as_ref() >= key.as_ref()
            {
                return None;
            }
            self.skip_ws();
            self.eat(b':')?;
            self.hasher.write_byte(b':');
            if project_fields.contains(&key.as_ref()) {
                let val = self.parse_wire_and_hash(depth + 1)?;
                map.insert(key.as_ref().to_owned(), val);
            } else {
                self.scan_value_and_hash(depth + 1)?;
            }
            prev_key = Some(key);
            self.skip_ws();
            match *self.bytes.get(self.pos)? {
                b',' => self.pos += 1,
                b'}' => {
                    self.pos += 1;
                    self.hasher.write_byte(b'}');
                    return Some(WireJson::Obj(map));
                }
                _ => return None,
            }
        }
    }

    /// `certificates` オブジェクトを全量厳格検証＋正規ハッシュしつつ、
    /// `only_cert_key` に一致する単一証明書だけを `WireJson` へ実体化し全キー一覧を返す。
    /// `project_fields` が `Some(fields)` かつ対象証明書が JSON オブジェクトの場合、指定トップレベルキーだけを実体化する。
    fn scan_certificates_selective_and_hash(
        &mut self,
        only_cert_key: Option<&str>,
        project_fields: Option<&[&str]>,
    ) -> Option<(Option<WireJson>, Vec<String>)> {
        self.skip_ws();
        self.eat(b'{')?;
        self.hasher.write_byte(b'{');
        self.skip_ws();
        let mut keys = Vec::new();
        let mut selected = None;
        if self.bytes.get(self.pos) == Some(&b'}') {
            self.pos += 1;
            self.hasher.write_byte(b'}');
            return Some((selected, keys));
        }
        let mut prev_key: Option<std::borrow::Cow<'a, str>> = None;
        loop {
            self.skip_ws();
            if prev_key.is_some() {
                self.hasher.write_byte(b',');
            }
            let key = self.read_string_and_hash()?;
            if let Some(prev) = &prev_key
                && prev.as_ref() >= key.as_ref()
            {
                return None;
            }
            keys.push(key.as_ref().to_owned());
            self.skip_ws();
            self.eat(b':')?;
            self.hasher.write_byte(b':');
            if only_cert_key == Some(key.as_ref()) {
                self.skip_ws();
                let val = if let Some(fields) = project_fields
                    && self.bytes.get(self.pos) == Some(&b'{')
                {
                    self.parse_projected_object_and_hash(2, fields)?
                } else {
                    self.parse_wire_and_hash(2)?
                };
                selected = Some(val);
            } else {
                self.scan_value_and_hash(2)?;
            }
            prev_key = Some(key);
            self.skip_ws();
            match *self.bytes.get(self.pos)? {
                b',' => self.pos += 1,
                b'}' => {
                    self.pos += 1;
                    self.hasher.write_byte(b'}');
                    return Some((selected, keys));
                }
                _ => return None,
            }
        }
    }

    /// 要求された単一証明書配下だけを `WireJson` へ実体化しつつ正規ハッシュも同時に行う。
    fn parse_wire_and_hash(&mut self, depth: usize) -> Option<WireJson> {
        self.skip_ws();
        let b = *self.bytes.get(self.pos)?;
        match b {
            b'"' => Some(WireJson::Str(self.read_string_and_hash()?.into_owned())),
            b'{' => {
                if depth >= archsig_common::limits::DEFAULT_MAX_JSON_DEPTH {
                    return None;
                }
                self.eat(b'{')?;
                self.hasher.write_byte(b'{');
                self.skip_ws();
                let mut map = WireJsonObject::new();
                if self.bytes.get(self.pos) == Some(&b'}') {
                    self.pos += 1;
                    self.hasher.write_byte(b'}');
                    return Some(WireJson::Obj(map));
                }
                let mut prev_key: Option<String> = None;
                loop {
                    self.skip_ws();
                    if prev_key.is_some() {
                        self.hasher.write_byte(b',');
                    }
                    let key = self.read_string_and_hash()?.into_owned();
                    if let Some(prev) = &prev_key
                        && prev.as_str() >= key.as_str()
                    {
                        return None;
                    }
                    self.skip_ws();
                    self.eat(b':')?;
                    self.hasher.write_byte(b':');
                    let val = self.parse_wire_and_hash(depth + 1)?;
                    prev_key = Some(key.clone());
                    map.insert(key, val);
                    self.skip_ws();
                    match *self.bytes.get(self.pos)? {
                        b',' => self.pos += 1,
                        b'}' => {
                            self.pos += 1;
                            self.hasher.write_byte(b'}');
                            return Some(WireJson::Obj(map));
                        }
                        _ => return None,
                    }
                }
            }
            b'[' => {
                if depth >= archsig_common::limits::DEFAULT_MAX_JSON_DEPTH {
                    return None;
                }
                self.eat(b'[')?;
                self.hasher.write_byte(b'[');
                self.skip_ws();
                let mut items = Vec::new();
                if self.bytes.get(self.pos) == Some(&b']') {
                    self.pos += 1;
                    self.hasher.write_byte(b']');
                    return Some(WireJson::Arr(items));
                }
                let mut first = true;
                loop {
                    if !first {
                        self.hasher.write_byte(b',');
                    }
                    first = false;
                    items.push(self.parse_wire_and_hash(depth + 1)?);
                    self.skip_ws();
                    match *self.bytes.get(self.pos)? {
                        b',' => self.pos += 1,
                        b']' => {
                            self.pos += 1;
                            self.hasher.write_byte(b']');
                            return Some(WireJson::Arr(items));
                        }
                        _ => return None,
                    }
                }
            }
            b't' => {
                if self.bytes.get(self.pos..self.pos + 4) == Some(b"true") {
                    self.pos += 4;
                    self.hasher.write_bool(true);
                    Some(WireJson::Bool(true))
                } else {
                    None
                }
            }
            b'f' => {
                if self.bytes.get(self.pos..self.pos + 5) == Some(b"false") {
                    self.pos += 5;
                    self.hasher.write_bool(false);
                    Some(WireJson::Bool(false))
                } else {
                    None
                }
            }
            b'n' => {
                if self.bytes.get(self.pos..self.pos + 4) == Some(b"null") {
                    self.pos += 4;
                    self.hasher.write_null();
                    Some(WireJson::Null)
                } else {
                    None
                }
            }
            b'-' | b'0'..=b'9' => self.read_int_and_hash(),
            _ => None,
        }
    }

    fn scan_applicability_checks_and_hash(&mut self) -> Option<()> {
        self.skip_ws();
        self.eat(b'[')?;
        self.hasher.write_byte(b'[');
        self.skip_ws();
        if self.bytes.get(self.pos) == Some(&b']') {
            self.pos += 1;
            self.hasher.write_byte(b']');
            return Some(());
        }
        let mut first = true;
        loop {
            if !first {
                self.hasher.write_byte(b',');
            }
            first = false;
            self.skip_ws();
            self.eat(b'{')?;
            self.hasher.write_byte(b'{');
            self.skip_ws();
            if self.read_string_and_hash()?.as_ref() != "detail" {
                return None;
            }
            self.skip_ws();
            self.eat(b':')?;
            self.hasher.write_byte(b':');
            self.skip_ws();
            let _ = self.read_string_and_hash()?;
            self.skip_ws();
            self.eat(b',')?;
            self.hasher.write_byte(b',');

            self.skip_ws();
            if self.read_string_and_hash()?.as_ref() != "name" {
                return None;
            }
            self.skip_ws();
            self.eat(b':')?;
            self.hasher.write_byte(b':');
            self.skip_ws();
            let _ = self.read_string_and_hash()?;
            self.skip_ws();
            self.eat(b',')?;
            self.hasher.write_byte(b',');

            self.skip_ws();
            if self.read_string_and_hash()?.as_ref() != "passed" {
                return None;
            }
            self.skip_ws();
            self.eat(b':')?;
            self.hasher.write_byte(b':');
            self.skip_ws();
            if self.bytes.get(self.pos..self.pos + 4) == Some(b"true") {
                self.pos += 4;
                self.hasher.write_bool(true);
            } else if self.bytes.get(self.pos..self.pos + 5) == Some(b"false") {
                self.pos += 5;
                self.hasher.write_bool(false);
            } else {
                return None;
            }
            self.skip_ws();
            self.eat(b'}')?;
            self.hasher.write_byte(b'}');

            self.skip_ws();
            match *self.bytes.get(self.pos)? {
                b',' => self.pos += 1,
                b']' => {
                    self.pos += 1;
                    self.hasher.write_byte(b']');
                    return Some(());
                }
                _ => return None,
            }
        }
    }

    fn parse_evidence_root(
        &mut self,
        only_cert_key: Option<&str>,
        project_fields: Option<&[&str]>,
    ) -> Option<(String, Option<WireJson>, Vec<String>)> {
        self.skip_ws();
        self.eat(b'{')?;
        self.hasher.write_byte(b'{');

        // 1. applicability_checks
        self.skip_ws();
        if self.read_string_and_hash()?.as_ref() != "applicability_checks" {
            return None;
        }
        self.skip_ws();
        self.eat(b':')?;
        self.hasher.write_byte(b':');
        self.scan_applicability_checks_and_hash()?;
        self.skip_ws();
        self.eat(b',')?;
        self.hasher.write_byte(b',');

        // 2. certificates
        self.skip_ws();
        if self.read_string_and_hash()?.as_ref() != "certificates" {
            return None;
        }
        self.skip_ws();
        self.eat(b':')?;
        self.hasher.write_byte(b':');
        let (cert_val, cert_keys) =
            self.scan_certificates_selective_and_hash(only_cert_key, project_fields)?;
        self.skip_ws();
        self.eat(b',')?;
        self.hasher.write_byte(b',');

        // 3. inputs（60KB 超の observed_facts を含むがヒープ確保ゼロで全量検証＋SHA-256 ハッシュ）
        self.skip_ws();
        if self.read_string_and_hash()?.as_ref() != "inputs" {
            return None;
        }
        self.skip_ws();
        self.eat(b':')?;
        self.hasher.write_byte(b':');
        self.scan_value_and_hash(1)?;
        self.skip_ws();
        self.eat(b',')?;
        self.hasher.write_byte(b',');

        // 4. ir_digest
        self.skip_ws();
        if self.read_string_and_hash()?.as_ref() != "ir_digest" {
            return None;
        }
        self.skip_ws();
        self.eat(b':')?;
        self.hasher.write_byte(b':');
        self.skip_ws();
        let ir_digest = self.read_string_and_hash()?.into_owned();
        self.skip_ws();
        self.eat(b',')?;
        self.hasher.write_byte(b',');

        // 5. reevaluation
        self.skip_ws();
        if self.read_string_and_hash()?.as_ref() != "reevaluation" {
            return None;
        }
        self.skip_ws();
        self.eat(b':')?;
        self.hasher.write_byte(b':');
        self.scan_value_and_hash(1)?;
        self.skip_ws();
        self.eat(b'}')?;
        self.hasher.write_byte(b'}');

        Some((ir_digest, cert_val, cert_keys))
    }
}

#[cfg(test)]
mod stream_evidence_tests {
    use super::*;
    use crate::envelope::{ApplicabilityCheck, EvidenceDoc};
    use std::collections::BTreeMap;

    #[test]
    fn stream_verifier_matches_full_jnode_digest_and_certificates() {
        let mut certs = BTreeMap::new();
        certs.insert(
            "ground_eval".to_owned(),
            WireJson::obj([("checked_tuples", WireJson::Nat(100))]),
        );
        certs.insert(
            "verify_outcomes".to_owned(),
            WireJson::obj([
                ("count", WireJson::Int(-42)),
                (
                    "escaped",
                    WireJson::Str("a\"b\\c\n\t/雪\u{0001}".to_owned()),
                ),
                ("flag", WireJson::Bool(true)),
                ("nil", WireJson::Null),
                ("u", WireJson::Nat(999)),
            ]),
        );
        let doc = EvidenceDoc {
            ir_digest: "sha256:0123456789abcdef".to_owned(),
            inputs: WireJson::obj([
                (
                    "observed_facts",
                    WireJson::Arr(vec![WireJson::obj([
                        ("path", WireJson::Str("src/mod_0.py:1-3".to_owned())),
                        ("val", WireJson::Str("line1\nline2\"q\"".to_owned())),
                    ])]),
                ),
                ("snapshot", WireJson::Str("v0".to_owned())),
            ]),
            applicability_checks: vec![ApplicabilityCheck {
                name: "domain_closed".to_owned(),
                passed: true,
                detail: "closed\nchecked".to_owned(),
            }],
            certificates: certs.clone(),
            reevaluation: WireJson::obj([("checked", WireJson::Bool(true))]),
        };
        let pretty = doc.try_to_pretty_json().expect("pretty");
        let (stream_digest, stream_ir_digest, selected, keys) =
            try_stream_verify_evidence_json(pretty.as_bytes(), Some("verify_outcomes"), None)
                .expect("fast path");
        let expected_digest = crate::store::compute_evidence_digest(&doc).expect("expected");
        assert_eq!(stream_digest, expected_digest);
        assert_eq!(stream_ir_digest, doc.ir_digest);
        assert_eq!(selected.as_ref(), certs.get("verify_outcomes"));
        assert_eq!(
            keys,
            vec!["ground_eval".to_owned(), "verify_outcomes".to_owned()]
        );

        // Explicit field projection returns only requested keys while hashing full document.
        let (proj_digest, _, proj_selected, _) = try_stream_verify_evidence_json(
            pretty.as_bytes(),
            Some("verify_outcomes"),
            Some(&["count", "flag"]),
        )
        .expect("fast path projected");
        assert_eq!(proj_digest, expected_digest);
        assert_eq!(
            proj_selected,
            Some(WireJson::obj([
                ("count", WireJson::Int(-42)),
                ("flag", WireJson::Bool(true)),
            ]))
        );

        // Out-of-order keys fall back to None (full JNode path).
        let reordered = r#"{"reevaluation":{},"ir_digest":"sha256:x","inputs":{},"certificates":{},"applicability_checks":[]}"#;
        assert!(
            try_stream_verify_evidence_json(reordered.as_bytes(), Some("verify_outcomes"), None)
                .is_none()
        );

        // Duplicate keys inside nested object fall back to None (rejected by parse_strict_json).
        let dup = pretty.replace(
            "\"snapshot\": \"v0\"",
            "\"snapshot\": \"v0\", \"snapshot\": \"v1\"",
        );
        assert!(
            try_stream_verify_evidence_json(dup.as_bytes(), Some("verify_outcomes"), None)
                .is_none()
        );
    }

    #[test]
    fn stream_verifier_rejects_or_falls_back_on_edge_cases() {
        let base = r#"{"applicability_checks":[],"certificates":{"c":{"k":1}},"inputs":{},"ir_digest":"sha256:00","reevaluation":{}}"#;
        assert!(try_stream_verify_evidence_json(base.as_bytes(), Some("c"), None).is_some());

        // UTF-8 BOM must fall back to None.
        let mut with_bom = vec![0xEF, 0xBB, 0xBF];
        with_bom.extend_from_slice(base.as_bytes());
        assert!(try_stream_verify_evidence_json(&with_bom, Some("c"), None).is_none());

        // Unpaired high surrogate must fall back to None.
        let bad_surrogate = base.replace("\"sha256:00\"", "\"\\uD800\"");
        assert!(
            try_stream_verify_evidence_json(bad_surrogate.as_bytes(), Some("c"), None).is_none()
        );

        // Unpaired low surrogate must fall back to None.
        let bad_low_surrogate = base.replace("\"sha256:00\"", "\"\\uDC00\"");
        assert!(
            try_stream_verify_evidence_json(bad_low_surrogate.as_bytes(), Some("c"), None)
                .is_none()
        );

        // Valid surrogate pair (U+1F600) hashes identically to JNode canonical hash.
        let valid_surrogate = base.replace("\"sha256:00\"", "\"\\uD83D\\uDE00\"");
        let (stream_d, stream_ir, _, _) =
            try_stream_verify_evidence_json(valid_surrogate.as_bytes(), Some("c"), None)
                .expect("valid surrogate pair");
        assert_eq!(stream_ir, "\u{1F600}");
        let node = parse_strict_json(valid_surrogate.as_bytes()).expect("strict parse");
        let mut h = archsig_common::canonical::CanonicalJsonHasher::new();
        hash_jnode_canonical(&node, &mut h).expect("hash");
        assert_eq!(stream_d, h.finish());

        // Escaped object keys in sorted decoded order match JNode canonical hash.
        let escaped_keys = r#"{"applicability_checks":[],"certificates":{"c":{"a\nb":1,"a\"b":2}},"inputs":{},"ir_digest":"sha256:00","reevaluation":{}}"#;
        let (ek_d, _, ek_sel, _) =
            try_stream_verify_evidence_json(escaped_keys.as_bytes(), Some("c"), None)
                .expect("escaped keys");
        let ek_node = parse_strict_json(escaped_keys.as_bytes()).expect("strict parse");
        let mut ek_h = archsig_common::canonical::CanonicalJsonHasher::new();
        hash_jnode_canonical(&ek_node, &mut ek_h).expect("hash");
        assert_eq!(ek_d, ek_h.finish());
        assert_eq!(
            ek_sel,
            Some(WireJson::obj([
                ("a\nb", WireJson::Nat(1)),
                ("a\"b", WireJson::Nat(2)),
            ]))
        );

        // Negative zero (-0), float, and trailing garbage fall back to None.
        let neg_zero = base.replace(":1", ":-0");
        assert!(try_stream_verify_evidence_json(neg_zero.as_bytes(), Some("c"), None).is_none());
        let float_val = base.replace(":1", ":1.5");
        assert!(try_stream_verify_evidence_json(float_val.as_bytes(), Some("c"), None).is_none());
        let trailing = format!("{base} 123");
        assert!(try_stream_verify_evidence_json(trailing.as_bytes(), Some("c"), None).is_none());

        // Nesting depth > DEFAULT_MAX_JSON_DEPTH (256) falls back to None.
        let max_d = archsig_common::limits::DEFAULT_MAX_JSON_DEPTH;
        let deep_arr = format!("{}{}", "[".repeat(max_d), "]".repeat(max_d));
        let too_deep = base.replace("\"inputs\":{}", &format!("\"inputs\":{deep_arr}"));
        assert!(try_stream_verify_evidence_json(too_deep.as_bytes(), Some("c"), None).is_none());
    }
}
