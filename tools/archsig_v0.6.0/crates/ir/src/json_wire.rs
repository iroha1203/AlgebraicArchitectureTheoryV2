//! ゼロ外部依存の正規 JSON 読み書き基盤（`archsig.response/1`・`evidence.json`・`.archsig/store/`・`.archsig/cache/`）。

use crate::error::{IrError, IrResult};
use archsig_common::json::{JNode, JValue, parse as parse_strict_json};
use std::collections::BTreeMap;
use std::fmt::Write as _;

/// 1 行正規 JSON および整形 JSON の表現値（キーは常に UTF-8 byte 順）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WireJson {
    Null,
    Bool(bool),
    Int(i64),
    Nat(u64),
    Str(String),
    Arr(Vec<WireJson>),
    Obj(BTreeMap<String, WireJson>),
}

impl WireJson {
    pub fn obj(entries: impl IntoIterator<Item = (impl Into<String>, WireJson)>) -> Self {
        let mut map = BTreeMap::new();
        for (k, v) in entries {
            map.insert(k.into(), v);
        }
        Self::Obj(map)
    }

    /// 空白・改行なしの 1 行正規 JSON へ直列化する。
    pub fn to_canonical_json_line(&self) -> String {
        let mut out = String::new();
        self.write_compact(&mut out);
        out
    }

    /// 2 スペース字下げの整形正規 JSON（末尾 LF 付き）へ直列化する。
    pub fn to_pretty_json(&self) -> String {
        let mut out = String::new();
        self.write_pretty(0, &mut out);
        out.push('\n');
        out
    }

    fn write_compact(&self, out: &mut String) {
        match self {
            WireJson::Null => out.push_str("null"),
            WireJson::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
            WireJson::Int(n) => {
                let _ = write!(out, "{n}");
            }
            WireJson::Nat(n) => {
                let _ = write!(out, "{n}");
            }
            WireJson::Str(s) => write_json_str(s, out),
            WireJson::Arr(items) => {
                out.push('[');
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    item.write_compact(out);
                }
                out.push(']');
            }
            WireJson::Obj(map) => {
                out.push('{');
                for (i, (k, v)) in map.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    write_json_str(k, out);
                    out.push(':');
                    v.write_compact(out);
                }
                out.push('}');
            }
        }
    }

    fn write_pretty(&self, indent: usize, out: &mut String) {
        match self {
            WireJson::Arr(items) => {
                if items.is_empty() {
                    out.push_str("[]");
                    return;
                }
                out.push_str("[\n");
                for (i, item) in items.iter().enumerate() {
                    push_spaces(out, indent + 2);
                    item.write_pretty(indent + 2, out);
                    if i + 1 < items.len() {
                        out.push(',');
                    }
                    out.push('\n');
                }
                push_spaces(out, indent);
                out.push(']');
            }
            WireJson::Obj(map) => {
                if map.is_empty() {
                    out.push_str("{}");
                    return;
                }
                out.push_str("{\n");
                let len = map.len();
                for (i, (k, v)) in map.iter().enumerate() {
                    push_spaces(out, indent + 2);
                    write_json_str(k, out);
                    out.push_str(": ");
                    v.write_pretty(indent + 2, out);
                    if i + 1 < len {
                        out.push(',');
                    }
                    out.push('\n');
                }
                push_spaces(out, indent);
                out.push('}');
            }
            _ => self.write_compact(out),
        }
    }

    pub fn as_obj(&self, ctx: &str) -> IrResult<&BTreeMap<String, WireJson>> {
        match self {
            WireJson::Obj(m) => Ok(m),
            _ => Err(IrError::invalid(
                "invalid_json",
                format!("expected JSON object at {ctx}"),
            )),
        }
    }

    pub fn as_str(&self, ctx: &str) -> IrResult<&str> {
        match self {
            WireJson::Str(s) => Ok(s.as_str()),
            _ => Err(IrError::invalid(
                "invalid_json",
                format!("expected JSON string at {ctx}"),
            )),
        }
    }

    pub fn as_bool(&self, ctx: &str) -> IrResult<bool> {
        match self {
            WireJson::Bool(b) => Ok(*b),
            _ => Err(IrError::invalid(
                "invalid_json",
                format!("expected JSON boolean at {ctx}"),
            )),
        }
    }

    pub fn as_u64(&self, ctx: &str) -> IrResult<u64> {
        match self {
            WireJson::Nat(n) => Ok(*n),
            WireJson::Int(n) if *n >= 0 => Ok(*n as u64),
            _ => Err(IrError::invalid(
                "invalid_json",
                format!("expected non-negative JSON integer at {ctx}"),
            )),
        }
    }

    pub fn as_usize(&self, ctx: &str) -> IrResult<usize> {
        let v = self.as_u64(ctx)?;
        usize::try_from(v).map_err(|_| {
            IrError::invalid(
                "invalid_json",
                format!("JSON integer `{v}` exceeds usize at {ctx}"),
            )
        })
    }

    pub fn as_arr(&self, ctx: &str) -> IrResult<&[WireJson]> {
        match self {
            WireJson::Arr(items) => Ok(items.as_slice()),
            _ => Err(IrError::invalid(
                "invalid_json",
                format!("expected JSON array at {ctx}"),
            )),
        }
    }
}

pub fn req_field<'a>(
    obj: &'a BTreeMap<String, WireJson>,
    key: &str,
    ctx: &str,
) -> IrResult<&'a WireJson> {
    obj.get(key).ok_or_else(|| {
        IrError::invalid(
            "invalid_json",
            format!("missing required JSON field `{key}` at {ctx}"),
        )
    })
}

pub fn opt_str_field(
    obj: &BTreeMap<String, WireJson>,
    key: &str,
    ctx: &str,
) -> IrResult<Option<String>> {
    match obj.get(key) {
        None | Some(WireJson::Null) => Ok(None),
        Some(WireJson::Str(s)) => Ok(Some(s.clone())),
        Some(_) => Err(IrError::invalid(
            "invalid_json",
            format!("expected string or null for `{key}` at {ctx}"),
        )),
    }
}

pub fn opt_u64_field(
    obj: &BTreeMap<String, WireJson>,
    key: &str,
    ctx: &str,
) -> IrResult<Option<u64>> {
    match obj.get(key) {
        None | Some(WireJson::Null) => Ok(None),
        Some(v) => Ok(Some(v.as_u64(ctx)?)),
    }
}

/// 厳格 UTF-8・BOM 禁止・重複キー禁止・深度制限つき JSON パーサで読み込む。
pub fn parse_wire_json(bytes: &[u8]) -> IrResult<WireJson> {
    let node = parse_strict_json(bytes)
        .map_err(|issue| IrError::invalid("invalid_json", issue.message.clone()))?;
    jnode_to_wire(&node)
}

fn jnode_to_wire(node: &JNode) -> IrResult<WireJson> {
    match &node.value {
        JValue::Null => Ok(WireJson::Null),
        JValue::Bool(b) => Ok(WireJson::Bool(*b)),
        JValue::Str(s) => Ok(WireJson::Str(s.clone())),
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
                out.push(jnode_to_wire(item)?);
            }
            Ok(WireJson::Arr(out))
        }
        JValue::Obj(entries) => {
            let mut map = BTreeMap::new();
            for (k, v) in entries {
                map.insert(k.clone(), jnode_to_wire(v)?);
            }
            Ok(WireJson::Obj(map))
        }
    }
}

fn push_spaces(out: &mut String, count: usize) {
    for _ in 0..count {
        out.push(' ');
    }
}

fn write_json_str(s: &str, out: &mut String) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\u{08}' => out.push_str("\\b"),
            '\u{0C}' => out.push_str("\\f"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}
