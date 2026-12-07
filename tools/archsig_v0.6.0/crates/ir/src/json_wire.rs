//! ゼロ外部依存の正規 JSON 読み書き基盤（`archsig.response/1`・`evidence.json`・`.archsig/store/`・`.archsig/cache/`）。

use crate::error::{IrError, IrResult};
pub use archsig_common::canonical::{Json as WireJson, JsonObject as WireJsonObject};
use archsig_common::json::{JNode, JValue, parse as parse_strict_json};
use std::fmt::Write as _;

/// `archsig-ir` の出力規約（`\b/\f/\n/\r/\t` エスケープ・pretty 末尾 `\n`・型検査付き参照）を提供する拡張トレイト。
pub trait WireJsonExt {
    fn to_canonical_json_line(&self) -> String;
    fn to_pretty_json(&self) -> String;
    fn as_obj(&self, ctx: &str) -> IrResult<&WireJsonObject>;
    fn as_str(&self, ctx: &str) -> IrResult<&str>;
    fn as_bool(&self, ctx: &str) -> IrResult<bool>;
    fn as_u64(&self, ctx: &str) -> IrResult<u64>;
    fn as_usize(&self, ctx: &str) -> IrResult<usize>;
    fn as_arr(&self, ctx: &str) -> IrResult<&[WireJson]>;
}

impl WireJsonExt for WireJson {
    /// 空白・改行なしの 1 行正規 JSON へ直列化する。
    fn to_canonical_json_line(&self) -> String {
        let mut out = String::new();
        write_compact(self, &mut out);
        out
    }

    /// 2 スペース字下げの整形正規 JSON（末尾 LF 付き）へ直列化する。
    fn to_pretty_json(&self) -> String {
        let mut out = String::new();
        write_pretty(self, 0, &mut out);
        out.push('\n');
        out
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

fn write_compact(val: &WireJson, out: &mut String) {
    match val {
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
                write_compact(item, out);
            }
            out.push(']');
        }
        WireJson::NodeReferences(refs) => {
            out.push('[');
            for (i, r) in refs.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                let _ = write!(out, "{{\"node\":\"n{r}\"}}");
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
                write_compact(v, out);
            }
            out.push('}');
        }
    }
}

fn write_pretty(val: &WireJson, indent: usize, out: &mut String) {
    match val {
        WireJson::Arr(items) => {
            if items.is_empty() {
                out.push_str("[]");
                return;
            }
            out.push_str("[\n");
            for (i, item) in items.iter().enumerate() {
                push_spaces(out, indent + 2);
                write_pretty(item, indent + 2, out);
                if i + 1 < items.len() {
                    out.push(',');
                }
                out.push('\n');
            }
            push_spaces(out, indent);
            out.push(']');
        }
        WireJson::NodeReferences(refs) => {
            if refs.is_empty() {
                out.push_str("[]");
                return;
            }
            out.push_str("[\n");
            for (i, r) in refs.iter().enumerate() {
                push_spaces(out, indent + 2);
                out.push_str("{\n");
                push_spaces(out, indent + 4);
                let _ = writeln!(out, "\"node\": \"n{r}\"");
                push_spaces(out, indent + 2);
                out.push('}');
                if i + 1 < refs.len() {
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
                write_pretty(v, indent + 2, out);
                if i + 1 < len {
                    out.push(',');
                }
                out.push('\n');
            }
            push_spaces(out, indent);
            out.push('}');
        }
        _ => write_compact(val, out),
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
            let mut map = WireJsonObject::new();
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
