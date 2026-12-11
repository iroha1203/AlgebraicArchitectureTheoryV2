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
