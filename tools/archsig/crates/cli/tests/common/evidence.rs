//! `archsig-cli` 統合テスト共通の証跡ロード・`WireJson` アクセサ群。
#![allow(dead_code)]

use crate::common::TempWs;
use archsig_ir::{EvidenceDoc, IrResult, ResponseEnvelope, WireJson, parse_wire_json};
use std::collections::BTreeSet;
use std::fs;

/// 応答エンベロープの `evidence_ref` から生 `WireJson` 証跡を読み込む。
pub fn load_evidence_json(ws: &TempWs, env: &ResponseEnvelope) -> WireJson {
    let ev_rel = env
        .evidence_ref
        .as_deref()
        .expect("expected evidence_ref on envelope");
    let raw = fs::read(ws.root.join(ev_rel)).expect("read evidence doc");
    parse_wire_json(&raw).expect("parse evidence json")
}

/// 永続ハンドルから型付き [`EvidenceDoc`] を読み込む。
pub fn load_evidence_doc(ws: &TempWs, handle: &str) -> IrResult<EvidenceDoc> {
    archsig_ir::store::load_evidence(&ws.root.join(".archsig"), handle)
}

pub fn jget<'a>(v: &'a WireJson, key: &str) -> Option<&'a WireJson> {
    match v {
        WireJson::Obj(m) => m.get(key),
        _ => None,
    }
}

pub fn jstr(v: &WireJson) -> Option<&str> {
    match v {
        WireJson::Str(s) => Some(s.as_str()),
        _ => None,
    }
}

pub fn jbool(v: &WireJson) -> Option<bool> {
    match v {
        WireJson::Bool(b) => Some(*b),
        _ => None,
    }
}

pub fn jnat(v: &WireJson) -> Option<u64> {
    match v {
        WireJson::Nat(n) => Some(*n),
        WireJson::Int(i) if *i >= 0 => Some(*i as u64),
        _ => None,
    }
}

pub fn jarr(v: &WireJson) -> Option<&[WireJson]> {
    match v {
        WireJson::Arr(xs) => Some(xs.as_slice()),
        _ => None,
    }
}

pub fn extract_str_set(arr: &WireJson) -> BTreeSet<String> {
    let WireJson::Arr(items) = arr else {
        panic!("expected array, got {arr:?}");
    };
    items
        .iter()
        .map(|v| match v {
            WireJson::Str(s) => s.clone(),
            other => panic!("expected string item, got {other:?}"),
        })
        .collect()
}
