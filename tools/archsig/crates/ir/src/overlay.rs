//! 候補スナップショット上書き（`SnapshotOverlay`）および型付きハンドル `--on <handle>#<idx>` 復元。

use crate::error::{IrError, IrResult};
use crate::json_wire::{WireJson, WireJsonExt};
use crate::model::{FieldState, IrRat, IrValue, UnifiedIr};
use crate::provenance::ProvenanceRef;
use crate::store::{HandleRef, LoadedHandle};
use num_bigint::{BigInt, BigUint};
use std::collections::BTreeMap;

/// オーバーレイ内の単一スロット上書き状態（既知値と明示的欠測を型で区別する）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OverlayEntry {
    Known(IrValue),
    Missing,
}

impl OverlayEntry {
    pub fn as_known(&self) -> Option<&IrValue> {
        match self {
            Self::Known(v) => Some(v),
            Self::Missing => None,
        }
    }

    pub fn is_missing(&self) -> bool {
        matches!(self, Self::Missing)
    }

    pub fn from_opt(val: Option<IrValue>) -> Self {
        match val {
            Some(v) => Self::Known(v),
            None => Self::Missing,
        }
    }
}

/// `SnapshotOverlay::lookup_field` が返す厳密なフィールド状態。
/// `Option<&IrValue>` の `None` による 5 状態の混同を型で解消する。
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OverlayFieldState<'a> {
    OverrideKnown(&'a IrValue),
    OverrideMissing,
    BaselineKnown(&'a IrValue),
    BaselineMissing,
    SnapshotMissing,
    SubjectMissing,
    FieldMissing,
}

impl<'a> OverlayFieldState<'a> {
    pub fn known_value(&self) -> Option<&'a IrValue> {
        match self {
            Self::OverrideKnown(v) | Self::BaselineKnown(v) => Some(v),
            Self::OverrideMissing
            | Self::BaselineMissing
            | Self::SnapshotMissing
            | Self::SubjectMissing
            | Self::FieldMissing => None,
        }
    }

    pub fn is_missing(&self) -> bool {
        matches!(self, Self::OverrideMissing | Self::BaselineMissing)
    }

    pub fn is_absent(&self) -> bool {
        matches!(
            self,
            Self::SnapshotMissing | Self::SubjectMissing | Self::FieldMissing
        )
    }
}

/// スナップショットの不変基底を汚さずに候補割当・一時更新を重畳するオーバーレイ。
///
/// 内部マップ `overrides` / `override_provenance` は非公開とし、検証済みメソッド経由でのみ操作する。
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SnapshotOverlay {
    pub snapshot_id: Option<String>,
    overrides: BTreeMap<(String, String), OverlayEntry>,
    override_provenance: BTreeMap<(String, String), ProvenanceRef>,
    pub source_handle: Option<String>,
    pub candidate_index: Option<usize>,
}

impl SnapshotOverlay {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn for_snapshot(snapshot_id: impl Into<String>) -> Self {
        Self {
            snapshot_id: Some(snapshot_id.into()),
            ..Self::default()
        }
    }

    pub fn insert_known(&mut self, key: (String, String), val: IrValue) {
        self.overrides.insert(key, OverlayEntry::Known(val));
    }

    pub fn insert_missing(&mut self, key: (String, String)) {
        self.overrides.insert(key, OverlayEntry::Missing);
    }

    pub fn insert_entry(&mut self, key: (String, String), entry: OverlayEntry) {
        self.overrides.insert(key, entry);
    }

    pub fn insert_opt(&mut self, key: (String, String), val: Option<IrValue>) {
        self.overrides.insert(key, OverlayEntry::from_opt(val));
    }

    pub fn remove_override(&mut self, key: &(String, String)) -> Option<OverlayEntry> {
        self.override_provenance.remove(key);
        self.overrides.remove(key)
    }

    pub fn set_provenance(&mut self, key: (String, String), prov: ProvenanceRef) {
        self.override_provenance.insert(key, prov);
    }

    pub fn provenance(&self, subject_id: &str, field_name: &str) -> Option<&ProvenanceRef> {
        self.override_provenance
            .get(&(subject_id.to_owned(), field_name.to_owned()))
    }

    pub fn get_override(&self, subject_id: &str, field_name: &str) -> Option<&OverlayEntry> {
        self.overrides
            .get(&(subject_id.to_owned(), field_name.to_owned()))
    }

    pub fn get_override_key(&self, key: &(String, String)) -> Option<&OverlayEntry> {
        self.overrides.get(key)
    }

    pub fn override_iter(&self) -> impl Iterator<Item = (&(String, String), &OverlayEntry)> {
        self.overrides.iter()
    }

    pub fn override_keys(&self) -> impl Iterator<Item = &(String, String)> {
        self.overrides.keys()
    }

    pub fn override_len(&self) -> usize {
        self.overrides.len()
    }

    pub fn is_empty(&self) -> bool {
        self.overrides.is_empty()
    }

    /// オーバーレイ（任意）・基底スナップショット・存在欠如の 7 状態を厳密に区別して返す。
    pub fn lookup_field_opt<'a>(
        overlay: Option<&'a Self>,
        ir: &'a UnifiedIr,
        snapshot_id: &str,
        subject_id: &str,
        field_name: &str,
    ) -> OverlayFieldState<'a> {
        let Some(snap) = ir.object_model.snapshots.get(snapshot_id) else {
            return OverlayFieldState::SnapshotMissing;
        };
        let Some(subj) = snap.subjects.get(subject_id) else {
            return OverlayFieldState::SubjectMissing;
        };
        let Some(base_field) = subj.fields.get(field_name) else {
            return OverlayFieldState::FieldMissing;
        };
        if let Some(ov) = overlay {
            let applies =
                ov.snapshot_id.is_none() || ov.snapshot_id.as_deref() == Some(snapshot_id);
            if applies && let Some(entry) = ov.get_override(subject_id, field_name) {
                return match entry {
                    OverlayEntry::Known(v) => OverlayFieldState::OverrideKnown(v),
                    OverlayEntry::Missing => OverlayFieldState::OverrideMissing,
                };
            }
        }
        match base_field {
            FieldState::Known { value, .. } => OverlayFieldState::BaselineKnown(value),
            FieldState::Missing { .. } => OverlayFieldState::BaselineMissing,
        }
    }

    /// オーバーレイ・基底スナップショット・存在欠如の 7 状態を厳密に区別して返す。
    pub fn lookup_field<'a>(
        &'a self,
        ir: &'a UnifiedIr,
        snapshot_id: &str,
        subject_id: &str,
        field_name: &str,
    ) -> OverlayFieldState<'a> {
        Self::lookup_field_opt(Some(self), ir, snapshot_id, subject_id, field_name)
    }
}

/// 型付きハンドル `<handle>#<idx>` から抽出した生割当一覧（値デコード前）。
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct HandleAssignments {
    pub snapshot_id: Option<String>,
    pub candidate_index: usize,
    pub candidate_kind: String,
    pub has_assignments_field: bool,
    pub raw_assignments: Vec<(String, String, WireJson)>,
}

/// 型付きハンドル `<handle>#<idx>` からスナップショット ID と生 `assignments` 列を抽出する。
pub fn extract_handle_assignments(
    loaded: &LoadedHandle,
    href: &HandleRef,
) -> IrResult<HandleAssignments> {
    let idx = href.candidate_index.unwrap_or(0);
    let cand = loaded
        .stored
        .envelope
        .candidates
        .iter()
        .find(|c| c.index == idx)
        .ok_or_else(|| {
            IrError::invalid(
                "out_of_range_candidate",
                format!(
                    "candidate index #{idx} out of range for handle `{}` (count {})",
                    href.handle,
                    loaded.stored.envelope.candidates.len()
                ),
            )
        })?;
    let mut out = HandleAssignments {
        snapshot_id: None,
        candidate_index: idx,
        candidate_kind: cand.kind.clone(),
        has_assignments_field: false,
        raw_assignments: Vec::new(),
    };
    let WireJson::Obj(map) = &cand.payload else {
        return Ok(out);
    };
    if let Some(WireJson::Str(sid)) = map.get("snapshot") {
        out.snapshot_id = Some(sid.clone());
    }
    if let Some(WireJson::Arr(items)) = map.get("assignments") {
        out.has_assignments_field = true;
        for item in items {
            let obj = item.as_obj("CandidateEntry.assignments[]")?;
            let subject = obj
                .get("subject")
                .and_then(|v| v.as_str("subject").ok())
                .ok_or_else(|| IrError::invalid("invalid_handle", "assignment missing `subject`"))?
                .to_owned();
            let field = obj
                .get("field")
                .and_then(|v| v.as_str("field").ok())
                .ok_or_else(|| IrError::invalid("invalid_handle", "assignment missing `field`"))?
                .to_owned();
            let raw_val = obj
                .get("value")
                .ok_or_else(|| IrError::invalid("invalid_handle", "assignment missing `value`"))?;
            out.raw_assignments.push((subject, field, raw_val.clone()));
        }
    }
    Ok(out)
}

/// 型付きハンドル `<handle>#<idx>` から `SnapshotOverlay` を抽出する。
///
/// `CandidateEntry.payload` が `assignments` 配列（各要素 `{"subject", "field", "value"}`）を
/// 持つ場合は `IrValue` へ厳密復元し、`Missing` / `Unit` / `0` / `None` を一切混同しない。
pub fn extract_overlay_from_handle(
    loaded: &LoadedHandle,
    href: &HandleRef,
) -> IrResult<SnapshotOverlay> {
    let extracted = extract_handle_assignments(loaded, href)?;
    let mut overlay = SnapshotOverlay {
        snapshot_id: extracted.snapshot_id,
        source_handle: Some(href.handle.clone()),
        candidate_index: Some(extracted.candidate_index),
        ..Default::default()
    };
    for (subject, field, raw_val) in extracted.raw_assignments {
        let ir_val = decode_wire_opt_ir_value(&raw_val)?;
        overlay.insert_opt((subject, field), ir_val);
    }
    Ok(overlay)
}

/// 指定 `target_subject` のオーバーレイのみ抽出し、`allowed_kinds` 以外を `unsupported_handle_value` (exit 69) で拒否する。
pub fn extract_subject_overlay_filtered(
    ov: &HandleAssignments,
    href: &HandleRef,
    target_subject: &str,
    allowed_kinds: &[&str],
) -> IrResult<SnapshotOverlay> {
    let mut overlay = SnapshotOverlay {
        snapshot_id: ov.snapshot_id.clone(),
        source_handle: Some(href.handle.clone()),
        candidate_index: Some(ov.candidate_index),
        ..Default::default()
    };
    for (subject, field, raw_val) in &ov.raw_assignments {
        if subject != target_subject {
            continue;
        }
        let obj = raw_val.as_obj("IrValue")?;
        let kind = obj
            .get("kind")
            .ok_or_else(|| IrError::invalid("invalid_handle", "IrValue missing `kind`"))?
            .as_str("IrValue.kind")?;
        if !allowed_kinds.contains(&kind) {
            return Err(IrError::unsupported(
                "unsupported_handle_value",
                format!("unsupported candidate value kind `{kind}`"),
            ));
        }
        let ir_val = decode_wire_opt_ir_value(raw_val)?;
        overlay.insert_opt((subject.clone(), field.clone()), ir_val);
    }
    Ok(overlay)
}

/// 候補オーバーレイ値 (`Option<IrValue>`) を `WireJson` へ直列化する (`None` = `"missing"`)。
pub fn encode_opt_ir_value(val: Option<&IrValue>) -> WireJson {
    match val {
        Some(v) => encode_ir_value(v),
        None => WireJson::obj([("kind", WireJson::Str("missing".to_owned()))]),
    }
}

/// `IrValue` を型・タグを失わずに `WireJson` へ直列化する（`Unit` / `0` / `None` 分離）。
pub fn encode_ir_value(val: &IrValue) -> WireJson {
    match val {
        IrValue::Unit => WireJson::obj([("kind", WireJson::Str("unit".to_owned()))]),
        IrValue::Bool(b) => WireJson::obj([
            ("kind", WireJson::Str("bool".into())),
            ("v", WireJson::Bool(*b)),
        ]),
        IrValue::Str(s) => WireJson::obj([
            ("kind", WireJson::Str("str".into())),
            ("v", WireJson::Str(s.clone())),
        ]),
        IrValue::Int(n) => WireJson::obj([
            ("kind", WireJson::Str("z".into())),
            ("v", WireJson::Str(n.to_string())),
        ]),
        IrValue::Rat(r) => WireJson::obj([
            ("kind", WireJson::Str("q".into())),
            ("num", WireJson::Str(r.num().to_string())),
            ("den", WireJson::Str(r.den().to_string())),
        ]),
        IrValue::Fp { value, modulus } => WireJson::obj([
            ("kind", WireJson::Str("fp".into())),
            ("v", WireJson::Str(value.to_string())),
            ("p", WireJson::Str(modulus.to_string())),
        ]),
        IrValue::SubjectRef { snapshot, subject } => WireJson::obj([
            ("kind", WireJson::Str("subj".into())),
            ("snapshot", WireJson::Str(snapshot.clone())),
            ("subject", WireJson::Str(subject.clone())),
        ]),
        IrValue::SelfSubjectRef(subject) => WireJson::obj([
            ("kind", WireJson::Str("self_subj".into())),
            ("subject", WireJson::Str(subject.clone())),
        ]),
        IrValue::Ident(s) => WireJson::obj([
            ("kind", WireJson::Str("ident".into())),
            ("v", WireJson::Str(s.clone())),
        ]),
        IrValue::None => WireJson::obj([("kind", WireJson::Str("none".into()))]),
        IrValue::Some(inner) => WireJson::obj([
            ("kind", WireJson::Str("some".into())),
            ("v", encode_ir_value(inner)),
        ]),
        IrValue::Tuple(xs) => WireJson::obj([
            ("kind", WireJson::Str("tuple".into())),
            ("v", WireJson::Arr(xs.iter().map(encode_ir_value).collect())),
        ]),
        IrValue::List(xs) => WireJson::obj([
            ("kind", WireJson::Str("list".into())),
            ("v", WireJson::Arr(xs.iter().map(encode_ir_value).collect())),
        ]),
        IrValue::Set(xs) => WireJson::obj([
            ("kind", WireJson::Str("set".into())),
            ("v", WireJson::Arr(xs.iter().map(encode_ir_value).collect())),
        ]),
        IrValue::Map(pairs) => WireJson::obj([
            ("kind", WireJson::Str("map".into())),
            (
                "v",
                WireJson::Arr(
                    pairs
                        .iter()
                        .map(|(k, v)| {
                            WireJson::obj([("k", encode_ir_value(k)), ("v", encode_ir_value(v))])
                        })
                        .collect(),
                ),
            ),
        ]),
        IrValue::Ctor { path, args } => WireJson::obj([
            ("kind", WireJson::Str("ctor".into())),
            ("path", WireJson::Str(path.clone())),
            (
                "args",
                WireJson::Arr(args.iter().map(encode_ir_value).collect()),
            ),
        ]),
        IrValue::Fn {
            params, body_repr, ..
        } => WireJson::obj([
            ("kind", WireJson::Str("fn".into())),
            (
                "params",
                WireJson::Arr(params.iter().cloned().map(WireJson::Str).collect()),
            ),
            ("body", WireJson::Str(body_repr.clone())),
        ]),
    }
}

/// タグ付き `WireJson` から `Option<IrValue>` を厳密復元する (`"missing"` は `None`)。
pub fn decode_wire_opt_ir_value(v: &WireJson) -> IrResult<Option<IrValue>> {
    let obj = v.as_obj("IrValue")?;
    let kind = obj
        .get("kind")
        .and_then(|x| x.as_str("IrValue.kind").ok())
        .ok_or_else(|| IrError::invalid("invalid_handle", "IrValue missing `kind`"))?;
    if kind == "missing" {
        Ok(None)
    } else {
        decode_wire_ir_value(v).map(Some)
    }
}

/// タグ付き `WireJson` から `IrValue` を厳密復元する。
pub fn decode_wire_ir_value(v: &WireJson) -> IrResult<IrValue> {
    let obj = v.as_obj("IrValue")?;
    let kind = obj
        .get("kind")
        .and_then(|x| x.as_str("IrValue.kind").ok())
        .ok_or_else(|| IrError::invalid("invalid_handle", "IrValue missing `kind`"))?;
    match kind {
        "missing" => Err(IrError::invalid(
            "invalid_handle",
            "unexpected `missing` where concrete IrValue was required",
        )),
        "unit" => Ok(IrValue::Unit),
        "none" => Ok(IrValue::None),
        "bool" => Ok(IrValue::Bool(
            obj.get("v")
                .and_then(|x| x.as_bool("IrValue.v").ok())
                .ok_or_else(|| IrError::invalid("invalid_handle", "invalid bool IrValue"))?,
        )),
        "str" => Ok(IrValue::Str(
            obj.get("v")
                .and_then(|x| x.as_str("IrValue.v").ok())
                .ok_or_else(|| IrError::invalid("invalid_handle", "invalid str IrValue"))?
                .to_owned(),
        )),
        "ident" => Ok(IrValue::Ident(
            obj.get("v")
                .and_then(|x| x.as_str("IrValue.v").ok())
                .ok_or_else(|| IrError::invalid("invalid_handle", "invalid ident IrValue"))?
                .to_owned(),
        )),
        "z" => {
            let s = obj
                .get("v")
                .and_then(|x| x.as_str("IrValue.v").ok())
                .ok_or_else(|| IrError::invalid("invalid_handle", "invalid Z IrValue"))?;
            let n = s.parse::<BigInt>().map_err(|_| {
                IrError::invalid("invalid_handle", format!("invalid Z literal `{s}`"))
            })?;
            Ok(IrValue::Int(n))
        }
        "q" => {
            let ns = obj
                .get("num")
                .and_then(|x| x.as_str("num").ok())
                .ok_or_else(|| IrError::invalid("invalid_handle", "invalid Q IrValue"))?;
            let ds = obj
                .get("den")
                .and_then(|x| x.as_str("den").ok())
                .ok_or_else(|| IrError::invalid("invalid_handle", "invalid Q IrValue"))?;
            let num = ns
                .parse::<BigInt>()
                .map_err(|_| IrError::invalid("invalid_handle", format!("invalid Q num `{ns}`")))?;
            let den = ds
                .parse::<BigInt>()
                .map_err(|_| IrError::invalid("invalid_handle", format!("invalid Q den `{ds}`")))?;
            let rat = IrRat::try_new(num, den).ok_or_else(|| {
                IrError::invalid("invalid_handle", "zero denominator in Q IrValue")
            })?;
            Ok(IrValue::Rat(rat))
        }
        "fp" => {
            let vs = obj
                .get("v")
                .and_then(|x| x.as_str("v").ok())
                .ok_or_else(|| IrError::invalid("invalid_handle", "invalid Fp IrValue"))?;
            let ps = obj
                .get("p")
                .and_then(|x| x.as_str("p").ok())
                .ok_or_else(|| IrError::invalid("invalid_handle", "invalid Fp modulus"))?;
            let value = vs.parse::<BigInt>().map_err(|_| {
                IrError::invalid("invalid_handle", format!("invalid Fp val `{vs}`"))
            })?;
            let modulus = ps.parse::<BigUint>().map_err(|_| {
                IrError::invalid("invalid_handle", format!("invalid Fp mod `{ps}`"))
            })?;
            Ok(IrValue::Fp { value, modulus })
        }
        "subj" => {
            let snapshot = obj
                .get("snapshot")
                .and_then(|x| x.as_str("snapshot").ok())
                .ok_or_else(|| IrError::invalid("invalid_handle", "invalid SubjectRef"))?
                .to_owned();
            let subject = obj
                .get("subject")
                .and_then(|x| x.as_str("subject").ok())
                .ok_or_else(|| IrError::invalid("invalid_handle", "invalid SubjectRef"))?
                .to_owned();
            Ok(IrValue::SubjectRef { snapshot, subject })
        }
        "self_subj" => {
            let subject = obj
                .get("subject")
                .and_then(|x| x.as_str("subject").ok())
                .ok_or_else(|| IrError::invalid("invalid_handle", "invalid SelfSubjectRef"))?
                .to_owned();
            Ok(IrValue::SelfSubjectRef(subject))
        }
        "some" => {
            let inner = obj
                .get("v")
                .ok_or_else(|| IrError::invalid("invalid_handle", "invalid Some IrValue"))?;
            Ok(IrValue::Some(Box::new(decode_wire_ir_value(inner)?)))
        }
        "tuple" | "list" | "set" => {
            let arr = obj
                .get("v")
                .and_then(|x| x.as_arr("v").ok())
                .ok_or_else(|| IrError::invalid("invalid_handle", "invalid seq IrValue"))?;
            let mut items = Vec::with_capacity(arr.len());
            for el in arr {
                items.push(decode_wire_ir_value(el)?);
            }
            match kind {
                "tuple" => Ok(IrValue::Tuple(items)),
                "list" => Ok(IrValue::List(items)),
                _ => Ok(IrValue::Set(items)),
            }
        }
        "map" => {
            let arr = obj
                .get("v")
                .and_then(|x| x.as_arr("v").ok())
                .ok_or_else(|| IrError::invalid("invalid_handle", "invalid map IrValue"))?;
            let mut pairs = Vec::with_capacity(arr.len());
            for p in arr {
                let po = p.as_obj("map entry")?;
                let k = po
                    .get("k")
                    .ok_or_else(|| IrError::invalid("invalid_handle", "map entry missing `k`"))?;
                let v = po
                    .get("v")
                    .ok_or_else(|| IrError::invalid("invalid_handle", "map entry missing `v`"))?;
                pairs.push((decode_wire_ir_value(k)?, decode_wire_ir_value(v)?));
            }
            Ok(IrValue::Map(pairs))
        }
        "ctor" => {
            let path = obj
                .get("path")
                .and_then(|x| x.as_str("path").ok())
                .ok_or_else(|| IrError::invalid("invalid_handle", "invalid Ctor IrValue"))?
                .to_owned();
            let arr = match obj.get("args") {
                Some(x) => x
                    .as_arr("args")
                    .map_err(|_| IrError::invalid("invalid_handle", "invalid Ctor args"))?,
                None => &[],
            };
            let mut args = Vec::with_capacity(arr.len());
            for a in arr {
                args.push(decode_wire_ir_value(a)?);
            }
            Ok(IrValue::Ctor { path, args })
        }
        "fn" => {
            let params_arr = obj
                .get("params")
                .and_then(|x| x.as_arr("params").ok())
                .ok_or_else(|| IrError::invalid("invalid_handle", "invalid Fn params"))?;
            let mut params = Vec::with_capacity(params_arr.len());
            for p in params_arr {
                params.push(
                    p.as_str("param")
                        .map_err(|_| IrError::invalid("invalid_handle", "invalid Fn param"))?
                        .to_owned(),
                );
            }
            let body_repr = obj
                .get("body")
                .and_then(|x| x.as_str("body").ok())
                .ok_or_else(|| IrError::invalid("invalid_handle", "invalid Fn body"))?
                .to_owned();
            Ok(IrValue::Fn {
                params,
                body_repr,
                body: None,
            })
        }
        other => Err(IrError::invalid(
            "invalid_handle",
            format!("unsupported IrValue kind `{other}`"),
        )),
    }
}
