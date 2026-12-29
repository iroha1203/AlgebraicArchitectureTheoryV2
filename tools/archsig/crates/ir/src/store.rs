//! 型付きハンドルストア（`.archsig/store/`）・監査証跡保存・第 1 段コマンドキャッシュ（`results.md §2.2, §3` / `computations.md §4.3`）。

use crate::codes::Verdict;
use crate::envelope::{CandidateEntry, EvidenceDoc, ResponseEnvelope};
use crate::error::{IrError, IrResult, fs_err_to_ir};
use crate::json_wire::{
    WireJson, WireJsonExt, hash_jnode_canonical, jnode_to_wire_owned, parse_wire_json, req_field,
    try_stream_verify_evidence_json,
};
use archsig_common::canonical::{CanonicalJsonHasher, sha256_digest};
use archsig_common::fs::{self as cfs, FsErrorKind};
use archsig_common::json::{JNode, JValue, parse as parse_strict_json};
use std::path::{Path, PathBuf};

fn read_no_symlink(path: &Path) -> IrResult<String> {
    cfs::read_no_symlink(path).map_err(fs_err_to_ir)
}

fn reject_symlink_if_exists(path: &Path) -> IrResult<()> {
    cfs::reject_symlink_if_exists(path).map_err(fs_err_to_ir)
}

fn write_atomic_no_symlink_opts(path: &Path, bytes: &[u8], no_fsync: bool) -> IrResult<()> {
    cfs::write_atomic_no_symlink_opts(path, bytes, no_fsync).map_err(fs_err_to_ir)
}

/// `<handle>#<idx>` パース結果。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HandleRef {
    pub handle: String,
    pub candidate_index: Option<usize>,
}

impl HandleRef {
    /// `<handle>` または `<handle>#<idx>` を厳格パースする。
    pub fn parse(raw: &str) -> IrResult<Self> {
        if raw.is_empty() {
            return Err(IrError::invalid_handle_ref(raw, "empty handle reference"));
        }
        let (handle_part, idx_part) = match raw.split_once('#') {
            Some((h, idx_s)) => {
                if idx_s.is_empty()
                    || !idx_s.bytes().all(|b| b.is_ascii_digit())
                    || (idx_s.len() > 1 && idx_s.starts_with('0'))
                {
                    return Err(IrError::invalid_handle_ref(
                        raw,
                        "candidate index must be a canonical non-negative integer",
                    ));
                }
                let idx = idx_s.parse::<usize>().map_err(|_| {
                    IrError::invalid_handle_ref(raw, "candidate index exceeds usize")
                })?;
                (h, Some(idx))
            }
            None => (raw, None),
        };
        validate_handle_id(handle_part)?;
        Ok(Self {
            handle: handle_part.to_owned(),
            candidate_index: idx_part,
        })
    }
}

pub fn validate_handle_id(handle: &str) -> IrResult<()> {
    let Some(rest) = handle.strip_prefix("h_") else {
        return Err(IrError::invalid_handle_ref(
            handle,
            "handle must start with `h_` and fit `h_<cmd3>_<hex>` within 64 chars",
        ));
    };
    let Some((cmd, suffix)) = rest.split_once('_') else {
        return Err(IrError::invalid_handle_ref(
            handle,
            "handle must have format `h_<cmd3>_<hex>`",
        ));
    };
    if handle.len() > 64
        || cmd.len() < 2
        || suffix.is_empty()
        || !cmd
            .bytes()
            .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit())
        || !suffix
            .bytes()
            .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit())
    {
        return Err(IrError::invalid_handle_ref(
            handle,
            "handle must follow `h_<cmd>_<hex>` with lowercase ASCII alphanumerics",
        ));
    }
    Ok(())
}

/// 決定論的ハンドル ID（`h_<cmd3>_<12hex>`）を算出する（`results.md §2.2`）。
pub fn compute_handle_id(
    command: &str,
    ir_digest: &str,
    canonical_args: &str,
    limits_digest: &str,
) -> String {
    let prefix = cmd_prefix(command);
    let payload = WireJson::obj([
        ("command", WireJson::Str(command.to_owned())),
        ("ir_digest", WireJson::Str(ir_digest.to_owned())),
        ("args", WireJson::Str(canonical_args.to_owned())),
        ("limits_digest", WireJson::Str(limits_digest.to_owned())),
    ]);
    let digest = sha256_digest(payload.to_canonical_json_line().as_bytes());
    let hex = digest
        .strip_prefix("sha256:")
        .unwrap_or(&digest)
        .get(..12)
        .unwrap_or("000000000000");
    format!("h_{prefix}_{hex}")
}

fn cmd_prefix(command: &str) -> String {
    match command {
        "verify" => return "ver".to_owned(),
        "solve" => return "sol".to_owned(),
        "compose" => return "cmp".to_owned(),
        "triage" => return "tri".to_owned(),
        "plan-obs" => return "obs".to_owned(),
        "diff" => return "dif".to_owned(),
        "tla" | "tla-export" | "tla-ingest" => return "tla".to_owned(),
        _ => {}
    }
    let mut cleaned: String = command
        .bytes()
        .filter(u8::is_ascii_alphabetic)
        .map(|b| (b as char).to_ascii_lowercase())
        .take(3)
        .collect();
    while cleaned.len() < 3 {
        cleaned.push('x');
    }
    cleaned
}

/// `.archsig/store/<handle>.json` の永続化単位。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StoredHandle {
    pub handle: String,
    pub command: String,
    pub ir_digest: String,
    pub envelope: ResponseEnvelope,
}

impl StoredHandle {
    pub fn to_wire_json(&self) -> WireJson {
        WireJson::obj([
            ("handle", WireJson::Str(self.handle.clone())),
            ("command", WireJson::Str(self.command.clone())),
            ("ir_digest", WireJson::Str(self.ir_digest.clone())),
            ("envelope", self.envelope.to_wire_json()),
        ])
    }

    pub fn from_wire_json(v: &WireJson) -> IrResult<Self> {
        let obj = v.as_obj("StoredHandle")?;
        let handle = req_field(obj, "handle", "StoredHandle")?
            .as_str("StoredHandle.handle")?
            .to_owned();
        validate_handle_id(&handle)?;
        Ok(Self {
            handle,
            command: req_field(obj, "command", "StoredHandle")?
                .as_str("StoredHandle.command")?
                .to_owned(),
            ir_digest: req_field(obj, "ir_digest", "StoredHandle")?
                .as_str("StoredHandle.ir_digest")?
                .to_owned(),
            envelope: ResponseEnvelope::from_wire_json(req_field(
                obj,
                "envelope",
                "StoredHandle",
            )?)?,
        })
    }
}

/// `<handle>#<idx>` 解決結果。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoadedHandle {
    pub stored: StoredHandle,
    pub selected_candidate: Option<CandidateEntry>,
}

fn ensure_dir_no_symlink(dir: &Path) -> IrResult<()> {
    cfs::ensure_dir_no_symlink(dir).map_err(|e| match e.kind {
        FsErrorKind::SymlinkRejected => IrError::symlink_rejected(&e.message),
        _ => IrError::io_error(e.message),
    })
}

fn compute_store_digest_from_fields(
    command: &str,
    envelope_wire: &WireJson,
    evidence_digest: Option<&str>,
    handle: &str,
    ir_digest: &str,
) -> IrResult<String> {
    let mut h = CanonicalJsonHasher::new();
    h.write_raw(b"{");
    let mut first = true;
    h.write_field_key(&mut first, "command");
    h.write_json_str(command);
    h.write_field_key(&mut first, "envelope");
    h.try_write_json_value_at_depth(envelope_wire, 1)
        .map_err(|iss| IrError::invalid("json_depth_exceeded", iss.message))?;
    if let Some(ed) = evidence_digest {
        h.write_field_key(&mut first, "evidence_digest");
        h.write_json_str(ed);
    }
    h.write_field_key(&mut first, "handle");
    h.write_json_str(handle);
    h.write_field_key(&mut first, "ir_digest");
    h.write_json_str(ir_digest);
    h.write_raw(b"}");
    Ok(h.finish())
}

pub fn compute_evidence_digest(doc: &EvidenceDoc) -> IrResult<String> {
    let mut h = CanonicalJsonHasher::new();
    h.write_raw(b"{");
    let mut first = true;
    h.write_field_key(&mut first, "applicability_checks");
    h.write_raw(b"[");
    let mut first_chk = true;
    for chk in &doc.applicability_checks {
        h.write_elem_sep(&mut first_chk);
        h.write_raw(b"{");
        let mut fc = true;
        h.write_field_key(&mut fc, "detail");
        h.write_json_str(&chk.detail);
        h.write_field_key(&mut fc, "name");
        h.write_json_str(&chk.name);
        h.write_field_key(&mut fc, "passed");
        h.write_bool(chk.passed);
        h.write_raw(b"}");
    }
    h.write_raw(b"]");
    h.write_field_key(&mut first, "certificates");
    h.write_raw(b"{");
    let mut first_cert = true;
    for (k, v) in &doc.certificates {
        h.write_field_key(&mut first_cert, k);
        h.try_write_json_value_at_depth(v, 2)
            .map_err(|iss| IrError::invalid("json_depth_exceeded", iss.message))?;
    }
    h.write_raw(b"}");
    h.write_field_key(&mut first, "inputs");
    h.try_write_json_value_at_depth(&doc.inputs, 1)
        .map_err(|iss| IrError::invalid("json_depth_exceeded", iss.message))?;
    h.write_field_key(&mut first, "ir_digest");
    h.write_json_str(&doc.ir_digest);
    h.write_field_key(&mut first, "reevaluation");
    h.try_write_json_value_at_depth(&doc.reevaluation, 1)
        .map_err(|iss| IrError::invalid("json_depth_exceeded", iss.message))?;
    h.write_raw(b"}");
    Ok(h.finish())
}

pub fn save_handle(state_dir: &Path, stored: &StoredHandle) -> IrResult<PathBuf> {
    save_handle_opts(state_dir, stored, false)
}

pub fn save_handle_opts(
    state_dir: &Path,
    stored: &StoredHandle,
    no_fsync: bool,
) -> IrResult<PathBuf> {
    save_handle_with_evidence_digest_opts(state_dir, stored, None, no_fsync)
}

pub fn save_handle_with_evidence_digest_opts(
    state_dir: &Path,
    stored: &StoredHandle,
    evidence_digest: Option<&str>,
    no_fsync: bool,
) -> IrResult<PathBuf> {
    validate_handle_id(&stored.handle)?;
    ensure_dir_no_symlink(state_dir)?;
    let store_dir = state_dir.join("store");
    ensure_dir_no_symlink(&store_dir)?;
    let path = store_dir.join(format!("{}.json", stored.handle));
    let env_wire = stored.envelope.to_wire_json();
    let store_digest = compute_store_digest_from_fields(
        &stored.command,
        &env_wire,
        evidence_digest,
        &stored.handle,
        &stored.ir_digest,
    )?;
    let mut pairs = vec![
        ("handle", WireJson::Str(stored.handle.clone())),
        ("command", WireJson::Str(stored.command.clone())),
        ("ir_digest", WireJson::Str(stored.ir_digest.clone())),
        ("envelope", env_wire),
        ("store_digest", WireJson::Str(store_digest)),
    ];
    if let Some(ed) = evidence_digest {
        pairs.push(("evidence_digest", WireJson::Str(ed.to_owned())));
    }
    let content = WireJson::obj(pairs).try_to_pretty_json()?;
    write_atomic_no_symlink_opts(&path, content.as_bytes(), no_fsync)?;
    Ok(path)
}

fn load_handle_raw_verified(
    state_dir: &Path,
    handle: &str,
) -> IrResult<(StoredHandle, Option<String>)> {
    validate_handle_id(handle)?;
    reject_symlink_if_exists(state_dir)?;
    let store_dir = state_dir.join("store");
    reject_symlink_if_exists(&store_dir)?;
    let path = store_dir.join(format!("{handle}.json"));
    reject_symlink_if_exists(&path)?;
    if !path.exists() {
        return Err(IrError::unknown_handle(handle));
    }
    let text = read_no_symlink(&path)?;
    let wire = parse_wire_json(text.as_bytes())?;
    let obj = wire.as_obj("StoredHandle")?;
    let stored = StoredHandle::from_wire_json(&wire)?;
    if stored.handle != handle {
        return Err(IrError::invalid(
            "corrupted_store",
            format!(
                "handle store `{handle}` contains mismatched handle `{}`",
                stored.handle
            ),
        ));
    }
    let evidence_digest = match obj.get("evidence_digest") {
        Some(v) => Some(v.as_str("StoredHandle.evidence_digest")?.to_owned()),
        None => None,
    };
    let recorded_store_digest_v = obj.get("store_digest").ok_or_else(|| {
        IrError::invalid(
            "corrupted_store",
            format!("handle store `{handle}` is missing required `store_digest`"),
        )
    })?;
    let recorded = recorded_store_digest_v.as_str("StoredHandle.store_digest")?;
    let env_wire = req_field(obj, "envelope", "StoredHandle")?;
    let actual = compute_store_digest_from_fields(
        &stored.command,
        env_wire,
        evidence_digest.as_deref(),
        &stored.handle,
        &stored.ir_digest,
    )?;
    if actual != recorded {
        return Err(IrError::invalid(
            "corrupted_store",
            format!(
                "handle store `{handle}` integrity check failed (expected {recorded}, got {actual})"
            ),
        ));
    }
    stored.envelope.validate(true)?;
    Ok((stored, evidence_digest))
}

fn validate_evidence_jnode_structure(node: &JNode) -> IrResult<(&str, usize)> {
    let JValue::Obj(entries) = &node.value else {
        return Err(IrError::invalid(
            "invalid_json",
            "expected JSON object at EvidenceDoc",
        ));
    };
    let mut ir_digest: Option<&str> = None;
    let mut cert_idx: Option<usize> = None;
    let mut has_inputs = false;
    let mut has_checks = false;
    let mut has_reeval = false;
    for (idx, (k, v)) in entries.iter().enumerate() {
        match k.as_str() {
            "inputs" => has_inputs = true,
            "reevaluation" => has_reeval = true,
            "ir_digest" => match &v.value {
                JValue::Str(s) => ir_digest = Some(s.as_str()),
                _ => {
                    return Err(IrError::invalid(
                        "invalid_json",
                        "expected JSON string at EvidenceDoc.ir_digest",
                    ));
                }
            },
            "certificates" => {
                if !matches!(v.value, JValue::Obj(_)) {
                    return Err(IrError::invalid(
                        "invalid_json",
                        "expected JSON object at EvidenceDoc.certificates",
                    ));
                }
                cert_idx = Some(idx);
            }
            "applicability_checks" => {
                let JValue::Arr(items) = &v.value else {
                    return Err(IrError::invalid(
                        "invalid_json",
                        "expected JSON array at EvidenceDoc.applicability_checks",
                    ));
                };
                for item in items {
                    let JValue::Obj(chk_fields) = &item.value else {
                        return Err(IrError::invalid(
                            "invalid_json",
                            "expected JSON object at ApplicabilityCheck",
                        ));
                    };
                    let mut has_name = false;
                    let mut has_passed = false;
                    let mut has_detail = false;
                    for (ck, cv) in chk_fields {
                        match ck.as_str() {
                            "name" if matches!(cv.value, JValue::Str(_)) => has_name = true,
                            "passed" if matches!(cv.value, JValue::Bool(_)) => has_passed = true,
                            "detail" if matches!(cv.value, JValue::Str(_)) => has_detail = true,
                            _ => {
                                return Err(IrError::invalid(
                                    "invalid_json",
                                    format!("invalid field `{ck}` at ApplicabilityCheck"),
                                ));
                            }
                        }
                    }
                    if !(has_name && has_passed && has_detail) {
                        return Err(IrError::invalid(
                            "invalid_json",
                            "missing required field in ApplicabilityCheck",
                        ));
                    }
                }
                has_checks = true;
            }
            other => {
                return Err(IrError::invalid(
                    "invalid_json",
                    format!("unexpected field `{other}` at EvidenceDoc"),
                ));
            }
        }
    }
    let Some(ir_d) = ir_digest else {
        return Err(IrError::invalid(
            "invalid_json",
            "missing required JSON field `ir_digest` at EvidenceDoc",
        ));
    };
    let Some(c_idx) = cert_idx else {
        return Err(IrError::invalid(
            "invalid_json",
            "missing required JSON field `certificates` at EvidenceDoc",
        ));
    };
    if !has_inputs {
        return Err(IrError::invalid(
            "invalid_json",
            "missing required JSON field `inputs` at EvidenceDoc",
        ));
    }
    if !has_checks {
        return Err(IrError::invalid(
            "invalid_json",
            "missing required JSON field `applicability_checks` at EvidenceDoc",
        ));
    }
    if !has_reeval {
        return Err(IrError::invalid(
            "invalid_json",
            "missing required JSON field `reevaluation` at EvidenceDoc",
        ));
    }
    Ok((ir_d, c_idx))
}

fn read_evidence_text_checked(state_dir: &Path, handle: &str) -> IrResult<String> {
    let ev_dir = state_dir.join("evidence");
    reject_symlink_if_exists(&ev_dir)?;
    let ev_path = ev_dir.join(format!("{handle}.json"));
    reject_symlink_if_exists(&ev_path)?;
    if !ev_path.exists() {
        return Err(IrError::invalid(
            "corrupted_evidence",
            format!("evidence file for handle `{handle}` is missing"),
        ));
    }
    read_no_symlink(&ev_path)
}

fn verify_evidence_jnode_from_text(
    text: &str,
    handle: &str,
    expected_evidence_digest: Option<&str>,
    expected_ir_digest: &str,
) -> IrResult<(JNode, usize)> {
    let node = parse_strict_json(text.as_bytes())
        .map_err(|issue| IrError::invalid("invalid_json", issue.message.clone()))?;
    let (ev_ir_digest, cert_idx) = validate_evidence_jnode_structure(&node)?;
    if let Some(ed) = expected_evidence_digest {
        let mut h = CanonicalJsonHasher::new();
        hash_jnode_canonical(&node, &mut h)?;
        let actual = h.finish();
        if actual != ed {
            return Err(IrError::invalid(
                "corrupted_evidence",
                format!("evidence `{handle}` integrity check failed (expected {ed}, got {actual})"),
            ));
        }
    }
    if ev_ir_digest != expected_ir_digest {
        return Err(IrError::invalid(
            "corrupted_evidence",
            format!(
                "evidence `{handle}` ir_digest mismatch (store `{expected_ir_digest}`, evidence `{ev_ir_digest}`)"
            ),
        ));
    }
    Ok((node, cert_idx))
}

fn load_verified_evidence_jnode(
    state_dir: &Path,
    handle: &str,
    expected_evidence_digest: Option<&str>,
    expected_ir_digest: &str,
) -> IrResult<(JNode, usize)> {
    let text = read_evidence_text_checked(state_dir, handle)?;
    verify_evidence_jnode_from_text(&text, handle, expected_evidence_digest, expected_ir_digest)
}

fn verify_evidence_against_store(
    state_dir: &Path,
    handle: &str,
    expected_evidence_digest: &str,
    expected_ir_digest: &str,
) -> IrResult<()> {
    let text = read_evidence_text_checked(state_dir, handle)?;
    if let Some((actual, ev_ir_digest, _, _)) =
        try_stream_verify_evidence_json(text.as_bytes(), None, None)
    {
        if actual != expected_evidence_digest {
            return Err(IrError::invalid(
                "corrupted_evidence",
                format!(
                    "evidence `{handle}` integrity check failed (expected {expected_evidence_digest}, got {actual})"
                ),
            ));
        }
        if ev_ir_digest != expected_ir_digest {
            return Err(IrError::invalid(
                "corrupted_evidence",
                format!(
                    "evidence `{handle}` ir_digest mismatch (store `{expected_ir_digest}`, evidence `{ev_ir_digest}`)"
                ),
            ));
        }
        return Ok(());
    }
    let _ = verify_evidence_jnode_from_text(
        &text,
        handle,
        Some(expected_evidence_digest),
        expected_ir_digest,
    )?;
    Ok(())
}

pub fn load_handle(state_dir: &Path, handle: &str) -> IrResult<StoredHandle> {
    let (stored, evidence_digest) = load_handle_raw_verified(state_dir, handle)?;
    if let Some(ed) = evidence_digest.as_deref() {
        verify_evidence_against_store(state_dir, handle, ed, &stored.ir_digest)?;
    }
    Ok(stored)
}

/// ハンドル本体と監査証跡の完全性（`store_digest`・`evidence_digest`・`ir_digest`）を全量検証したうえで、
/// 要求された単一証明書 `cert_key` の全内容を `WireJson` へ実体化し、全証明書キー一覧とともに返す
/// （60KB 超の `inputs` や未使用証明書の不要なデシリアライズを回避）。
pub fn load_handle_certificate_verified(
    state_dir: &Path,
    handle: &str,
    cert_key: &str,
) -> IrResult<(StoredHandle, Option<WireJson>, Vec<String>)> {
    load_handle_certificate_verified_inner(state_dir, handle, cert_key, None)
}

/// ハンドル本体と監査証跡の完全性を全量検証したうえで、要求された単一証明書 `cert_key` が
/// JSON オブジェクトである場合に指定トップレベルキー `project_fields` のみを `WireJson` へ投影して返す。
/// 高速ストリーミング経路・`JNode` フォールバック経路の双方で同一の投影結果を返す。
pub fn load_handle_certificate_fields_verified(
    state_dir: &Path,
    handle: &str,
    cert_key: &str,
    project_fields: &[&str],
) -> IrResult<(StoredHandle, Option<WireJson>, Vec<String>)> {
    load_handle_certificate_verified_inner(state_dir, handle, cert_key, Some(project_fields))
}

fn load_handle_certificate_verified_inner(
    state_dir: &Path,
    handle: &str,
    cert_key: &str,
    project_fields: Option<&[&str]>,
) -> IrResult<(StoredHandle, Option<WireJson>, Vec<String>)> {
    let (stored, evidence_digest) = load_handle_raw_verified(state_dir, handle)?;
    let text = read_evidence_text_checked(state_dir, handle)?;
    if let Some((actual, ev_ir_digest, selected, cert_keys)) =
        try_stream_verify_evidence_json(text.as_bytes(), Some(cert_key), project_fields)
    {
        if let Some(ed) = evidence_digest.as_deref()
            && actual != ed
        {
            return Err(IrError::invalid(
                "corrupted_evidence",
                format!("evidence `{handle}` integrity check failed (expected {ed}, got {actual})"),
            ));
        }
        if ev_ir_digest != stored.ir_digest {
            return Err(IrError::invalid(
                "corrupted_evidence",
                format!(
                    "evidence `{handle}` ir_digest mismatch (store `{}`, evidence `{ev_ir_digest}`)",
                    stored.ir_digest
                ),
            ));
        }
        return Ok((stored, selected, cert_keys));
    }
    let (mut node, cert_idx) = verify_evidence_jnode_from_text(
        &text,
        handle,
        evidence_digest.as_deref(),
        &stored.ir_digest,
    )?;
    let mut cert_node = match &mut node.value {
        JValue::Obj(entries) => std::mem::replace(
            &mut entries[cert_idx].1,
            JNode {
                value: JValue::Null,
            },
        ),
        _ => unreachable!("validated as JSON object"),
    };
    let cert_entries = match std::mem::replace(&mut cert_node.value, JValue::Null) {
        JValue::Obj(entries) => entries,
        _ => unreachable!("validated as JSON object"),
    };
    let mut cert_keys = Vec::with_capacity(cert_entries.len());
    let mut selected = None;
    for (k, mut v) in cert_entries {
        if k == cert_key {
            selected = Some(
                match (
                    project_fields,
                    std::mem::replace(&mut v.value, JValue::Null),
                ) {
                    (Some(fields), JValue::Obj(obj_entries)) => {
                        let mut map = crate::json_wire::WireJsonObject::new();
                        for (fk, fv) in obj_entries {
                            if fields.contains(&fk.as_str()) {
                                map.insert(fk, jnode_to_wire_owned(fv)?);
                            }
                        }
                        WireJson::Obj(map)
                    }
                    (_, other) => jnode_to_wire_owned(JNode { value: other })?,
                },
            );
        }
        cert_keys.push(k);
    }
    Ok((stored, selected, cert_keys))
}

/// ハンドル本体と監査証跡を 1 パスで読み込み、双方のダイジェスト整合を 1 回ずつ検証して返す。
pub fn load_handle_with_evidence(
    state_dir: &Path,
    handle: &str,
) -> IrResult<(StoredHandle, EvidenceDoc)> {
    let (stored, evidence_digest) = load_handle_raw_verified(state_dir, handle)?;
    let (node, _) = load_verified_evidence_jnode(
        state_dir,
        handle,
        evidence_digest.as_deref(),
        &stored.ir_digest,
    )?;
    let wire = jnode_to_wire_owned(node)?;
    let doc = EvidenceDoc::from_wire_json(&wire)?;
    Ok((stored, doc))
}

/// 現在の `ir_digest` と照合しつつ `<handle>` または `<handle>#<idx>` を読み込む（不一致時は `stale_handle`）。
pub fn load_handle_checked(
    state_dir: &Path,
    href: &HandleRef,
    current_ir_digest: &str,
) -> IrResult<LoadedHandle> {
    let stored = load_handle(state_dir, &href.handle)?;
    if stored.ir_digest != current_ir_digest {
        return Err(IrError::stale_handle(
            &href.handle,
            current_ir_digest,
            &stored.ir_digest,
        ));
    }
    let selected_candidate = if let Some(idx) = href.candidate_index {
        let entry = stored
            .envelope
            .candidates
            .iter()
            .find(|c| c.index == idx)
            .cloned()
            .ok_or_else(|| {
                IrError::invalid(
                    "out_of_range_candidate",
                    format!(
                        "candidate index #{idx} not present in handle `{}` ({} candidates)",
                        href.handle,
                        stored.envelope.candidates.len()
                    ),
                )
            })?;
        Some(entry)
    } else {
        None
    };
    Ok(LoadedHandle {
        stored,
        selected_candidate,
    })
}

pub fn save_evidence(state_dir: &Path, handle: &str, doc: &EvidenceDoc) -> IrResult<PathBuf> {
    save_evidence_opts(state_dir, handle, doc, false)
}

pub fn save_evidence_opts(
    state_dir: &Path,
    handle: &str,
    doc: &EvidenceDoc,
    no_fsync: bool,
) -> IrResult<PathBuf> {
    validate_handle_id(handle)?;
    ensure_dir_no_symlink(state_dir)?;
    let ev_dir = state_dir.join("evidence");
    ensure_dir_no_symlink(&ev_dir)?;
    let path = ev_dir.join(format!("{handle}.json"));
    let content = doc.try_to_pretty_json()?;
    write_atomic_no_symlink_opts(&path, content.as_bytes(), no_fsync)?;
    Ok(path)
}

pub fn load_evidence(state_dir: &Path, handle: &str) -> IrResult<EvidenceDoc> {
    validate_handle_id(handle)?;
    reject_symlink_if_exists(state_dir)?;
    let ev_dir = state_dir.join("evidence");
    reject_symlink_if_exists(&ev_dir)?;
    let path = ev_dir.join(format!("{handle}.json"));
    reject_symlink_if_exists(&path)?;
    if !path.exists() {
        return Err(IrError::unknown_handle(handle));
    }
    let text = read_no_symlink(&path)?;
    let doc = EvidenceDoc::from_json_bytes(text.as_bytes())?;
    let store_path = state_dir.join("store").join(format!("{handle}.json"));
    if !store_path.exists() {
        return Err(IrError::invalid(
            "corrupted_evidence",
            format!("handle store for evidence `{handle}` is missing"),
        ));
    }
    let (stored, evidence_digest) = load_handle_raw_verified(state_dir, handle)?;
    if let Some(ed) = evidence_digest.as_deref() {
        let actual = compute_evidence_digest(&doc)?;
        if actual != ed {
            return Err(IrError::invalid(
                "corrupted_evidence",
                format!("evidence `{handle}` integrity check failed (expected {ed}, got {actual})"),
            ));
        }
    }
    if doc.ir_digest != stored.ir_digest {
        return Err(IrError::invalid(
            "corrupted_evidence",
            format!(
                "evidence `{handle}` ir_digest mismatch (store `{}`, evidence `{}`)",
                stored.ir_digest, doc.ir_digest
            ),
        ));
    }
    Ok(doc)
}

/// 第 1 段コマンド単位決定論キャッシュのキー（`computations.md §4.3`）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CommandCacheKey {
    pub ir_digest: String,
    pub command: String,
    pub canonical_args: String,
    pub limits_digest: String,
    pub backend_version: String,
}

impl CommandCacheKey {
    pub fn cache_digest_hex(&self) -> String {
        let wire = WireJson::obj([
            ("ir_digest", WireJson::Str(self.ir_digest.clone())),
            ("command", WireJson::Str(self.command.clone())),
            ("args", WireJson::Str(self.canonical_args.clone())),
            ("limits_digest", WireJson::Str(self.limits_digest.clone())),
            (
                "backend_version",
                WireJson::Str(self.backend_version.clone()),
            ),
        ]);
        let full = sha256_digest(wire.to_canonical_json_line().as_bytes());
        full.strip_prefix("sha256:").unwrap_or(&full).to_owned()
    }
}

pub fn save_cached_response(
    state_dir: &Path,
    key: &CommandCacheKey,
    envelope: &ResponseEnvelope,
) -> IrResult<PathBuf> {
    envelope.validate(true)?;
    ensure_dir_no_symlink(state_dir)?;
    let cache_dir = state_dir.join("cache");
    ensure_dir_no_symlink(&cache_dir)?;
    let hex = key.cache_digest_hex();
    let path = cache_dir.join(format!("{hex}.json"));
    let doc = WireJson::obj([
        ("key_digest", WireJson::Str(format!("sha256:{hex}"))),
        ("ir_digest", WireJson::Str(key.ir_digest.clone())),
        ("envelope", envelope.to_wire_json()),
    ]);
    let line = doc.try_to_canonical_json_line()?;
    write_atomic_no_symlink_opts(&path, line.as_bytes(), true)?;
    Ok(path)
}

pub fn load_cached_response(
    state_dir: &Path,
    key: &CommandCacheKey,
) -> IrResult<Option<ResponseEnvelope>> {
    reject_symlink_if_exists(state_dir)?;
    let cache_dir = state_dir.join("cache");
    reject_symlink_if_exists(&cache_dir)?;
    let hex = key.cache_digest_hex();
    let path = cache_dir.join(format!("{hex}.json"));
    reject_symlink_if_exists(&path)?;
    if !path.exists() {
        return Ok(None);
    }
    let text = read_no_symlink(&path)?;
    let wire = parse_wire_json(text.as_bytes())?;
    let obj = wire.as_obj("CommandCacheEntry")?;
    let recorded_ir = req_field(obj, "ir_digest", "CommandCacheEntry")?.as_str("ir_digest")?;
    if recorded_ir != key.ir_digest {
        return Ok(None);
    }
    let env = ResponseEnvelope::from_wire_json(req_field(obj, "envelope", "CommandCacheEntry")?)?;
    if env.verdict == Verdict::Interrupted {
        return Ok(None);
    }
    env.validate(true)?;
    Ok(Some(env))
}

#[cfg(test)]
mod store_cert_projection_tests {
    use super::*;
    use crate::codes::{ProofScopeKind, SourceFreshness};
    use crate::envelope::{ApplicabilityCheck, ProofScope};
    use std::collections::BTreeMap;

    fn make_temp_state_dir(tag: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!(
            "archsig_store_cert_proj_{tag}_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("create temp state dir");
        dir
    }

    fn make_sample_handle_and_doc() -> (StoredHandle, EvidenceDoc) {
        let handle = "h_dif_0123456789ab".to_owned();
        let ir_digest = "sha256:abcdef0123456789".to_owned();
        let mut env = ResponseEnvelope::noncompute(
            "diff",
            Verdict::Established,
            "diff ok",
            Vec::new(),
            Vec::new(),
            Vec::new(),
        );
        env.handle = Some(handle.clone());
        env.proof_scope = Some(ProofScope {
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used: vec![crate::codes::BackendKind::BasicEval],
            source_freshness: SourceFreshness::Fresh,
            applicability_satisfied: true,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: true,
            caveat: String::new(),
        });
        env.evidence_ref = Some(format!(".archsig/evidence/{handle}.json"));
        let stored = StoredHandle {
            handle,
            command: "diff".to_owned(),
            ir_digest: ir_digest.clone(),
            envelope: env,
        };
        let mut certs = BTreeMap::new();
        certs.insert(
            "invalidation_cone".to_owned(),
            WireJson::obj([
                (
                    "affected_law_decls",
                    WireJson::Arr(vec![WireJson::Str("L.ok".to_owned())]),
                ),
                (
                    "affected_subjects",
                    WireJson::Arr(vec![WireJson::Str("s0".to_owned())]),
                ),
                (
                    "unmodeled_paths",
                    WireJson::Arr(vec![WireJson::Str("src/unmodeled.py".to_owned())]),
                ),
            ]),
        );
        let doc = EvidenceDoc {
            ir_digest,
            inputs: WireJson::obj([("snapshot", WireJson::Str("v0".to_owned()))]),
            applicability_checks: vec![ApplicabilityCheck {
                name: "domain_closed".to_owned(),
                passed: true,
                detail: "ok".to_owned(),
            }],
            certificates: certs,
            reevaluation: WireJson::obj([("checked", WireJson::Bool(true))]),
        };
        (stored, doc)
    }

    #[test]
    fn fast_path_and_fallback_return_identical_full_and_projected_certificates() {
        let state_dir = make_temp_state_dir("parity");
        let (stored, doc) = make_sample_handle_and_doc();
        let ev_digest = compute_evidence_digest(&doc).expect("ev digest");
        save_handle_with_evidence_digest_opts(&state_dir, &stored, Some(&ev_digest), true)
            .expect("save handle");
        save_evidence_opts(&state_dir, &stored.handle, &doc, true).expect("save evidence");

        // Fast path (sorted keys written by save_evidence_opts)
        let (_, fast_full, fast_keys) =
            load_handle_certificate_verified(&state_dir, &stored.handle, "invalidation_cone")
                .expect("fast full");
        let (_, fast_proj, fast_proj_keys) = load_handle_certificate_fields_verified(
            &state_dir,
            &stored.handle,
            "invalidation_cone",
            &["affected_law_decls", "unmodeled_paths"],
        )
        .expect("fast proj");
        assert_eq!(
            fast_full.as_ref(),
            doc.certificates.get("invalidation_cone")
        );
        assert_eq!(
            fast_proj,
            Some(WireJson::obj([
                (
                    "affected_law_decls",
                    WireJson::Arr(vec![WireJson::Str("L.ok".to_owned())]),
                ),
                (
                    "unmodeled_paths",
                    WireJson::Arr(vec![WireJson::Str("src/unmodeled.py".to_owned())]),
                ),
            ]))
        );
        assert_eq!(fast_keys, vec!["invalidation_cone".to_owned()]);
        assert_eq!(fast_proj_keys, fast_keys);

        // Reorder top-level keys to force JNode fallback path while keeping canonical digest identical.
        let ev_path = state_dir
            .join("evidence")
            .join(format!("{}.json", stored.handle));
        let reordered = format!(
            r#"{{"reevaluation":{{"checked":true}},"ir_digest":"{}","inputs":{{"snapshot":"v0"}},"certificates":{{"invalidation_cone":{{"unmodeled_paths":["src/unmodeled.py"],"affected_subjects":["s0"],"affected_law_decls":["L.ok"]}}}},"applicability_checks":[{{"passed":true,"name":"domain_closed","detail":"ok"}}]}}"#,
            doc.ir_digest
        );
        assert!(
            try_stream_verify_evidence_json(
                reordered.as_bytes(),
                Some("invalidation_cone"),
                Some(&["affected_law_decls", "unmodeled_paths"])
            )
            .is_none(),
            "reordered keys must exercise JNode fallback"
        );
        std::fs::write(&ev_path, &reordered).expect("write reordered");

        let (_, fb_full, fb_keys) =
            load_handle_certificate_verified(&state_dir, &stored.handle, "invalidation_cone")
                .expect("fallback full");
        let (_, fb_proj, fb_proj_keys) = load_handle_certificate_fields_verified(
            &state_dir,
            &stored.handle,
            "invalidation_cone",
            &["affected_law_decls", "unmodeled_paths"],
        )
        .expect("fallback proj");
        assert_eq!(fb_full, fast_full);
        assert_eq!(fb_proj, fast_proj);
        assert_eq!(fb_keys, fast_keys);
        assert_eq!(fb_proj_keys, fast_proj_keys);

        // 1-byte tamper in an unprojected field (`affected_subjects`: s0 -> s1) must still fail!
        let tampered = reordered.replacen("\"s0\"", "\"s1\"", 1);
        std::fs::write(&ev_path, &tampered).expect("write tampered");
        let err = load_handle_certificate_fields_verified(
            &state_dir,
            &stored.handle,
            "invalidation_cone",
            &["affected_law_decls", "unmodeled_paths"],
        )
        .expect_err("tampered unprojected field must fail");
        assert_eq!(err.code, "corrupted_evidence");

        let _ = std::fs::remove_dir_all(&state_dir);
    }

    #[test]
    fn compute_evidence_digest_enforces_same_nesting_depth_as_canonical_wire() {
        let max_d = archsig_common::limits::DEFAULT_MAX_JSON_DEPTH;
        // Root EvidenceDoc `{}` is depth 0; `inputs` starts at depth 1.
        // Nesting `max_d - 1` arrays inside `inputs` reaches depth `max_d - 1` (allowed),
        // while `max_d` nested arrays reaches depth `max_d` (exceeds limit).
        let mut at_limit = WireJson::Nat(1);
        for _ in 0..(max_d - 1) {
            at_limit = WireJson::Arr(vec![at_limit]);
        }
        let doc_ok = EvidenceDoc {
            ir_digest: "sha256:00".to_owned(),
            inputs: at_limit.clone(),
            applicability_checks: Vec::new(),
            certificates: BTreeMap::new(),
            reevaluation: WireJson::Obj(Default::default()),
        };
        let d_stream = compute_evidence_digest(&doc_ok).expect("at limit should succeed");
        let d_wire = sha256_digest(
            doc_ok
                .to_wire_json()
                .try_to_canonical_json_line()
                .expect("wire at limit")
                .as_bytes(),
        );
        assert_eq!(d_stream, d_wire);

        let doc_over = EvidenceDoc {
            ir_digest: "sha256:00".to_owned(),
            inputs: WireJson::Arr(vec![at_limit]),
            applicability_checks: Vec::new(),
            certificates: BTreeMap::new(),
            reevaluation: WireJson::Obj(Default::default()),
        };
        let err = compute_evidence_digest(&doc_over).expect_err("exceeding depth must fail");
        assert_eq!(err.code, "json_depth_exceeded");
        assert!(
            doc_over
                .to_wire_json()
                .try_to_canonical_json_line()
                .is_err()
        );
    }
}
