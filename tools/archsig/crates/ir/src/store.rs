//! 型付きハンドルストア（`.archsig/store/`）・監査証跡保存・第 1 段コマンドキャッシュ（`results.md §2.2, §3` / `computations.md §4.3`）。

use crate::codes::Verdict;
use crate::envelope::{CandidateEntry, EvidenceDoc, ResponseEnvelope};
use crate::error::{IrError, IrResult, fs_err_to_ir};
use crate::json_wire::{WireJson, WireJsonExt, parse_wire_json, req_field};
use archsig_common::canonical::sha256_digest;
use archsig_common::fs::{self as cfs, FsErrorKind};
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

fn compute_store_digest(stored: &StoredHandle, evidence_digest: Option<&str>) -> IrResult<String> {
    let mut pairs = vec![
        ("handle", WireJson::Str(stored.handle.clone())),
        ("command", WireJson::Str(stored.command.clone())),
        ("ir_digest", WireJson::Str(stored.ir_digest.clone())),
        ("envelope", stored.envelope.to_wire_json()),
    ];
    if let Some(ed) = evidence_digest {
        pairs.push(("evidence_digest", WireJson::Str(ed.to_owned())));
    }
    let line = WireJson::obj(pairs).try_to_canonical_json_line()?;
    Ok(sha256_digest(line.as_bytes()))
}

pub fn compute_evidence_digest(doc: &EvidenceDoc) -> IrResult<String> {
    let line = doc.to_wire_json().try_to_canonical_json_line()?;
    Ok(sha256_digest(line.as_bytes()))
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
    let store_digest = compute_store_digest(stored, evidence_digest)?;
    let mut pairs = vec![
        ("handle", WireJson::Str(stored.handle.clone())),
        ("command", WireJson::Str(stored.command.clone())),
        ("ir_digest", WireJson::Str(stored.ir_digest.clone())),
        ("envelope", stored.envelope.to_wire_json()),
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
    let actual = compute_store_digest(&stored, evidence_digest.as_deref())?;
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

fn verify_evidence_against_store(
    state_dir: &Path,
    handle: &str,
    expected_evidence_digest: &str,
    expected_ir_digest: &str,
) -> IrResult<()> {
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
    let text = read_no_symlink(&ev_path)?;
    let doc = EvidenceDoc::from_json_bytes(text.as_bytes())?;
    let actual = compute_evidence_digest(&doc)?;
    if actual != expected_evidence_digest {
        return Err(IrError::invalid(
            "corrupted_evidence",
            format!(
                "evidence `{handle}` integrity check failed (expected {expected_evidence_digest}, got {actual})"
            ),
        ));
    }
    if doc.ir_digest != expected_ir_digest {
        return Err(IrError::invalid(
            "corrupted_evidence",
            format!(
                "evidence `{handle}` ir_digest mismatch (store `{expected_ir_digest}`, evidence `{}`)",
                doc.ir_digest
            ),
        ));
    }
    Ok(())
}

pub fn load_handle(state_dir: &Path, handle: &str) -> IrResult<StoredHandle> {
    let (stored, evidence_digest) = load_handle_raw_verified(state_dir, handle)?;
    if let Some(ed) = evidence_digest.as_deref() {
        verify_evidence_against_store(state_dir, handle, ed, &stored.ir_digest)?;
    }
    Ok(stored)
}

/// ハンドル本体と監査証跡を 1 パスで読み込み、双方のダイジェスト整合を 1 回ずつ検証して返す。
pub fn load_handle_with_evidence(
    state_dir: &Path,
    handle: &str,
) -> IrResult<(StoredHandle, EvidenceDoc)> {
    let (stored, evidence_digest) = load_handle_raw_verified(state_dir, handle)?;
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
    let text = read_no_symlink(&ev_path)?;
    let doc = EvidenceDoc::from_json_bytes(text.as_bytes())?;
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
