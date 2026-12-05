//! リポジトリ一括鮮度検証（`archsig evidence --root REPO_DIR --all`）および行番号変換ユーティリティ（AC4）。

use super::evidence_parse::{
    FreshnessInputs, freshness_inputs_from_checked, invalid, parse_freshness_inputs,
};
use crate::cli::EvidenceArgs;
use crate::observe::Response;
use archsig_common::canonical::{Json, JsonObject, sha256_digest};
use archsig_common::control::{Checkpoint, Control};
use archsig_common::json::JNode;
use archsig_common::limits::read_regular_file_bounded;
use archsig_input::archmap::CheckedArchMap;
use archsig_input::result::ResultIssue;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

/// `text` 内の UTF-8 byte 半開区間 `[start, end)` を 1-based 行範囲 `(line_start, line_end)` へ変換する。
pub fn byte_span_to_lines(text: &str, start: usize, end: usize) -> (u64, u64) {
    let clamped_start = start.min(text.len());
    let line_start = 1 + text.as_bytes()[..clamped_start]
        .iter()
        .filter(|&&b| b == b'\n')
        .count() as u64;
    if end <= start {
        return (line_start, line_start);
    }
    let clamped_end = end.min(text.len());
    let slice_end = &text[..clamped_end];
    let before_trailing = slice_end.strip_suffix('\n').unwrap_or(slice_end);
    let line_end = 1 + before_trailing
        .as_bytes()
        .iter()
        .filter(|&&b| b == b'\n')
        .count() as u64;
    (line_start, line_end.max(line_start))
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SourceFreshness {
    pub id: String,
    pub uri: String,
    pub expected_digest: String,
    pub actual_digest: Option<String>,
    pub checked_paths: Vec<String>,
    pub status: &'static str,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AtomLocationCheck {
    pub source: String,
    pub path: String,
    pub resolved_path: String,
    pub span: Option<(usize, usize)>,
    pub line_start: Option<u64>,
    pub line_end: Option<u64>,
    pub status: &'static str,
    pub actual_digest: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AtomFreshness {
    pub snapshot: String,
    pub atom: String,
    pub subject: String,
    pub field: String,
    pub origin: String,
    pub status: &'static str,
    pub locations: Vec<AtomLocationCheck>,
}

impl AtomFreshness {
    pub fn coord_key(&self) -> String {
        format!("{}:{}:{}", self.snapshot, self.subject, self.field)
    }

    pub fn selector(&self) -> String {
        format!("{}/{}", self.snapshot, self.atom)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FreshnessReport {
    pub root: String,
    pub all_fresh: bool,
    pub sources: Vec<SourceFreshness>,
    pub observed_atoms: Vec<AtomFreshness>,
}

impl FreshnessReport {
    pub fn stale_coord_keys(&self) -> BTreeSet<String> {
        self.observed_atoms
            .iter()
            .filter(|a| a.status != "matched")
            .map(AtomFreshness::coord_key)
            .collect()
    }

    pub fn to_json(&self) -> Json {
        let mut matched_count = 0u64;
        let mut digest_mismatch_count = 0u64;
        let mut missing_file_count = 0u64;
        let mut span_oob_count = 0u64;
        for a in &self.observed_atoms {
            match a.status {
                "matched" => matched_count += 1,
                "digest_mismatch" => digest_mismatch_count += 1,
                "missing_file" => missing_file_count += 1,
                "span_out_of_bounds" => span_oob_count += 1,
                _ => {}
            }
        }
        let sources_json: Vec<Json> = self
            .sources
            .iter()
            .map(|s| {
                let mut obj = JsonObject::from([
                    ("id".into(), Json::str(&s.id)),
                    ("uri".into(), Json::str(&s.uri)),
                    ("expected_digest".into(), Json::str(&s.expected_digest)),
                    (
                        "checked_paths".into(),
                        Json::Arr(s.checked_paths.iter().map(Json::str).collect()),
                    ),
                    ("status".into(), Json::str(s.status)),
                ]);
                if let Some(actual) = &s.actual_digest {
                    obj.insert("actual_digest".into(), Json::str(actual));
                }
                Json::Obj(obj)
            })
            .collect();

        let atom_to_json = |a: &AtomFreshness| -> Json {
            let locs: Vec<Json> = a
                .locations
                .iter()
                .map(|l| {
                    let mut lo = JsonObject::from([
                        ("source".into(), Json::str(&l.source)),
                        ("path".into(), Json::str(&l.path)),
                        ("resolved_path".into(), Json::str(&l.resolved_path)),
                        ("status".into(), Json::str(l.status)),
                    ]);
                    if let Some((s, e)) = l.span {
                        lo.insert(
                            "span".into(),
                            Json::Arr(vec![Json::Nat(s as u64), Json::Nat(e as u64)]),
                        );
                    }
                    if let Some(ls) = l.line_start {
                        lo.insert("line_start".into(), Json::Nat(ls));
                    }
                    if let Some(le) = l.line_end {
                        lo.insert("line_end".into(), Json::Nat(le));
                    }
                    if let Some(actual) = &l.actual_digest {
                        lo.insert("actual_digest".into(), Json::str(actual));
                    }
                    Json::Obj(lo)
                })
                .collect();
            Json::obj([
                ("snapshot", Json::str(&a.snapshot)),
                ("atom", Json::str(&a.atom)),
                ("subject", Json::str(&a.subject)),
                ("field", Json::str(&a.field)),
                ("coord", Json::str(a.coord_key())),
                ("origin", Json::str(&a.origin)),
                ("status", Json::str(a.status)),
                ("locations", Json::Arr(locs)),
            ])
        };

        let atoms_json: Vec<Json> = self.observed_atoms.iter().map(atom_to_json).collect();
        let stale_json: Vec<Json> = self
            .observed_atoms
            .iter()
            .filter(|a| a.status != "matched")
            .map(atom_to_json)
            .collect();

        let counts = Json::obj([
            ("sources", Json::Nat(self.sources.len() as u64)),
            (
                "observed_atoms",
                Json::Nat(self.observed_atoms.len() as u64),
            ),
            ("matched", Json::Nat(matched_count)),
            ("digest_mismatch", Json::Nat(digest_mismatch_count)),
            ("missing_file", Json::Nat(missing_file_count)),
            ("span_out_of_bounds", Json::Nat(span_oob_count)),
            ("stale", Json::Nat(stale_json.len() as u64)),
        ]);

        Json::obj([
            ("format", Json::str("archsig.evidence.report/1")),
            ("root", Json::str(&self.root)),
            ("all_fresh", Json::Bool(self.all_fresh)),
            ("counts", counts),
            ("sources", Json::Arr(sources_json)),
            ("observed_atoms", Json::Arr(atoms_json)),
            ("stale_atoms", Json::Arr(stale_json)),
            (
                "verification",
                Json::str(
                    "Local bytes under --root were checked against declared SHA-256 digests and UTF-8 byte spans. Revision provenance, reading coverage, meaning and Law fidelity remain caller obligations.",
                ),
            ),
        ])
    }
}

pub fn execute(
    args: &EvidenceArgs,
    max_file_bytes: u64,
    control: &Control,
    jobs: usize,
) -> Result<Response, Box<ResultIssue>> {
    let root = args
        .root
        .as_deref()
        .ok_or_else(|| usage("--root", "--all requires --root DIR"))?;
    let bytes = read_regular_file_bounded(&args.archmap, max_file_bytes).map_err(|err| {
        Box::new(ResultIssue::Io {
            operation: "read",
            path: args.archmap.to_string_lossy().into_owned(),
            message: err.to_string(),
        })
    })?;
    let node =
        archsig_common::json::parse(&bytes).map_err(|iss| Box::new(ResultIssue::Input(*iss)))?;
    let report = check_repo_freshness(&node, root, &args.sources, max_file_bytes, control, jobs)?;
    let code = u8::from(!report.all_fresh);
    Ok(Response {
        text: report.to_json().canonical(),
        code,
    })
}

enum CachedFile {
    Missing,
    Unreadable,
    NonUtf8 { digest: String },
    Loaded { digest: String, text: String },
}

fn read_cached_entry(path: &Path, max_file_bytes: u64) -> CachedFile {
    match read_regular_file_bounded(path, max_file_bytes) {
        Ok(bytes) => {
            let digest = sha256_digest(&bytes);
            match String::from_utf8(bytes) {
                Ok(text) => CachedFile::Loaded { digest, text },
                Err(_) => CachedFile::NonUtf8 { digest },
            }
        }
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => CachedFile::Missing,
        Err(_) => CachedFile::Unreadable,
    }
}

fn prepopulate_file_cache(
    paths: &[PathBuf],
    max_file_bytes: u64,
    control: &Control,
    jobs: usize,
) -> Result<BTreeMap<PathBuf, CachedFile>, Box<ResultIssue>> {
    let mut cache = BTreeMap::new();
    if paths.is_empty() {
        return Ok(cache);
    }
    if let Err(sig) = control.checkpoint(Checkpoint::Work) {
        return Err(Box::new(ResultIssue::Cancelled(sig)));
    }
    if jobs <= 1 || paths.len() <= 1 {
        for path in paths {
            if let Err(sig) = control.checkpoint(Checkpoint::Work) {
                return Err(Box::new(ResultIssue::Cancelled(sig)));
            }
            cache.insert(path.clone(), read_cached_entry(path, max_file_bytes));
        }
        return Ok(cache);
    }

    let worker_count = jobs.min(paths.len());
    let shared = control.shared();
    let verbose_backtrace = archsig_common::diagnostic::backtrace_requested();
    let next_idx = AtomicUsize::new(0);
    let slots: Vec<Mutex<Option<CachedFile>>> =
        (0..paths.len()).map(|_| Mutex::new(None)).collect();
    let worker_panic: Mutex<Option<archsig_common::diagnostic::PanicInfo>> = Mutex::new(None);

    std::thread::scope(|scope| {
        for _ in 0..worker_count {
            let worker_shared = shared.clone();
            let next_ref = &next_idx;
            let slot_slice = slots.as_slice();
            let panic_ref = &worker_panic;
            scope.spawn(move || {
                crate::run::shigure::parallel::run_worker_with_panic_capture(
                    verbose_backtrace,
                    panic_ref,
                    || next_ref.store(paths.len(), Ordering::Relaxed),
                    || {
                        let local_control = worker_shared.into_control();
                        loop {
                            if local_control.checkpoint(Checkpoint::Work).is_err() {
                                break;
                            }
                            let idx = next_ref.fetch_add(1, Ordering::Relaxed);
                            if idx >= paths.len() {
                                break;
                            }
                            let entry = read_cached_entry(&paths[idx], max_file_bytes);
                            *slot_slice[idx].lock().expect("cache slot mutex") = Some(entry);
                        }
                    },
                );
            });
        }
    });

    if let Some(info) = worker_panic
        .into_inner()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
    {
        let msg = info.message.clone();
        archsig_common::diagnostic::record_last_panic(info);
        std::panic::resume_unwind(Box::new(msg));
    }

    if let Some(sig) = control.stop_reason() {
        return Err(Box::new(ResultIssue::Cancelled(sig)));
    }
    for (path, slot) in paths.iter().zip(slots) {
        if let Some(entry) = slot.into_inner().expect("cache slot mutex") {
            cache.insert(path.clone(), entry);
        }
    }
    Ok(cache)
}

fn load_cached<'a>(
    path: &Path,
    max_file_bytes: u64,
    cache: &'a mut BTreeMap<PathBuf, CachedFile>,
) -> &'a CachedFile {
    if !cache.contains_key(path) {
        cache.insert(path.to_path_buf(), read_cached_entry(path, max_file_bytes));
    }
    &cache[path]
}

pub fn check_repo_freshness(
    archmap_node: &JNode,
    root: &Path,
    explicit_sources: &BTreeMap<String, PathBuf>,
    max_file_bytes: u64,
    control: &Control,
    jobs: usize,
) -> Result<FreshnessReport, Box<ResultIssue>> {
    let inputs = parse_freshness_inputs(archmap_node)?;
    evaluate_freshness(
        inputs,
        root,
        explicit_sources,
        max_file_bytes,
        control,
        jobs,
        true,
    )
}

/// 既に検査済みの `CheckedArchMap` を再利用し、二重 JSON パースなしでリポジトリ鮮度を検証する。
/// `archsig impact` 専用であり、`span` の境界検査（`span_out_of_bounds`）は維持する一方、
/// 未使用の `line_start` / `line_end` 行番号計算は省略して `None` を返す。
pub(super) fn check_repo_freshness_from_checked_without_lines(
    archmap: &CheckedArchMap,
    root: &Path,
    explicit_sources: &BTreeMap<String, PathBuf>,
    max_file_bytes: u64,
    control: &Control,
    jobs: usize,
) -> Result<FreshnessReport, Box<ResultIssue>> {
    let inputs = freshness_inputs_from_checked(archmap)?;
    evaluate_freshness(
        inputs,
        root,
        explicit_sources,
        max_file_bytes,
        control,
        jobs,
        false,
    )
}

fn evaluate_freshness(
    inputs: FreshnessInputs<'_>,
    root: &Path,
    explicit_sources: &BTreeMap<String, PathBuf>,
    max_file_bytes: u64,
    control: &Control,
    jobs: usize,
    compute_lines: bool,
) -> Result<FreshnessReport, Box<ResultIssue>> {
    let FreshnessInputs {
        source_map,
        origin_map,
        paths_by_source,
        expanded_snapshots,
    } = inputs;

    let referenced_sources: BTreeSet<&str> = paths_by_source
        .keys()
        .copied()
        .chain(explicit_sources.keys().map(String::as_str))
        .collect();
    let mut unique_paths: BTreeSet<PathBuf> = BTreeSet::new();
    for (src_id, src) in &source_map {
        if let Some(p) = explicit_sources.get(*src_id) {
            unique_paths.insert(p.clone());
        } else if let Some(rel_paths) = paths_by_source.get(src_id) {
            for rel in rel_paths {
                unique_paths.insert(root.join(rel));
            }
        } else if let Some(rel) = safe_file_uri_rel(src.uri) {
            unique_paths.insert(root.join(rel));
        }
    }
    for o in origin_map.values() {
        for loc in &o.locations {
            let resolved = explicit_sources
                .get(loc.source)
                .cloned()
                .unwrap_or_else(|| root.join(loc.path));
            unique_paths.insert(resolved);
        }
    }
    let ordered_paths: Vec<PathBuf> = unique_paths.into_iter().collect();
    let mut file_cache = prepopulate_file_cache(&ordered_paths, max_file_bytes, control, jobs)?;
    let mut source_results = Vec::with_capacity(source_map.len());
    let mut all_fresh = true;

    for (src_id, src) in &source_map {
        let candidate_paths: Vec<(String, PathBuf)> = if let Some(p) = explicit_sources.get(*src_id)
        {
            vec![(p.to_string_lossy().into_owned(), p.clone())]
        } else if let Some(rel_paths) = paths_by_source.get(src_id) {
            rel_paths
                .iter()
                .map(|rel| (rel.clone(), root.join(rel)))
                .collect()
        } else if let Some(rel) = safe_file_uri_rel(src.uri) {
            vec![(rel.to_owned(), root.join(rel))]
        } else {
            Vec::new()
        };

        let mut worst_status = "matched";
        let mut actual_digest = None;
        let mut checked_paths = Vec::with_capacity(candidate_paths.len());
        if candidate_paths.is_empty() {
            if !referenced_sources.contains(src_id) && !src.uri.starts_with("file://") {
                worst_status = "unreferenced";
            } else {
                worst_status = "missing_file";
                all_fresh = false;
            }
        }
        for (display, abs_path) in candidate_paths {
            checked_paths.push(display);
            match load_cached(&abs_path, max_file_bytes, &mut file_cache) {
                CachedFile::Missing | CachedFile::Unreadable => {
                    worst_status = worse_status(worst_status, "missing_file");
                }
                CachedFile::NonUtf8 { digest } | CachedFile::Loaded { digest, .. } => {
                    if digest != src.digest {
                        worst_status = worse_status(worst_status, "digest_mismatch");
                        actual_digest.get_or_insert_with(|| digest.clone());
                    }
                }
            }
        }
        if !matches!(worst_status, "matched" | "unreferenced") {
            all_fresh = false;
        }
        source_results.push(SourceFreshness {
            id: src.id.to_owned(),
            uri: src.uri.to_owned(),
            expected_digest: src.digest.to_owned(),
            actual_digest,
            checked_paths,
            status: worst_status,
        });
    }

    let mut observed_atoms = Vec::new();
    for snap in &expanded_snapshots {
        if let Err(sig) = control.checkpoint(Checkpoint::Work) {
            return Err(Box::new(ResultIssue::Cancelled(sig)));
        }
        for atom in &snap.atoms {
            let origin = origin_map
                .get(atom.origin)
                .ok_or_else(|| invalid(format!("missing origin reference: {}", atom.origin)))?;
            if origin.mode != "observed" {
                continue;
            }
            let mut atom_status = if origin.locations.is_empty() {
                "missing_file"
            } else {
                "matched"
            };
            let mut loc_checks = Vec::with_capacity(origin.locations.len());
            for loc in &origin.locations {
                let src = source_map
                    .get(loc.source)
                    .ok_or_else(|| invalid(format!("missing source reference: {}", loc.source)))?;
                let resolved = explicit_sources
                    .get(loc.source)
                    .cloned()
                    .unwrap_or_else(|| root.join(loc.path));
                let resolved_str = resolved.to_string_lossy().into_owned();
                let (loc_status, actual_digest, line_start, line_end) =
                    match load_cached(&resolved, max_file_bytes, &mut file_cache) {
                        CachedFile::Missing | CachedFile::Unreadable => {
                            ("missing_file", None, None, None)
                        }
                        CachedFile::NonUtf8 { digest } => {
                            if digest != src.digest {
                                ("digest_mismatch", Some(digest.clone()), None, None)
                            } else {
                                ("span_out_of_bounds", Some(digest.clone()), None, None)
                            }
                        }
                        CachedFile::Loaded { digest, text } => {
                            if digest != src.digest {
                                ("digest_mismatch", Some(digest.clone()), None, None)
                            } else if let Some((start, end)) = loc.span {
                                if text.get(start..end).is_some() {
                                    let (ls, le) = if compute_lines {
                                        let (s, e) = byte_span_to_lines(text, start, end);
                                        (Some(s), Some(e))
                                    } else {
                                        (None, None)
                                    };
                                    ("matched", Some(digest.clone()), ls, le)
                                } else {
                                    ("span_out_of_bounds", Some(digest.clone()), None, None)
                                }
                            } else {
                                let (ls, le) = if compute_lines {
                                    let (s, e) = byte_span_to_lines(text, 0, text.len());
                                    (Some(s), Some(e))
                                } else {
                                    (None, None)
                                };
                                ("matched", Some(digest.clone()), ls, le)
                            }
                        }
                    };
                atom_status = worse_status(atom_status, loc_status);
                loc_checks.push(AtomLocationCheck {
                    source: loc.source.to_owned(),
                    path: loc.path.to_owned(),
                    resolved_path: resolved_str,
                    span: loc.span,
                    line_start,
                    line_end,
                    status: loc_status,
                    actual_digest,
                });
            }
            if atom_status != "matched" {
                all_fresh = false;
            }
            observed_atoms.push(AtomFreshness {
                snapshot: snap.id.to_owned(),
                atom: atom.id.to_owned(),
                subject: atom.subject.to_owned(),
                field: atom.field.to_owned(),
                origin: atom.origin.to_owned(),
                status: atom_status,
                locations: loc_checks,
            });
        }
    }
    observed_atoms.sort_by(|a, b| (&a.snapshot, &a.atom).cmp(&(&b.snapshot, &b.atom)));

    Ok(FreshnessReport {
        root: root.to_string_lossy().into_owned(),
        all_fresh,
        sources: source_results,
        observed_atoms,
    })
}

fn worse_status(current: &'static str, candidate: &'static str) -> &'static str {
    fn rank(s: &str) -> u8 {
        match s {
            "matched" => 0,
            "span_out_of_bounds" => 1,
            "digest_mismatch" => 2,
            "missing_file" => 3,
            _ => 4,
        }
    }
    if rank(candidate) > rank(current) {
        candidate
    } else {
        current
    }
}

fn safe_file_uri_rel(uri: &str) -> Option<&str> {
    let rel = uri.strip_prefix("file://")?;
    if rel.is_empty()
        || rel.starts_with('/')
        || rel
            .split('/')
            .any(|s| s.is_empty() || s == "." || s == "..")
    {
        return None;
    }
    Some(rel)
}

fn usage(argument: &str, message: &str) -> Box<ResultIssue> {
    Box::new(ResultIssue::Usage {
        argument: argument.into(),
        message: message.into(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use archsig_input::archmap::check_archmap;
    use archsig_input::definition::check_definitions;

    #[test]
    fn checked_freshness_matches_json_freshness_across_statuses_and_delta() {
        let dir = std::env::temp_dir().join(format!(
            "archsig_evidence_checked_parity_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let ok_bytes = b"hello world\n";
        let ok_digest = sha256_digest(ok_bytes);
        let changed_bytes = b"changed content\n";
        let old_digest = sha256_digest(b"old content\n");
        std::fs::write(dir.join("ok.txt"), ok_bytes).unwrap();
        std::fs::write(dir.join("changed.txt"), changed_bytes).unwrap();

        let def_json = r#"{
          "format": "archsig.atom-definition/1",
          "semantics": "archsig/0.6.0",
          "vocabularies": [{
            "semantics": "archsig/0.6.0",
            "namespace": "EvP",
            "version": "1",
            "dependencies": [],
            "declarations": [{
              "kind": "entity",
              "name": "EvP.Item",
              "meaning": "item",
              "parameters": [],
              "fields": [
                {"name": "a", "type": "Z", "meaning": "a"},
                {"name": "b", "type": "Z", "meaning": "b"},
                {"name": "c", "type": "Z", "meaning": "c"},
                {"name": "d", "type": "Z", "meaning": "d"}
              ],
              "alignments": []
            }]
          }]
        }"#;
        let defs = check_definitions(&[("def0", def_json.as_bytes())]).unwrap();
        let vocab_digest = defs.vocabularies()["EvP"].digest.clone();
        let map_json = format!(
            r#"{{
              "format": "archsig.archmap/2",
              "semantics": "archsig/0.6.0",
              "vocabularies": [{{"namespace": "EvP", "version": "1", "digest": "{vocab_digest}"}}],
              "sources": [
                {{"id": "s_ok", "uri": "file://ok.txt", "revision": "r1", "digest": "{ok_digest}"}},
                {{"id": "s_chg", "uri": "file://changed.txt", "revision": "r1", "digest": "{old_digest}"}},
                {{"id": "s_miss", "uri": "file://missing.txt", "revision": "r1", "digest": "{ok_digest}"}}
              ],
              "origins": [
                {{"id": "o_ok", "mode": "observed", "kind": "static_analysis", "method": "m", "locations": [{{"source": "s_ok", "path": "ok.txt", "span": [0, 5]}}]}},
                {{"id": "o_oob", "mode": "observed", "kind": "static_analysis", "method": "m", "locations": [{{"source": "s_ok", "path": "ok.txt", "span": [0, 999]}}]}},
                {{"id": "o_chg", "mode": "observed", "kind": "static_analysis", "method": "m", "locations": [{{"source": "s_chg", "path": "changed.txt", "span": [0, 4]}}]}},
                {{"id": "o_miss", "mode": "observed", "kind": "static_analysis", "method": "m", "locations": [{{"source": "s_miss", "path": "missing.txt", "span": [0, 1]}}]}}
              ],
              "snapshots": [
                {{
                  "id": "snap0",
                  "origin": "o_ok",
                  "subjects": [{{"id": "x", "type": "EvP.Item", "origin": "o_ok"}}],
                  "atoms": [
                    {{"id": "a1", "subject": "x", "field": "EvP.Item.a", "value": "1", "origin": "o_ok"}},
                    {{"id": "a2", "subject": "x", "field": "EvP.Item.b", "value": "2", "origin": "o_oob"}},
                    {{"id": "a3", "subject": "x", "field": "EvP.Item.c", "value": "3", "origin": "o_chg"}},
                    {{"id": "a4", "subject": "x", "field": "EvP.Item.d", "value": "4", "origin": "o_miss"}}
                  ]
                }},
                {{
                  "id": "snap1",
                  "base": "snap0",
                  "origin": "o_ok",
                  "atoms": {{"remove": ["a4"]}}
                }}
              ]
            }}"#
        );

        let checked_map = check_archmap(map_json.as_bytes(), &defs).unwrap();
        let jnode = archsig_common::json::parse(map_json.as_bytes()).unwrap();
        let control = Control::unlimited();
        let explicit = BTreeMap::new();

        let from_json =
            check_repo_freshness(&jnode, &dir, &explicit, 1 << 20, &control, 1).unwrap();
        let from_checked = check_repo_freshness_from_checked_without_lines(
            &checked_map,
            &dir,
            &explicit,
            1 << 20,
            &control,
            1,
        )
        .unwrap();

        assert_eq!(from_checked.all_fresh, from_json.all_fresh);
        assert_eq!(from_checked.sources, from_json.sources);
        assert_eq!(
            from_checked.stale_coord_keys(),
            from_json.stale_coord_keys()
        );
        let statuses = |r: &FreshnessReport| -> Vec<(String, String, &'static str)> {
            r.observed_atoms
                .iter()
                .map(|a| (a.snapshot.clone(), a.atom.clone(), a.status))
                .collect()
        };
        assert_eq!(statuses(&from_checked), statuses(&from_json));
        assert!(
            from_checked
                .observed_atoms
                .iter()
                .flat_map(|a| &a.locations)
                .all(|l| l.line_start.is_none() && l.line_end.is_none())
        );
        let _ = std::fs::remove_dir_all(&dir);
    }
}
