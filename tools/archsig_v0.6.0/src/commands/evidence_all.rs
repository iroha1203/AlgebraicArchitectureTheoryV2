//! リポジトリ一括鮮度検証（`archsig evidence --root REPO_DIR --all`）および行番号変換ユーティリティ（AC4）。

use crate::cli::EvidenceArgs;
use crate::observe::Response;
use archsig_common::canonical::{Json, JsonObject, sha256_digest};
use archsig_common::issue::{Code, Details, Issue, Location};
use archsig_common::json::{JNode, JValue};
use archsig_common::limits::read_regular_file_bounded;
use archsig_input::result::ResultIssue;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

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

pub fn execute(args: &EvidenceArgs, max_file_bytes: u64) -> Result<Response, Box<ResultIssue>> {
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
    let report = check_repo_freshness(&node, root, &args.sources, max_file_bytes)?;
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

fn load_cached<'a>(
    path: &Path,
    max_file_bytes: u64,
    cache: &'a mut BTreeMap<PathBuf, CachedFile>,
) -> &'a CachedFile {
    if !cache.contains_key(path) {
        let entry = match read_regular_file_bounded(path, max_file_bytes) {
            Ok(bytes) => {
                let digest = sha256_digest(&bytes);
                match String::from_utf8(bytes) {
                    Ok(text) => CachedFile::Loaded { digest, text },
                    Err(_) => CachedFile::NonUtf8 { digest },
                }
            }
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => CachedFile::Missing,
            Err(_) => CachedFile::Unreadable,
        };
        cache.insert(path.to_path_buf(), entry);
    }
    &cache[path]
}

pub fn check_repo_freshness(
    archmap_node: &JNode,
    root: &Path,
    explicit_sources: &BTreeMap<String, PathBuf>,
    max_file_bytes: u64,
) -> Result<FreshnessReport, Box<ResultIssue>> {
    let sources_arr = arr(field(archmap_node, "sources")?)?;
    let origins_arr = arr(field(archmap_node, "origins")?)?;
    let snapshots_arr = arr(field(archmap_node, "snapshots")?)?;

    struct RawSrc<'a> {
        id: &'a str,
        uri: &'a str,
        digest: &'a str,
    }
    let mut source_map: BTreeMap<&str, RawSrc<'_>> = BTreeMap::new();
    for s in sources_arr {
        let id = req_str(s, "id")?;
        let uri = req_str(s, "uri")?;
        let digest = req_str(s, "digest")?;
        if source_map.insert(id, RawSrc { id, uri, digest }).is_some() {
            return Err(invalid(format!("duplicate source id: {id}")));
        }
    }

    struct RawLoc<'a> {
        source: &'a str,
        path: &'a str,
        span: Option<(usize, usize)>,
    }
    struct RawOrigin<'a> {
        mode: &'a str,
        locations: Vec<RawLoc<'a>>,
    }
    let mut origin_map: BTreeMap<&str, RawOrigin<'_>> = BTreeMap::new();
    let mut paths_by_source: BTreeMap<&str, BTreeSet<String>> = BTreeMap::new();
    for o in origins_arr {
        let id = req_str(o, "id")?;
        let mode = req_str(o, "mode")?;
        let mut locs = Vec::new();
        for l in arr(field(o, "locations")?)? {
            let src = req_str(l, "source")?;
            let path = req_str(l, "path")?;
            validate_relative_path(path, id)?;
            let span = parse_optional_span(l, id)?;
            paths_by_source
                .entry(src)
                .or_default()
                .insert(path.to_owned());
            locs.push(RawLoc {
                source: src,
                path,
                span,
            });
        }
        if origin_map
            .insert(
                id,
                RawOrigin {
                    mode,
                    locations: locs,
                },
            )
            .is_some()
        {
            return Err(invalid(format!("duplicate origin id: {id}")));
        }
    }

    let mut file_cache: BTreeMap<PathBuf, CachedFile> = BTreeMap::new();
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
            worst_status = "missing_file";
            all_fresh = false;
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
        if worst_status != "matched" {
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
    for snap in snapshots_arr {
        let snap_id = req_str(snap, "id")?;
        if let Some(atoms) = opt_field(snap, "atoms")? {
            for atom in arr(atoms)? {
                let atom_id = req_str(atom, "id")?;
                let subject = req_str(atom, "subject")?;
                let field_name = req_str(atom, "field")?;
                let origin_id = req_str(atom, "origin")?;
                let origin = origin_map
                    .get(origin_id)
                    .ok_or_else(|| invalid(format!("missing origin reference: {origin_id}")))?;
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
                    let src = source_map.get(loc.source).ok_or_else(|| {
                        invalid(format!("missing source reference: {}", loc.source))
                    })?;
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
                                        let (ls, le) = byte_span_to_lines(text, start, end);
                                        ("matched", Some(digest.clone()), Some(ls), Some(le))
                                    } else {
                                        ("span_out_of_bounds", Some(digest.clone()), None, None)
                                    }
                                } else {
                                    let (ls, le) = byte_span_to_lines(text, 0, text.len());
                                    ("matched", Some(digest.clone()), Some(ls), Some(le))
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
                    snapshot: snap_id.to_owned(),
                    atom: atom_id.to_owned(),
                    subject: subject.to_owned(),
                    field: field_name.to_owned(),
                    origin: origin_id.to_owned(),
                    status: atom_status,
                    locations: loc_checks,
                });
            }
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

fn validate_relative_path(path: &str, context: &str) -> Result<(), Box<ResultIssue>> {
    if path.is_empty()
        || path.starts_with('/')
        || path
            .split('/')
            .any(|s| s.is_empty() || s == "." || s == "..")
    {
        return Err(invalid(format!(
            "location path `{path}` in origin `{context}` must be relative"
        )));
    }
    Ok(())
}

fn parse_optional_span(
    loc: &JNode,
    origin_id: &str,
) -> Result<Option<(usize, usize)>, Box<ResultIssue>> {
    let Some(span_node) = opt_field(loc, "span")? else {
        return Ok(None);
    };
    let parts = arr(span_node)?;
    if parts.len() != 2 {
        return Err(invalid(format!(
            "invalid byte span in origin `{origin_id}`"
        )));
    }
    let parse_nat = |node: &JNode| -> Result<usize, Box<ResultIssue>> {
        if let JValue::Num(n) = &node.value
            && n.bytes().all(|b| b.is_ascii_digit())
            && let Ok(v) = n.parse()
        {
            return Ok(v);
        }
        Err(invalid(format!(
            "invalid byte span in origin `{origin_id}`"
        )))
    };
    let start = parse_nat(&parts[0])?;
    let end = parse_nat(&parts[1])?;
    if start > end {
        return Err(invalid(format!("span start > end in origin `{origin_id}`")));
    }
    Ok(Some((start, end)))
}

fn usage(argument: &str, message: &str) -> Box<ResultIssue> {
    Box::new(ResultIssue::Usage {
        argument: argument.into(),
        message: message.into(),
    })
}

fn invalid(message: impl Into<String>) -> Box<ResultIssue> {
    Box::new(ResultIssue::Input(Issue {
        code: Code::Type,
        message: message.into(),
        location: Location::ArchMap {
            pointer: String::new(),
            span: None,
        },
        details: Details::Empty,
    }))
}

fn obj(node: &JNode) -> Result<&[(String, JNode)], Box<ResultIssue>> {
    if let JValue::Obj(fields) = &node.value {
        Ok(fields)
    } else {
        Err(invalid("expected an object"))
    }
}

fn opt_field<'a>(node: &'a JNode, key: &str) -> Result<Option<&'a JNode>, Box<ResultIssue>> {
    Ok(obj(node)?.iter().find(|(k, _)| k == key).map(|(_, v)| v))
}

fn field<'a>(node: &'a JNode, key: &str) -> Result<&'a JNode, Box<ResultIssue>> {
    opt_field(node, key)?.ok_or_else(|| invalid(format!("missing field: {key}")))
}

fn arr(node: &JNode) -> Result<&[JNode], Box<ResultIssue>> {
    if let JValue::Arr(items) = &node.value {
        Ok(items)
    } else {
        Err(invalid("expected an array"))
    }
}

fn req_str<'a>(node: &'a JNode, key: &str) -> Result<&'a str, Box<ResultIssue>> {
    let val = field(node, key)?;
    if let JValue::Str(s) = &val.value
        && !s.is_empty()
    {
        return Ok(s);
    }
    Err(invalid(format!(
        "expected nonempty string for field `{key}`"
    )))
}
