//! `evidence --all` および `impact` 用の ArchMap 鮮度検証入力抽出（JNode / CheckedArchMap 共通）。

use archsig_common::issue::{Code, Details, Issue, Location};
use archsig_common::json::{JNode, JValue};
use archsig_input::archmap::{CheckedArchMap, Slot};
use archsig_input::result::ResultIssue;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

pub(super) struct RawSrc<'a> {
    pub id: &'a str,
    pub uri: &'a str,
    pub digest: &'a str,
}

pub(super) struct RawLoc<'a> {
    pub source: &'a str,
    pub path: &'a str,
    pub span: Option<(usize, usize)>,
}

pub(super) struct RawOrigin<'a> {
    pub mode: &'a str,
    pub locations: Vec<RawLoc<'a>>,
}

#[derive(Clone)]
pub(super) struct RawAtomEntry<'a> {
    pub id: &'a str,
    pub subject: &'a str,
    pub field: &'a str,
    pub origin: &'a str,
}

#[derive(Clone)]
pub(super) struct ExpandedSnapshot<'a> {
    pub id: &'a str,
    pub atoms: Vec<RawAtomEntry<'a>>,
}

pub(super) struct FreshnessInputs<'a> {
    pub source_map: BTreeMap<&'a str, RawSrc<'a>>,
    pub origin_map: BTreeMap<&'a str, RawOrigin<'a>>,
    pub paths_by_source: BTreeMap<&'a str, BTreeSet<String>>,
    pub expanded_snapshots: Vec<ExpandedSnapshot<'a>>,
}

pub(super) fn parse_freshness_inputs<'a>(
    archmap_node: &'a JNode,
) -> Result<FreshnessInputs<'a>, Box<ResultIssue>> {
    let sources_arr = arr(field(archmap_node, "sources")?)?;
    let origins_arr = arr(field(archmap_node, "origins")?)?;
    let snapshots_arr = arr(field(archmap_node, "snapshots")?)?;

    let mut source_map: BTreeMap<&'a str, RawSrc<'a>> = BTreeMap::new();
    for s in sources_arr {
        let id = req_str(s, "id")?;
        let uri = req_str(s, "uri")?;
        let digest = req_str(s, "digest")?;
        if source_map.insert(id, RawSrc { id, uri, digest }).is_some() {
            return Err(invalid(format!("duplicate source id: {id}")));
        }
    }

    let mut origin_map: BTreeMap<&'a str, RawOrigin<'a>> = BTreeMap::new();
    let mut paths_by_source: BTreeMap<&'a str, BTreeSet<String>> = BTreeMap::new();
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

    let expanded_snapshots = expand_snapshots(snapshots_arr)?;
    Ok(FreshnessInputs {
        source_map,
        origin_map,
        paths_by_source,
        expanded_snapshots,
    })
}

/// 既に静的検査・delta 展開済みの `CheckedArchMap` から二重 JSON パースなしで鮮度検証入力を構築する。
pub(super) fn freshness_inputs_from_checked<'a>(
    archmap: &'a CheckedArchMap,
) -> Result<FreshnessInputs<'a>, Box<ResultIssue>> {
    let mut source_map: BTreeMap<&'a str, RawSrc<'a>> = BTreeMap::new();
    for s in archmap.sources() {
        let id = s.id.as_str();
        if source_map
            .insert(
                id,
                RawSrc {
                    id,
                    uri: s.uri.as_str(),
                    digest: s.digest.as_str(),
                },
            )
            .is_some()
        {
            return Err(invalid(format!("duplicate source id: {id}")));
        }
    }

    let mut origin_map: BTreeMap<&'a str, RawOrigin<'a>> = BTreeMap::new();
    let mut paths_by_source: BTreeMap<&'a str, BTreeSet<String>> = BTreeMap::new();
    for o in archmap.origins() {
        let id = o.id.as_str();
        let mut locs = Vec::with_capacity(o.locations.len());
        for l in &o.locations {
            let src = l.source.as_str();
            let path = l.path.as_str();
            validate_relative_path(path, id)?;
            let span = match l.span {
                None => None,
                Some((s, e)) => {
                    let start = usize::try_from(s)
                        .map_err(|_| invalid(format!("invalid byte span in origin `{id}`")))?;
                    let end = usize::try_from(e)
                        .map_err(|_| invalid(format!("invalid byte span in origin `{id}`")))?;
                    if start > end {
                        return Err(invalid(format!("span start > end in origin `{id}`")));
                    }
                    Some((start, end))
                }
            };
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
                    mode: o.mode.wire(),
                    locations: locs,
                },
            )
            .is_some()
        {
            return Err(invalid(format!("duplicate origin id: {id}")));
        }
    }

    let mut expanded_snapshots = Vec::with_capacity(archmap.snapshots().len());
    for snap in archmap.snapshots() {
        let mut atoms = Vec::new();
        for subj in &snap.subjects {
            for fld in &subj.fields {
                if let Slot::Known { atom, origin, .. } = &fld.slot {
                    atoms.push(RawAtomEntry {
                        id: atom.as_str(),
                        subject: subj.id.as_str(),
                        field: fld.name.as_str(),
                        origin: origin.as_str(),
                    });
                }
            }
        }
        expanded_snapshots.push(ExpandedSnapshot {
            id: snap.id.as_str(),
            atoms,
        });
    }

    Ok(FreshnessInputs {
        source_map,
        origin_map,
        paths_by_source,
        expanded_snapshots,
    })
}

pub(super) fn invalid(message: impl Into<String>) -> Box<ResultIssue> {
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

struct PatchSpec<'a, T> {
    put: Vec<T>,
    remove: Vec<&'a str>,
}

enum RawSnapInput<'a> {
    Full {
        id: &'a str,
        subjects: Vec<&'a str>,
        atoms: Vec<RawAtomEntry<'a>>,
    },
    Delta {
        id: &'a str,
        base: &'a str,
        subjects: PatchSpec<'a, &'a str>,
        atoms: PatchSpec<'a, RawAtomEntry<'a>>,
    },
}

#[derive(Clone)]
struct ExpandedFull<'a> {
    id: &'a str,
    subjects: BTreeSet<&'a str>,
    atoms: Vec<RawAtomEntry<'a>>,
}

fn parse_raw_atoms<'a>(nodes: &'a [JNode]) -> Result<Vec<RawAtomEntry<'a>>, Box<ResultIssue>> {
    let mut out = Vec::with_capacity(nodes.len());
    let mut seen = BTreeSet::new();
    for atom in nodes {
        let id = req_str(atom, "id")?;
        if !seen.insert(id) {
            return Err(invalid(format!("duplicate atom id `{id}`")));
        }
        out.push(RawAtomEntry {
            id,
            subject: req_str(atom, "subject")?,
            field: req_str(atom, "field")?,
            origin: req_str(atom, "origin")?,
        });
    }
    Ok(out)
}

fn parse_raw_subjects(nodes: &[JNode]) -> Result<Vec<&str>, Box<ResultIssue>> {
    let mut out = Vec::with_capacity(nodes.len());
    let mut seen = BTreeSet::new();
    for subj in nodes {
        let id = req_str(subj, "id")?;
        if !seen.insert(id) {
            return Err(invalid(format!("duplicate subject id `{id}`")));
        }
        out.push(id);
    }
    Ok(out)
}

fn parse_str_array<'a>(node: &'a JNode, key: &str) -> Result<Vec<&'a str>, Box<ResultIssue>> {
    let items = arr(node)?;
    let mut out = Vec::with_capacity(items.len());
    for item in items {
        if let JValue::Str(s) = &item.value
            && !s.is_empty()
        {
            out.push(s.as_str());
        } else {
            return Err(invalid(format!("expected nonempty string in `{key}`")));
        }
    }
    Ok(out)
}

fn parse_patch<'a, T>(
    node_opt: Option<&'a JNode>,
    read_put: impl FnOnce(&'a [JNode]) -> Result<Vec<T>, Box<ResultIssue>>,
    id_of: impl Fn(&T) -> &'a str,
) -> Result<PatchSpec<'a, T>, Box<ResultIssue>> {
    let Some(node) = node_opt else {
        return Ok(PatchSpec {
            put: Vec::new(),
            remove: Vec::new(),
        });
    };
    let put = if let Some(p) = opt_field(node, "put")? {
        read_put(arr(p)?)?
    } else {
        Vec::new()
    };
    let mut seen: BTreeSet<&'a str> = put.iter().map(id_of).collect();
    let remove = if let Some(r) = opt_field(node, "remove")? {
        let items = parse_str_array(r, "remove")?;
        for &target_id in &items {
            if !seen.insert(target_id) {
                return Err(invalid(format!(
                    "cannot modify or delete the same ID `{target_id}` more than once in delta patch"
                )));
            }
        }
        items
    } else {
        Vec::new()
    };
    Ok(PatchSpec { put, remove })
}

fn expand_snapshots<'a>(
    snapshots_arr: &'a [JNode],
) -> Result<Vec<ExpandedSnapshot<'a>>, Box<ResultIssue>> {
    let mut inputs = Vec::with_capacity(snapshots_arr.len());
    let mut id_to_idx: BTreeMap<&'a str, usize> = BTreeMap::new();
    for (idx, snap) in snapshots_arr.iter().enumerate() {
        let id = req_str(snap, "id")?;
        if id_to_idx.insert(id, idx).is_some() {
            return Err(invalid(format!("duplicate snapshot id: {id}")));
        }
        if let Some(base_node) = opt_field(snap, "base")? {
            let JValue::Str(base) = &base_node.value else {
                return Err(invalid(format!("invalid `base` on snapshot `{id}`")));
            };
            let subjects = parse_patch(opt_field(snap, "subjects")?, parse_raw_subjects, |s| *s)?;
            let atoms = parse_patch(opt_field(snap, "atoms")?, parse_raw_atoms, |a| a.id)?;
            inputs.push(Some(RawSnapInput::Delta {
                id,
                base: base.as_str(),
                subjects,
                atoms,
            }));
        } else {
            let subjects = parse_raw_subjects(arr(field(snap, "subjects")?)?)?;
            let atoms = parse_raw_atoms(arr(field(snap, "atoms")?)?)?;
            inputs.push(Some(RawSnapInput::Full {
                id,
                subjects,
                atoms,
            }));
        }
    }

    let mut children = vec![Vec::new(); inputs.len()];
    let mut ready = VecDeque::new();
    for (idx, item) in inputs.iter().enumerate() {
        match item.as_ref().expect("unexpanded") {
            RawSnapInput::Full { .. } => ready.push_back(idx),
            RawSnapInput::Delta { id, base, .. } => {
                let &parent = id_to_idx.get(base).ok_or_else(|| {
                    invalid(format!("base snapshot `{base}` on `{id}` does not exist"))
                })?;
                children[parent].push(idx);
            }
        }
    }

    let mut expanded: Vec<Option<ExpandedFull<'a>>> = vec![None; inputs.len()];
    while let Some(idx) = ready.pop_front() {
        let snap = match inputs[idx].take().expect("expanded once") {
            RawSnapInput::Full {
                id,
                subjects,
                atoms,
            } => ExpandedFull {
                id,
                subjects: subjects.into_iter().collect(),
                atoms,
            },
            RawSnapInput::Delta {
                id,
                base,
                subjects,
                atoms,
            } => {
                let parent = expanded[id_to_idx[base]]
                    .as_ref()
                    .expect("parent expanded before child");
                let mut subj_set = parent.subjects.clone();
                let mut removed_subjs = BTreeSet::new();
                for s in subjects.remove {
                    if !subj_set.remove(s) {
                        return Err(invalid(format!(
                            "subject `{s}` to delete in snapshot `{id}` does not exist"
                        )));
                    }
                    removed_subjs.insert(s);
                }
                for s in subjects.put {
                    subj_set.insert(s);
                }
                let mut atom_map: BTreeMap<&'a str, RawAtomEntry<'a>> = BTreeMap::new();
                for atom in &parent.atoms {
                    if !removed_subjs.contains(atom.subject) {
                        atom_map.insert(atom.id, atom.clone());
                    }
                }
                for a_id in atoms.remove {
                    if atom_map.remove(a_id).is_none() {
                        return Err(invalid(format!(
                            "atom `{a_id}` to delete in snapshot `{id}` does not exist"
                        )));
                    }
                }
                for atom in atoms.put {
                    atom_map.insert(atom.id, atom);
                }
                ExpandedFull {
                    id,
                    subjects: subj_set,
                    atoms: atom_map.into_values().collect(),
                }
            }
        };
        expanded[idx] = Some(snap);
        for &child in &children[idx] {
            ready.push_back(child);
        }
    }

    expanded
        .into_iter()
        .map(|s| {
            s.map(|e| ExpandedSnapshot {
                id: e.id,
                atoms: e.atoms,
            })
            .ok_or_else(|| invalid("delta snapshot inheritance cycle"))
        })
        .collect()
}
