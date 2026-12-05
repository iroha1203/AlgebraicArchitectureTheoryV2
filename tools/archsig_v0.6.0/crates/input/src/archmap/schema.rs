//! ArchMap の JSON を schema に沿って読む。版を先に確かめ、未知欄・欠けた欄・null・ID・
//! 表の重複・由来の形式を検査する。

use super::*;
use archsig_common::control::{Checkpoint, Control};
use archsig_common::json::InputError;
use archsig_common::json::{JNode, JValue, pointer_push};
use std::collections::HashSet;
mod delta;

#[derive(Clone)]
pub struct RawSubject {
    pub id: String,
    pub ty: String,
    pub origin: String,
    pub pointer: String,
}

/// An uninterrupted inheritance path; each delta shares its predecessor.
#[derive(Clone, Default)]
pub struct Rebases(Option<std::sync::Arc<Rebase>>);
struct Rebase {
    from: String,
    to: String,
    previous: Rebases,
}
impl Rebases {
    pub(super) fn inherit(&self, from: &str, to: &str) -> Self {
        Self(Some(std::sync::Arc::new(Rebase {
            from: from.into(),
            to: to.into(),
            previous: self.clone(),
        })))
    }
    pub(super) fn resolve<E: InputError>(&self, snapshot: &str, c: &Control) -> Result<String, E> {
        let Some(latest) = &self.0 else {
            return Ok(snapshot.into());
        };
        let mut node = self.0.as_deref();
        while let Some(step) = node {
            E::checkpoint(c, Checkpoint::ArchMapIteration)?;
            // Along this path every later step rebases the previous destination.
            if snapshot == step.from {
                return Ok(latest.to.clone());
            }
            node = step.previous.0.as_deref();
        }
        Ok(snapshot.into())
    }
}
impl Drop for Rebases {
    fn drop(&mut self) {
        // Deep delta inputs must not turn shared-history cleanup into recursion.
        let mut next = self.0.take();
        while let Some(node) = next {
            match std::sync::Arc::try_unwrap(node) {
                Ok(mut node) => next = node.previous.0.take(),
                Err(_) => break,
            }
        }
    }
}

#[derive(Clone)]
pub struct RawAtom<'a> {
    pub id: String,
    pub subject: String,
    pub field: String,
    pub value: &'a JNode,
    pub rebases: Rebases,
    pub origin: String,
    pub pointer: String,
}

#[derive(Clone)]
pub struct RawCandidateRef<'a> {
    pub id: String,
    pub subject: String,
    pub field: String,
    pub value: &'a JNode,
    pub rebases: Rebases,
    pub origin: String,
    pub cost: Option<String>,
    pub pointer: String,
}

#[derive(Clone)]
pub struct RawSnapshot<'a> {
    pub id: String,
    pub origin: String,
    pub pointer: String,
    pub subjects: Vec<RawSubject>,
    pub atoms: Vec<RawAtom<'a>>,
    pub candidates: Vec<RawCandidateRef<'a>>,
}

pub struct RawDocument<'a> {
    pub vocabularies: Vec<Binding>,
    pub sources: Vec<(Source, String)>,
    pub origins: Vec<(Origin, String)>,
    pub snapshots: Vec<RawSnapshot<'a>>,
}

pub(super) fn syntax(pointer: &str, message: impl Into<String>) -> Box<Issue> {
    issue(Code::Syntax, pointer, message)
}

// Every schema helper shares the caller's stop latch, including error exits.
pub(super) fn step<E: InputError, T>(
    control: &Control,
    run: impl FnOnce(&Control) -> Result<T, E>,
) -> Result<T, E> {
    E::checkpoint(control, Checkpoint::ArchMapSchema)?;
    let result = run(control);
    E::finish(result, control, Checkpoint::ArchMapSchema)
}

/// 決まった欄だけを持つ object。
pub(super) struct Obj<'a, E> {
    pointer: String,
    entries: &'a [(String, JNode)],
    control: Control,
    error: std::marker::PhantomData<E>,
}

impl<'a, E: InputError> Obj<'a, E> {
    pub(super) fn new(
        node: &'a JNode,
        pointer: &str,
        required: &[&str],
        optional: &[&str],
        control: &Control,
    ) -> Result<Self, E> {
        step::<E, _>(control, |control| {
            let JValue::Obj(entries) = &node.value else {
                return Err(not_null(node, pointer)
                    .unwrap_or_else(|| syntax(pointer, "expected an object"))
                    .into());
            };
            for (k, v) in entries {
                step::<E, _>(control, |control| {
                    let child = pointer_push(pointer, k);
                    let mut allowed = false;
                    for (index, candidate) in required.iter().chain(optional).enumerate() {
                        if step::<E, _>(control, |_| {
                            let matches = *candidate == k;
                            if !matches && index + 1 == required.len() + optional.len() {
                                return Err(syntax(&child, format!("unknown field `{k}`")).into());
                            }
                            Ok(matches)
                        })? {
                            allowed = true;
                            break;
                        }
                    }
                    if !allowed {
                        return Err(syntax(&child, format!("unknown field `{k}`")).into());
                    }
                    if let JValue::Null = v.value {
                        return Err(syntax(&child, "null is not allowed").into());
                    }
                    Ok(())
                })?;
            }
            for r in required {
                step::<E, _>(control, |control| {
                    field_map::<E, _>(entries, r, control, |found| {
                        found.map(|_| ()).ok_or_else(|| {
                            syntax(pointer, format!("missing required field `{r}`")).into()
                        })
                    })
                })?;
            }
            Ok(Self {
                pointer: pointer.to_owned(),
                entries,
                control: control.clone(),
                error: std::marker::PhantomData,
            })
        })
    }
    pub(super) fn get(&self, key: &str) -> Result<Option<(&'a JNode, String)>, E> {
        step::<E, _>(&self.control, |control| {
            Ok(field::<E>(self.entries, key, control)?
                .map(|v| (v, pointer_push(&self.pointer, key))))
        })
    }
    pub(super) fn req(&self, key: &str) -> Result<(&'a JNode, String), E> {
        Ok(self.get(key)?.expect("必須欄は確認済み"))
    }
    pub(super) fn string(&self, key: &str) -> Result<String, E> {
        step::<E, _>(&self.control, |_| {
            let (v, p) = self.req(key)?;
            as_string(v, &p).map_err(E::from)
        })
    }
    pub(super) fn id(&self, key: &str) -> Result<String, E> {
        step::<E, _>(&self.control, |control| {
            let (v, p) = self.req(key)?;
            let s = as_string(v, &p)?;
            identifier::<E>(
                &s,
                true,
                control,
                Some(&|| syntax(&p, format!("`{s}` is not a valid Id"))),
            )?;
            Ok(s)
        })
    }
    fn array(&self, key: &str) -> Result<(&'a [JNode], String), E> {
        step::<E, _>(&self.control, |_| {
            let (v, p) = self.req(key)?;
            match &v.value {
                JValue::Arr(items) => Ok((items.as_slice(), p)),
                _ => Err(syntax(&p, "expected an array").into()),
            }
        })
    }
}

pub(crate) fn field_map<'a, E: InputError, T>(
    entries: &'a [(String, JNode)],
    key: &str,
    control: &Control,
    finish: impl FnOnce(Option<&'a JNode>) -> Result<T, E>,
) -> Result<T, E> {
    for (index, (k, v)) in entries.iter().enumerate() {
        E::checkpoint(control, Checkpoint::ArchMapSchema)?;
        let found = k == key;
        if found || index + 1 == entries.len() {
            return E::finish(
                finish(found.then_some(v)),
                control,
                Checkpoint::ArchMapSchema,
            );
        }
        E::checkpoint(control, Checkpoint::ArchMapSchema)?;
    }
    E::finish(finish(None), control, Checkpoint::ArchMapSchema)
}
pub(crate) fn field<'a, E: InputError>(
    entries: &'a [(String, JNode)],
    key: &str,
    control: &Control,
) -> Result<Option<&'a JNode>, E> {
    field_map(entries, key, control, Ok)
}

fn not_null(node: &JNode, pointer: &str) -> Option<Box<Issue>> {
    matches!(node.value, JValue::Null).then(|| syntax(pointer, "null is not allowed"))
}

pub fn as_string(node: &JNode, pointer: &str) -> AResult<String> {
    match &node.value {
        JValue::Str(s) => Ok(s.clone()),
        _ => Err(not_null(node, pointer).unwrap_or_else(|| syntax(pointer, "expected a string"))),
    }
}

#[allow(dead_code)]
pub fn is_id(s: &str) -> bool {
    is_id_controlled::<Box<Issue>>(s, &Control::unlimited()).expect("ordinary schema helper")
}

fn identifier<E: InputError>(
    s: &str,
    dotted: bool,
    control: &Control,
    invalid: Option<&dyn Fn() -> Box<Issue>>,
) -> Result<bool, E> {
    step::<E, _>(control, |control| {
        let mut cs = s.chars();
        let first = step::<E, _>(control, |_| {
            let valid = cs.next().is_some_and(|c| c.is_ascii_alphabetic());
            if !valid && let Some(invalid) = invalid {
                return Err(invalid().into());
            }
            Ok(valid)
        })?;
        if !first {
            return Ok(false);
        }
        for c in cs {
            if !step::<E, _>(control, |_| {
                let valid =
                    c.is_ascii_alphanumeric() || c == '_' || (dotted && matches!(c, '.' | '-'));
                if !valid && let Some(invalid) = invalid {
                    return Err(invalid().into());
                }
                Ok(valid)
            })? {
                return Ok(false);
            }
        }
        Ok(true)
    })
}

pub(crate) fn is_id_controlled<E: InputError>(s: &str, control: &Control) -> Result<bool, E> {
    identifier::<E>(s, true, control, None)
}

#[allow(dead_code)]
pub fn is_qname(s: &str) -> bool {
    is_qname_controlled::<Box<Issue>>(s, &Control::unlimited()).expect("ordinary schema helper")
}
fn is_qname_controlled<E: InputError>(s: &str, control: &Control) -> Result<bool, E> {
    qname::<E>(s, control, None)
}
pub(super) fn qname<E: InputError>(
    s: &str,
    control: &Control,
    invalid: Option<&dyn Fn() -> Box<Issue>>,
) -> Result<bool, E> {
    step::<E, _>(control, |control| {
        for part in s.split('.') {
            if !step::<E, _>(control, |control| {
                identifier::<E>(part, false, control, invalid)
            })? {
                return Ok(false);
            }
        }
        Ok(true)
    })
}

fn is_digest(s: &str) -> bool {
    s.strip_prefix("sha256:").is_some_and(|h| {
        h.len() == 64
            && h.bytes()
                .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
    })
}

/// metadata の Nat。値が 0..=2^53−1 の整数である JSON number。
fn as_nat(node: &JNode, pointer: &str) -> AResult<u64> {
    let JValue::Num(text) = &node.value else {
        return Err(not_null(node, pointer).unwrap_or_else(|| syntax(pointer, "expected a Nat")));
    };
    nat_value(text).ok_or_else(|| syntax(pointer, "Nat must be an integer in 0..9007199254740991"))
}

/// JSON number の綴りが表す数を丸めずに読み、0..2^53−1 の整数なら返す。
pub fn nat_value(text: &str) -> Option<u64> {
    const MAX: u64 = 9_007_199_254_740_991;
    let (negative, rest) = match text.strip_prefix('-') {
        Some(r) => (true, r),
        None => (false, text),
    };
    let (mantissa, exp) = match rest.find(['e', 'E']) {
        Some(i) => (&rest[..i], &rest[i + 1..]),
        None => (rest, "0"),
    };
    let (int, frac) = mantissa.split_once('.').unwrap_or((mantissa, ""));
    let digits = format!("{int}{frac}");
    let digits = digits.trim_start_matches('0');
    if digits.is_empty() {
        return Some(0);
    }
    if negative {
        return None;
    }
    let trimmed = digits.trim_end_matches('0');
    // 値は trimmed × 10^shift。i64 に収まらない指数では、値は整数でないか上限を超える。
    let exp: i64 = exp.parse().ok()?;
    let shift = i128::from(exp) - frac.len() as i128 + (digits.len() - trimmed.len()) as i128;
    if shift < 0 || trimmed.len() as i128 + shift > 16 {
        return None;
    }
    let value: u64 = format!("{trimmed}{}", "0".repeat(shift as usize))
        .parse()
        .ok()?;
    (value <= MAX).then_some(value)
}

fn unsupported_version(format: String, semantics: Option<String>) -> Box<Issue> {
    Box::new(Issue {
        code: Code::UnsupportedVersion,
        message: "unsupported format or semantics".into(),
        location: Location::ArchMap {
            pointer: if format != FORMAT {
                "/format"
            } else {
                "/semantics"
            }
            .into(),
            span: None,
        },
        details: Details::Version {
            found_format: format,
            found_semantics: semantics,
        },
    })
}

/// 版を先に確かめてから schema を読む。未知版の欄を未知欄として先に拒否しない。
pub fn read_document<'a, E: InputError>(
    root: &'a JNode,
    control: &Control,
) -> Result<RawDocument<'a>, E> {
    step::<E, _>(control, |control| read_document_inner::<E>(root, control))
}

fn read_document_inner<'a, E: InputError>(
    root: &'a JNode,
    control: &Control,
) -> Result<RawDocument<'a>, E> {
    let JValue::Obj(entries) = &root.value else {
        return Err((syntax("", "ArchMap must be an object")).into());
    };
    let format_node = field_map::<E, _>(entries, "format", control, |found| {
        found.ok_or_else(|| syntax("/format", "format must be a string").into())
    })?;
    let format = match &format_node.value {
        JValue::Str(s) => s.clone(),
        _ => return Err((syntax("/format", "format must be a string")).into()),
    };
    let semantics_node = field_map::<E, _>(entries, "semantics", control, |found| {
        found.ok_or_else(|| unsupported_version(format.clone(), None).into())
    })?;
    let semantics = match &semantics_node.value {
        JValue::Str(s) => Some(s.clone()),
        _ => return Err((syntax("/semantics", "semantics must be a string")).into()),
    };
    if format != FORMAT || semantics.as_deref() != Some(SEMANTICS) {
        return Err(unsupported_version(format, semantics).into());
    }
    let top = Obj::<E>::new(
        root,
        "",
        &[
            "format",
            "semantics",
            "vocabularies",
            "sources",
            "origins",
            "snapshots",
        ],
        &[],
        control,
    )?;

    let (items, ptr) = top.array("vocabularies")?;
    let mut vocabularies = Vec::new();
    let mut namespaces = HashSet::new();
    for (i, v) in items.iter().enumerate() {
        E::checkpoint(control, Checkpoint::ArchMapIteration)?;
        let pointer = format!("{ptr}/{i}");
        let o = Obj::<E>::new(
            v,
            &pointer,
            &["namespace", "version", "digest"],
            &[],
            control,
        )?;
        let namespace = o.string("namespace")?;
        identifier::<E>(
            &namespace,
            false,
            control,
            Some(&|| syntax(&format!("{pointer}/namespace"), "namespace must be a name")),
        )?;
        if archsig_common::names::is_reserved(&namespace) {
            return Err(
                (syntax(&format!("{pointer}/namespace"), "namespace must be a name")).into(),
            );
        }
        let version = o.string("version")?;
        if version.is_empty() {
            return Err((syntax(
                &format!("{pointer}/version"),
                "version must be a nonempty string",
            ))
            .into());
        }
        let digest = o.string("digest")?;
        if !is_digest(&digest) {
            return Err((syntax(&format!("{pointer}/digest"), "invalid Digest format")).into());
        }
        if !namespaces.insert(namespace.clone()) {
            return Err((issue(
                Code::DuplicateId,
                &format!("{pointer}/namespace"),
                format!("duplicate binding for namespace `{namespace}`"),
            ))
            .into());
        }
        vocabularies.push(Binding {
            namespace,
            version,
            digest,
            location: Location::ArchMap {
                pointer,
                span: None,
            },
        });
    }

    let (items, ptr) = top.array("sources")?;
    let mut sources = Vec::new();
    let mut ids = HashSet::new();
    for (i, v) in items.iter().enumerate() {
        E::checkpoint(control, Checkpoint::ArchMapIteration)?;
        let p = format!("{ptr}/{i}");
        let o = Obj::<E>::new(v, &p, &["id", "uri", "revision", "digest"], &[], control)?;
        let id = o.id("id")?;
        if !ids.insert(id.clone()) {
            return Err((issue(
                Code::DuplicateId,
                &format!("{p}/id"),
                format!("duplicate source `{id}`"),
            ))
            .into());
        }
        let uri = o.string("uri")?;
        let revision = o.string("revision")?;
        if uri.is_empty() || revision.is_empty() {
            return Err((syntax(&p, "uri and revision must be nonempty strings")).into());
        }
        let digest = o.string("digest")?;
        if !is_digest(&digest) {
            return Err((syntax(&format!("{p}/digest"), "invalid Digest format")).into());
        }
        sources.push((
            Source {
                id,
                uri,
                revision,
                digest,
            },
            p,
        ));
    }

    let (items, ptr) = top.array("origins")?;
    let mut origins = Vec::new();
    let mut ids = HashSet::new();
    for (i, v) in items.iter().enumerate() {
        E::checkpoint(control, Checkpoint::ArchMapIteration)?;
        let p = format!("{ptr}/{i}");
        let o = Obj::<E>::new(
            v,
            &p,
            &["id", "mode", "method", "locations"],
            &["note", "kind"],
            control,
        )?;
        let id = o.id("id")?;
        if !ids.insert(id.clone()) {
            return Err((issue(
                Code::DuplicateId,
                &format!("{p}/id"),
                format!("duplicate origin `{id}`"),
            ))
            .into());
        }
        let mode = match o.string("mode")?.as_str() {
            "observed" => Mode::Observed,
            "proposed" => Mode::Proposed,
            "specification" => Mode::Specification,
            _ => {
                return Err((syntax(
                    &format!("{p}/mode"),
                    "mode must be observed, proposed, or specification",
                ))
                .into());
            }
        };
        let method = o.string("method")?;
        if method.is_empty() {
            return Err(
                (syntax(&format!("{p}/method"), "method must be a nonempty string")).into(),
            );
        }
        let note = match o.get("note")? {
            Some((v, np)) => Some(as_string(v, &np)?),
            None => None,
        };
        let kind = match o.get("kind")? {
            Some((v, kp)) => {
                let raw = as_string(v, &kp)?;
                match OriginKind::from_wire(&raw) {
                    Some(k) => Some(k),
                    None => {
                        return Err((syntax(
                            &kp,
                            "kind must be static_analysis, runtime_observation, llm_candidate, or human_adopted",
                        ))
                        .into());
                    }
                }
            }
            None => None,
        };
        let (locs, lptr) = o.array("locations")?;
        let mut locations = Vec::new();
        for (j, l) in locs.iter().enumerate() {
            E::checkpoint(control, Checkpoint::ArchMapIteration)?;
            locations.push(read_location::<E>(l, &format!("{lptr}/{j}"), control)?);
        }
        if mode == Mode::Observed && locations.is_empty() {
            return Err((syntax(
                &format!("{p}/locations"),
                "observed requires at least one location",
            ))
            .into());
        }
        if mode != Mode::Observed
            && locations.is_empty()
            && note.as_deref().unwrap_or("").is_empty()
        {
            return Err((syntax(
                &p,
                "proposed or specification with empty locations requires a nonempty note",
            ))
            .into());
        }
        origins.push((
            Origin {
                id,
                mode,
                method,
                kind,
                locations,
                note,
            },
            p,
        ));
    }

    let (items, ptr) = top.array("snapshots")?;
    let snapshots = delta::read_snapshots::<E>(items, &ptr, control)?;
    Ok(RawDocument {
        vocabularies,
        sources,
        origins,
        snapshots,
    })
}

fn read_location<E: InputError>(
    node: &JNode,
    pointer: &str,
    control: &Control,
) -> Result<SourceLocation, E> {
    step::<E, _>(control, |control| {
        read_location_inner::<E>(node, pointer, control)
    })
}
fn read_location_inner<E: InputError>(
    node: &JNode,
    pointer: &str,
    control: &Control,
) -> Result<SourceLocation, E> {
    let o = Obj::<E>::new(node, pointer, &["source", "path"], &["span"], control)?;
    let source = o.id("source")?;
    let path = o.string("path")?;
    let path_error = || {
        syntax(
            &format!("{pointer}/path"),
            "path must be relative to source root and contain no empty, absolute, `.`, or `..` components",
        )
    };
    if path.is_empty() || path.starts_with('/') {
        return Err(path_error().into());
    }
    for segment in path.split('/') {
        step::<E, _>(control, |_| {
            if segment == "." || segment == ".." {
                Err(path_error().into())
            } else {
                Ok(())
            }
        })?;
    }
    let span = match o.get("span")? {
        None => None,
        Some((v, sp)) => match &v.value {
            JValue::Arr(items) if items.len() == 2 => {
                let s = step::<E, _>(control, |_| {
                    as_nat(&items[0], &format!("{sp}/0")).map_err(E::from)
                })?;
                let e = step::<E, _>(control, |_| {
                    as_nat(&items[1], &format!("{sp}/1")).map_err(E::from)
                })?;
                if s > e {
                    return Err(syntax(&sp, "span must satisfy start <= end").into());
                }
                Some((s, e))
            }
            _ => return Err(syntax(&sp, "span must contain two Nat values").into()),
        },
    };
    Ok(SourceLocation { source, path, span })
}

#[cfg(test)]
mod interruption_tests {
    use super::*;
    use crate::result::Signal;
    use archsig_common::control::CheckFailure;
    use std::{cell::Cell, rc::Rc};
    type E = CheckFailure<Box<Issue>>;

    fn probe(at: Option<usize>) -> (Control, Rc<Cell<usize>>) {
        let count = Rc::new(Cell::new(0));
        let seen = count.clone();
        (
            Control::new(move |point| {
                if point == Checkpoint::ArchMapSchema {
                    seen.set(seen.get() + 1);
                }
                at.filter(|at| *at == seen.get()).map(|_| Signal::Term)
            }),
            count,
        )
    }

    #[test]
    fn id_and_qname_characters_and_parts_are_interruptible() {
        let count = |s: &str, qualified: bool| {
            let (control, seen) = probe(None);
            let valid = if qualified {
                is_qname_controlled::<E>(s, &control)
            } else {
                is_id_controlled::<E>(s, &control)
            };
            assert!(valid.unwrap());
            seen.get()
        };
        assert_eq!(count("Abcd", false), count("A", false) + 6);
        assert!(count("A.B.C", true) > count("A", true) + 8);
        for qualified in [false, true] {
            let text = if qualified { "Aa.Bb.Cc" } else { "Abcd-ef" };
            let total = count(text, qualified);
            for at in 1..=total {
                let (control, _) = probe(Some(at));
                let result = if qualified {
                    is_qname_controlled::<E>(text, &control)
                } else {
                    is_id_controlled::<E>(text, &control)
                };
                assert!(matches!(result, Err(CheckFailure::Stopped(Signal::Term))));
            }
        }
    }

    #[test]
    fn object_lookup_visits_each_candidate_before_and_after() {
        let root = archsig_common::json::parse(br#"{"a":true,"b":true,"c":true}"#).unwrap();
        let control = Control::unlimited();
        let object = Obj::<E>::new(&root, "", &["a", "b", "c"], &[], &control).unwrap();
        let count = |key| {
            let (control, seen) = probe(None);
            let object = Obj::<E> {
                pointer: object.pointer.clone(),
                entries: object.entries,
                control,
                error: std::marker::PhantomData,
            };
            assert!(object.get(key).unwrap().is_some());
            seen.get()
        };
        assert_eq!(count("c"), count("a") + 4);
        for at in 1..=count("c") {
            let (control, _) = probe(Some(at));
            let object = Obj::<E> {
                pointer: String::new(),
                entries: object.entries,
                control,
                error: std::marker::PhantomData,
            };
            assert!(matches!(object.get("c"), Err(CheckFailure::Stopped(_))));
        }
    }

    #[test]
    fn relative_path_segments_and_nat_metadata_share_the_control() {
        let count = |path: &str, span: &str| {
            let source = format!(r#"{{"source":"s","path":"{path}","span":{span}}}"#);
            let root = archsig_common::json::parse(source.as_bytes()).unwrap();
            let (control, seen) = probe(None);
            read_location::<E>(&root, "/location", &control).unwrap();
            seen.get()
        };
        assert_eq!(count("a/b/c", "[0,1]"), count("a", "[0,1]") + 4);
        let source = br#"{"source":"s","path":"a/b/c","span":[0,1]}"#;
        let root = archsig_common::json::parse(source).unwrap();
        for at in 1..=count("a/b/c", "[0,1]") {
            let (control, _) = probe(Some(at));
            assert!(matches!(
                read_location::<E>(&root, "/location", &control),
                Err(CheckFailure::Stopped(_))
            ));
        }
    }
}

#[cfg(test)]
mod required_identifier_priority_tests {
    use super::*;
    use crate::result::Signal;
    use archsig_common::control::CheckFailure;
    use std::{cell::Cell, rc::Rc};
    type E = CheckFailure<Box<Issue>>;

    #[test]
    fn first_or_later_invalid_character_yields_to_cancellation() {
        for (text, at) in [("!", 3), ("x!", 5)] {
            let probe = || {
                let seen = Rc::new(Cell::new(0));
                Control::new(move |point| {
                    if point == Checkpoint::ArchMapSchema {
                        seen.set(seen.get() + 1);
                    }
                    (seen.get() >= at).then_some(Signal::Term)
                })
            };
            let original = || syntax("/snapshots/0/id", format!("`{text}` is not a valid Id"));
            let control = probe();
            let result = identifier::<E>(text, true, &control, Some(&original));
            assert!(matches!(result, Err(CheckFailure::Stopped(Signal::Term))));
            let control = probe();
            assert!(matches!(
                is_id_controlled::<E>(text, &control),
                Err(CheckFailure::Stopped(_))
            ));
        }
    }
}
