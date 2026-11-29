//! ArchMap 候補原子 (`Snapshot.candidates`) の読み取り・検査（AC4）。

use super::schema::{Obj, RawCandidateRef, RawSnapshot, Rebases, as_string, qname, step, syntax};
use super::{Subject, issue, value};
use crate::definition::model::CheckedDefinitions;
use archsig_common::control::{CheckFailure, Checkpoint, Control};
use archsig_common::issue::{Code, Issue};
use archsig_common::json::{InputError, JNode};
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, Zero};
use std::collections::{HashMap, HashSet};

pub type RawCandidate<'a> = RawCandidateRef<'a>;

#[derive(Debug, PartialEq)]
pub struct CandidateAtom {
    pub id: String,
    pub subject: String,
    pub field: String,
    pub origin: String,
    pub value: value::Value,
    pub cost: Option<String>,
    pub pointer: String,
}

pub(super) fn read_candidates<'a, E: InputError>(
    items: &'a [JNode],
    ptr: &str,
    control: &Control,
) -> Result<Vec<RawCandidate<'a>>, E> {
    let mut result = Vec::with_capacity(items.len());
    let mut ids = HashSet::new();
    for (i, node) in items.iter().enumerate() {
        E::checkpoint(control, Checkpoint::ArchMapIteration)?;
        let p = format!("{ptr}/{i}");
        let o = Obj::<E>::new(
            node,
            &p,
            &["id", "subject", "field", "value", "origin"],
            &["cost"],
            control,
        )?;
        let id = o.id("id")?;
        if !ids.insert(id.clone()) {
            return Err(issue(
                Code::DuplicateId,
                &format!("{p}/id"),
                format!("duplicate candidate `{id}`"),
            )
            .into());
        }
        let field = o.string("field")?;
        qname::<E>(
            &field,
            control,
            Some(&|| {
                syntax(
                    &format!("{p}/field"),
                    "field must be a fully qualified name",
                )
            }),
        )?;
        let cost = match o.get("cost")? {
            Some((v, cp)) => {
                let raw = step::<E, _>(control, |_| as_string(v, &cp).map_err(E::from))?;
                if !is_valid_nonneg_cost(&raw) {
                    return Err(syntax(
                        &cp,
                        "candidate cost must be a nonnegative integer or reduced rational `p/q`",
                    )
                    .into());
                }
                Some(raw)
            }
            None => None,
        };
        result.push(RawCandidateRef {
            id,
            subject: o.id("subject")?,
            field,
            value: o.req("value")?.0,
            rebases: Rebases::default(),
            origin: o.id("origin")?,
            cost,
            pointer: p,
        });
    }
    Ok(result)
}

fn is_canonical_uint(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()) && (s == "0" || !s.starts_with('0'))
}

fn is_valid_nonneg_cost(raw: &str) -> bool {
    if raw != raw.trim() {
        return false;
    }
    if let Some((n_str, d_str)) = raw.split_once('/') {
        if !is_canonical_uint(n_str) || !is_canonical_uint(d_str) {
            return false;
        }
        let (Ok(n), Ok(d)) = (n_str.parse::<BigInt>(), d_str.parse::<BigInt>()) else {
            return false;
        };
        !n.is_negative()
            && d.is_positive()
            && ((n.is_zero() && d.is_one()) || (!n.is_zero() && n.gcd(&d).is_one()))
    } else {
        is_canonical_uint(raw)
    }
}

fn resolve_candidate_slot<'a, E: InputError>(
    snap: &RawSnapshot<'_>,
    c: &'a RawCandidate<'a>,
    atom_ids: &HashSet<&str>,
    subjects: &[Subject],
    index: &HashMap<String, usize>,
    seen_fact_origins: &mut HashSet<(usize, usize, &'a str)>,
    control: &Control,
) -> Result<Result<(usize, usize), Box<Issue>>, E> {
    if atom_ids.contains(c.id.as_str()) {
        return Ok(Err(issue(
            Code::DuplicateId,
            &format!("{}/id", c.pointer),
            format!(
                "candidate `{}` collides with Atom ID `{}` in snapshot `{}`",
                c.id, c.id, snap.id
            ),
        )));
    }
    let Some(&si) = index.get(&c.subject) else {
        return Ok(Err(issue(
            Code::Reference,
            &format!("{}/subject", c.pointer),
            format!("subject `{}` does not exist", c.subject),
        )));
    };
    let subject_ty = &subjects[si].ty;
    let mut field_index = None;
    for (i, field) in subjects[si].fields.iter().enumerate() {
        E::checkpoint(control, Checkpoint::ArchMapSchema)?;
        if field.name == c.field {
            field_index = Some(i);
            break;
        }
    }
    let Some(fi) = field_index else {
        return Ok(Err(issue(
            Code::Reference,
            &format!("{}/field", c.pointer),
            format!("`{subject_ty}` has no field `{}`", c.field),
        )));
    };
    if !seen_fact_origins.insert((si, fi, c.origin.as_str())) {
        return Ok(Err(issue(
            Code::DuplicateFact,
            &c.pointer,
            format!(
                "candidate field of `{}` named `{}` for origin `{}` is recorded twice",
                c.subject, c.field, c.origin
            ),
        )));
    }
    Ok(Ok((si, fi)))
}

pub(super) fn check_snapshot_candidates<E: InputError>(
    snap: &RawSnapshot<'_>,
    subjects: &[Subject],
    index: &HashMap<String, usize>,
    definitions: &CheckedDefinitions,
    roster: &value::Roster<'_>,
    control: &Control,
) -> Result<Vec<CandidateAtom>, E> {
    let atom_ids: HashSet<&str> = snap.atoms.iter().map(|a| a.id.as_str()).collect();
    let mut seen_fact_origins: HashSet<(usize, usize, &str)> = HashSet::new();
    let mut out = Vec::with_capacity(snap.candidates.len());
    for c in &snap.candidates {
        E::checkpoint(control, Checkpoint::ArchMapIteration)?;
        let (si, fi) = match resolve_candidate_slot::<E>(
            snap,
            c,
            &atom_ids,
            subjects,
            index,
            &mut seen_fact_origins,
            control,
        )? {
            Ok(pair) => pair,
            Err(iss) => return Err(E::from(iss)),
        };
        let vptr = format!("{}/value", c.pointer);
        let namespace = &definitions.declarations[subjects[si].ty.as_str()].namespace;
        let ty = &subjects[si].fields[fi].ty;
        let val = value::read_value_node::<E>(
            c.value,
            &c.rebases,
            ty,
            namespace,
            &vptr,
            definitions,
            roster,
            control,
        )?;
        out.push(CandidateAtom {
            id: c.id.clone(),
            subject: c.subject.clone(),
            field: c.field.clone(),
            origin: c.origin.clone(),
            value: val,
            cost: c.cost.clone(),
            pointer: c.pointer.clone(),
        });
        E::checkpoint(control, Checkpoint::ArchMapIteration)?;
    }
    Ok(out)
}

pub(super) fn check_snapshot_candidates_batch(
    snap: &RawSnapshot<'_>,
    subjects: &[Subject],
    index: &HashMap<String, usize>,
    definitions: &CheckedDefinitions,
    roster: &value::Roster<'_>,
    control: &Control,
    on_issue: &mut impl FnMut(Box<Issue>),
) -> Result<Vec<CandidateAtom>, archsig_common::control::Signal> {
    let atom_ids: HashSet<&str> = snap.atoms.iter().map(|a| a.id.as_str()).collect();
    let mut seen_fact_origins: HashSet<(usize, usize, &str)> = HashSet::new();
    let mut out = Vec::with_capacity(snap.candidates.len());
    for c in &snap.candidates {
        control.checkpoint(Checkpoint::ArchMapIteration)?;
        let slot = match resolve_candidate_slot::<CheckFailure<Box<Issue>>>(
            snap,
            c,
            &atom_ids,
            subjects,
            index,
            &mut seen_fact_origins,
            control,
        ) {
            Ok(Ok(pair)) => pair,
            Ok(Err(iss)) => {
                on_issue(iss);
                continue;
            }
            Err(CheckFailure::Stopped(s)) => return Err(s),
            Err(CheckFailure::Input(iss)) => {
                on_issue(iss);
                continue;
            }
        };
        let (si, fi) = slot;
        let vptr = format!("{}/value", c.pointer);
        let namespace = &definitions.declarations[subjects[si].ty.as_str()].namespace;
        let ty = &subjects[si].fields[fi].ty;
        match value::read_value_node::<CheckFailure<Box<Issue>>>(
            c.value,
            &c.rebases,
            ty,
            namespace,
            &vptr,
            definitions,
            roster,
            control,
        ) {
            Ok(val) => out.push(CandidateAtom {
                id: c.id.clone(),
                subject: c.subject.clone(),
                field: c.field.clone(),
                origin: c.origin.clone(),
                value: val,
                cost: c.cost.clone(),
                pointer: c.pointer.clone(),
            }),
            Err(CheckFailure::Stopped(s)) => return Err(s),
            Err(CheckFailure::Input(iss)) => on_issue(iss),
        }
        control.checkpoint(Checkpoint::ArchMapIteration)?;
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use crate::archmap::{ArchMapFailure, check_archmap};
    use crate::definition::check_definitions;
    use archsig_common::issue::Code;

    const DEF_SRC: &str = r#"{
        "format": "archsig.atom-definition/1",
        "semantics": "archsig/0.6.0",
        "vocabularies": [{
            "semantics": "archsig/0.6.0",
            "namespace": "M",
            "version": "1",
            "dependencies": [],
            "declarations": [
                {
                    "kind": "entity",
                    "name": "M.Node",
                    "meaning": "test node",
                    "parameters": [],
                    "fields": [{"name": "x", "type": "Z", "meaning": "coord x"}],
                    "alignments": []
                }
            ]
        }]
    }"#;

    fn defs_checked() -> crate::definition::model::CheckedDefinitions {
        check_definitions(&[("m.json", DEF_SRC.as_bytes())]).unwrap()
    }

    fn sample_doc(extra_snap_fields: &str) -> String {
        let defs = defs_checked();
        let digest = defs.vocabularies["M"].digest.clone();
        format!(
            r#"{{
                "format": "archsig.archmap/2",
                "semantics": "archsig/0.6.0",
                "vocabularies": [{{"namespace": "M", "version": "1", "digest": "{digest}"}}],
                "sources": [{{"id": "src1", "uri": "file://a.rs", "revision": "r1", "digest": "sha256:0000000000000000000000000000000000000000000000000000000000000000"}}],
                "origins": [
                    {{"id": "obs", "mode": "observed", "method": "static", "locations": [{{"source": "src1", "path": "a.rs"}}]}},
                    {{"id": "llm1", "mode": "proposed", "method": "llm", "kind": "llm_candidate", "locations": [], "note": "llm guess 1"}},
                    {{"id": "llm2", "mode": "proposed", "method": "llm", "kind": "llm_candidate", "locations": [], "note": "llm guess 2"}}
                ],
                "snapshots": [{{
                    "id": "s0",
                    "origin": "obs",
                    "subjects": [{{"id": "n0", "type": "M.Node", "origin": "obs"}}],
                    "atoms": [{{"id": "a0", "subject": "n0", "field": "M.Node.x", "value": "1", "origin": "obs"}}]
                    {extra_snap_fields}
                }}]
            }}"#
        )
    }

    #[test]
    fn model_digest_unchanged_when_candidates_omitted_or_empty() {
        let defs = defs_checked();
        let d_omitted = check_archmap(sample_doc("").as_bytes(), &defs).unwrap();
        let d_empty = check_archmap(sample_doc(r#", "candidates": []"#).as_bytes(), &defs).unwrap();
        assert_eq!(d_omitted.model_digest(), d_empty.model_digest());
        assert!(d_omitted.candidates("s0").is_empty());
    }

    #[test]
    fn candidates_allow_multiple_origins_per_slot_and_canonicalize_order() {
        let defs = defs_checked();
        let a = sample_doc(
            r#", "candidates": [
                {"id": "c1", "subject": "n0", "field": "M.Node.x", "value": "2", "origin": "llm1", "cost": "1"},
                {"id": "c2", "subject": "n0", "field": "M.Node.x", "value": "3", "origin": "llm2", "cost": "2"}
            ]"#,
        );
        let b = sample_doc(
            r#", "candidates": [
                {"id": "c2", "subject": "n0", "field": "M.Node.x", "value": "3", "origin": "llm2", "cost": "2"},
                {"id": "c1", "subject": "n0", "field": "M.Node.x", "value": "2", "origin": "llm1", "cost": "1"}
            ]"#,
        );
        let ca = check_archmap(a.as_bytes(), &defs).unwrap();
        let cb = check_archmap(b.as_bytes(), &defs).unwrap();
        assert_eq!(ca.model_digest(), cb.model_digest());
        let c_omitted = check_archmap(sample_doc("").as_bytes(), &defs).unwrap();
        assert_ne!(ca.model_digest(), c_omitted.model_digest());
        assert_eq!(ca.candidates("s0").len(), 2);
    }

    #[test]
    fn duplicate_subject_field_origin_and_atom_id_collision_fail() {
        let defs = defs_checked();
        let dup_origin = sample_doc(
            r#", "candidates": [
                {"id": "c1", "subject": "n0", "field": "M.Node.x", "value": "2", "origin": "llm1"},
                {"id": "c2", "subject": "n0", "field": "M.Node.x", "value": "3", "origin": "llm1"}
            ]"#,
        );
        let err: ArchMapFailure = check_archmap(dup_origin.as_bytes(), &defs).unwrap_err();
        assert_eq!(err.issue.code, Code::DuplicateFact);

        let atom_collision = sample_doc(
            r#", "candidates": [
                {"id": "a0", "subject": "n0", "field": "M.Node.x", "value": "2", "origin": "llm1"}
            ]"#,
        );
        let err2 = check_archmap(atom_collision.as_bytes(), &defs).unwrap_err();
        assert_eq!(err2.issue.code, Code::DuplicateId);
    }

    #[test]
    fn delta_snapshot_inherits_rebases_and_removes_candidates() {
        let defs = defs_checked();
        let digest = defs.vocabularies["M"].digest.clone();
        let doc = format!(
            r#"{{
                "format": "archsig.archmap/2",
                "semantics": "archsig/0.6.0",
                "vocabularies": [{{"namespace": "M", "version": "1", "digest": "{digest}"}}],
                "sources": [],
                "origins": [
                    {{"id": "spec", "mode": "specification", "method": "human", "locations": [], "note": "s"}},
                    {{"id": "llm1", "mode": "proposed", "method": "llm", "kind": "llm_candidate", "locations": [], "note": "c1"}},
                    {{"id": "llm2", "mode": "proposed", "method": "llm", "kind": "llm_candidate", "locations": [], "note": "c2"}}
                ],
                "snapshots": [
                    {{
                        "id": "s0",
                        "origin": "spec",
                        "subjects": [{{"id": "n0", "type": "M.Node", "origin": "spec"}}],
                        "atoms": [],
                        "candidates": [
                            {{"id": "c1", "subject": "n0", "field": "M.Node.x", "value": "2", "origin": "llm1"}},
                            {{"id": "c2", "subject": "n0", "field": "M.Node.x", "value": "3", "origin": "llm2"}}
                        ]
                    }},
                    {{
                        "id": "s1",
                        "origin": "spec",
                        "base": "s0",
                        "candidates": {{
                            "remove": ["c2"],
                            "put": [{{"id": "c3", "subject": "n0", "field": "M.Node.x", "value": "4", "origin": "llm2"}}]
                        }}
                    }}
                ]
            }}"#
        );
        let checked = check_archmap(doc.as_bytes(), &defs).unwrap();
        assert_eq!(checked.candidates("s0").len(), 2);
        let s1_cands: Vec<&str> = checked
            .candidates("s1")
            .iter()
            .map(|c| c.id.as_str())
            .collect();
        assert_eq!(s1_cands, vec!["c1", "c3"]);
    }

    #[test]
    fn candidate_cost_requires_canonical_nonneg_int_or_reduced_rational() {
        let defs = defs_checked();
        for bad in ["-0", "+1", "001", " 1", "1 ", "1/02", "2/4", "-1/2", "1/0"] {
            let doc = sample_doc(&format!(
                r#", "candidates": [{{"id": "c1", "subject": "n0", "field": "M.Node.x", "value": "2", "origin": "llm1", "cost": "{bad}"}}]"#
            ));
            let err = check_archmap(doc.as_bytes(), &defs).unwrap_err();
            assert_eq!(err.issue.code, Code::Syntax, "expected Syntax for `{bad}`");
        }
        for ok in ["0", "1", "42", "3/2", "0/1"] {
            let doc = sample_doc(&format!(
                r#", "candidates": [{{"id": "c1", "subject": "n0", "field": "M.Node.x", "value": "2", "origin": "llm1", "cost": "{ok}"}}]"#
            ));
            assert!(
                check_archmap(doc.as_bytes(), &defs).is_ok(),
                "expected Ok for `{ok}`"
            );
        }
    }
}
