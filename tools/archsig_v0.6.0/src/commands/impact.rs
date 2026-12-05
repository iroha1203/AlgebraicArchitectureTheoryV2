//! 無効化錐による差分影響分析（`archsig impact`・AAT 第19章 19.2 / AC4）。

use super::impact_graph::{
    CoordUniverse, Hypergraph, build_coord_universe, collect_law_hyperedges,
};
use super::impact_questions::{classify_questions, parse_impact_questions};
use super::{CommandOutput, evidence_all, stopped};
use crate::cli::{ImpactArgs, emit_progress};
use crate::run::{Signals, output};
use archsig_common::canonical::{Json, JsonObject};
use archsig_common::control::{Checkpoint, Control};
use archsig_input::input::{CheckedInputs, InputSources, InputStatus, check_inputs};
use archsig_input::result::{ResultIssue, Status};
use archsig_shigure::bridge::parse_z_lit;
use archsig_shigure::ir::provenance::{MathClause, OriginKind, Provenance, SourceRef};
use archsig_shigure::ir::revision::{
    CheckedRevisionTask, RevisionConstraintSpec, RevisionCoordSpec, RevisionKind,
    RevisionPredicate, RevisionSideSpec, RevisionTaskSpec,
};
use archsig_shigure::ir::term::{CoeffDomain, ScalarLit};
use archsig_shigure::solver::solve_revision_task;
use std::collections::{BTreeMap, BTreeSet, HashSet, VecDeque};

pub fn execute(
    args: &ImpactArgs,
    max_file_bytes: u64,
    signals: &mut dyn Signals,
    control: &Control,
) -> Result<CommandOutput, crate::run::Outcome> {
    emit_progress(&format!(
        "impact: reading {} atom definition(s), law, and archmap",
        args.atom_definitions.len()
    ));
    let mut def_bytes = Vec::with_capacity(args.atom_definitions.len());
    for (idx, path) in args.atom_definitions.iter().enumerate() {
        def_bytes.push((
            format!("definition{idx}"),
            super::read_bounded(path, max_file_bytes, signals)?,
        ));
    }
    let law_bytes = super::read_bounded(&args.law, max_file_bytes, signals)?;
    let map_bytes = super::read_bounded(&args.archmap, max_file_bytes, signals)?;

    let parsed_questions = parse_impact_questions(&args.asks, signals, control)?;

    emit_progress("impact: validating inputs");
    let sources = InputSources::from_bytes(
        def_bytes.into_iter().map(|(_, b)| b).collect(),
        law_bytes,
        map_bytes,
    );
    let checked = check_inputs(sources, control).map_err(|failure| {
        let (status, code) = match failure.status() {
            InputStatus::Invalid => (Status::Invalid, 65),
            InputStatus::Unsupported => (Status::Unsupported, 69),
            InputStatus::Interrupted => (Status::Interrupted, 75),
            InputStatus::Error => (Status::Error, 70),
        };
        let mut outcome = output::notify(
            signals,
            status,
            code,
            control.stop_reason(),
            failure.issues().to_vec(),
        );
        crate::run::diagnostics::decorate_outcome_with_sources(&mut outcome, failure.sources());
        outcome
    })?;

    emit_progress(&format!(
        "impact: checking repository freshness under {}",
        args.root.display()
    ));
    let freshness = evidence_all::check_repo_freshness_from_checked_without_lines(
        checked.archmap(),
        &args.root,
        &args.sources,
        max_file_bytes,
        control,
        crate::cli::active_jobs(),
    )
    .map_err(|iss| {
        if let ResultIssue::Cancelled(sig) = iss.as_ref() {
            return output::notify(
                signals,
                Status::Interrupted,
                archsig_input::result::exit_code(Status::Interrupted, Some(*sig), &[]),
                control.stop_reason().or(Some(*sig)),
                vec![iss.wire()],
            );
        }
        let code = match iss.as_ref() {
            ResultIssue::Io { .. } => 74,
            ResultIssue::Usage { .. } => 64,
            _ => 65,
        };
        let status = if code == 74 {
            Status::Error
        } else {
            Status::Invalid
        };
        output::notify(
            signals,
            status,
            code,
            control.stop_reason(),
            vec![iss.wire()],
        )
    })?;

    let mut atom_status_by_coord: BTreeMap<String, (&str, Option<String>)> = BTreeMap::new();
    for atom in &freshness.observed_atoms {
        atom_status_by_coord.insert(atom.coord_key(), (atom.status, Some(atom.atom.clone())));
    }

    let coord_universe = build_coord_universe(checked.archmap(), &atom_status_by_coord);
    let delta_coords = freshness.stale_coord_keys();
    let hypergraph = collect_law_hyperedges(&checked, &coord_universe);

    emit_progress(&format!(
        "impact: solving Ch.19.2 Cone(Delta) over {} coord(s) and {} hyperedge(s)",
        coord_universe.len(),
        hypergraph.edges.len()
    ));
    let (cone_coords, outside_coords, outside_proj_eq) = compute_cone_via_revision(
        &coord_universe,
        &delta_coords,
        &hypergraph,
        signals,
        control,
    )?;

    let mut in_cone = vec![false; coord_universe.len()];
    for c in &cone_coords {
        if let Some(cid) = coord_universe.id_of(c) {
            in_cone[cid] = true;
        }
    }
    let mut is_delta = vec![false; coord_universe.len()];
    let mut delta_ids = Vec::with_capacity(delta_coords.len());
    for c in &delta_coords {
        if let Some(cid) = coord_universe.id_of(c) {
            is_delta[cid] = true;
            delta_ids.push(cid);
        }
    }

    let cone_reasons = trace_cone_reasons(&coord_universe, &delta_ids, &in_cone, &hypergraph);

    let mut affected_atoms = Vec::new();
    let mut unaffected_atoms = Vec::new();
    for (cid, entry) in coord_universe.entries().iter().enumerate() {
        let coord = &entry.key;
        let meta = &entry.meta;
        let mut obj = JsonObject::from([
            ("coord".into(), Json::str(coord)),
            ("snapshot".into(), Json::str(&meta.snapshot)),
            ("subject".into(), Json::str(&meta.subject)),
            ("subject_type".into(), Json::str(&meta.subject_ty)),
            ("field".into(), Json::str(&meta.field)),
            ("known".into(), Json::Bool(meta.known)),
            ("freshness_status".into(), Json::str(meta.stale_status)),
        ]);
        if let Some(aid) = &meta.atom_id {
            obj.insert("atom".into(), Json::str(aid));
        }
        if let Some(oid) = &meta.origin_id {
            obj.insert("origin".into(), Json::str(oid));
        }
        if in_cone[cid] {
            let reasons = &cone_reasons[cid];
            obj.insert("in_cone".into(), Json::Bool(true));
            obj.insert("direct_stale".into(), Json::Bool(is_delta[cid]));
            obj.insert(
                "reasons".into(),
                Json::Arr(reasons.iter().map(Json::str).collect()),
            );
            affected_atoms.push(Json::Obj(obj));
        } else {
            obj.insert("in_cone".into(), Json::Bool(false));
            unaffected_atoms.push(Json::Obj(obj));
        }
    }

    let decls = classify_declarations(
        &checked,
        &coord_universe,
        &delta_coords,
        &in_cone,
        &hypergraph,
    );
    let affected_laws = decls.affected;
    let unaffected_laws = decls.unaffected;

    let (affected_questions, unaffected_questions) = classify_questions(
        &parsed_questions,
        &checked,
        &delta_coords,
        &cone_coords,
        &decls.affected_names,
        &decls.affected_readings,
        &decls.known_decls,
    );

    let delta_json: Vec<Json> = delta_coords
        .iter()
        .map(|coord| {
            let meta = coord_universe.get_meta(coord);
            let mut obj = JsonObject::from([("coord".into(), Json::str(coord))]);
            if let Some(m) = meta {
                obj.insert("snapshot".into(), Json::str(&m.snapshot));
                obj.insert("subject".into(), Json::str(&m.subject));
                obj.insert("field".into(), Json::str(&m.field));
                obj.insert("status".into(), Json::str(m.stale_status));
                if let Some(aid) = &m.atom_id {
                    obj.insert("atom".into(), Json::str(aid));
                }
            }
            Json::Obj(obj)
        })
        .collect();

    let mut counts = JsonObject::from([
        (
            "universe_coords".into(),
            Json::Nat(coord_universe.len() as u64),
        ),
        ("delta".into(), Json::Nat(delta_coords.len() as u64)),
        ("cone".into(), Json::Nat(cone_coords.len() as u64)),
        (
            "outside_cone".into(),
            Json::Nat(outside_coords.len() as u64),
        ),
        (
            "affected_laws".into(),
            Json::Nat(affected_laws.len() as u64),
        ),
        (
            "unaffected_laws".into(),
            Json::Nat(unaffected_laws.len() as u64),
        ),
    ]);
    if !parsed_questions.is_empty() {
        counts.insert(
            "affected_questions".into(),
            Json::Nat(affected_questions.len() as u64),
        );
        counts.insert(
            "unaffected_questions".into(),
            Json::Nat(unaffected_questions.len() as u64),
        );
    }

    let json = Json::obj([
        ("format", Json::str("archsig.impact/1")),
        ("root", Json::str(args.root.to_string_lossy().as_ref())),
        ("has_impact", Json::Bool(!delta_coords.is_empty())),
        (
            "freshness",
            Json::obj([
                ("all_fresh", Json::Bool(freshness.all_fresh)),
                ("sources", Json::Nat(freshness.sources.len() as u64)),
                (
                    "observed_atoms",
                    Json::Nat(freshness.observed_atoms.len() as u64),
                ),
                (
                    "stale_atoms",
                    Json::Nat(
                        freshness
                            .observed_atoms
                            .iter()
                            .filter(|a| a.status != "matched")
                            .count() as u64,
                    ),
                ),
            ]),
        ),
        ("counts", Json::Obj(counts)),
        ("delta", Json::Arr(delta_json)),
        (
            "invalidation_cone",
            Json::Arr(cone_coords.iter().map(Json::str).collect()),
        ),
        (
            "outside_cone_coords",
            Json::Arr(outside_coords.iter().map(Json::str).collect()),
        ),
        (
            "affected",
            Json::obj([
                ("atoms", Json::Arr(affected_atoms)),
                ("laws", Json::Arr(affected_laws)),
                ("questions", Json::Arr(affected_questions)),
            ]),
        ),
        (
            "unaffected",
            Json::obj([
                ("atoms", Json::Arr(unaffected_atoms)),
                ("laws", Json::Arr(unaffected_laws)),
                ("questions", Json::Arr(unaffected_questions)),
            ]),
        ),
        ("provenance", {
            let mut prov_obj = JsonObject::from([(
                "clauses".into(),
                Json::Arr(vec![Json::str(MathClause::AatCh19Thm19Dot4.stable_id())]),
            )]);
            if let Some(b) = outside_proj_eq {
                prov_obj.insert("outside_projection_equal".into(), Json::Bool(b));
            }
            Json::Obj(prov_obj)
        }),
    ]);

    Ok(CommandOutput { json, exit_code: 0 })
}

type ConeComputation = (BTreeSet<String>, BTreeSet<String>, Option<bool>);

fn compute_cone_via_revision(
    coord_universe: &CoordUniverse,
    delta_coords: &BTreeSet<String>,
    hypergraph: &Hypergraph,
    signals: &mut dyn Signals,
    control: &Control,
) -> Result<ConeComputation, crate::run::Outcome> {
    if coord_universe.is_empty() {
        return Ok((BTreeSet::new(), BTreeSet::new(), None));
    }
    if let Err(sig) = control.checkpoint(Checkpoint::Work) {
        return Err(stopped(signals, sig));
    }

    let zero = parse_z_lit("0").expect("zero literal");
    let coords: Vec<RevisionCoordSpec> = coord_universe
        .entries()
        .iter()
        .map(|entry| RevisionCoordSpec {
            id: entry.key.clone(),
            domain_values: vec![zero.clone()],
        })
        .collect();
    let assign_all: BTreeMap<String, ScalarLit> = coord_universe
        .entries()
        .iter()
        .map(|entry| (entry.key.clone(), zero.clone()))
        .collect();

    // 同一の CoordId 列を持つ重複超辺を文字列化前に除外する。
    let mut seen_supports: HashSet<&[usize]> = HashSet::new();
    let mut shared_constraints = Vec::new();
    for (idx, edge) in hypergraph.edges.iter().enumerate() {
        if edge.coords.len() < 2 {
            continue;
        }
        if !seen_supports.insert(edge.coords.as_slice()) {
            continue;
        }
        let sup: Vec<String> = edge
            .coords
            .iter()
            .map(|&cid| coord_universe.key(cid).to_owned())
            .collect();
        let tuple = vec![zero.clone(); sup.len()];
        let decl_name = &hypergraph.decls[edge.decl_idx].name;
        shared_constraints.push(RevisionConstraintSpec {
            id: format!("edge_{idx}_{decl_name}"),
            support: sup.clone(),
            predicate: RevisionPredicate::AllowedTuples {
                coords: sup,
                tuples: vec![tuple],
            },
        });
    }

    let prov = Provenance::new(
        vec![
            SourceRef::new("law", OriginKind::HumanAdopted),
            SourceRef::new("archmap", OriginKind::RuntimeObservation),
        ],
        vec![],
    );
    let task_spec = RevisionTaskSpec {
        name: "archsig_impact_cone".to_owned(),
        kind: RevisionKind::Span,
        coeff_domain: CoeffDomain::Z,
        coords,
        shared_constraints,
        before: RevisionSideSpec {
            assignments: assign_all.clone(),
            extra_constraints: vec![],
        },
        after: RevisionSideSpec {
            assignments: assign_all,
            extra_constraints: vec![],
        },
        explicit_delta_coords: delta_coords.iter().cloned().collect(),
        probes: vec![],
        snf_spec: None,
        max_completions: 0,
        provenance: prov,
        undeclared_unobserved_slots: vec![],
    };
    let checked_rev = CheckedRevisionTask::validate(task_spec).map_err(|err| {
        output::notify(
            signals,
            Status::Error,
            70,
            control.stop_reason(),
            vec![
                ResultIssue::Internal {
                    operation: "impact".to_owned(),
                    message: format!("failed to build Ch.19.2 revision task: {err:?}"),
                }
                .wire(),
            ],
        )
    })?;
    let outcome = archsig_shigure::control::with_active_control(control, || {
        solve_revision_task(&checked_rev)
    });
    if let Some(sig) = control.stop_reason() {
        return Err(output::notify(
            signals,
            Status::Interrupted,
            archsig_input::result::exit_code(Status::Interrupted, Some(sig), &[]),
            Some(sig),
            vec![sig.issue()],
        ));
    }
    let rev_detail = outcome.revision.ok_or_else(|| {
        output::notify(
            signals,
            Status::Error,
            70,
            control.stop_reason(),
            vec![
                ResultIssue::Internal {
                    operation: "impact".to_owned(),
                    message: format!(
                        "Ch.19.2 solver did not return revision detail: {:?}",
                        outcome.verdict
                    ),
                }
                .wire(),
            ],
        )
    })?;
    // 単一 snapshot の構造的な錐閉包では前後値比較を行わないため `outside_projection_equal` は返さない。
    Ok((
        rev_detail.invalidation_cone.into_iter().collect(),
        rev_detail.outside_cone_coords.into_iter().collect(),
        None,
    ))
}

fn trace_cone_reasons(
    coord_universe: &CoordUniverse,
    delta_ids: &[usize],
    in_cone: &[bool],
    hypergraph: &Hypergraph,
) -> Vec<Vec<String>> {
    let n = coord_universe.len();
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (edge_idx, edge) in hypergraph.edges.iter().enumerate() {
        if edge.coords.len() < 2 {
            continue;
        }
        for &cid in &edge.coords {
            if in_cone[cid] {
                adj[cid].push(edge_idx);
            }
        }
    }

    let mut visited = vec![false; n];
    let mut visited_edge = vec![false; hypergraph.edges.len()];
    let mut is_delta = vec![false; n];
    let mut seen_decl: Vec<HashSet<usize>> = vec![HashSet::new(); n];
    let mut coupled_by_coord: Vec<Vec<(usize, usize)>> = vec![Vec::new(); n];
    let mut queue: VecDeque<usize> = VecDeque::with_capacity(delta_ids.len());

    for &cid in delta_ids {
        is_delta[cid] = true;
        if !visited[cid] {
            visited[cid] = true;
            queue.push_back(cid);
        }
    }
    while let Some(curr) = queue.pop_front() {
        for &edge_idx in &adj[curr] {
            if visited_edge[edge_idx] {
                continue;
            }
            visited_edge[edge_idx] = true;
            let edge = &hypergraph.edges[edge_idx];
            for &nbr in &edge.coords {
                if nbr == curr || !in_cone[nbr] {
                    continue;
                }
                if seen_decl[nbr].insert(edge.decl_idx) {
                    coupled_by_coord[nbr].push((edge.decl_idx, curr));
                }
                if !visited[nbr] {
                    visited[nbr] = true;
                    queue.push_back(nbr);
                }
            }
        }
    }

    let mut out = vec![Vec::new(); n];
    for cid in 0..n {
        if !in_cone[cid] {
            continue;
        }
        let mut set: BTreeSet<String> = BTreeSet::new();
        if is_delta[cid] {
            set.insert("stale observed source".to_owned());
        }
        let pairs = &mut coupled_by_coord[cid];
        pairs.sort_unstable();
        pairs.dedup();
        for &(decl_idx, src) in pairs.iter() {
            let decl = &hypergraph.decls[decl_idx];
            set.insert(format!(
                "coupled via {} ({}) with {}",
                decl.name,
                decl.kind,
                coord_universe.key(src)
            ));
        }
        out[cid] = set.into_iter().collect();
    }
    out
}

struct DeclClassification {
    affected: Vec<Json>,
    unaffected: Vec<Json>,
    affected_names: BTreeSet<String>,
    affected_readings: BTreeSet<String>,
    known_decls: BTreeSet<String>,
}

fn classify_declarations(
    checked: &CheckedInputs,
    coord_universe: &CoordUniverse,
    delta_coords: &BTreeSet<String>,
    in_cone: &[bool],
    hypergraph: &Hypergraph,
) -> DeclClassification {
    let has_stale = !delta_coords.is_empty();
    let mut coords_by_decl: BTreeMap<&str, (&'static str, &str, Vec<usize>, bool)> =
        BTreeMap::new();
    for edge in &hypergraph.edges {
        let decl = &hypergraph.decls[edge.decl_idx];
        let entry = coords_by_decl
            .entry(decl.name.as_str())
            .or_insert_with(|| (decl.kind, decl.reading.as_str(), Vec::new(), false));
        entry.2.extend_from_slice(&edge.coords);
        entry.3 |= decl.unbounded_fail_closed;
    }

    let mut affected_names = BTreeSet::new();
    let mut affected_readings = BTreeSet::new();
    for (&name, (_, reading, coords, fail_closed)) in &mut coords_by_decl {
        coords.sort_unstable();
        coords.dedup();
        if coords.iter().any(|&cid| in_cone[cid]) || (has_stale && *fail_closed) {
            affected_names.insert(name.to_owned());
            affected_readings.insert((*reading).to_owned());
        }
    }
    // 依存する宣言にも伝播する。
    loop {
        let mut changed = false;
        for info in checked.law().infos() {
            if !affected_names.contains(&info.name)
                && info.dependencies.iter().any(|d| affected_names.contains(d))
            {
                affected_names.insert(info.name.clone());
                if let Some((r, _)) = info.name.rsplit_once('.') {
                    affected_readings.insert(r.to_owned());
                }
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    let mut affected = Vec::new();
    let mut unaffected = Vec::new();
    let mut known_decls = BTreeSet::new();
    for (name, (kind, reading, coords, fail_closed)) in coords_by_decl {
        known_decls.insert(name.to_owned());
        let touching: Vec<Json> = coords
            .iter()
            .copied()
            .filter(|&cid| in_cone[cid])
            .map(|cid| Json::str(coord_universe.key(cid)))
            .collect();
        let entry = Json::obj([
            ("name", Json::str(name)),
            ("kind", Json::str(kind)),
            ("reading", Json::str(reading)),
            (
                "coords",
                Json::Arr(
                    coords
                        .iter()
                        .map(|&cid| Json::str(coord_universe.key(cid)))
                        .collect(),
                ),
            ),
            ("touching_cone_coords", Json::Arr(touching)),
            ("fail_closed", Json::Bool(has_stale && fail_closed)),
        ]);
        if affected_names.contains(name) {
            affected.push(entry);
        } else {
            unaffected.push(entry);
        }
    }
    DeclClassification {
        affected,
        unaffected,
        affected_names,
        affected_readings,
        known_decls,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::commands::impact_graph::{CoordMeta, DeclMeta, LawEdge};

    #[test]
    fn trace_cone_reasons_indexed_bfs_dedups_and_isolates_outside_coords() {
        let mk_meta = |f: &str| CoordMeta {
            snapshot: "s0".to_owned(),
            subject: "a".to_owned(),
            subject_ty: "Demo.Item".to_owned(),
            field: f.to_owned(),
            atom_id: None,
            origin_id: None,
            known: true,
            stale_status: "matched",
        };
        let universe = CoordUniverse::from_entries_for_test(vec![
            ("s0:a:f0".to_owned(), mk_meta("f0")),
            ("s0:a:f1".to_owned(), mk_meta("f1")),
            ("s0:a:f2".to_owned(), mk_meta("f2")),
            ("s0:b:f3".to_owned(), mk_meta("f3")),
        ]);
        let hypergraph = Hypergraph {
            decls: vec![
                DeclMeta {
                    name: "R.law_a".to_owned(),
                    kind: "law",
                    reading: "R".to_owned(),
                    unbounded_fail_closed: false,
                },
                DeclMeta {
                    name: "R.law_b".to_owned(),
                    kind: "law",
                    reading: "R".to_owned(),
                    unbounded_fail_closed: false,
                },
            ],
            edges: vec![
                // 同一宣言からの重複辺 (0, 1)
                LawEdge {
                    decl_idx: 0,
                    coords: vec![0, 1],
                },
                LawEdge {
                    decl_idx: 0,
                    coords: vec![0, 1],
                },
                // 次ホップ (1, 2)
                LawEdge {
                    decl_idx: 1,
                    coords: vec![1, 2],
                },
                // 錐外座標 3 を含む単座標辺
                LawEdge {
                    decl_idx: 1,
                    coords: vec![3],
                },
            ],
        };
        let in_cone = vec![true, true, true, false];
        let reasons = trace_cone_reasons(&universe, &[0], &in_cone, &hypergraph);
        assert_eq!(reasons[0], vec!["stale observed source".to_owned()]);
        assert_eq!(
            reasons[1],
            vec!["coupled via R.law_a (law) with s0:a:f0".to_owned()]
        );
        assert_eq!(
            reasons[2],
            vec!["coupled via R.law_b (law) with s0:a:f1".to_owned()]
        );
        assert!(reasons[3].is_empty());
    }

    #[test]
    fn trace_cone_reasons_scales_linearly_on_large_hyperedge() {
        let count = 500;
        let entries: Vec<_> = (0..count)
            .map(|i| {
                let subj = format!("s{i:04}");
                (
                    format!("s0:{subj}:f0"),
                    CoordMeta {
                        snapshot: "s0".to_owned(),
                        subject: subj,
                        subject_ty: "Demo.Item".to_owned(),
                        field: "f0".to_owned(),
                        atom_id: None,
                        origin_id: None,
                        known: true,
                        stale_status: "matched",
                    },
                )
            })
            .collect();
        let universe = CoordUniverse::from_entries_for_test(entries);
        let hypergraph = Hypergraph {
            decls: vec![DeclMeta {
                name: "R.big".to_owned(),
                kind: "law",
                reading: "R".to_owned(),
                unbounded_fail_closed: true,
            }],
            edges: vec![LawEdge {
                decl_idx: 0,
                coords: (0..count).collect(),
            }],
        };
        let in_cone = vec![true; count];
        let reasons = trace_cone_reasons(&universe, &[0], &in_cone, &hypergraph);
        assert_eq!(reasons[0], vec!["stale observed source".to_owned()]);
        for r in &reasons[1..] {
            assert_eq!(r, &vec!["coupled via R.big (law) with s0:s0000:f0".to_owned()]);
        }
    }
}
