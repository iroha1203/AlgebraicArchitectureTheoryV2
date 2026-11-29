//! 無効化錐による差分影響分析（`archsig impact`・AAT 第19章 19.2 / AC4）。

use super::impact_graph::{CoordMeta, LawEdge, build_coord_universe, collect_law_hyperedges};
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
use std::collections::{BTreeMap, BTreeSet, VecDeque};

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
        map_bytes.clone(),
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
    let map_jnode = archsig_common::json::parse_with_max_depth(
        &map_bytes,
        archsig_common::limits::DEFAULT_MAX_JSON_DEPTH,
    )
    .map_err(|iss| {
        output::notify(
            signals,
            Status::Invalid,
            65,
            control.stop_reason(),
            vec![ResultIssue::Input(*iss).wire()],
        )
    })?;
    let freshness = evidence_all::check_repo_freshness(
        &map_jnode,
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
    let hyperedges = collect_law_hyperedges(&checked, &coord_universe);

    emit_progress(&format!(
        "impact: solving Ch.19.2 Cone(Delta) over {} coord(s) and {} hyperedge(s)",
        coord_universe.len(),
        hyperedges.len()
    ));
    let (cone_coords, outside_coords, outside_proj_eq) = compute_cone_via_revision(
        &coord_universe,
        &delta_coords,
        &hyperedges,
        signals,
        control,
    )?;

    let cone_reasons = trace_cone_reasons(&delta_coords, &cone_coords, &hyperedges);

    let mut affected_atoms = Vec::new();
    let mut unaffected_atoms = Vec::new();
    for (coord, meta) in &coord_universe {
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
        if cone_coords.contains(coord) {
            let reasons = cone_reasons.get(coord).cloned().unwrap_or_default();
            obj.insert("in_cone".into(), Json::Bool(true));
            obj.insert(
                "direct_stale".into(),
                Json::Bool(delta_coords.contains(coord)),
            );
            obj.insert(
                "reasons".into(),
                Json::Arr(reasons.into_iter().map(Json::str).collect()),
            );
            affected_atoms.push(Json::Obj(obj));
        } else {
            obj.insert("in_cone".into(), Json::Bool(false));
            unaffected_atoms.push(Json::Obj(obj));
        }
    }

    let decls = classify_declarations(&checked, &delta_coords, &cone_coords, &hyperedges);
    let affected_laws = decls.affected;
    let unaffected_laws = decls.unaffected;

    let (affected_questions, unaffected_questions) = classify_questions(
        &parsed_questions,
        &checked,
        &delta_coords,
        &cone_coords,
        &decls.affected_names,
        &decls.affected_readings,
        &decls.decl_coords,
    );

    let delta_json: Vec<Json> = delta_coords
        .iter()
        .map(|coord| {
            let meta = coord_universe.get(coord);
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
    coord_universe: &BTreeMap<String, CoordMeta>,
    delta_coords: &BTreeSet<String>,
    hyperedges: &[LawEdge],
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
        .keys()
        .map(|k| RevisionCoordSpec {
            id: k.clone(),
            domain_values: vec![zero.clone()],
        })
        .collect();
    let assign_all: BTreeMap<String, ScalarLit> = coord_universe
        .keys()
        .map(|k| (k.clone(), zero.clone()))
        .collect();

    let mut seen_supports: BTreeSet<Vec<String>> = BTreeSet::new();
    let mut shared_constraints = Vec::new();
    for (idx, edge) in hyperedges.iter().enumerate() {
        if edge.coords.len() < 2 {
            continue;
        }
        let sup: Vec<String> = edge.coords.iter().cloned().collect();
        if !seen_supports.insert(sup.clone()) {
            continue;
        }
        let tuple = vec![zero.clone(); sup.len()];
        shared_constraints.push(RevisionConstraintSpec {
            id: format!("edge_{idx}_{}", edge.name),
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
    delta_coords: &BTreeSet<String>,
    cone_coords: &BTreeSet<String>,
    hyperedges: &[LawEdge],
) -> BTreeMap<String, Vec<String>> {
    let mut reasons: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut queue: VecDeque<String> = VecDeque::new();
    let mut visited: BTreeSet<String> = BTreeSet::new();

    for c in delta_coords {
        reasons
            .entry(c.clone())
            .or_default()
            .insert("stale observed source".to_owned());
        visited.insert(c.clone());
        queue.push_back(c.clone());
    }
    while let Some(curr) = queue.pop_front() {
        for edge in hyperedges {
            if !edge.coords.contains(&curr) {
                continue;
            }
            for nbr in &edge.coords {
                if nbr == &curr || !cone_coords.contains(nbr) {
                    continue;
                }
                reasons.entry(nbr.clone()).or_default().insert(format!(
                    "coupled via {} ({}) with {}",
                    edge.name, edge.kind, curr
                ));
                if visited.insert(nbr.clone()) {
                    queue.push_back(nbr.clone());
                }
            }
        }
    }
    reasons
        .into_iter()
        .map(|(k, s)| (k, s.into_iter().collect()))
        .collect()
}

struct DeclClassification {
    affected: Vec<Json>,
    unaffected: Vec<Json>,
    affected_names: BTreeSet<String>,
    affected_readings: BTreeSet<String>,
    decl_coords: BTreeMap<String, BTreeSet<String>>,
}

fn classify_declarations(
    checked: &CheckedInputs,
    delta_coords: &BTreeSet<String>,
    cone_coords: &BTreeSet<String>,
    hyperedges: &[LawEdge],
) -> DeclClassification {
    let has_stale = !delta_coords.is_empty();
    let mut coords_by_decl: BTreeMap<String, (&'static str, String, BTreeSet<String>, bool)> =
        BTreeMap::new();
    for edge in hyperedges {
        let entry = coords_by_decl
            .entry(edge.name.clone())
            .or_insert_with(|| (edge.kind, edge.reading.clone(), BTreeSet::new(), false));
        entry.2.extend(edge.coords.iter().cloned());
        entry.3 |= edge.unbounded_fail_closed;
    }

    let mut affected_names = BTreeSet::new();
    let mut affected_readings = BTreeSet::new();
    for (name, (_, reading, coords, fail_closed)) in &coords_by_decl {
        if coords.iter().any(|c| cone_coords.contains(c)) || (has_stale && *fail_closed) {
            affected_names.insert(name.clone());
            affected_readings.insert(reading.clone());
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
    let mut decl_coords_out = BTreeMap::new();
    for (name, (kind, reading, coords, fail_closed)) in coords_by_decl {
        let touching: Vec<String> = coords.intersection(cone_coords).cloned().collect();
        decl_coords_out.insert(name.clone(), coords.clone());
        let entry = Json::obj([
            ("name", Json::str(&name)),
            ("kind", Json::str(kind)),
            ("reading", Json::str(&reading)),
            ("coords", Json::Arr(coords.iter().map(Json::str).collect())),
            (
                "touching_cone_coords",
                Json::Arr(touching.iter().map(Json::str).collect()),
            ),
            ("fail_closed", Json::Bool(has_stale && fail_closed)),
        ]);
        if affected_names.contains(&name) {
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
        decl_coords: decl_coords_out,
    }
}
