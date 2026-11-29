//! 無効化錐による差分影響分析（`archsig impact`・AAT 第19章 19.2 / AC4）。

use super::impact_questions::{classify_questions, parse_impact_questions};
use super::{CommandOutput, evidence_all, stopped};
use crate::cli::{ImpactArgs, emit_progress};
use crate::run::{Signals, output};
use archsig_common::canonical::{Json, JsonObject};
use archsig_common::control::{Checkpoint, Control};
use archsig_input::archmap::{CheckedArchMap, Slot};
use archsig_input::input::{CheckedInputs, InputSources, InputStatus, check_inputs};
use archsig_input::law::CheckedLaw;
use archsig_input::law::ast::{ExprId, ExprKind, QuantDomain, QuantSplit};
use archsig_input::law::model::Signature;
use archsig_input::law::shigure::ShigureCoordBinding;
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

#[derive(Clone, Debug)]
struct CoordMeta {
    snapshot: String,
    subject: String,
    subject_ty: String,
    field: String,
    atom_id: Option<String>,
    origin_id: Option<String>,
    known: bool,
    stale_status: &'static str,
}

#[derive(Clone, Debug)]
struct LawEdge {
    name: String,
    kind: &'static str,
    reading: String,
    coords: BTreeSet<String>,
}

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
    let freshness =
        evidence_all::check_repo_freshness(&map_jnode, &args.root, &args.sources, max_file_bytes)
            .map_err(|iss| {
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

    let decls = classify_declarations(&checked, &cone_coords, &hyperedges);
    let affected_laws = decls.affected;
    let unaffected_laws = decls.unaffected;

    let (affected_questions, unaffected_questions) = classify_questions(
        &parsed_questions,
        &checked,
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

fn build_coord_universe(
    archmap: &CheckedArchMap,
    atom_status: &BTreeMap<String, (&'static str, Option<String>)>,
) -> BTreeMap<String, CoordMeta> {
    let mut out = BTreeMap::new();
    for snap in archmap.snapshots() {
        for subj in &snap.subjects {
            for fld in &subj.fields {
                let coord = format!("{}:{}:{}", snap.id, subj.id, fld.name.as_str());
                let (atom_id, origin_id, known) = match &fld.slot {
                    Slot::Known { atom, origin, .. } => {
                        (Some(atom.clone()), Some(origin.clone()), true)
                    }
                    Slot::Missing => (None, Some(subj.origin.clone()), false),
                };
                let stale_status = atom_status
                    .get(&coord)
                    .map(|(st, _)| *st)
                    .unwrap_or(if known { "matched" } else { "missing_slot" });
                out.insert(
                    coord,
                    CoordMeta {
                        snapshot: snap.id.clone(),
                        subject: subj.id.clone(),
                        subject_ty: subj.ty.as_str().to_owned(),
                        field: fld.name.as_str().to_owned(),
                        atom_id,
                        origin_id,
                        known,
                        stale_status,
                    },
                );
            }
        }
    }
    out
}

fn push_field_ref(raw: &str, out: &mut BTreeSet<(String, String)>) {
    if let Some((entity_part, _)) = raw.rsplit_once('.') {
        out.insert((entity_part.to_owned(), raw.to_owned()));
    }
}

fn collect_expr_fields(law: &CheckedLaw, roots: &[ExprId]) -> BTreeSet<(String, String)> {
    let nodes = &law.program().nodes;
    let mut visited = BTreeSet::new();
    let mut stack = roots.to_vec();
    let mut out = BTreeSet::new();

    while let Some(id) = stack.pop() {
        if !visited.insert(id) {
            continue;
        }
        let Some(node) = nodes.get(id) else {
            continue;
        };
        if let Some(fld) = &node.field {
            push_field_ref(fld.as_str(), &mut out);
        }
        if let Some(lex) = &node.lexical {
            for proj in &lex.projections {
                push_field_ref(proj.name.as_str(), &mut out);
            }
        }
        match &node.kind {
            ExprKind::Let { value, body, .. } => {
                stack.push(*value);
                stack.push(*body);
            }
            ExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                stack.push(*cond);
                stack.push(*then_branch);
                stack.push(*else_branch);
            }
            ExprKind::Match { scrutinee, arms } => {
                stack.push(*scrutinee);
                for arm in arms {
                    stack.push(arm.body);
                }
            }
            ExprKind::Quant { split, .. } => match split {
                QuantSplit::Fixed { domain, body } => {
                    if let QuantDomain::In(e) = domain {
                        stack.push(*e);
                    }
                    stack.push(*body);
                }
                QuantSplit::Candidates(cands) => {
                    for (dom, body) in cands {
                        if let QuantDomain::In(e) = dom {
                            stack.push(*e);
                        }
                        stack.push(*body);
                    }
                }
            },
            ExprKind::Binary { lhs, rhs, .. } => {
                stack.push(*lhs);
                stack.push(*rhs);
            }
            ExprKind::Unary { operand, .. }
            | ExprKind::Field { base: operand, .. }
            | ExprKind::Index { base: operand, .. }
            | ExprKind::Group(operand)
            | ExprKind::Some(operand)
            | ExprKind::Fn { body: operand, .. }
            | ExprKind::Family { owner: operand, .. } => {
                stack.push(*operand);
            }
            ExprKind::Call { callee, args } => {
                stack.push(*callee);
                stack.extend(args.iter().copied());
            }
            ExprKind::With { base, updates } => {
                stack.push(*base);
                for (_, e) in updates {
                    stack.push(*e);
                }
            }
            ExprKind::Tuple(items)
            | ExprKind::ListLit { items, .. }
            | ExprKind::SetLit { items, .. } => {
                stack.extend(items.iter().copied());
            }
            ExprKind::Comprehension {
                elem,
                domain,
                filter,
                ..
            } => {
                stack.push(*elem);
                stack.push(*domain);
                if let Some(f) = filter {
                    stack.push(*f);
                }
            }
            ExprKind::Dotted(_)
            | ExprKind::ThenOp
            | ExprKind::Int(_)
            | ExprKind::Str(_)
            | ExprKind::Bool(_)
            | ExprKind::Unit
            | ExprKind::None(_) => {}
        }
    }
    out
}

fn collect_law_hyperedges(
    checked: &CheckedInputs,
    coord_universe: &BTreeMap<String, CoordMeta>,
) -> Vec<LawEdge> {
    let law = checked.law();
    let archmap = checked.archmap();

    let mut direct_fields: BTreeMap<String, BTreeSet<(String, String)>> = BTreeMap::new();
    for (name, decl) in law.declarations() {
        let mut roots = Vec::new();
        match &decl.signature {
            Signature::View { body, .. } => roots.push(*body),
            Signature::Law { guard, body, .. } | Signature::Change { guard, body, .. } => {
                if let Some(g) = guard {
                    roots.push(*g);
                }
                roots.push(*body);
            }
            Signature::Local { guard, reads, .. } => {
                if let Some(g) = guard {
                    roots.push(*g);
                }
                roots.extend(reads.iter().copied());
            }
            Signature::Relation {
                guard, left, right, ..
            } => {
                if let Some(g) = guard {
                    roots.push(*g);
                }
                roots.push(*left);
                roots.push(*right);
            }
            _ => {}
        }
        direct_fields.insert(name.clone(), collect_expr_fields(law, &roots));
    }

    let mut closure_fields = direct_fields;
    loop {
        let mut changed = false;
        for info in law.infos() {
            let mut merged = closure_fields.get(&info.name).cloned().unwrap_or_default();
            let before = merged.len();
            for dep in &info.dependencies {
                if let Some(df) = closure_fields.get(dep) {
                    merged.extend(df.iter().cloned());
                }
            }
            if merged.len() > before {
                closure_fields.insert(info.name.clone(), merged);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    let mut edges = Vec::new();
    for info in law.infos() {
        if !matches!(info.kind, "law" | "view" | "local" | "change" | "relation") {
            continue;
        }
        let reading = info
            .name
            .rsplit_once('.')
            .map_or_else(|| info.name.clone(), |(r, _)| r.to_owned());
        let fields = closure_fields.get(&info.name).cloned().unwrap_or_default();
        if fields.is_empty() {
            edges.push(LawEdge {
                name: info.name.clone(),
                kind: info.kind,
                reading,
                coords: BTreeSet::new(),
            });
            continue;
        }
        let distinct_entities: BTreeSet<&str> =
            fields.iter().map(|(ent, _)| ent.as_str()).collect();
        for snap in archmap.snapshots() {
            if distinct_entities.len() == 1 {
                let target_ent = *distinct_entities.iter().next().expect("1 entity");
                for subj in snap.subjects.iter().filter(|s| s.ty.as_str() == target_ent) {
                    let mut coords = BTreeSet::new();
                    for (_, fld_full) in &fields {
                        let key = format!("{}:{}:{}", snap.id, subj.id, fld_full);
                        if coord_universe.contains_key(&key) {
                            coords.insert(key);
                        }
                    }
                    if !coords.is_empty() {
                        edges.push(LawEdge {
                            name: info.name.clone(),
                            kind: info.kind,
                            reading: reading.clone(),
                            coords,
                        });
                    }
                }
            } else {
                let mut coords = BTreeSet::new();
                for subj in &snap.subjects {
                    for (ent, fld_full) in &fields {
                        if subj.ty.as_str() == ent {
                            let key = format!("{}:{}:{}", snap.id, subj.id, fld_full);
                            if coord_universe.contains_key(&key) {
                                coords.insert(key);
                            }
                        }
                    }
                }
                if !coords.is_empty() {
                    edges.push(LawEdge {
                        name: info.name.clone(),
                        kind: info.kind,
                        reading: reading.clone(),
                        coords,
                    });
                }
            }
        }
    }

    let shig = law.shigure();
    let mut pres_coords: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (pname, pres) in &shig.presentations {
        let mut entity_fields: BTreeSet<(String, String)> = BTreeSet::new();
        let mut exact_coords = BTreeSet::new();
        for ph in &pres.phases {
            for c in &ph.coords {
                match &c.binding {
                    ShigureCoordBinding::Symbolic => {}
                    ShigureCoordBinding::ObservedField { entity, field, .. } => {
                        let field_full = if field.starts_with(&format!("{entity}.")) {
                            field.clone()
                        } else {
                            format!("{entity}.{field}")
                        };
                        entity_fields.insert((entity.clone(), field_full));
                    }
                    ShigureCoordBinding::ObservedSubjectField(obs) => {
                        let prefix = format!("{}:{}:", obs.snapshot, obs.subject);
                        for (coord, meta) in coord_universe {
                            if coord.starts_with(&prefix)
                                && (meta.field == obs.field
                                    || meta.field.ends_with(&format!(".{}", obs.field)))
                            {
                                exact_coords.insert(coord.clone());
                            }
                        }
                    }
                }
            }
        }
        let mut all_c = exact_coords;
        for (ent, fld) in entity_fields {
            for (coord, meta) in coord_universe {
                if meta.subject_ty == ent
                    && (meta.field == fld || meta.field.ends_with(&format!(".{fld}")))
                {
                    all_c.insert(coord.clone());
                }
            }
        }
        pres_coords.insert(pname.clone(), all_c.clone());
        edges.push(LawEdge {
            name: pname.clone(),
            kind: "shigure_presentation",
            reading: pres.reading.clone(),
            coords: all_c,
        });
    }
    for (cname, cmp) in &shig.comparisons {
        let mut coords = pres_coords.get(&cmp.before).cloned().unwrap_or_default();
        if let Some(ac) = pres_coords.get(&cmp.after) {
            coords.extend(ac.iter().cloned());
        }
        edges.push(LawEdge {
            name: cname.clone(),
            kind: "shigure_comparison",
            reading: cmp.reading.clone(),
            coords,
        });
    }
    for (tname, task) in &shig.tasks {
        let coords = pres_coords
            .get(
                shig.comparisons
                    .get(&task.comparison)
                    .map_or("", |c| c.before.as_str()),
            )
            .cloned()
            .unwrap_or_default();
        edges.push(LawEdge {
            name: tname.clone(),
            kind: "shigure_task",
            reading: task.reading.clone(),
            coords,
        });
    }
    edges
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
        return Ok((BTreeSet::new(), BTreeSet::new(), Some(true)));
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
    let outcome = solve_revision_task(&checked_rev);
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
    Ok((
        rev_detail.invalidation_cone.into_iter().collect(),
        rev_detail.outside_cone_coords.into_iter().collect(),
        rev_detail.outside_projection_equal,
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
    cone_coords: &BTreeSet<String>,
    hyperedges: &[LawEdge],
) -> DeclClassification {
    let mut coords_by_decl: BTreeMap<String, (&'static str, String, BTreeSet<String>)> =
        BTreeMap::new();
    for edge in hyperedges {
        let entry = coords_by_decl
            .entry(edge.name.clone())
            .or_insert_with(|| (edge.kind, edge.reading.clone(), BTreeSet::new()));
        entry.2.extend(edge.coords.iter().cloned());
    }

    let mut affected_names = BTreeSet::new();
    let mut affected_readings = BTreeSet::new();
    for (name, (_, reading, coords)) in &coords_by_decl {
        if coords.iter().any(|c| cone_coords.contains(c)) {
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
    for (name, (kind, reading, coords)) in coords_by_decl {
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
