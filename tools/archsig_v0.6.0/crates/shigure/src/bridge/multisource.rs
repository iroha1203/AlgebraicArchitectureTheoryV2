//! 通常 `reading` + ArchMap (`atoms` + `candidates`) から `CheckedMultisourceTask` への自動 lowering（AC4）。
//!
//! 責務:
//! - 線形制約 `law` を抽出（非線形・範囲外構文は `BridgeOutcome::Unsupported` で明示沈黙し近似しない）
//! - 観測済み Atom と `Snapshot.candidates` を由来ごとに `SourcePresentationSpec` へ束ね、
//!   候補があるときは信頼済み基底 + 候補集合に対する `SupportGoalSpec` を構成する

use super::revision::{collect_reading_equations, equations_to_linear_system};
use super::{BridgeOutcome, parse_scalar_str};
use crate::convert::{ShigureBindings, archmap_value_to_scalar};
use crate::ir::multisource::{
    CandidateRecordSpec, CheckedMultisourceTask, MultisourceTaskSpec, SourcePresentationSpec,
    SupportGoalFormula, SupportGoalSpec,
};
use crate::ir::provenance::{OriginKind, Provenance, SourceRef};
use crate::ir::result::SilenceReason;
use crate::ir::revision::{RevisionConstraintSpec, RevisionCoordSpec, RevisionPredicate};
use crate::ir::term::{CoeffDomain, ScalarLit};
use crate::ir::validate::ValidationError;
use archsig_input::archmap::{CheckedArchMap, Slot, Snapshot, Subject};
use archsig_input::input::CheckedInputs;
use num_bigint::BigInt;
use num_traits::Zero;
use std::collections::{BTreeMap, BTreeSet};

const CONST_ONE_COORD: &str = "__const_one";

fn map_revision_err<T>(err: BridgeOutcome<T>) -> BridgeOutcome<CheckedMultisourceTask> {
    match err {
        BridgeOutcome::Lowered(_) => unreachable!(),
        BridgeOutcome::Unsupported(r) => BridgeOutcome::Unsupported(r),
        BridgeOutcome::Error(e) => BridgeOutcome::Error(e),
    }
}

fn scalar_is_zero(lit: &ScalarLit) -> bool {
    match lit {
        ScalarLit::Z(n) => n.is_zero(),
        ScalarLit::Q { num, .. } => num.is_zero(),
        ScalarLit::Fp { value, .. } => value.is_zero(),
    }
}

fn neg_scalar(lit: &ScalarLit) -> ScalarLit {
    match lit {
        ScalarLit::Z(n) => ScalarLit::Z(-n),
        ScalarLit::Q { num, den } => ScalarLit::Q {
            num: -num,
            den: den.clone(),
        },
        ScalarLit::Fp { value, modulus } => {
            if value.is_zero() {
                ScalarLit::Fp {
                    value: value.clone(),
                    modulus: modulus.clone(),
                }
            } else {
                ScalarLit::Fp {
                    value: modulus - (value % modulus),
                    modulus: modulus.clone(),
                }
            }
        }
    }
}

fn domain_zero_and_one(domain: &CoeffDomain) -> (ScalarLit, ScalarLit) {
    match domain {
        CoeffDomain::Z => (ScalarLit::Z(BigInt::from(0)), ScalarLit::Z(BigInt::from(1))),
        CoeffDomain::Q => (
            ScalarLit::Q {
                num: BigInt::from(0),
                den: BigInt::from(1),
            },
            ScalarLit::Q {
                num: BigInt::from(1),
                den: BigInt::from(1),
            },
        ),
        CoeffDomain::Fp(p) => (
            ScalarLit::Fp {
                value: num_bigint::BigUint::from(0u8),
                modulus: p.clone(),
            },
            ScalarLit::Fp {
                value: num_bigint::BigUint::from(1u8) % p,
                modulus: p.clone(),
            },
        ),
    }
}

#[allow(clippy::result_large_err)]
fn resolve_target_snapshot<'a>(
    archmap: &'a CheckedArchMap,
    snapshot_id: Option<&str>,
) -> Result<&'a Snapshot, BridgeOutcome<CheckedMultisourceTask>> {
    if let Some(sid) = snapshot_id {
        archmap
            .snapshots()
            .iter()
            .find(|s| s.id == sid)
            .ok_or_else(|| {
                BridgeOutcome::Error(ValidationError::UnknownRef {
                    kind: "snapshot",
                    name: sid.to_owned(),
                    context: "shigure_multisource".to_owned(),
                })
            })
    } else if archmap.snapshots().len() == 1 {
        Ok(&archmap.snapshots()[0])
    } else {
        Err(BridgeOutcome::Unsupported(
            SilenceReason::ApplicabilityConditionNotMet {
                condition: "multisource_single_snapshot".to_owned(),
                detail: format!(
                    "expected a single snapshot or explicit snapshot=ID (found {} snapshots)",
                    archmap.snapshots().len()
                ),
            },
        ))
    }
}

#[allow(clippy::result_large_err)]
fn resolve_target_subject<'a>(
    snap: &'a Snapshot,
    entity_full: &str,
    bindings: &ShigureBindings,
) -> Result<&'a Subject, BridgeOutcome<CheckedMultisourceTask>> {
    let short_ent = entity_full.rsplit('.').next().unwrap_or(entity_full);
    if !bindings.subject_bindings.is_empty() {
        let mut selected: Option<&'a Subject> = None;
        for (key, target) in &bindings.subject_bindings {
            if key != entity_full && key != short_ent {
                return Err(BridgeOutcome::Error(ValidationError::ConversionError {
                    detail: format!(
                        "shigure_multisource bind key `{key}` must name target entity `{entity_full}` or `{short_ent}` (not a law parameter)"
                    ),
                }));
            }
            if target.snapshot != snap.id {
                return Err(BridgeOutcome::Error(ValidationError::ConversionError {
                    detail: format!(
                        "shigure_multisource bind.{key} targets snapshot `{}` instead of `{}`",
                        target.snapshot, snap.id
                    ),
                }));
            }
            let subj = snap
                .subjects
                .iter()
                .find(|s| s.id == target.subject)
                .ok_or_else(|| {
                    BridgeOutcome::Error(ValidationError::UnknownRef {
                        kind: "subject",
                        name: format!("@{}/{}", target.snapshot, target.subject),
                        context: "shigure_multisource".to_owned(),
                    })
                })?;
            if subj.ty.as_str() != entity_full {
                return Err(BridgeOutcome::Error(ValidationError::ConversionError {
                    detail: format!(
                        "shigure_multisource bind.{key} subject `{}` has entity `{}` instead of `{entity_full}`",
                        subj.id, subj.ty
                    ),
                }));
            }
            if let Some(prev) = selected
                && prev.id != subj.id
            {
                return Err(BridgeOutcome::Error(ValidationError::ConversionError {
                    detail: format!(
                        "conflicting shigure_multisource bindings for `{entity_full}`: `{}` vs `{}`",
                        prev.id, subj.id
                    ),
                }));
            }
            selected = Some(subj);
        }
        return Ok(selected.expect("non-empty subject_bindings"));
    }
    let matching: Vec<&Subject> = snap
        .subjects
        .iter()
        .filter(|s| s.ty.as_str() == entity_full)
        .collect();
    if matching.len() == 1 {
        Ok(matching[0])
    } else {
        Err(BridgeOutcome::Unsupported(
            SilenceReason::ApplicabilityConditionNotMet {
                condition: "multisource_single_subject".to_owned(),
                detail: format!(
                    "snapshot `{}` has {} subject(s) of `{entity_full}`; bind one explicitly",
                    snap.id,
                    matching.len()
                ),
            },
        ))
    }
}

fn map_origin(
    archmap: &CheckedArchMap,
    origin_id: &str,
    atom_id: &str,
) -> Result<Vec<SourceRef>, ValidationError> {
    crate::convert::resolve_archmap_origin_with_atom(
        archmap,
        origin_id,
        Some(atom_id.to_owned()),
        "shigure_multisource",
    )
}

/// 通常 `reading` と ArchMap (`atoms` + `candidates`) から `CheckedMultisourceTask` を構築する。
pub fn lower_reading_multisource(
    inputs: &CheckedInputs,
    reading: &str,
    snapshot_id: Option<&str>,
    bindings: &ShigureBindings,
) -> BridgeOutcome<CheckedMultisourceTask> {
    let (entity_full, domain, field_names, eqs, mut prov_origins) =
        match collect_reading_equations(inputs.law(), reading) {
            Ok(v) => v,
            Err(err) => return map_revision_err(err),
        };
    if eqs.is_empty() {
        return BridgeOutcome::Unsupported(SilenceReason::ApplicabilityConditionNotMet {
            condition: "multisource_required_law".to_owned(),
            detail: format!("reading `{reading}` has no required equality law"),
        });
    }
    let (matrix, rhs) = match equations_to_linear_system(&eqs, &field_names, &domain) {
        Ok(sys) => sys,
        Err(reason) => return BridgeOutcome::Unsupported(reason),
    };

    let snap = match resolve_target_snapshot(inputs.archmap(), snapshot_id) {
        Ok(s) => s,
        Err(out) => return out,
    };
    let subj = match resolve_target_subject(snap, &entity_full, bindings) {
        Ok(s) => s,
        Err(out) => return out,
    };

    let (zero_lit, one_lit) = domain_zero_and_one(&domain);
    let needs_const_one = rhs.iter().any(|r| !scalar_is_zero(r));
    let mut bg_constraints = Vec::with_capacity(matrix.len());
    for (idx, (row, b)) in matrix.iter().zip(&rhs).enumerate() {
        let mut terms = Vec::new();
        let mut support = Vec::new();
        for (coeff, fname) in row.iter().zip(&field_names) {
            if !scalar_is_zero(coeff) {
                terms.push((coeff.clone(), fname.clone()));
                support.push(fname.clone());
            }
        }
        if !scalar_is_zero(b) {
            terms.push((neg_scalar(b), CONST_ONE_COORD.to_owned()));
            support.push(CONST_ONE_COORD.to_owned());
        }
        if terms.is_empty() {
            terms.push((zero_lit.clone(), field_names[0].clone()));
            support.push(field_names[0].clone());
        }
        bg_constraints.push(RevisionConstraintSpec {
            id: format!("{reading}::law_{idx}"),
            support,
            predicate: RevisionPredicate::LinearZero { terms },
        });
    }

    let field_set: BTreeSet<&str> = field_names.iter().map(String::as_str).collect();
    let entity_prefix = format!("{entity_full}.");
    let mut coord_vals: BTreeMap<String, Vec<ScalarLit>> = field_names
        .iter()
        .map(|f| (f.clone(), Vec::new()))
        .collect();
    let mut grouped_sources: BTreeMap<String, SourcePresentationSpec> = BTreeMap::new();
    let mut trusted_assignments: BTreeMap<String, ScalarLit> = BTreeMap::new();

    for fld in &subj.fields {
        let short = fld
            .name
            .as_str()
            .strip_prefix(&entity_prefix)
            .unwrap_or(fld.name.as_str());
        if !field_set.contains(short) {
            continue;
        }
        if let Slot::Known {
            atom,
            origin,
            value,
            ..
        } = &fld.slot
        {
            let lit = match archmap_value_to_scalar(value, &domain, fld.name.as_str()) {
                Ok(v) => v,
                Err(e) => return BridgeOutcome::Error(e),
            };
            let vals = coord_vals.entry(short.to_owned()).or_default();
            if !vals.contains(&lit) {
                vals.push(lit.clone());
            }
            let srefs = match map_origin(inputs.archmap(), origin, atom) {
                Ok(v) => v,
                Err(e) => return BridgeOutcome::Error(e),
            };
            for r in &srefs {
                prov_origins.insert(r.clone());
            }
            let sref = srefs.into_iter().next().expect("non-empty source refs");
            if sref.kind != OriginKind::LlmCandidate {
                trusted_assignments.insert(short.to_owned(), lit.clone());
            }
            insert_source_assignment(&mut grouped_sources, origin, atom, short, lit, sref);
        }
    }

    let mut cand_specs = Vec::new();
    for cand in inputs.archmap().candidates(&snap.id) {
        if cand.subject != subj.id {
            continue;
        }
        let short = cand
            .field
            .strip_prefix(&entity_prefix)
            .unwrap_or(cand.field.as_str());
        if !field_set.contains(short) {
            continue;
        }
        let lit = match archmap_value_to_scalar(&cand.value, &domain, &cand.field) {
            Ok(v) => v,
            Err(e) => return BridgeOutcome::Error(e),
        };
        let vals = coord_vals.entry(short.to_owned()).or_default();
        if !vals.contains(&lit) {
            vals.push(lit.clone());
        }
        let cost = match &cand.cost {
            Some(c) => match parse_scalar_str(c) {
                Some(clit) => Some(clit),
                None => {
                    return BridgeOutcome::Error(ValidationError::ConversionError {
                        detail: format!("invalid candidate cost `{c}` on `{}`", cand.id),
                    });
                }
            },
            None => None,
        };
        let srefs = match map_origin(inputs.archmap(), &cand.origin, &cand.id) {
            Ok(v) => v,
            Err(e) => return BridgeOutcome::Error(e),
        };
        for r in &srefs {
            prov_origins.insert(r.clone());
        }
        let sref = srefs.into_iter().next().expect("non-empty source refs");
        insert_source_assignment(
            &mut grouped_sources,
            &cand.origin,
            &cand.id,
            short,
            lit.clone(),
            sref.clone(),
        );
        cand_specs.push(CandidateRecordSpec {
            id: cand.id.clone(),
            coord: short.to_owned(),
            value: lit,
            cost,
            origin: sref,
            verified_actual_value: None,
        });
    }

    let mut referenced_fields: BTreeSet<&str> = BTreeSet::new();
    for row in &matrix {
        for (coeff, fname) in row.iter().zip(&field_names) {
            if !scalar_is_zero(coeff) {
                referenced_fields.insert(fname.as_str());
            }
        }
    }

    let mut missing_slots: Vec<String> = Vec::new();
    let mut coords: Vec<RevisionCoordSpec> = field_names
        .iter()
        .map(|f| {
            let mut vals = coord_vals.remove(f).unwrap_or_default();
            if vals.is_empty() {
                if referenced_fields.contains(f.as_str()) {
                    missing_slots.push(format!("{entity_full}.{f}"));
                }
                // `CheckedMultisourceTask::validate` requires non-empty `domain_values`;
                // the solver short-circuits to `Undetermined(UnobservedDependency)` via
                // `undeclared_unobserved_slots`.
                vals.push(zero_lit.clone());
            }
            RevisionCoordSpec {
                id: f.clone(),
                domain_values: vals,
            }
        })
        .collect();
    if needs_const_one {
        coords.push(RevisionCoordSpec {
            id: CONST_ONE_COORD.to_owned(),
            domain_values: vec![one_lit],
        });
    }

    let support_goal = if !cand_specs.is_empty() {
        let with_cost = cand_specs.iter().filter(|c| c.cost.is_some()).count();
        if with_cost > 0 && with_cost < cand_specs.len() {
            return BridgeOutcome::Error(ValidationError::ConversionError {
                detail: "candidate costs must be specified on either all candidates or none"
                    .to_owned(),
            });
        }
        Some(SupportGoalSpec {
            trusted_assignments,
            candidates: cand_specs,
            goal: SupportGoalFormula::AllConstraints(bg_constraints.clone()),
            expected_truth: true,
            check_post_adoption_stability: true,
        })
    } else {
        None
    };

    let sources: Vec<SourcePresentationSpec> = grouped_sources.into_values().collect();
    let spec = MultisourceTaskSpec {
        name: format!("{reading}::multisource"),
        coeff_domain: domain,
        coords,
        background_constraints: bg_constraints,
        sources,
        support_goal,
        max_sources_subset_steps: 4096,
        max_results: 64,
        provenance: Provenance::new(prov_origins.into_iter().collect(), vec![]),
        undeclared_unobserved_slots: missing_slots,
    };

    match CheckedMultisourceTask::validate(spec) {
        Ok(task) => BridgeOutcome::Lowered(task),
        Err(e) => BridgeOutcome::Error(e),
    }
}

fn insert_source_assignment(
    grouped: &mut BTreeMap<String, SourcePresentationSpec>,
    origin_id: &str,
    fact_id: &str,
    coord: &str,
    lit: ScalarLit,
    sref: SourceRef,
) {
    let conflict = grouped
        .get(origin_id)
        .and_then(|src| src.assignments.get(coord))
        .is_some_and(|existing| existing != &lit);
    let key = if conflict {
        format!("{origin_id}#{fact_id}")
    } else {
        origin_id.to_owned()
    };
    let entry = grouped
        .entry(key.clone())
        .or_insert_with(|| SourcePresentationSpec {
            source_id: key,
            origin: sref,
            assignments: BTreeMap::new(),
            forbidden_values: vec![],
            extra_constraints: vec![],
        });
    entry.assignments.insert(coord.to_owned(), lit);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::provenance::OriginKind;
    use crate::solver::solve_multisource_task;
    use archsig_input::definition::check_definitions;

    fn make_inputs(law_extra: &str, candidates_json: &str) -> CheckedInputs {
        let def_src = r#"{
            "format": "archsig.atom-definition/1",
            "semantics": "archsig/0.6.0",
            "vocabularies": [{
                "semantics": "archsig/0.6.0",
                "namespace": "M",
                "version": "1",
                "dependencies": [],
                "declarations": [{
                    "kind": "entity",
                    "name": "M.Sys",
                    "meaning": "sys",
                    "parameters": [],
                    "fields": [
                        {"name": "a", "type": "Z", "meaning": "a"},
                        {"name": "b", "type": "Z", "meaning": "b"},
                        {"name": "c", "type": "Z", "meaning": "c"}
                    ],
                    "alignments": []
                }]
            }]
        }"#;
        let defs = check_definitions(&[("def.json", def_src.as_bytes())]).unwrap();
        let digest = defs.vocabularies()["M"].digest.clone();
        let law_src = format!(
            r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading R {{
    use vocabulary M version "1" digest "{digest}";
    law required balance(s: Sys): s.a + s.b = s.c;
    {law_extra}
}}
"#
        );
        let map_src = format!(
            r#"{{
                "format": "archsig.archmap/2",
                "semantics": "archsig/0.6.0",
                "vocabularies": [{{"namespace": "M", "version": "1", "digest": "{digest}"}}],
                "sources": [
                    {{"id": "src_a", "uri": "file://a.rs", "revision": "r1", "digest": "sha256:0000000000000000000000000000000000000000000000000000000000000000"}}
                ],
                "origins": [
                    {{"id": "obs_static", "mode": "observed", "method": "static", "kind": "static_analysis", "locations": [{{"source": "src_a", "path": "a.rs", "span": [0, 5]}}]}},
                    {{"id": "llm_guess", "mode": "proposed", "method": "llm", "kind": "llm_candidate", "locations": [{{"source": "src_a", "path": "a.rs", "span": [0, 5]}}], "note": "llm guess"}}
                ],
                "snapshots": [{{
                    "id": "s0",
                    "origin": "obs_static",
                    "subjects": [{{"id": "sys0", "type": "M.Sys", "origin": "obs_static"}}],
                    "atoms": [
                        {{"id": "atom_a", "subject": "sys0", "field": "M.Sys.a", "value": "2", "origin": "obs_static"}},
                        {{"id": "atom_b", "subject": "sys0", "field": "M.Sys.b", "value": "3", "origin": "obs_static"}}
                    ]
                    {candidates_json}
                }}]
            }}"#
        );
        let sources = archsig_input::input::InputSources::from_bytes(
            vec![def_src.as_bytes().to_vec()],
            law_src.into_bytes(),
            map_src.into_bytes(),
        );
        archsig_input::input::check_inputs(sources, &archsig_common::control::Control::unlimited())
            .unwrap()
    }

    #[test]
    fn lowers_candidates_and_prioritizes_llm_in_triage() {
        let inputs = make_inputs(
            "",
            r#", "candidates": [
                {"id": "cand_c_bad", "subject": "sys0", "field": "M.Sys.c", "value": "9", "origin": "llm_guess", "cost": "1"},
                {"id": "cand_c_good", "subject": "sys0", "field": "M.Sys.c", "value": "5", "origin": "obs_static", "cost": "10"}
            ]"#,
        );
        let BridgeOutcome::Lowered(task) =
            lower_reading_multisource(&inputs, "R", Some("s0"), &ShigureBindings::default())
        else {
            panic!("expected lowered multisource task");
        };
        let out = solve_multisource_task(&task);
        let ms = out.multisource.expect("multisource outcome");
        assert!(!ms.all_sources_consistent);
        assert!(
            ms.minimal_conflict_sets
                .iter()
                .any(|s| s == &vec!["llm_guess"])
        );
        let sg = ms.support_goal.expect("support goal");
        assert_eq!(sg.minimal_supports.len(), 1);
        assert_eq!(sg.minimal_supports[0].support, vec!["cand_c_good"]);
        assert!(!ms.triage_items.is_empty());
        assert_eq!(ms.triage_items[0].priority, "high_llm_candidate");
        assert!(
            ms.triage_items[0]
                .origin_kinds
                .contains(&OriginKind::LlmCandidate)
        );
    }

    #[test]
    fn nonlinear_law_fails_closed_as_unsupported() {
        let inputs = make_inputs("law required sq(s: Sys): s.a * s.b = s.c;", "");
        assert!(matches!(
            lower_reading_multisource(&inputs, "R", Some("s0"), &ShigureBindings::default()),
            BridgeOutcome::Unsupported(_)
        ));
    }

    #[test]
    fn missing_referenced_field_yields_undetermined_unobserved_dependency() {
        let inputs = make_inputs("", "");
        let BridgeOutcome::Lowered(task) =
            lower_reading_multisource(&inputs, "R", Some("s0"), &ShigureBindings::default())
        else {
            panic!("expected lowered multisource task");
        };
        assert_eq!(task.undeclared_unobserved_slots(), &["M.Sys.c".to_owned()]);
        let out = solve_multisource_task(&task);
        assert!(matches!(
            out.verdict,
            crate::ir::result::Verdict::Undetermined(
                crate::ir::result::SilenceReason::UnobservedDependency { ref slots }
            ) if slots == &vec!["M.Sys.c".to_owned()]
        ));
    }

    #[test]
    fn partial_candidate_cost_returns_conversion_error() {
        let inputs = make_inputs(
            "",
            r#", "candidates": [
                {"id": "cand_c1", "subject": "sys0", "field": "M.Sys.c", "value": "5", "origin": "obs_static", "cost": "1"},
                {"id": "cand_c2", "subject": "sys0", "field": "M.Sys.c", "value": "9", "origin": "llm_guess"}
            ]"#,
        );
        assert!(matches!(
            lower_reading_multisource(&inputs, "R", Some("s0"), &ShigureBindings::default()),
            BridgeOutcome::Error(ValidationError::ConversionError { .. })
        ));
    }

    #[test]
    fn missing_origin_kind_returns_conversion_error() {
        let def_src = r#"{
            "format": "archsig.atom-definition/1",
            "semantics": "archsig/0.6.0",
            "vocabularies": [{
                "semantics": "archsig/0.6.0",
                "namespace": "M",
                "version": "1",
                "dependencies": [],
                "declarations": [{
                    "kind": "entity",
                    "name": "M.Sys",
                    "meaning": "sys",
                    "parameters": [],
                    "fields": [
                        {"name": "a", "type": "Z", "meaning": "a"},
                        {"name": "b", "type": "Z", "meaning": "b"}
                    ],
                    "alignments": []
                }]
            }]
        }"#;
        let defs = check_definitions(&[("def.json", def_src.as_bytes())]).unwrap();
        let digest = defs.vocabularies()["M"].digest.clone();
        let law_src = format!(
            r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading R {{
    use vocabulary M version "1" digest "{digest}";
    law required eq(s: Sys): s.a = s.b;
}}
"#
        );
        let map_src = format!(
            r#"{{
                "format": "archsig.archmap/2",
                "semantics": "archsig/0.6.0",
                "vocabularies": [{{"namespace": "M", "version": "1", "digest": "{digest}"}}],
                "sources": [
                    {{"id": "src_a", "uri": "file://a.rs", "revision": "r1", "digest": "sha256:0000000000000000000000000000000000000000000000000000000000000000"}}
                ],
                "origins": [
                    {{"id": "obs_no_kind", "mode": "observed", "method": "static", "locations": [{{"source": "src_a", "path": "a.rs", "span": [0, 5]}}]}}
                ],
                "snapshots": [{{
                    "id": "s0",
                    "origin": "obs_no_kind",
                    "subjects": [{{"id": "sys0", "type": "M.Sys", "origin": "obs_no_kind"}}],
                    "atoms": [
                        {{"id": "atom_a", "subject": "sys0", "field": "M.Sys.a", "value": "2", "origin": "obs_no_kind"}},
                        {{"id": "atom_b", "subject": "sys0", "field": "M.Sys.b", "value": "3", "origin": "obs_no_kind"}}
                    ]
                }}]
            }}"#
        );
        let sources = archsig_input::input::InputSources::from_bytes(
            vec![def_src.as_bytes().to_vec()],
            law_src.into_bytes(),
            map_src.into_bytes(),
        );
        let inputs =
            archsig_input::input::check_inputs(sources, &archsig_common::control::Control::unlimited())
                .unwrap();
        let err = match lower_reading_multisource(&inputs, "R", Some("s0"), &ShigureBindings::default()) {
            BridgeOutcome::Error(e) => e,
            other => panic!("expected ConversionError, got {other:?}"),
        };
        assert!(format!("{err:?}").contains("kind"), "err: {err:?}");
    }

    #[test]
    fn param_name_bind_key_returns_conversion_error_for_one_and_two_subjects() {
        let mut bindings = ShigureBindings::default();
        bindings.subject_bindings.insert(
            "s".to_owned(),
            crate::convert::SubjectTarget {
                snapshot: "s0".to_owned(),
                subject: "sys0".to_owned(),
            },
        );
        // 1-subject snapshot must still reject `bind.s` (parameter name instead of entity `M.Sys`/`Sys`).
        let inputs_one = make_inputs("", "");
        assert!(matches!(
            lower_reading_multisource(&inputs_one, "R", Some("s0"), &bindings),
            BridgeOutcome::Error(ValidationError::ConversionError { .. })
        ));

        // 2-subject snapshot must also return Error (exit 65), not Unsupported (exit 2).
        let def_src = r#"{
            "format": "archsig.atom-definition/1",
            "semantics": "archsig/0.6.0",
            "vocabularies": [{
                "semantics": "archsig/0.6.0",
                "namespace": "M",
                "version": "1",
                "dependencies": [],
                "declarations": [{
                    "kind": "entity",
                    "name": "M.Sys",
                    "meaning": "sys",
                    "parameters": [],
                    "fields": [
                        {"name": "a", "type": "Z", "meaning": "a"},
                        {"name": "b", "type": "Z", "meaning": "b"}
                    ],
                    "alignments": []
                }]
            }]
        }"#;
        let defs = check_definitions(&[("def.json", def_src.as_bytes())]).unwrap();
        let digest = defs.vocabularies()["M"].digest.clone();
        let law_src = format!(
            r#"law "archsig.law/2" semantics "archsig/0.6.0";
reading R {{
    use vocabulary M version "1" digest "{digest}";
    law required eq(s: Sys): s.a = s.b;
}}
"#
        );
        let map_src = format!(
            r#"{{
                "format": "archsig.archmap/2",
                "semantics": "archsig/0.6.0",
                "vocabularies": [{{"namespace": "M", "version": "1", "digest": "{digest}"}}],
                "sources": [
                    {{"id": "src_a", "uri": "file://a.rs", "revision": "r1", "digest": "sha256:0000000000000000000000000000000000000000000000000000000000000000"}}
                ],
                "origins": [
                    {{"id": "obs_static", "mode": "observed", "method": "static", "kind": "static_analysis", "locations": [{{"source": "src_a", "path": "a.rs", "span": [0, 5]}}]}}
                ],
                "snapshots": [{{
                    "id": "s0",
                    "origin": "obs_static",
                    "subjects": [
                        {{"id": "sys0", "type": "M.Sys", "origin": "obs_static"}},
                        {{"id": "sys1", "type": "M.Sys", "origin": "obs_static"}}
                    ],
                    "atoms": [
                        {{"id": "atom_a0", "subject": "sys0", "field": "M.Sys.a", "value": "2", "origin": "obs_static"}},
                        {{"id": "atom_b0", "subject": "sys0", "field": "M.Sys.b", "value": "3", "origin": "obs_static"}},
                        {{"id": "atom_a1", "subject": "sys1", "field": "M.Sys.a", "value": "4", "origin": "obs_static"}},
                        {{"id": "atom_b1", "subject": "sys1", "field": "M.Sys.b", "value": "4", "origin": "obs_static"}}
                    ]
                }}]
            }}"#
        );
        let sources = archsig_input::input::InputSources::from_bytes(
            vec![def_src.as_bytes().to_vec()],
            law_src.into_bytes(),
            map_src.into_bytes(),
        );
        let inputs_two =
            archsig_input::input::check_inputs(sources, &archsig_common::control::Control::unlimited())
                .unwrap();
        assert!(matches!(
            lower_reading_multisource(&inputs_two, "R", Some("s0"), &bindings),
            BridgeOutcome::Error(ValidationError::ConversionError { .. })
        ));
    }
}
