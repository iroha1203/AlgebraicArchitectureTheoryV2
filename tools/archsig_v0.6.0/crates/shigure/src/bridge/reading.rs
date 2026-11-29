//! 通常 `reading` の `change` + `required law` + `view` から `CheckedShigureTask` への自動 lowering。

use super::BridgeOutcome;
use super::expr::{
    ExprLowerCtx, lower_law_equalities, lower_poly_ast, type_to_coeff_domain, unwrap_group,
};
use crate::convert::{
    ObservedLookup, ShigureBindings, bind_task_scalar_params, resolve_observed_coord_bound,
};
use crate::ir::change::{ChangeSpec, EditableTarget, EvalCondition, ParamDecl, PointDomain};
use crate::ir::presentation::{
    ComparisonPair, CoordDecl, CoordValue, LawKind, ObservationDecl, PhaseDecl, Presentation,
    SortDecl, StateComparison, StateLaw, WordTranslation,
};
use crate::ir::provenance::{OriginKind, Provenance, SourceRef};
use crate::ir::result::SilenceReason;
use crate::ir::term::{CoeffDomain, PolyExpr};
use crate::ir::validate::{CheckedShigureTask, ValidationError};
use crate::solver::ShigureQueryKind;
use archsig_common::types::Type;
use archsig_input::input::CheckedInputs;
use archsig_input::law::ast::{ExprKind, Role};
use archsig_input::law::model::Signature;
use std::collections::{BTreeMap, BTreeSet};

const ACTIVE_PHASE: &str = "Active";
const SCALAR_SORT: &str = "Scalar";

/// `decl_name`（`Reading.Change`, 一意な `Change`, または `change` が 1 件の `Reading`）を解決する。
pub fn resolve_reading_change_decl(
    inputs: &CheckedInputs,
    requested: &str,
) -> Result<String, ValidationError> {
    let decls = inputs.law().declarations();
    if let Some(d) = decls.get(requested)
        && matches!(d.signature, Signature::Change { .. })
    {
        return Ok(requested.to_owned());
    }
    let suffix = format!(".{requested}");
    let short_matches: Vec<&String> = decls
        .iter()
        .filter(|(k, d)| k.ends_with(&suffix) && matches!(d.signature, Signature::Change { .. }))
        .map(|(k, _)| k)
        .collect();
    match short_matches.as_slice() {
        [only] => return Ok((*only).clone()),
        many if many.len() > 1 => {
            return Err(ValidationError::ConversionError {
                detail: format!(
                    "ambiguous short change name `{requested}`; specify full `Reading.Change` among [{}]",
                    many.iter()
                        .map(|s| s.as_str())
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
            });
        }
        _ => {}
    }

    let reading_prefix = format!("{requested}.");
    let reading_changes: Vec<&String> = decls
        .iter()
        .filter(|(k, d)| {
            k.starts_with(&reading_prefix) && matches!(d.signature, Signature::Change { .. })
        })
        .map(|(k, _)| k)
        .collect();
    match reading_changes.as_slice() {
        [only] => Ok((*only).clone()),
        many if many.len() > 1 => Err(ValidationError::ConversionError {
            detail: format!(
                "reading `{requested}` has multiple `change` declarations ({}); specify `Reading.Change`",
                many.iter()
                    .map(|s| s.as_str())
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
        }),
        _ => Err(ValidationError::UnknownRef {
            kind: "change declaration",
            name: requested.to_owned(),
            context: "ReadingBridge".to_owned(),
        }),
    }
}

/// 通常 `reading` の `change` と同 `reading` 内の `required` law・スカラー `view` を
/// `CheckedShigureTask` へ自動変換する。
pub fn lower_reading_task(
    inputs: &CheckedInputs,
    decl_name: &str,
    snapshot_id: Option<&str>,
    bindings: &ShigureBindings,
) -> BridgeOutcome<CheckedShigureTask> {
    lower_reading_task_for_query(
        inputs,
        decl_name,
        snapshot_id,
        bindings,
        ShigureQueryKind::ConditionalSolutionSpace,
    )
}

/// 指定された `ShigureQueryKind` に適した既定点集合域で通常 `reading` を
/// `CheckedShigureTask` へ自動変換する。
pub fn lower_reading_task_for_query(
    inputs: &CheckedInputs,
    decl_name: &str,
    snapshot_id: Option<&str>,
    bindings: &ShigureBindings,
    query: ShigureQueryKind,
) -> BridgeOutcome<CheckedShigureTask> {
    let change_full = match resolve_reading_change_decl(inputs, decl_name) {
        Ok(name) => name,
        Err(err) => return BridgeOutcome::Error(err),
    };
    let law = inputs.law();
    let decl = &law.declarations()[&change_full];
    let Signature::Change {
        params,
        guard,
        body,
    } = &decl.signature
    else {
        unreachable!("resolved change declaration")
    };

    if guard.is_some() {
        return BridgeOutcome::Unsupported(SilenceReason::ApplicabilityConditionNotMet {
            condition: "change_guard_absent".to_owned(),
            detail: format!(
                "guarded change declaration `{change_full}` cannot be lowered to unconditional SHIGURE state map"
            ),
        });
    }
    let Some((target_param, rest_params)) = params.split_first() else {
        return BridgeOutcome::Unsupported(SilenceReason::ApplicabilityConditionNotMet {
            condition: "change_target_param".to_owned(),
            detail: format!("change `{change_full}` has no parameters"),
        });
    };
    let Type::Ref(entity_full) = &target_param.ty else {
        return BridgeOutcome::Unsupported(SilenceReason::ApplicabilityConditionNotMet {
            condition: "change_target_entity".to_owned(),
            detail: format!(
                "first parameter of `{change_full}` must be an Entity reference, got `{:?}`",
                target_param.ty.wire()
            ),
        });
    };

    let Some(def_decl) = law.definitions().declarations().get(entity_full) else {
        return BridgeOutcome::Error(ValidationError::UnknownRef {
            kind: "entity declaration",
            name: entity_full.clone(),
            context: change_full,
        });
    };
    let Some((ent_params, ent_fields)) = def_decl.signature.record_fields() else {
        return BridgeOutcome::Unsupported(SilenceReason::ApplicabilityConditionNotMet {
            condition: "entity_record_fields".to_owned(),
            detail: format!("declaration `{entity_full}` has no record fields"),
        });
    };

    let mut candidate_domains: BTreeSet<String> = BTreeSet::new();
    let mut scalar_field_names: Vec<(String, CoeffDomain)> = Vec::new();
    let mut all_record_fields: Vec<(&str, &Type)> = Vec::new();
    for f in ent_params.iter().chain(ent_fields) {
        all_record_fields.push((f.name.as_str(), &f.ty));
        if let Some(dom) = type_to_coeff_domain(&f.ty) {
            candidate_domains.insert(dom.to_string());
            scalar_field_names.push((f.name.to_string(), dom));
        }
    }
    let mut change_param_decls: Vec<(String, CoeffDomain)> = Vec::new();
    for p in rest_params {
        let Some(dom) = type_to_coeff_domain(&p.ty) else {
            return BridgeOutcome::Unsupported(SilenceReason::ApplicabilityConditionNotMet {
                condition: "change_scalar_params".to_owned(),
                detail: format!(
                    "parameter `{}` of `{change_full}` has non-scalar type `{:?}`",
                    p.name,
                    p.ty.wire()
                ),
            });
        };
        candidate_domains.insert(dom.to_string());
        change_param_decls.push((p.name.clone(), dom));
    }

    if scalar_field_names.is_empty() {
        return BridgeOutcome::Unsupported(SilenceReason::ApplicabilityConditionNotMet {
            condition: "entity_has_scalar_coords".to_owned(),
            detail: format!("entity `{entity_full}` has no scalar fields to bridge"),
        });
    }
    if candidate_domains.len() > 1 {
        return BridgeOutcome::Unsupported(SilenceReason::ApplicabilityConditionNotMet {
            condition: "uniform_coeff_domain".to_owned(),
            detail: format!(
                "entity `{entity_full}` and `{change_full}` mix multiple scalar domains ({})",
                candidate_domains.into_iter().collect::<Vec<_>>().join(", ")
            ),
        });
    }
    let coeff_domain = scalar_field_names[0].1.clone();
    let scalar_coord_set: BTreeSet<String> =
        scalar_field_names.iter().map(|(n, _)| n.clone()).collect();
    let param_var_set: BTreeSet<String> =
        change_param_decls.iter().map(|(n, _)| n.clone()).collect();

    let body_id = unwrap_group(law, *body);
    let Some(body_node) = law.program().nodes.get(body_id) else {
        return BridgeOutcome::Unsupported(SilenceReason::ApplicabilityConditionNotMet {
            condition: "change_body".to_owned(),
            detail: format!("missing body expression for `{change_full}`"),
        });
    };
    let ExprKind::With { base, updates } = &body_node.kind else {
        return BridgeOutcome::Unsupported(SilenceReason::ApplicabilityConditionNotMet {
            condition: "change_body_with_record".to_owned(),
            detail: format!(
                "change `{change_full}` body must be `<param> with {{ ... }}` (conditional `if`/`match` updates are not approximated)"
            ),
        });
    };
    let base_id = unwrap_group(law, *base);
    let base_is_root = matches!(
        law.program().nodes.get(base_id).map(|n| &n.kind),
        Some(ExprKind::Dotted(parts)) if parts.len() == 1 && parts[0].name == target_param.name
    );
    if !base_is_root {
        return BridgeOutcome::Unsupported(SilenceReason::ApplicabilityConditionNotMet {
            condition: "change_with_target".to_owned(),
            detail: format!(
                "`with` base in `{change_full}` must be `{}`",
                target_param.name
            ),
        });
    }

    let mut coord_updates: BTreeMap<String, PolyExpr> = BTreeMap::new();
    for (name, _) in &scalar_field_names {
        coord_updates.insert(name.clone(), PolyExpr::StateVar(name.clone()));
    }
    let change_ctx = ExprLowerCtx {
        law,
        domain: &coeff_domain,
        entity_full,
        root_param: &target_param.name,
        scalar_coords: &scalar_coord_set,
        param_vars: &param_var_set,
        local_vars: BTreeMap::new(),
        active_views: BTreeSet::new(),
        depth: 0,
        decl_name: &change_full,
    };
    for (fld, expr_id) in updates {
        if !scalar_coord_set.contains(&fld.name) {
            return BridgeOutcome::Unsupported(SilenceReason::ApplicabilityConditionNotMet {
                condition: "change_scalar_update".to_owned(),
                detail: format!(
                    "update to non-scalar field `{}` in `{change_full}` is outside bridge subset",
                    fld.name
                ),
            });
        }
        let lowered = match lower_poly_ast(&change_ctx, *expr_id) {
            Ok(e) => e,
            Err(silence) => return BridgeOutcome::Unsupported(silence),
        };
        coord_updates.insert(fld.name.clone(), lowered);
    }

    let empty_params = BTreeSet::new();
    let mut state_laws = Vec::new();
    let mut observations = Vec::new();
    let mut reading_origins: BTreeSet<SourceRef> =
        BTreeSet::from([
            SourceRef::new("law", OriginKind::HumanAdopted).with_law_declaration(&change_full)
        ]);

    for (dname, d) in law.declarations() {
        if d.reading != decl.reading {
            continue;
        }
        let d_ref = SourceRef::new("law", OriginKind::HumanAdopted).with_law_declaration(dname);
        match &d.signature {
            Signature::Law {
                role: Role::Required,
                params: lparams,
                guard: lguard,
                body: lbody,
            } => {
                if lguard.is_some() {
                    return BridgeOutcome::Unsupported(
                        SilenceReason::ApplicabilityConditionNotMet {
                            condition: "law_guard_absent".to_owned(),
                            detail: format!(
                                "guarded required law `{dname}` cannot be skipped or approximated"
                            ),
                        },
                    );
                }
                if lparams.len() != 1 || lparams[0].ty != Type::Ref(entity_full.clone()) {
                    return BridgeOutcome::Unsupported(
                        SilenceReason::ApplicabilityConditionNotMet {
                            condition: "law_single_entity_param".to_owned(),
                            detail: format!(
                                "required law `{dname}` parameters are outside single-entity bridge subset"
                            ),
                        },
                    );
                }
                let lctx = ExprLowerCtx {
                    law,
                    domain: &coeff_domain,
                    entity_full,
                    root_param: &lparams[0].name,
                    scalar_coords: &scalar_coord_set,
                    param_vars: &empty_params,
                    local_vars: BTreeMap::new(),
                    active_views: BTreeSet::new(),
                    depth: 0,
                    decl_name: dname,
                };
                let eqs = match lower_law_equalities(&lctx, *lbody) {
                    Ok(eqs) => eqs,
                    Err(silence) => return BridgeOutcome::Unsupported(silence),
                };
                let short = dname.rsplit_once('.').map_or(dname.as_str(), |(_, s)| s);
                for (i, eq) in eqs.into_iter().enumerate() {
                    let lname = if i == 0 {
                        short.to_owned()
                    } else {
                        format!("{short}_{i}")
                    };
                    state_laws.push(StateLaw {
                        name: lname,
                        kind: LawKind::Semantic,
                        polynomial: eq,
                        provenance: Some(d_ref.clone()),
                    });
                }
                reading_origins.insert(d_ref);
            }
            Signature::View {
                params: vparams,
                returns,
                body: vbody,
            } if vparams.len() == 1
                && vparams[0].ty == Type::Ref(entity_full.clone())
                && type_to_coeff_domain(returns).as_ref() == Some(&coeff_domain) =>
            {
                let vctx = ExprLowerCtx {
                    law,
                    domain: &coeff_domain,
                    entity_full,
                    root_param: &vparams[0].name,
                    scalar_coords: &scalar_coord_set,
                    param_vars: &empty_params,
                    local_vars: BTreeMap::new(),
                    active_views: BTreeSet::new(),
                    depth: 0,
                    decl_name: dname,
                };
                let expr = match lower_poly_ast(&vctx, *vbody) {
                    Ok(e) => e,
                    Err(silence) => return BridgeOutcome::Unsupported(silence),
                };
                let short = dname.rsplit_once('.').map_or(dname.as_str(), |(_, s)| s);
                observations.push(ObservationDecl {
                    name: short.to_owned(),
                    phase: ACTIVE_PHASE.to_owned(),
                    components: vec![expr],
                    provenance: Some(d_ref.clone()),
                });
                reading_origins.insert(d_ref);
            }
            _ => {}
        }
    }

    if observations.is_empty() {
        let base_ref =
            SourceRef::new("law", OriginKind::HumanAdopted).with_law_declaration(&change_full);
        observations.push(ObservationDecl {
            name: "state".to_owned(),
            phase: ACTIVE_PHASE.to_owned(),
            components: scalar_field_names
                .iter()
                .map(|(n, _)| PolyExpr::StateVar(n.clone()))
                .collect(),
            provenance: Some(base_ref),
        });
    }

    let archmap = inputs.archmap();
    let has_entity_in_archmap = archmap.snapshots().iter().any(|s| {
        snapshot_id.is_none_or(|sid| sid == s.id)
            && s.subjects
                .iter()
                .any(|subj| subj.ty.as_str() == entity_full)
    });
    let has_entity_subject_bind = bindings.subject_bindings.values().any(|target| {
        snapshot_id.is_none_or(|sid| sid == target.snapshot)
            && archmap.snapshots().iter().any(|s| {
                s.id == target.snapshot
                    && s.subjects
                        .iter()
                        .any(|subj| subj.id == target.subject && subj.ty.as_str() == entity_full)
            })
    });
    let has_entity_override = bindings.archmap_overrides.keys().any(|(snap, subj, fld)| {
        scalar_field_names
            .iter()
            .any(|(f, _)| fld == f || fld == &format!("{entity_full}.{f}"))
            && snapshot_id.is_none_or(|sid| sid == snap)
            && archmap.snapshots().iter().any(|s| {
                s.id == *snap
                    && s.subjects
                        .iter()
                        .any(|sb| sb.id == *subj && sb.ty.as_str() == entity_full)
            })
    });
    let has_entity_scalar_bind = scalar_field_names.iter().any(|(fname, _)| {
        bindings.scalar_bindings.contains_key(fname)
            || bindings
                .scalar_bindings
                .contains_key(&format!("{entity_full}.{fname}"))
    });
    let ground_coords = snapshot_id.is_some()
        || has_entity_in_archmap
        || has_entity_subject_bind
        || has_entity_override
        || has_entity_scalar_bind;

    let law_ref =
        SourceRef::new("law", OriginKind::HumanAdopted).with_law_declaration(&change_full);
    let mut coords = Vec::with_capacity(scalar_field_names.len());
    for (fname, _) in &scalar_field_names {
        let field_full = format!("{entity_full}.{fname}");
        let (value, provenance) = if ground_coords {
            match resolve_observed_coord_bound(
                archmap,
                snapshot_id,
                bindings,
                Some(fname),
                ObservedLookup::Entity {
                    entity: entity_full,
                    field: &field_full,
                },
                &coeff_domain,
                &law_ref,
            ) {
                Ok((cv, refs)) => {
                    let first = refs.first().cloned();
                    for r in refs {
                        reading_origins.insert(r);
                    }
                    (cv, first)
                }
                Err(e) => return BridgeOutcome::Error(e),
            }
        } else {
            (CoordValue::Symbolic, Some(law_ref.clone()))
        };
        coords.push(CoordDecl {
            name: fname.clone(),
            sort: SCALAR_SORT.to_owned(),
            value,
            provenance,
        });
    }

    let make_pres = |suffix: &str| Presentation {
        name: format!("{change_full}::{suffix}"),
        coeff_domain: coeff_domain.clone(),
        sorts: vec![SortDecl {
            name: SCALAR_SORT.to_owned(),
            rank: 1,
            coeff_domain: coeff_domain.clone(),
            provenance: Some(law_ref.clone()),
        }],
        phases: vec![PhaseDecl {
            name: ACTIVE_PHASE.to_owned(),
            coords: coords.clone(),
            state_laws: state_laws.clone(),
            provenance: Some(law_ref.clone()),
        }],
        operations: vec![],
        observations: observations.clone(),
        provenance: Provenance::new(reading_origins.iter().cloned().collect(), vec![]),
    };

    let mut pair = ComparisonPair {
        before: make_pres("before"),
        after: make_pres("after"),
        state_comparisons: vec![StateComparison {
            after_phase: ACTIVE_PHASE.to_owned(),
            before_phase: ACTIVE_PHASE.to_owned(),
            map: coord_updates,
            provenance: Some(law_ref.clone()),
        }],
        word_translation: WordTranslation::default(),
    };

    let mut change_spec = ChangeSpec {
        name: format!("{change_full}::change"),
        coeff_domain: coeff_domain.clone(),
        parameters: change_param_decls
            .into_iter()
            .map(|(n, dom)| ParamDecl {
                name: n,
                coeff_domain: dom,
                provenance: Some(law_ref.clone()),
            })
            .collect(),
        fixed: vec![],
        editable: vec![EditableTarget::StateComparisonExpr {
            after_phase: ACTIVE_PHASE.to_owned(),
        }],
        provenance: Provenance::new(vec![law_ref.clone()], vec![]),
    };
    let mut eval_opt = if query == ShigureQueryKind::InteractionAnalysis {
        // G-141 F11 の相互作用解析は UniversalRing 上で定義されるため、明示的評価条件を付けない。
        None
    } else {
        let point_domain = match &coeff_domain {
            CoeffDomain::Z => PointDomain::IntegerPoints,
            CoeffDomain::Q => PointDomain::RationalPoints,
            CoeffDomain::Fp(p) => PointDomain::FiniteFieldPoints(p.clone()),
        };
        Some(EvalCondition {
            name: format!("{change_full}::eval"),
            evaluations: vec![],
            equations: vec![],
            invertibles: vec![],
            point_domain,
            provenance: Provenance::new(vec![law_ref], vec![]),
        })
    };
    if let Err(err) = bind_task_scalar_params(&mut pair, &mut change_spec, &mut eval_opt, bindings)
    {
        return BridgeOutcome::Error(err);
    }

    match CheckedShigureTask::validate(pair, change_spec, eval_opt) {
        Ok(task) => BridgeOutcome::Lowered(task),
        Err(err) => BridgeOutcome::Error(err),
    }
}
