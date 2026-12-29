//! `CheckedBundle` → `UnifiedIr` 低下（Lowering）と正規 SHA-256 ダイジェスト算出（`computations.md §1`）。

use crate::dep_graph::{
    DepGraphInputs, MAX_CECH_SIMPLICES, build_cech_cover_with_control, build_dependency_graph,
};
use crate::error::{IrError, IrResult};
use crate::ir_digest::compute_ir_digest;
use crate::lower_laws::{
    expand_view_supports, lower_change_model, lower_correspondence_model, lower_exposes,
    lower_invariants, lower_operation_system, lower_views,
};
use crate::model::{
    CandidateFamily, ConstraintSystem, FieldState, IrAliasCandidate, IrCandidate, IrCompleteDecl,
    IrInterpretation, IrSnapshot, IrSubject, IrValue, ObjectModel, UnifiedIr, VisibilityCover,
};
use crate::provenance::{
    ProvenanceRef, resolve_provenance_cached, resolve_provenance_with_anchor_cached,
};
use archsig_common::control::{Checkpoint, Control};
use archsig_lang::ast::archmap::SourceAnchor;
use archsig_lang::ast::lock::LockFile;
use archsig_lang::check::CheckedBundle;
use archsig_lang::check::schema::ResolvedType;
use archsig_lang::digest::compute_schema_digests;
use archsig_lang::source_cache::SourceFileCache;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::Path;
use std::sync::Arc;

/// 検証済み DSL バンドルから不変の 8 コンポーネント `UnifiedIr` を構成する。
pub fn lower_bundle(bundle: &CheckedBundle, root_dir: Option<&Path>) -> IrResult<UnifiedIr> {
    let mut source_cache = SourceFileCache::default();
    lower_bundle_with_cache(bundle, root_dir, &mut source_cache)
}

/// 共有 `SourceFileCache` を使って `CheckedBundle` を `UnifiedIr` へローワリングする。
pub fn lower_bundle_with_cache(
    bundle: &CheckedBundle,
    root_dir: Option<&Path>,
    source_cache: &mut SourceFileCache,
) -> IrResult<UnifiedIr> {
    lower_bundle_with_control(bundle, root_dir, source_cache, &Control::unlimited())
}

/// `UnifiedIr` ローワリングのオプション。
#[derive(Clone, Copy, Debug)]
pub struct LowerOptions {
    /// `DependencyGraph` を構築するかどうか（`diff` / `verify --all-words` のみ参照、既定 `true`）。
    pub build_dependency_graph: bool,
}

impl Default for LowerOptions {
    fn default() -> Self {
        Self {
            build_dependency_graph: true,
        }
    }
}

/// 共有 `SourceFileCache` と協調中断 `Control` を使って `CheckedBundle` を `UnifiedIr` へローワリングする。
pub fn lower_bundle_with_control(
    bundle: &CheckedBundle,
    root_dir: Option<&Path>,
    source_cache: &mut SourceFileCache,
    control: &Control,
) -> IrResult<UnifiedIr> {
    lower_bundle_with_options(
        bundle,
        root_dir,
        source_cache,
        control,
        LowerOptions::default(),
    )
}

/// 明示的な `LowerOptions` を指定して `CheckedBundle` を `UnifiedIr` へローワリングする。
pub fn lower_bundle_with_options(
    bundle: &CheckedBundle,
    root_dir: Option<&Path>,
    source_cache: &mut SourceFileCache,
    control: &Control,
    options: LowerOptions,
) -> IrResult<UnifiedIr> {
    control
        .checkpoint(Checkpoint::Work)
        .map_err(|sig| IrError::interrupted(sig, "IR lowering interrupted"))?;
    let origins = build_provenances(bundle, root_dir, source_cache)?;
    let mut fact_prov_cache: BTreeMap<(String, Option<String>), ProvenanceRef> = BTreeMap::new();
    let object_model = build_object_model(
        bundle,
        &origins,
        root_dir,
        &mut fact_prov_cache,
        source_cache,
    )?;
    control
        .checkpoint(Checkpoint::Work)
        .map_err(|sig| IrError::interrupted(sig, "IR lowering interrupted"))?;
    let candidate_family = build_candidate_family(
        bundle,
        &origins,
        root_dir,
        &mut fact_prov_cache,
        source_cache,
    )?;

    let mut decl_kind_lookup = BTreeMap::new();
    if options.build_dependency_graph {
        for (mn, lm) in &bundle.laws.modules {
            for (dn, dk) in &lm.decl_kinds {
                decl_kind_lookup.insert(format!("{mn}.{dn}"), *dk);
            }
        }
    }

    let mut views = lower_views(&bundle.laws, &bundle.schemas)?;
    expand_view_supports(&mut views, &bundle.laws, &bundle.schemas);

    let exposes = lower_exposes(&bundle.laws, &bundle.schemas, &views)?;
    let invariants = lower_invariants(&bundle.laws, &bundle.schemas, &views);
    let cech_cover =
        build_cech_cover_with_control(&exposes, &invariants, MAX_CECH_SIMPLICES, control)?;
    let visibility_cover = VisibilityCover {
        views,
        exposes,
        cech_cover,
    };

    control
        .checkpoint(Checkpoint::Work)
        .map_err(|sig| IrError::interrupted(sig, "IR lowering interrupted"))?;
    let constraint_system = ConstraintSystem { invariants };
    let operation_system = lower_operation_system(
        bundle,
        &origins,
        root_dir,
        &mut fact_prov_cache,
        source_cache,
        &visibility_cover.views,
    )?;
    let change_model = lower_change_model(&bundle.laws, &bundle.schemas, &visibility_cover.views)?;
    let correspondence_model =
        lower_correspondence_model(&bundle.laws, &bundle.schemas, &visibility_cover.views)?;

    control
        .checkpoint(Checkpoint::Work)
        .map_err(|sig| IrError::interrupted(sig, "IR lowering interrupted"))?;
    let dependency_graph = if options.build_dependency_graph {
        build_dependency_graph(&DepGraphInputs {
            object_model: &object_model,
            operation_system: &operation_system,
            visibility_cover: &visibility_cover,
            constraint_system: &constraint_system,
            change_model: &change_model,
            correspondence_model: &correspondence_model,
            candidate_family: &candidate_family,
            decl_kind_lookup: &decl_kind_lookup,
        })
    } else {
        crate::model::DependencyGraph::default()
    };

    control
        .checkpoint(Checkpoint::Work)
        .map_err(|sig| IrError::interrupted(sig, "IR lowering interrupted"))?;
    let schema_digests = compute_schema_digests(&bundle.schemas);
    let mut ir = UnifiedIr {
        workspace_name: bundle.workspace.name.clone(),
        limits: bundle.workspace.limits.clone(),
        object_model,
        operation_system,
        visibility_cover,
        constraint_system,
        change_model,
        correspondence_model,
        candidate_family,
        dependency_graph,
        ir_digest: String::new(),
    };
    ir.ir_digest = compute_ir_digest(&ir, &schema_digests);
    Ok(ir)
}

fn build_provenances(
    bundle: &CheckedBundle,
    root_dir: Option<&Path>,
    source_cache: &mut SourceFileCache,
) -> IrResult<BTreeMap<String, ProvenanceRef>> {
    let lock: Option<&LockFile> = bundle.lock.as_ref();
    let mut out = BTreeMap::new();
    for (oid, origin) in &bundle.archmap.origins {
        out.insert(
            oid.clone(),
            resolve_provenance_cached(origin, lock, root_dir, Some(source_cache))?,
        );
    }
    Ok(out)
}

pub(crate) fn resolve_fact_provenance(
    origin_id: &str,
    fact_anchor: Option<&SourceAnchor>,
    origins: &BTreeMap<String, ProvenanceRef>,
    bundle: &CheckedBundle,
    root_dir: Option<&Path>,
    cache: &mut BTreeMap<(String, Option<String>), ProvenanceRef>,
    source_cache: &mut SourceFileCache,
) -> IrResult<ProvenanceRef> {
    let base = &origins[origin_id];
    let Some(anc) = fact_anchor else {
        return Ok(base.clone());
    };
    let origin_checked = &bundle.archmap.origins[origin_id];
    if origin_checked
        .anchor
        .as_ref()
        .is_some_and(|oa| oa.raw == anc.raw)
    {
        return Ok(base.clone());
    }
    let key = (origin_id.to_owned(), Some(anc.raw.clone()));
    if let Some(hit) = cache.get(&key) {
        return Ok(hit.clone());
    }
    let resolved = resolve_provenance_with_anchor_cached(
        origin_checked,
        Some(anc),
        bundle.lock.as_ref(),
        root_dir,
        Some(source_cache),
    )?;
    cache.insert(key, resolved.clone());
    Ok(resolved)
}

fn build_object_model(
    bundle: &CheckedBundle,
    origins: &BTreeMap<String, ProvenanceRef>,
    root_dir: Option<&Path>,
    fact_cache: &mut BTreeMap<(String, Option<String>), ProvenanceRef>,
    source_cache: &mut SourceFileCache,
) -> IrResult<ObjectModel> {
    let mut aligns = Vec::new();
    for s in bundle.schemas.schemas.values() {
        aligns.extend(s.aligns.clone());
    }
    let mut snapshots = BTreeMap::new();
    let mut lowered_subject_cache: HashMap<usize, Arc<IrSubject>> = HashMap::new();
    let empty_children = BTreeSet::new();
    for (sid, msnap) in &bundle.archmap.snapshots {
        let mut children_map: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for (subj_id, msubj) in &msnap.subjects {
            if let Some(owner) = &msubj.owned_by {
                children_map
                    .entry(owner.clone())
                    .or_default()
                    .insert(subj_id.clone());
            }
        }
        let mut subjects = BTreeMap::new();
        for (subj_id, msubj_arc) in &msnap.subjects {
            let expected_children = children_map.get(subj_id).unwrap_or(&empty_children);
            let ptr_key = Arc::as_ptr(msubj_arc) as usize;
            if let Some(cached) = lowered_subject_cache.get(&ptr_key)
                && &cached.children == expected_children
            {
                subjects.insert(subj_id.clone(), Arc::clone(cached));
                continue;
            }
            let msubj = msubj_arc.as_ref();
            let mut fields = BTreeMap::new();
            let schema_fields: Vec<(String, ResolvedType)> = if msubj.is_arrow {
                let arr = &bundle.schemas.arrows[&msubj.type_qname];
                let mut fs = vec![
                    (
                        "from".to_owned(),
                        endpoint_field_ty(&arr.from_entity, &arr.owned_by),
                    ),
                    (
                        "to".to_owned(),
                        endpoint_field_ty(&arr.to_entity, &arr.owned_by),
                    ),
                ];
                fs.extend(arr.fields.iter().map(|f| (f.name.clone(), f.ty.clone())));
                fs
            } else {
                bundle.schemas.entities[&msubj.type_qname]
                    .fields
                    .iter()
                    .map(|f| (f.name.clone(), f.ty.clone()))
                    .collect()
            };
            for (fname, fty) in schema_fields {
                if let Some(mf) = msubj.fields.get(&fname) {
                    let state = match &mf.value {
                        Some(value) => {
                            let prov = resolve_fact_provenance(
                                &mf.origin_id,
                                mf.anchor.as_ref(),
                                origins,
                                bundle,
                                root_dir,
                                fact_cache,
                                source_cache,
                            )?;
                            FieldState::Known {
                                value: crate::model::normalize_value_for_type(value, &mf.ty),
                                ty: mf.ty.clone(),
                                provenance: prov,
                            }
                        }
                        None => FieldState::Missing { ty: mf.ty.clone() },
                    };
                    fields.insert(fname, state);
                } else {
                    fields.insert(fname, FieldState::Missing { ty: fty });
                }
            }
            let arrow_endpoints = if msubj.is_arrow {
                let from_val = msubj
                    .fields
                    .get("from")
                    .and_then(|mf| mf.value.as_ref().and_then(extract_subject_ref));
                let to_val = msubj
                    .fields
                    .get("to")
                    .and_then(|mf| mf.value.as_ref().and_then(extract_subject_ref));
                Some((from_val, to_val))
            } else {
                None
            };
            let subj_prov = resolve_fact_provenance(
                &msubj.origin_id,
                msubj.anchor.as_ref(),
                origins,
                bundle,
                root_dir,
                fact_cache,
                source_cache,
            )?;
            let ir_subj = Arc::new(IrSubject {
                id: msubj.id.clone(),
                type_qname: msubj.type_qname.clone(),
                is_arrow: msubj.is_arrow,
                owned_by: msubj.owned_by.clone(),
                children: expected_children.clone(),
                arrow_endpoints,
                provenance: subj_prov,
                fields,
                missing_map_keys: msubj.missing_map_keys.clone(),
            });
            lowered_subject_cache.insert(ptr_key, Arc::clone(&ir_subj));
            subjects.insert(subj_id.clone(), ir_subj);
        }
        let mut completes = Vec::with_capacity(msnap.completes.len());
        for mc in &msnap.completes {
            let prov = resolve_fact_provenance(
                &mc.origin_id,
                mc.anchor.as_ref(),
                origins,
                bundle,
                root_dir,
                fact_cache,
                source_cache,
            )?;
            completes.push(IrCompleteDecl {
                type_qname: mc.type_qname.clone(),
                filter: mc.filter.clone(),
                provenance: prov,
            });
        }
        let subjects_by_type = IrSnapshot::build_subjects_by_type(&subjects);
        snapshots.insert(
            sid.clone(),
            IrSnapshot {
                id: msnap.id.clone(),
                mode: msnap.mode,
                extends: msnap.extends.clone(),
                provenance: origins[&msnap.by_origin].clone(),
                using_schemas: msnap.using_schemas.clone(),
                subjects,
                subjects_by_type,
                completes,
            },
        );
    }

    Ok(ObjectModel {
        schema_topo: bundle.schemas.topo_order.clone(),
        entities: bundle.schemas.entities.clone(),
        arrows: bundle.schemas.arrows.clone(),
        data_types: bundle.schemas.data_types.clone(),
        aligns,
        origins: origins.clone(),
        snapshot_topo: bundle.archmap.snapshot_topo.clone(),
        default_snapshot: bundle.archmap.default_snapshot.clone(),
        snapshots,
    })
}

fn endpoint_field_ty(ep: &str, owned_by: &(String, String)) -> ResolvedType {
    if ep == owned_by.1 {
        ResolvedType::Ref(ep.to_owned())
    } else {
        ResolvedType::Owned {
            target: ep.to_owned(),
            owner: owned_by.0.clone(),
        }
    }
}

fn extract_subject_ref(v: &IrValue) -> Option<String> {
    match v {
        IrValue::SubjectRef { subject, .. }
        | IrValue::SelfSubjectRef(subject)
        | IrValue::Ident(subject) => Some(subject.clone()),
        _ => None,
    }
}

fn build_candidate_family(
    bundle: &CheckedBundle,
    origins: &BTreeMap<String, ProvenanceRef>,
    root_dir: Option<&Path>,
    fact_cache: &mut BTreeMap<(String, Option<String>), ProvenanceRef>,
    source_cache: &mut SourceFileCache,
) -> IrResult<CandidateFamily> {
    let mut candidates_by_snapshot = BTreeMap::new();
    let mut aliases_by_snapshot = BTreeMap::new();
    for (sid, msnap) in &bundle.archmap.snapshots {
        let mut cands = Vec::with_capacity(msnap.candidates.len());
        for mc in &msnap.candidates {
            let prov = resolve_fact_provenance(
                &mc.origin_id,
                mc.anchor.as_ref(),
                origins,
                bundle,
                root_dir,
                fact_cache,
                source_cache,
            )?;
            cands.push(IrCandidate {
                snapshot: sid.clone(),
                subject: mc.subject.clone(),
                field: mc.field.clone(),
                value: mc.value.clone(),
                provenance: prov,
                from_snapshot: mc.from_snapshot.clone(),
            });
        }
        candidates_by_snapshot.insert(sid.clone(), cands);

        let mut aliases = Vec::with_capacity(msnap.aliases.len());
        for ma in &msnap.aliases {
            let prov = resolve_fact_provenance(
                &ma.origin_id,
                ma.anchor.as_ref(),
                origins,
                bundle,
                root_dir,
                fact_cache,
                source_cache,
            )?;
            aliases.push(IrAliasCandidate {
                snapshot: sid.clone(),
                lhs: ma.lhs.clone(),
                rhs: ma.rhs.clone(),
                provenance: prov,
                from_snapshot: ma.from_snapshot.clone(),
            });
        }
        aliases_by_snapshot.insert(sid.clone(), aliases);
    }

    let mut interpretations = BTreeMap::new();
    for (iid, interp) in &bundle.archmap.interpretations {
        let mut branch_origins = Vec::with_capacity(interp.branches.len());
        for b in &interp.branches {
            let prov = resolve_fact_provenance(
                &b.by_origin,
                b.anchor.as_ref(),
                origins,
                bundle,
                root_dir,
                fact_cache,
                source_cache,
            )?;
            branch_origins.push((b.id.clone(), prov));
        }
        interpretations.insert(
            iid.clone(),
            IrInterpretation {
                id: interp.id.clone(),
                on_snapshot: interp.on_snapshot.clone(),
                using_schemas: interp.using_schemas.clone(),
                branches: interp.branches.clone(),
                branch_origins,
            },
        );
    }

    Ok(CandidateFamily {
        candidates_by_snapshot,
        aliases_by_snapshot,
        interpretations,
    })
}
