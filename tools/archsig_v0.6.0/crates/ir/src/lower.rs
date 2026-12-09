//! `CheckedBundle` → `UnifiedIr` 低下（Lowering）と正規 SHA-256 ダイジェスト算出（`computations.md §1`）。

use crate::dep_graph::{DepGraphInputs, build_cech_cover, build_dependency_graph};
use crate::error::{IrError, IrResult};
use crate::ir_digest::compute_ir_digest;
use crate::lower_laws::{
    expand_view_supports, lower_change_model, lower_correspondence_model, lower_exposes,
    lower_invariants, lower_operation_system, lower_views,
};
use crate::model::{
    CandidateFamily, ConstraintSystem, FieldState, IrAliasCandidate, IrCandidate, IrCompleteDecl,
    IrDeclKind, IrInterpretation, IrRat, IrSnapshot, IrSubject, IrValue, ObjectModel, UnifiedIr,
    VisibilityCover,
};
use crate::provenance::{
    ProvenanceRef, resolve_provenance_cached, resolve_provenance_with_anchor_cached,
};
use archsig_lang::ast::archmap::{SourceAnchor, ValueExpr, ValueExprKind};
use archsig_lang::ast::lock::LockFile;
use archsig_lang::check::CheckedBundle;
use archsig_lang::check::schema::{CheckedData, ResolvedType};
use archsig_lang::digest::compute_schema_digests;
use archsig_lang::fmt::expr::format_expr;
use archsig_lang::source_cache::SourceFileCache;
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::Zero;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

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
    let origins = build_provenances(bundle, root_dir, source_cache)?;
    let mut fact_prov_cache: BTreeMap<(String, Option<String>), ProvenanceRef> = BTreeMap::new();
    let object_model = build_object_model(
        bundle,
        &origins,
        root_dir,
        &mut fact_prov_cache,
        source_cache,
    )?;
    let candidate_family = build_candidate_family(
        bundle,
        &origins,
        root_dir,
        &mut fact_prov_cache,
        source_cache,
    )?;

    let mut decl_kind_lookup = BTreeMap::new();
    for (mn, lm) in &bundle.laws.modules {
        for (dn, dk) in &lm.decl_kinds {
            decl_kind_lookup.insert(format!("{mn}.{dn}"), IrDeclKind::from_lang(*dk));
        }
    }

    let mut views = lower_views(&bundle.laws, &bundle.schemas)?;
    expand_view_supports(&mut views, &bundle.laws, &bundle.schemas);

    let exposes = lower_exposes(&bundle.laws, &bundle.schemas, &views)?;
    let invariants = lower_invariants(&bundle.laws, &bundle.schemas, &views);
    let cech_cover = build_cech_cover(&exposes, &invariants);
    let visibility_cover = VisibilityCover {
        views,
        exposes,
        cech_cover,
    };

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

    let dependency_graph = build_dependency_graph(&DepGraphInputs {
        object_model: &object_model,
        operation_system: &operation_system,
        visibility_cover: &visibility_cover,
        constraint_system: &constraint_system,
        change_model: &change_model,
        correspondence_model: &correspondence_model,
        candidate_family: &candidate_family,
        decl_kind_lookup: &decl_kind_lookup,
    });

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
        for (subj_id, msubj) in &msnap.subjects {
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
                    let prov = resolve_fact_provenance(
                        &mf.origin_id,
                        mf.anchor.as_ref(),
                        origins,
                        bundle,
                        root_dir,
                        fact_cache,
                        source_cache,
                    )?;
                    let state = match try_lower_value_expr_with_type(
                        &mf.value,
                        Some(&mf.ty),
                        &msnap.using_schemas,
                        &bundle.schemas.data_types,
                    )? {
                        Some(value) => FieldState::Known {
                            value,
                            ty: mf.ty.clone(),
                            provenance: prov,
                        },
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
                    .and_then(|mf| extract_subject_ref(&mf.value));
                let to_val = msubj
                    .fields
                    .get("to")
                    .and_then(|mf| extract_subject_ref(&mf.value));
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
            subjects.insert(
                subj_id.clone(),
                IrSubject {
                    id: msubj.id.clone(),
                    type_qname: msubj.type_qname.clone(),
                    is_arrow: msubj.is_arrow,
                    owned_by: msubj.owned_by.clone(),
                    children: children_map.get(subj_id).cloned().unwrap_or_default(),
                    arrow_endpoints,
                    provenance: subj_prov,
                    fields,
                    missing_map_keys: msubj.missing_map_keys.clone(),
                },
            );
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

fn extract_subject_ref(v: &ValueExpr) -> Option<String> {
    match &v.kind {
        ValueExprKind::SnapRef { subject, .. } | ValueExprKind::Ident(subject) => {
            Some(subject.clone())
        }
        ValueExprKind::Annotated { expr, .. } => extract_subject_ref(expr),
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
            let cand_ty = msnap
                .subjects
                .get(&mc.subject)
                .and_then(|s| schema_field_type(bundle, &s.type_qname, &mc.field));
            cands.push(IrCandidate {
                snapshot: sid.clone(),
                subject: mc.subject.clone(),
                field: mc.field.clone(),
                value: try_lower_value_expr_with_type(
                    &mc.value,
                    cand_ty.as_ref(),
                    &msnap.using_schemas,
                    &bundle.schemas.data_types,
                )?,
                provenance: prov,
                from_snapshot: mc.from_snapshot.clone(),
                raw: mc.clone(),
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
                raw: ma.clone(),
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

fn schema_field_type(
    bundle: &CheckedBundle,
    type_qname: &str,
    field: &str,
) -> Option<ResolvedType> {
    bundle
        .schemas
        .entities
        .get(type_qname)
        .and_then(|e| {
            e.fields
                .iter()
                .find(|f| f.name == field)
                .map(|f| f.ty.clone())
        })
        .or_else(|| {
            bundle.schemas.arrows.get(type_qname).and_then(|a| {
                a.fields
                    .iter()
                    .find(|f| f.name == field)
                    .map(|f| f.ty.clone())
            })
        })
}

pub(crate) struct ValueLowerCtx<'a> {
    pub(crate) using_schemas: &'a [String],
    pub(crate) data_types: &'a BTreeMap<String, CheckedData>,
}

/// 型・スキーマ情報を伴って `ValueExpr` を正規化済み `Option<IrValue>` へ変換する。
pub fn try_lower_value_expr_with_type(
    val: &ValueExpr,
    expected_ty: Option<&ResolvedType>,
    using_schemas: &[String],
    data_types: &BTreeMap<String, CheckedData>,
) -> IrResult<Option<IrValue>> {
    let lctx = ValueLowerCtx {
        using_schemas,
        data_types,
    };
    lower_value_expr_depth(val, expected_ty, Some(&lctx), 0)
}

/// `ValueExpr` を決定論的かつ `Missing` (`None`) と分離された `Option<IrValue>` へ変換する。
/// 深さ上限超過時は `Missing` と混同せず `IrError::invalid("nesting_depth_exceeded", ...)` を返す。
pub fn try_lower_value_expr(val: &ValueExpr) -> IrResult<Option<IrValue>> {
    lower_value_expr_depth(val, None, None, 0)
}

fn lower_value_expr_depth(
    val: &ValueExpr,
    expected_ty: Option<&ResolvedType>,
    lctx: Option<&ValueLowerCtx<'_>>,
    depth: usize,
) -> IrResult<Option<IrValue>> {
    if depth >= archsig_lang::parser::MAX_NESTING_DEPTH {
        return Err(IrError::invalid(
            "nesting_depth_exceeded",
            format!(
                "value expression nesting depth exceeds maximum allowed ({})",
                archsig_lang::parser::MAX_NESTING_DEPTH
            ),
        ));
    }
    archsig_common::maybe_grow_stack(|| lower_value_expr_depth_inner(val, expected_ty, lctx, depth))
}

fn resolve_ctor_meta<'a>(
    path: &archsig_lang::ast::types::TypeRef,
    expected_ty: Option<&ResolvedType>,
    lctx: Option<&ValueLowerCtx<'a>>,
) -> Option<(String, &'a [ResolvedType])> {
    let ctx = lctx?;
    let segs = &path.segments;
    if let Some(ResolvedType::Data(dq)) = expected_ty
        && let Some(dt) = ctx.data_types.get(dq)
    {
        let short = if segs.len() == 3 {
            &segs[2]
        } else if segs.len() == 2 {
            &segs[1]
        } else {
            return None;
        };
        if let Some(ctor) = dt.ctors.iter().find(|c| &c.name == short) {
            return Some((ctor.qname.clone(), &ctor.args));
        }
    }
    if segs.len() == 3 {
        let dq = format!("{}.{}", segs[0], segs[1]);
        if let Some(dt) = ctx.data_types.get(&dq)
            && let Some(ctor) = dt.ctors.iter().find(|c| c.name == segs[2])
        {
            return Some((ctor.qname.clone(), &ctor.args));
        }
    } else if segs.len() == 2 {
        let mut found = None;
        for s in ctx.using_schemas {
            let dq = format!("{s}.{}", segs[0]);
            if let Some(dt) = ctx.data_types.get(&dq)
                && let Some(ctor) = dt.ctors.iter().find(|c| c.name == segs[1])
            {
                if found.is_some() {
                    return None;
                }
                found = Some((ctor.qname.clone(), ctor.args.as_slice()));
            }
        }
        if found.is_some() {
            return found;
        }
    }
    None
}

fn lower_value_expr_depth_inner(
    val: &ValueExpr,
    expected_ty: Option<&ResolvedType>,
    lctx: Option<&ValueLowerCtx<'_>>,
    depth: usize,
) -> IrResult<Option<IrValue>> {
    match &val.kind {
        ValueExprKind::Missing => Ok(None),
        ValueExprKind::Unit => Ok(Some(IrValue::Unit)),
        ValueExprKind::Bool(b) => Ok(Some(IrValue::Bool(*b))),
        ValueExprKind::String(s) => Ok(Some(IrValue::Str(s.clone()))),
        ValueExprKind::Int(n) => Ok(Some(IrValue::Int(n.clone()))),
        ValueExprKind::Rat { num, den } => {
            let rat = IrRat::try_new(num.clone(), den.clone()).ok_or_else(|| {
                IrError::invalid(
                    "zero_denominator",
                    format!("rational literal `{num}/{den}` has zero denominator"),
                )
            })?;
            Ok(Some(IrValue::Rat(rat)))
        }
        ValueExprKind::Fp(fp) => {
            let value = if fp.modulus.is_zero() {
                fp.value.clone()
            } else {
                fp.value.mod_floor(&BigInt::from(fp.modulus.clone()))
            };
            Ok(Some(IrValue::Fp {
                value,
                modulus: fp.modulus.clone(),
            }))
        }
        ValueExprKind::SnapRef { snapshot, subject } => Ok(Some(IrValue::SubjectRef {
            snapshot: snapshot.clone(),
            subject: subject.clone(),
        })),
        ValueExprKind::Ident(s) => Ok(Some(IrValue::Ident(s.clone()))),
        ValueExprKind::None => Ok(Some(IrValue::None)),
        ValueExprKind::Some(inner) => {
            let inner_ty = match expected_ty {
                Some(ResolvedType::Option(t)) => Some(t.as_ref()),
                _ => None,
            };
            Ok(lower_value_expr_depth(inner, inner_ty, lctx, depth + 1)?
                .map(|v| IrValue::Some(Box::new(v))))
        }
        ValueExprKind::Annotated { expr, .. } => {
            lower_value_expr_depth(expr, expected_ty, lctx, depth + 1)
        }
        ValueExprKind::Tuple(items) => {
            let item_tys = match expected_ty {
                Some(ResolvedType::Tuple(ts)) if ts.len() == items.len() => Some(ts.as_slice()),
                _ => None,
            };
            let mut out = Vec::with_capacity(items.len());
            for (idx, item) in items.iter().enumerate() {
                let it = item_tys.and_then(|ts| ts.get(idx));
                let Some(v) = lower_value_expr_depth(item, it, lctx, depth + 1)? else {
                    return Ok(None);
                };
                out.push(v);
            }
            Ok(Some(IrValue::Tuple(out)))
        }
        ValueExprKind::List(items) => {
            let elem_ty = match expected_ty {
                Some(ResolvedType::List(t)) => Some(t.as_ref()),
                _ => None,
            };
            let mut out = Vec::with_capacity(items.len());
            for item in items {
                let Some(v) = lower_value_expr_depth(item, elem_ty, lctx, depth + 1)? else {
                    return Ok(None);
                };
                out.push(v);
            }
            Ok(Some(IrValue::List(out)))
        }
        ValueExprKind::Set(items) => {
            let elem_ty = match expected_ty {
                Some(ResolvedType::Set(t)) => Some(t.as_ref()),
                _ => None,
            };
            let mut vals = Vec::with_capacity(items.len());
            for item in items {
                let Some(v) = lower_value_expr_depth(item, elem_ty, lctx, depth + 1)? else {
                    return Ok(None);
                };
                vals.push(v);
            }
            vals.sort();
            vals.dedup();
            Ok(Some(IrValue::Set(vals)))
        }
        ValueExprKind::Map(entries) => {
            let (k_ty, v_ty) = match expected_ty {
                Some(ResolvedType::Map(k, v)) => (Some(k.as_ref()), Some(v.as_ref())),
                _ => (None, None),
            };
            let mut pairs = Vec::with_capacity(entries.len());
            for (k, v) in entries {
                let Some(lk) = lower_value_expr_depth(k, k_ty, lctx, depth + 1)? else {
                    return Ok(None);
                };
                let Some(lv) = lower_value_expr_depth(v, v_ty, lctx, depth + 1)? else {
                    return Ok(None);
                };
                pairs.push((lk, lv));
            }
            pairs.sort();
            Ok(Some(IrValue::Map(pairs)))
        }
        ValueExprKind::Ctor { path, args } => {
            let meta = resolve_ctor_meta(path, expected_ty, lctx);
            let (resolved_path, arg_tys) = match meta {
                Some((qname, tys)) if tys.len() == args.len() => (qname, Some(tys)),
                _ => (path.joined(), None),
            };
            let mut out = Vec::with_capacity(args.len());
            for (idx, a) in args.iter().enumerate() {
                let at = arg_tys.and_then(|ts| ts.get(idx));
                let Some(v) = lower_value_expr_depth(a, at, lctx, depth + 1)? else {
                    return Ok(None);
                };
                out.push(v);
            }
            Ok(Some(IrValue::Ctor {
                path: resolved_path,
                args: out,
            }))
        }
        ValueExprKind::Fn { params, body } => Ok(Some(IrValue::Fn {
            params: params.iter().map(|p| p.name.clone()).collect(),
            body_repr: format_expr(body),
        })),
    }
}
