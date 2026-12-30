//! Group E (E3 — 定理 23.9 / 23.10): 最小線形実現ハンドル（`plan-obs --from-trace`）の
//! 構築・`solve --on <handle>` 用オーバーレイ生成・`plan-obs --test-cases --on <handle>` 補助。

use crate::shigure_bridge::parse_scalar_lit_str;
use archsig_ir::minimal_realization::{
    PersistedMinimalRealization, PersistedRealizationOp, PersistedRealizationSort,
};
use archsig_ir::model::{FieldState, IrRat, IrValue};
use archsig_ir::overlay::SnapshotOverlay;
use archsig_ir::{IrError, IrResult, UnifiedIr};
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::ir::result::hankel::HankelSynthesisDetail;
use archsig_shigure::ir::term::{CoeffDomain, ScalarLit};
use num_bigint::{BigInt, BigUint};
use std::collections::BTreeMap;

/// `HankelSynthesisDetail` から永続化用 [`PersistedMinimalRealization`] を組み立てる。
pub(crate) fn build_persisted_minimal_realization(
    ir: &UnifiedIr,
    trace_id: &str,
    domain: &CoeffDomain,
    synth: &HankelSynthesisDetail,
    max_word_len: usize,
) -> PersistedMinimalRealization {
    let mut sorts = Vec::with_capacity(synth.reconstructed_sorts.len());
    for sr in &synth.reconstructed_sorts {
        let state_dim = sr.input_matrix.len();
        let state_var_names = resolve_sort_state_var_names(ir, &sr.sort, state_dim, domain);
        sorts.push(PersistedRealizationSort {
            sort: sr.sort.clone(),
            state_dim,
            hankel_rank: sr.hankel_rank,
            input_matrix: sr.input_matrix.clone(),
            output_matrix: sr.output_matrix.clone(),
            state_var_names,
        });
    }
    let ops = synth
        .reconstructed_ops
        .iter()
        .map(|o| PersistedRealizationOp {
            op: o.op.clone(),
            src: o.src.clone(),
            dst: o.dst.clone(),
            matrix: o.matrix.clone(),
        })
        .collect();
    PersistedMinimalRealization {
        trace_id: trace_id.to_owned(),
        coeff_domain: domain.to_string(),
        sorts,
        ops,
        max_word_length_checked: max_word_len,
        verified: synth.reevaluation.matched,
    }
}

fn resolve_sort_state_var_names(
    ir: &UnifiedIr,
    sort_name: &str,
    state_dim: usize,
    domain: &CoeffDomain,
) -> Vec<String> {
    let ent = ir
        .resolve_entity_qname(sort_name)
        .and_then(|q| ir.object_model.entities.get(&q));
    if let Some(e) = ent {
        let matching: Vec<String> = e
            .fields
            .iter()
            .filter(|f| match (&f.ty, domain) {
                (ResolvedType::Z, CoeffDomain::Z) | (ResolvedType::Q, CoeffDomain::Q) => true,
                (ResolvedType::Fp(p1), CoeffDomain::Fp(p2)) => p1 == p2,
                _ => false,
            })
            .map(|f| f.name.clone())
            .collect();
        if matching.len() == state_dim {
            return matching;
        }
    }
    (0..state_dim).map(|i| format!("x{i}")).collect()
}

/// `"Z"`, `"Q"`, `"Fp(p)"` を [`CoeffDomain`] へパースする。
pub(crate) fn parse_coeff_domain_str(raw: &str) -> IrResult<CoeffDomain> {
    let s = raw.trim();
    if s == "Z" {
        return Ok(CoeffDomain::Z);
    }
    if s == "Q" {
        return Ok(CoeffDomain::Q);
    }
    if let Some(inner) = s.strip_prefix("Fp(").and_then(|x| x.strip_suffix(')')) {
        let p = inner.trim().parse::<BigUint>().map_err(|_| {
            IrError::invalid(
                "invalid_handle",
                format!("invalid finite-field modulus in coeff_domain `{raw}`"),
            )
        })?;
        return Ok(CoeffDomain::Fp(p));
    }
    Err(IrError::invalid(
        "invalid_handle",
        format!("unsupported coeff_domain `{raw}` in minimal realization handle"),
    ))
}

/// `ScalarLit` を IR 値（[`IrValue`]）へ変換する。
pub(crate) fn scalar_lit_to_ir_value(lit: &ScalarLit, domain: &CoeffDomain) -> IrResult<IrValue> {
    match (lit, domain) {
        (ScalarLit::Z(n), CoeffDomain::Z) => Ok(IrValue::Int(n.clone())),
        (ScalarLit::Z(n), CoeffDomain::Q) => Ok(IrValue::Rat(IrRat::from_int(n.clone()))),
        (ScalarLit::Q { num, den }, CoeffDomain::Q) => {
            let r = IrRat::try_new(num.clone(), den.clone()).ok_or_else(|| {
                IrError::invalid("invalid_handle", "zero denominator in Q literal")
            })?;
            Ok(IrValue::Rat(r))
        }
        (ScalarLit::Fp { value, modulus }, CoeffDomain::Fp(dom_p)) if modulus == dom_p => {
            Ok(IrValue::Fp {
                value: BigInt::from(value.clone()),
                modulus: modulus.clone(),
            })
        }
        (ScalarLit::Z(n), CoeffDomain::Fp(dom_p)) => {
            let m_bi = BigInt::from(dom_p.clone());
            let rem = ((n % &m_bi) + &m_bi) % &m_bi;
            Ok(IrValue::Fp {
                value: rem,
                modulus: dom_p.clone(),
            })
        }
        _ => Err(IrError::invalid(
            "invalid_handle",
            format!("scalar literal `{lit}` does not match coeff_domain `{domain}`"),
        )),
    }
}

/// 最小実現の初期状態 $x_0$（`input_matrix` 列 0）から対象スナップショット上の [`SnapshotOverlay`] を構成する。
pub(crate) fn build_overlay_from_minimal_realization(
    ir: &UnifiedIr,
    snap_id: &str,
    mr: &PersistedMinimalRealization,
    handle_id: &str,
) -> IrResult<SnapshotOverlay> {
    let domain = parse_coeff_domain_str(&mr.coeff_domain)?;
    let snap = ir.object_model.snapshots.get(snap_id).ok_or_else(|| {
        IrError::usage(
            "unknown_snapshot",
            format!("snapshot `{snap_id}` not found"),
        )
    })?;
    let mut ov = SnapshotOverlay::for_snapshot(snap_id);
    ov.source_handle = Some(handle_id.to_owned());

    let mut applied = 0usize;
    for s in &mr.sorts {
        if s.state_dim == 0 || s.input_matrix.iter().any(Vec::is_empty) {
            return Err(IrError::invalid(
                "invalid_handle",
                format!(
                    "minimal realization sort `{}` has empty input matrix",
                    s.sort
                ),
            ));
        }
        let Some(resolved_qname) = ir.resolve_entity_qname_checked(&s.sort)? else {
            return Err(IrError::invalid(
                "realization_schema_mismatch",
                format!(
                    "minimal realization sort `{}` does not match any schema entity in IR",
                    s.sort
                ),
            ));
        };
        let matching_subjects: Vec<&str> = snap
            .subjects
            .iter()
            .filter(|(_, su)| su.type_qname == resolved_qname)
            .map(|(sid, _)| sid.as_str())
            .collect();
        for sid in matching_subjects {
            let subj = &snap.subjects[sid];
            let Some(ent) = ir.object_model.entities.get(&subj.type_qname) else {
                continue;
            };
            let entity_field_types: BTreeMap<&str, &ResolvedType> = ent
                .fields
                .iter()
                .map(|f| (f.name.as_str(), &f.ty))
                .collect();
            for (row_idx, fname) in s.state_var_names.iter().enumerate() {
                let Some(&fty) = entity_field_types.get(fname.as_str()) else {
                    return Err(IrError::invalid(
                        "realization_schema_mismatch",
                        format!(
                            "minimal realization coordinate `{fname}` does not exist on entity `{}` (subject `{sid}`)",
                            subj.type_qname
                        ),
                    ));
                };
                let type_ok = match (&domain, fty) {
                    (CoeffDomain::Z, ResolvedType::Z) => true,
                    (CoeffDomain::Q, ResolvedType::Q) => true,
                    (CoeffDomain::Fp(p), ResolvedType::Fp(q)) => p == q,
                    _ => false,
                };
                if !type_ok {
                    return Err(IrError::invalid(
                        "realization_schema_mismatch",
                        format!(
                            "minimal realization coordinate `{fname}` has domain `{domain}` incompatible with entity field `{}.{fname}`",
                            subj.type_qname
                        ),
                    ));
                }
                let lit = parse_scalar_lit_str(&s.input_matrix[row_idx][0], &domain).ok_or_else(
                    || {
                        IrError::invalid(
                            "invalid_handle",
                            format!(
                                "invalid input scalar `{}` for domain `{domain}`",
                                s.input_matrix[row_idx][0]
                            ),
                        )
                    },
                )?;
                let val = scalar_lit_to_ir_value(&lit, &domain)?;
                ov.insert_known((sid.to_owned(), fname.clone()), val);
                applied += 1;
            }
        }
    }
    if applied == 0 {
        return Err(IrError::invalid(
            "realization_schema_mismatch",
            format!(
                "minimal realization handle `{handle_id}` matched no entity subjects in snapshot `{snap_id}`"
            ),
        ));
    }
    Ok(ov)
}

/// 候補オーバーレイを対象スナップショットへ適用する前の fail-closed 整合性検査
/// （主体存在・エンティティ型一致・対象フィールド存在・値型適合性）を `verify` / `solve` / `plan-obs` で共通実施する。
pub(crate) fn validate_overlay_for_target_snapshot(
    ir: &UnifiedIr,
    snap_id: &str,
    ov: &SnapshotOverlay,
    handle_label: &str,
) -> IrResult<()> {
    let Some(target_snap) = ir.object_model.snapshots.get(snap_id) else {
        return Err(IrError::usage(
            "unknown_snapshot",
            format!("snapshot `{snap_id}` not found"),
        ));
    };
    let src_sid = ov.snapshot_id.as_deref();
    let src_snap = src_sid.and_then(|s| ir.object_model.snapshots.get(s));
    let cross_snap = src_sid.is_some_and(|s| s != snap_id);

    for ((subj, field), entry) in ov.override_iter() {
        let Some(target_subj) = target_snap.subjects.get(subj) else {
            return Err(IrError::usage(
                "snapshot_mismatch",
                format!(
                    "handle `{handle_label}` references subject `{subj}` which is absent from target snapshot `{snap_id}`"
                ),
            ));
        };
        if cross_snap
            && let Some(ss) = src_snap
            && let Some(src_subj) = ss.subjects.get(subj)
            && src_subj.type_qname != target_subj.type_qname
        {
            return Err(IrError::usage(
                "snapshot_mismatch",
                format!(
                    "handle `{handle_label}` subject `{subj}` has entity type `{}` in `{}`, which does not match `{}` in `{snap_id}`",
                    src_subj.type_qname,
                    src_sid.unwrap_or(""),
                    target_subj.type_qname
                ),
            ));
        }
        let target_ty = target_subj
            .fields
            .get(field)
            .map(|fs| match fs {
                FieldState::Known { ty, .. } | FieldState::Missing { ty } => ty.clone(),
            })
            .or_else(|| {
                ir.object_model
                    .entities
                    .get(&target_subj.type_qname)
                    .and_then(|e| e.fields.iter().find(|f| f.name == *field))
                    .map(|f| f.ty.clone())
            });
        let Some(target_ty) = target_ty else {
            return Err(IrError::usage(
                "snapshot_mismatch",
                format!(
                    "handle `{handle_label}` overrides `{subj}.{field}`, which does not exist on entity `{}` in snapshot `{snap_id}`",
                    target_subj.type_qname
                ),
            ));
        };
        if let archsig_ir::OverlayEntry::Known(val) = entry
            && !ir_value_compatible_with_type(val, &target_ty)
        {
            return Err(IrError::usage(
                "snapshot_mismatch",
                format!(
                    "handle `{handle_label}` override value for `{subj}.{field}` is incompatible with field type `{target_ty:?}` on entity `{}` in snapshot `{snap_id}`",
                    target_subj.type_qname
                ),
            ));
        }
    }
    Ok(())
}

fn ir_value_compatible_with_type(val: &IrValue, ty: &ResolvedType) -> bool {
    match (val, ty) {
        (IrValue::Unit, ResolvedType::Unit)
        | (IrValue::Bool(_), ResolvedType::Bool)
        | (IrValue::Int(_), ResolvedType::Z)
        | (IrValue::Rat(_), ResolvedType::Q)
        | (IrValue::Str(_), ResolvedType::Text)
        | (IrValue::Ctor { .. }, ResolvedType::Data(_))
        | (IrValue::None, ResolvedType::Option(_))
        | (IrValue::SelfSubjectRef(_) | IrValue::SubjectRef { .. }, ResolvedType::Ref(_))
        | (IrValue::SelfSubjectRef(_) | IrValue::SubjectRef { .. }, ResolvedType::Owned { .. })
        | (IrValue::SelfSubjectRef(_) | IrValue::SubjectRef { .. }, ResolvedType::Entity(_))
        | (IrValue::Fn { .. }, ResolvedType::Fn { .. }) => true,
        (IrValue::Fp { modulus, .. }, ResolvedType::Fp(p)) => modulus == p,
        (IrValue::Some(inner), ResolvedType::Option(inner_ty)) => {
            ir_value_compatible_with_type(inner, inner_ty)
        }
        (IrValue::Tuple(vs), ResolvedType::Tuple(ts)) => {
            vs.len() == ts.len()
                && vs
                    .iter()
                    .zip(ts.iter())
                    .all(|(v, t)| ir_value_compatible_with_type(v, t))
        }
        (IrValue::List(vs), ResolvedType::List(t)) | (IrValue::Set(vs), ResolvedType::Set(t)) => {
            vs.iter().all(|v| ir_value_compatible_with_type(v, t))
        }
        (IrValue::Map(entries), ResolvedType::Map(kt, vt)) => entries.iter().all(|(k, v)| {
            ir_value_compatible_with_type(k, kt) && ir_value_compatible_with_type(v, vt)
        }),
        _ => false,
    }
}

/// [`SnapshotOverlay`] を [`UnifiedIr`] の複製スナップショットへ適用した新しい IR を返す（元ワークスペース非変更）。
pub(crate) fn apply_overlay_to_ir(
    ir: &UnifiedIr,
    snap_id: &str,
    overlay: &SnapshotOverlay,
) -> UnifiedIr {
    let mut cloned = ir.clone();
    if let Some(snap) = cloned.object_model.snapshots.get_mut(snap_id) {
        for ((sid, fname), entry) in overlay.override_iter() {
            let Some(subj_arc) = snap.subjects.get_mut(sid) else {
                continue;
            };
            let subj = std::sync::Arc::make_mut(subj_arc);
            let Some(ty) = subj
                .fields
                .get(fname)
                .map(|fs| match fs {
                    FieldState::Known { ty, .. } | FieldState::Missing { ty } => ty.clone(),
                })
                .or_else(|| {
                    ir.object_model
                        .entities
                        .get(&subj.type_qname)
                        .and_then(|e| e.fields.iter().find(|f| &f.name == fname))
                        .map(|f| f.ty.clone())
                })
            else {
                continue;
            };
            let prov = subj
                .fields
                .get(fname)
                .and_then(|fs| match fs {
                    FieldState::Known { provenance, .. } => Some(provenance.clone()),
                    FieldState::Missing { .. } => None,
                })
                .unwrap_or_else(|| subj.provenance.clone());
            match entry {
                archsig_ir::OverlayEntry::Known(v) => {
                    subj.fields.insert(
                        fname.clone(),
                        FieldState::Known {
                            value: v.clone(),
                            ty,
                            provenance: prov,
                        },
                    );
                }
                archsig_ir::OverlayEntry::Missing => {
                    subj.fields
                        .insert(fname.clone(), FieldState::Missing { ty });
                }
            }
        }
    }
    cloned
}

pub(crate) fn select_realization_sort<'a>(
    mr: &'a PersistedMinimalRealization,
    entity_opt: Option<&str>,
) -> IrResult<&'a PersistedRealizationSort> {
    if let Some(want) = entity_opt {
        let matches: Vec<&PersistedRealizationSort> = if want.contains('.') {
            mr.sorts.iter().filter(|s| s.sort == want).collect()
        } else {
            let suffix = format!(".{want}");
            mr.sorts
                .iter()
                .filter(|s| s.sort == want || s.sort.ends_with(&suffix))
                .collect()
        };
        match matches.as_slice() {
            [only] => Ok(*only),
            [] => Err(IrError::usage(
                "unknown_target",
                format!(
                    "entity `{want}` not found in minimal realization sorts [{}]",
                    mr.sorts
                        .iter()
                        .map(|s| s.sort.as_str())
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
            )),
            many => Err(IrError::usage(
                "ambiguous_target",
                format!(
                    "entity `{want}` is ambiguous in minimal realization sorts [{}]; specify a qualified entity name",
                    many.iter()
                        .map(|s| s.sort.as_str())
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
            )),
        }
    } else if mr.sorts.len() == 1 {
        Ok(&mr.sorts[0])
    } else if mr.sorts.is_empty() {
        Err(IrError::invalid(
            "invalid_handle",
            "minimal realization handle contains no sorts",
        ))
    } else {
        Err(IrError::usage(
            "ambiguous_target",
            format!(
                "minimal realization contains multiple sorts [{}]; specify `--entity`",
                mr.sorts
                    .iter()
                    .map(|s| s.sort.as_str())
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
        ))
    }
}
