//! Group E (E3 — 定理 23.9 / 23.10): 最小線形実現ハンドル（`plan-obs --from-trace`）の
//! 構築・`verify --on <handle> --all-words`・`solve --on <handle>` 用オーバーレイ生成・
//! `plan-obs --test-cases --on <handle>` テスト設計導出。

use crate::poly_lower::{PolyLowerEnv, formula_to_poly_equations, int_to_scalar};
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, UndeterminedOutcomeArgs, build_shigure_provenance,
    finalize_compute_outcome, finalize_undetermined_outcome, handle_eval_err_or_undet,
    map_silence_reason, parse_scalar_lit_str, run_shigure_guarded, run_shigure_validated,
    shigure_checks_to_ir,
};
use crate::verify::{VerifyMode, VerifyRequest};
use archsig_ir::minimal_realization::{
    PersistedMinimalRealization, PersistedRealizationOp, PersistedRealizationSort,
};
use archsig_ir::model::{FieldState, IrRat, IrValue};
use archsig_ir::overlay::SnapshotOverlay;
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    BackendKind, EvidenceDoc, Finding, FindingCode, FindingKind, IrError, IrResult, ProofScopeKind,
    ResponseEnvelope, Severity, UndeterminedCode, UnifiedIr, Verdict, WireJson,
};
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::ir::provenance::MathClause;
use archsig_shigure::ir::result::Verdict as ShVerdict;
use archsig_shigure::ir::result::hankel::HankelSynthesisDetail;
use archsig_shigure::ir::safe_scheme::{
    SafeSchemeInitialStateSpec, SafeSchemeLawSpec, SafeSchemeOpSpec, SafeSchemeTaskSpec,
    validate_safe_scheme_task,
};
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use archsig_shigure::solve_safe_scheme_task;
use num_bigint::{BigInt, BigUint};
use std::collections::{BTreeMap, BTreeSet};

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
    let ent = resolve_ir_entity_qname(ir, sort_name).and_then(|q| ir.object_model.entities.get(&q));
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
        let Some(resolved_qname) = resolve_ir_entity_qname_checked(ir, &s.sort)? else {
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

/// E3 #1: `verify --on <minimal-realization-handle> --all-words` の実行経路。
///
/// 永続化された最小実現 $(x_0, \{A_o\}, C)$ を線形 `SafeSchemeTaskSpec` へ直接写像し、
/// 対象エンティティの `invariant required` に対して全語安全性と定理 24.3 所属恒等式証明を算出する。
pub(crate) fn run_verify_safe_scheme_on_realization(
    ctx: &CompileCtx<'_>,
    mr: &PersistedMinimalRealization,
    handle_id: &str,
    canonical_args: &str,
    cache_key: Option<&CommandCacheKey>,
    req: &VerifyRequest,
) -> IrResult<(ResponseEnvelope, EvidenceDoc)> {
    let VerifyMode::SafeScheme {
        entity,
        param_vals,
        dual_probe,
    } = &req.mode
    else {
        return Err(IrError::usage(
            "invalid_mode",
            "expected safe-scheme verify mode",
        ));
    };
    if !param_vals.is_empty() {
        return Err(IrError::usage(
            "conflicting_flags",
            "`--param-val` is not supported on minimal-realization handles whose linear operators are already concrete matrices",
        ));
    }

    let domain = parse_coeff_domain_str(&mr.coeff_domain)?;
    let sort_rec = select_realization_sort(mr, entity.as_deref())?;
    let vars = sort_rec.state_var_names.clone();
    if vars.is_empty() || sort_rec.input_matrix.iter().any(Vec::is_empty) {
        return finalize_undetermined_outcome(
            ctx,
            cache_key,
            UndeterminedOutcomeArgs {
                command: "verify",
                canonical_args,
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                detail: format!(
                    "minimal realization sort `{}` has empty state space or input matrix",
                    sort_rec.sort
                ),
                backends_used: vec![BackendKind::SafeScheme, BackendKind::HankelRealization],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                vacuously_true_empty_fiber: false,
                missing_slots: Vec::new(),
                next_actions: Vec::new(),
                inputs_doc: WireJson::obj([
                    ("on_handle", WireJson::Str(handle_id.to_owned())),
                    ("trace_id", WireJson::Str(mr.trace_id.clone())),
                    ("sort", WireJson::Str(sort_rec.sort.clone())),
                ]),
                limit_info: None,
            },
        );
    }

    // 1. 操作集合を最小実現の endomorphism (src == dst == sort) から構成し `--op` で厳密フィルタ
    let mut sh_ops = Vec::new();
    let end_ops: Vec<&PersistedRealizationOp> = mr
        .ops
        .iter()
        .filter(|op| op.src == sort_rec.sort && op.dst == sort_rec.sort)
        .collect();
    for want in &req.ops {
        let matched = end_ops
            .iter()
            .any(|op| op.op == *want || op.op.rsplit('.').next() == Some(want.as_str()));
        if !matched {
            return Err(IrError::usage(
                "invalid_operation",
                format!(
                    "`--op {want}` does not match any endomorphism operation on sort `{}` in minimal realization `{handle_id}`",
                    sort_rec.sort
                ),
            ));
        }
    }
    let op_filter: BTreeSet<&str> = req.ops.iter().map(String::as_str).collect();
    for op in &end_ops {
        let short_op = op.op.rsplit('.').next().unwrap_or(&op.op);
        if !op_filter.is_empty()
            && !op_filter.contains(op.op.as_str())
            && !op_filter.contains(short_op)
        {
            continue;
        }
        let mut updates = BTreeMap::new();
        for (row_idx, target_var) in vars.iter().enumerate() {
            let mut sum_expr: Option<PolyExpr> = None;
            for (col_idx, src_var) in vars.iter().enumerate() {
                let lit = parse_scalar_lit_str(&op.matrix[row_idx][col_idx], &domain).ok_or_else(
                    || {
                        IrError::invalid(
                            "invalid_handle",
                            format!(
                                "invalid op `{}` matrix scalar `{}`",
                                op.op, op.matrix[row_idx][col_idx]
                            ),
                        )
                    },
                )?;
                if is_zero_scalar_lit(&lit) {
                    continue;
                }
                let term = PolyExpr::constant(lit) * PolyExpr::state(src_var);
                sum_expr = Some(match sum_expr {
                    None => term,
                    Some(acc) => acc + term,
                });
            }
            let zero_lit = int_to_scalar(&0.into(), &domain)
                .map_err(|e| IrError::invalid("invalid_coeff_domain", e.message()))?;
            updates.insert(
                target_var.clone(),
                sum_expr.unwrap_or_else(|| PolyExpr::constant(zero_lit)),
            );
        }
        sh_ops.push(SafeSchemeOpSpec {
            name: op.op.clone(),
            guard: None,
            updates,
        });
    }
    if sh_ops.is_empty() {
        return Err(IrError::usage(
            "unknown_target",
            format!(
                "minimal realization `{handle_id}` has no matching endomorphism operations on sort `{}`",
                sort_rec.sort
            ),
        ));
    }

    if let Some(lm) = req.law_module.as_deref() {
        crate::shigure_bridge::validate_law_module_exists(ctx.ir, lm)?;
    }

    // 2. 対象エンティティの `invariant required` を状態座標 vars 上の多項式へ低下
    let entity_qname = resolve_ir_entity_qname(ctx.ir, &sort_rec.sort);
    let mut sh_laws = Vec::new();
    let inputs_doc = WireJson::obj([
        ("on_handle", WireJson::Str(handle_id.to_owned())),
        ("trace_id", WireJson::Str(mr.trace_id.clone())),
        ("sort", WireJson::Str(sort_rec.sort.clone())),
        ("coeff_domain", WireJson::Str(mr.coeff_domain.clone())),
    ]);
    if let Some(eq) = &entity_qname {
        let target_invs = crate::verify::safe_scheme::collect_target_entity_invariants_pub(
            ctx.ir,
            eq,
            &req.targets,
            req.law_module.as_deref(),
        )?;
        for inv in &target_invs {
            if inv.when_expr.is_some() {
                return finalize_undetermined_outcome(
                    ctx,
                    cache_key,
                    UndeterminedOutcomeArgs {
                        command: "verify",
                        canonical_args,
                        code: UndeterminedCode::ApplicabilityConditionNotMet,
                        detail: format!(
                            "invariant `{}` has a `when` guard outside unguarded global algebraic equality class",
                            inv.qname
                        ),
                        backends_used: vec![
                            BackendKind::SafeScheme,
                            BackendKind::HankelRealization,
                        ],
                        scope_kind: ProofScopeKind::ExactAlgebraicModel,
                        vacuously_true_empty_fiber: false,
                        missing_slots: Vec::new(),
                        next_actions: Vec::new(),
                        inputs_doc,
                        limit_info: None,
                    },
                );
            }
            let pname = &inv.entity_params[0].0;
            let p_env = PolyLowerEnv {
                ir: ctx.ir,
                snapshot_id: None,
                domain: domain.clone(),
                var_polys: BTreeMap::new(),
                entity_params: BTreeSet::from([pname.clone()]),
                field_vars: vars
                    .iter()
                    .map(|v| ((pname.clone(), v.clone()), PolyExpr::state(v)))
                    .collect(),
                post_field_vars: BTreeMap::new(),
                arg_vars: BTreeMap::new(),
            };
            let eqs = match formula_to_poly_equations(&inv.body, &p_env) {
                Ok(eqs) => eqs,
                Err(e) => {
                    return finalize_undetermined_outcome(
                        ctx,
                        cache_key,
                        UndeterminedOutcomeArgs {
                            command: "verify",
                            canonical_args,
                            code: UndeterminedCode::ApplicabilityConditionNotMet,
                            detail: format!(
                                "invariant `{}` cannot be lowered onto minimal realization coordinates [{}]: {}",
                                inv.qname,
                                vars.join(", "),
                                e.message()
                            ),
                            backends_used: vec![
                                BackendKind::SafeScheme,
                                BackendKind::HankelRealization,
                            ],
                            scope_kind: ProofScopeKind::ExactAlgebraicModel,
                            vacuously_true_empty_fiber: false,
                            missing_slots: Vec::new(),
                            next_actions: Vec::new(),
                            inputs_doc,
                            limit_info: None,
                        },
                    );
                }
            };
            for (idx, poly) in eqs.into_iter().enumerate() {
                sh_laws.push(SafeSchemeLawSpec {
                    name: if idx == 0 {
                        inv.qname.clone()
                    } else {
                        format!("{}#{idx}", inv.qname)
                    },
                    poly,
                });
            }
        }
    }
    if sh_laws.is_empty() {
        return finalize_undetermined_outcome(
            ctx,
            cache_key,
            UndeterminedOutcomeArgs {
                command: "verify",
                canonical_args,
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                detail: format!(
                    "no `invariant required` declarations found for minimal realization sort `{}`",
                    sort_rec.sort
                ),
                backends_used: vec![BackendKind::SafeScheme, BackendKind::HankelRealization],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                vacuously_true_empty_fiber: false,
                missing_slots: Vec::new(),
                next_actions: Vec::new(),
                inputs_doc,
                limit_info: None,
            },
        );
    }

    // 3. 初期状態 x_0 = input_matrix[:, 0]
    let mut init_vals = BTreeMap::new();
    for (row_idx, vname) in vars.iter().enumerate() {
        let lit =
            parse_scalar_lit_str(&sort_rec.input_matrix[row_idx][0], &domain).ok_or_else(|| {
                IrError::invalid(
                    "invalid_handle",
                    format!(
                        "invalid realization initial state scalar `{}`",
                        sort_rec.input_matrix[row_idx][0]
                    ),
                )
            })?;
        init_vals.insert(vname.clone(), lit);
    }
    let mut dual_states = Vec::new();
    if *dual_probe {
        let one = int_to_scalar(&1.into(), &domain)
            .map_err(|e| IrError::invalid("invalid_coeff_domain", e.message()))?;
        let zero = int_to_scalar(&0.into(), &domain)
            .map_err(|e| IrError::invalid("invalid_coeff_domain", e.message()))?;
        for dir_var in &vars {
            let mut dvals = BTreeMap::new();
            for (k, base_v) in &init_vals {
                let eps = if k == dir_var {
                    one.clone()
                } else {
                    zero.clone()
                };
                dvals.insert(k.clone(), (base_v.clone(), eps));
            }
            dual_states.push(archsig_shigure::ir::safe_scheme::SafeSchemeDualStateSpec {
                id: format!("{}__dual_{dir_var}", mr.trace_id),
                control_location: None,
                values: dvals,
            });
        }
    }

    let spec = SafeSchemeTaskSpec {
        name: format!("{}::realization_safe_scheme", sort_rec.sort),
        coeff_domain: domain,
        provenance: build_shigure_provenance(
            ctx.ir,
            vec![MathClause::AatCh23Thm23Dot10, MathClause::AatCh24Set24Dot1],
        ),
        vars: vars.clone(),
        laws: sh_laws,
        operations: sh_ops,
        control_locations: Vec::new(),
        control_transitions: Vec::new(),
        initial_states: vec![SafeSchemeInitialStateSpec {
            id: format!("realization:{}", mr.trace_id),
            control_location: None,
            values: init_vals,
        }],
        dual_states,
        unobserved_slots: Vec::new(),
    };

    let sh_out = match run_shigure_validated(ctx.ir, ctx.control, "safe_scheme_validation", || {
        validate_safe_scheme_task(spec)
    })
    .and_then(|checked| {
        run_shigure_guarded(ctx.ir, ctx.control, || solve_safe_scheme_task(&checked))
    }) {
        Ok(o) => o,
        Err(e) => {
            return handle_eval_err_or_undet(
                ctx,
                "verify",
                canonical_args,
                vec![BackendKind::SafeScheme, BackendKind::HankelRealization],
                inputs_doc,
                e,
            );
        }
    };

    let checks = shigure_checks_to_ir(&sh_out.applicability);
    let mut certs = BTreeMap::new();
    certs.insert(
        "minimal_realization_source".to_owned(),
        WireJson::obj([
            ("handle", WireJson::Str(handle_id.to_owned())),
            ("trace_id", WireJson::Str(mr.trace_id.clone())),
            ("sort", WireJson::Str(sort_rec.sort.clone())),
            ("state_dim", WireJson::Nat(sort_rec.state_dim as u64)),
        ]),
    );
    let mut findings = Vec::new();
    let mut m0 = 0usize;
    let mut reeval_ok = true;
    let mut reeval_doc = WireJson::obj([("checked", WireJson::Bool(true))]);
    let mut all_closure_verified = true;

    if let Some(ss) = sh_out.safe_scheme() {
        m0 = ss.stabilizing_word_length;
        reeval_ok = ss.reevaluation.matched;
        reeval_doc = ss.reevaluation.to_json();
        certs.insert("safe_scheme".to_owned(), ss.to_json());
        let (mem_cert, mem_ok) =
            crate::verify::safe_scheme::build_uniform_membership_certificate(ss);
        all_closure_verified = mem_ok;
        certs.insert("uniform_word_length_membership".to_owned(), mem_cert);
        for st in &ss.initial_state_results {
            if let Some(word) = &st.counterexample_word {
                findings.push(Finding {
                    id: format!("f_word_{}", st.id),
                    kind: FindingKind::Counterexample,
                    severity: Severity::Blocking,
                    code: FindingCode::Domain(
                        archsig_ir::DomainFindingCode::SafeSchemeCounterexampleWord,
                    ),
                    title: format!(
                        "最小実現 `{}` で最短反例語 [{}] を検出",
                        st.id,
                        word.join(" -> ")
                    ),
                    detail: WireJson::obj([
                        ("subject", WireJson::Str(st.id.clone())),
                        (
                            "word",
                            WireJson::Arr(word.iter().cloned().map(WireJson::Str).collect()),
                        ),
                        (
                            "violating_law",
                            st.violating_law
                                .as_ref()
                                .map_or(WireJson::Null, |l| WireJson::Str(l.clone())),
                        ),
                    ]),
                    locations: Vec::new(),
                });
            }
        }
        for dst in &ss.dual_state_results {
            if dst.safe_for_all_words && dst.counterexample_word.is_none() {
                continue;
            }
            let orig_sid = dst.id.split("__dual_").next().unwrap_or(&dst.id);
            let word = dst.counterexample_word.clone().unwrap_or_default();
            findings.push(Finding {
                id: format!("f_dual_word_{}", dst.id),
                kind: FindingKind::Counterexample,
                severity: Severity::Blocking,
                code: FindingCode::Domain(
                    archsig_ir::DomainFindingCode::SafeSchemeDualCounterexampleWord,
                ),
                title: format!(
                    "双対数接プローブ `{}` で一次非還元性／反例語 [{}] を検出",
                    dst.id,
                    word.join(" -> ")
                ),
                detail: WireJson::obj([
                    ("probe_id", WireJson::Str(dst.id.clone())),
                    ("subject", WireJson::Str(orig_sid.to_owned())),
                    (
                        "word",
                        WireJson::Arr(word.into_iter().map(WireJson::Str).collect()),
                    ),
                    (
                        "violating_law",
                        dst.violating_law
                            .as_ref()
                            .map_or(WireJson::Null, |l| WireJson::Str(l.clone())),
                    ),
                ]),
                locations: Vec::new(),
            });
        }
    }

    if !all_closure_verified
        || (!reeval_ok && matches!(sh_out.verdict, ShVerdict::Established | ShVerdict::Refuted))
    {
        return finalize_undetermined_outcome(
            ctx,
            cache_key,
            UndeterminedOutcomeArgs {
                command: "verify",
                canonical_args,
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                detail: if !all_closure_verified {
                    "Theorem 24.3 uniform word-length membership identity failed independent polynomial re-expansion".to_owned()
                } else {
                    "safe-scheme independent reevaluation did not confirm the solver verdict"
                        .to_owned()
                },
                backends_used: vec![BackendKind::SafeScheme, BackendKind::HankelRealization],
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                vacuously_true_empty_fiber: false,
                missing_slots: Vec::new(),
                next_actions: Vec::new(),
                inputs_doc,
                limit_info: None,
            },
        );
    }

    let (verdict, summary) = match &sh_out.verdict {
        ShVerdict::Established => (
            Verdict::Established,
            format!(
                "minimal realization `{}` ({}) safe for all operation words (stabilizing m0={m0}, Theorem 24.3 membership verified)",
                handle_id, sort_rec.sort
            ),
        ),
        ShVerdict::Refuted => (
            Verdict::Refuted,
            format!(
                "minimal realization `{}` ({}) has counterexample word(s) (m0={m0}, {} finding(s))",
                handle_id,
                sort_rec.sort,
                findings.len()
            ),
        ),
        ShVerdict::Undetermined(reason) => {
            let (code, detail, acts) = map_silence_reason(reason);
            return finalize_undetermined_outcome(
                ctx,
                cache_key,
                UndeterminedOutcomeArgs {
                    command: "verify",
                    canonical_args,
                    code,
                    detail,
                    backends_used: vec![BackendKind::SafeScheme, BackendKind::HankelRealization],
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    vacuously_true_empty_fiber: false,
                    missing_slots: Vec::new(),
                    next_actions: acts,
                    inputs_doc,
                    limit_info: None,
                },
            );
        }
    };

    finalize_compute_outcome(
        ctx,
        cache_key,
        ComputeOutcomeArgs {
            command: "verify",
            canonical_args,
            verdict,
            interrupt_kind: None,
            summary,
            findings,
            candidates: Vec::new(),
            missing_slots: Vec::new(),
            next_actions: Vec::new(),
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used: vec![BackendKind::SafeScheme, BackendKind::HankelRealization],
            applicability_satisfied: true,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: reeval_ok,
            caveat: "all-words safety evaluated directly on verified Hankel minimal realization (Theorem 23.10 + Theorem 24.3)".to_owned(),
            applicability_checks: checks,
            certificates: certs,
            reevaluation_doc: reeval_doc,
            inputs_doc,
        },
    )
}

pub(super) fn select_realization_sort<'a>(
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

fn resolve_ir_entity_qname_checked(ir: &UnifiedIr, sort_name: &str) -> IrResult<Option<String>> {
    if ir.object_model.entities.contains_key(sort_name) {
        return Ok(Some(sort_name.to_owned()));
    }
    if sort_name.contains('.') {
        return Ok(None);
    }
    let suffix = format!(".{sort_name}");
    let matches: Vec<&String> = ir
        .object_model
        .entities
        .keys()
        .filter(|k| k.ends_with(&suffix))
        .collect();
    match matches.as_slice() {
        [only] => Ok(Some((*only).clone())),
        [] => Ok(None),
        many => Err(IrError::usage(
            "ambiguous_entity",
            format!(
                "ambiguous entity short name `{sort_name}` matches multiple schema entities: {}",
                many.iter()
                    .map(|s| s.as_str())
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
        )),
    }
}

fn resolve_ir_entity_qname(ir: &UnifiedIr, sort_name: &str) -> Option<String> {
    resolve_ir_entity_qname_checked(ir, sort_name)
        .ok()
        .flatten()
}

fn is_zero_scalar_lit(lit: &ScalarLit) -> bool {
    match lit {
        ScalarLit::Z(n) => n == &BigInt::from(0),
        ScalarLit::Q { num, .. } => num == &BigInt::from(0),
        ScalarLit::Fp { value, .. } => value == &BigUint::from(0u32),
    }
}
