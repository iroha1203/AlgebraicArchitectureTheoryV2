//! `compose --compare-reading`・`plan-obs --interpretation` 用：
//! 線形操作系の特性多項式スペクトル根整合およびパラメータ付きモノドロミー大域選択診断
//! （AAT 第16章 §16.13 構成16.31・定理16.32・付録D §D.5–D.6 補題D.6・定理D.8・命題D.9・例D.10）。

use crate::poly_lower::entity_or_arrow_qname;
use crate::shigure_bridge::{
    CompileCtx, ComputeOutcomeArgs, UndeterminedOutcomeArgs, finalize_compute_outcome,
    finalize_interrupted, finalize_undetermined_outcome, run_shigure_guarded,
    try_load_cached_compute,
};
use archsig_eval::EvalError;
use archsig_ir::model::{FieldState, IrInterpretation, IrOperation, IrSnapshot, IrValue};
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    BackendKind, CandidateEntry, EvidenceDoc, Finding, FindingCode, FindingKind, IrResult,
    ProofScopeKind, ResourceLimitInfo, ResponseEnvelope, Severity, SourceLocation, TypedExpr,
    TypedExprKind, UndeterminedCode, Verdict, WireJson, provenance_to_location,
};
use archsig_lang::ast::archmap::ValueExprKind;
use archsig_lang::ast::expr::{BinaryOp, UnaryOp};
use archsig_lang::check::archmap::CheckedBranchVal;
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::algebra::poly::AlgebraError;
use archsig_shigure::algebra::scalar::{Rat, RingCoeff};
use archsig_shigure::algebra::spectral_monodromy::{
    analyze_parametric_monodromy_q, compare_spectral_patches,
};
use archsig_shigure::ir::provenance::MathClause;
use std::collections::{BTreeMap, BTreeSet};

pub(crate) enum SpectralRunOutcome {
    None,
    Interrupted(archsig_common::control::Signal, String),
    Undetermined(
        UndeterminedCode,
        Option<archsig_ir::ResourceLimitInfo>,
        String,
    ),
    Done {
        report_wire: WireJson,
        mismatch_finding: Option<Finding>,
    },
}

type PolyT = Vec<Rat>;

#[derive(Clone)]
struct AffInT {
    coeffs: Vec<PolyT>,
    constant: PolyT,
}

/// `compose --compare-reading` 用：粗・細モジュールの線形自己準同型群に対する特性多項式・無平方一致検査。
pub(crate) fn run_spectral_patch_checks(
    ctx: &CompileCtx<'_>,
    coarse_mod: &str,
    fine_mod: &str,
    snap_opt: Option<&IrSnapshot>,
) -> IrResult<SpectralRunOutcome> {
    let coarse_ops: Vec<&IrOperation> = ctx
        .ir
        .operation_system
        .operations
        .values()
        .filter(|op| {
            op.module == coarse_mod && op.when_expr.is_none() && !op.post_assigns.is_empty()
        })
        .collect();
    let fine_ops: Vec<&IrOperation> = ctx
        .ir
        .operation_system
        .operations
        .values()
        .filter(|op| op.module == fine_mod && op.when_expr.is_none() && !op.post_assigns.is_empty())
        .collect();
    if coarse_ops.is_empty() || fine_ops.is_empty() {
        return Ok(SpectralRunOutcome::None);
    }

    let coarse_mats: Vec<Vec<Vec<Rat>>> = coarse_ops
        .iter()
        .filter_map(|op| extract_endomorphism_q(ctx, op))
        .collect();
    let fine_mats: Vec<Vec<Vec<Rat>>> = fine_ops
        .iter()
        .filter_map(|op| extract_endomorphism_q(ctx, op))
        .collect();
    if coarse_mats.is_empty() || fine_mats.is_empty() {
        return Ok(SpectralRunOutcome::None);
    }

    let limits = ctx.ir.limits.clone();
    let report = match run_shigure_guarded(ctx.ir, ctx.control, || {
        compare_spectral_patches(&coarse_mats, &fine_mats, &limits)
    }) {
        Ok(Ok(rep)) => rep,
        Ok(Err(AlgebraError::Cancelled { signal, detail })) => {
            return Ok(SpectralRunOutcome::Interrupted(signal, detail));
        }
        Ok(Err(AlgebraError::ResourceLimitExceeded {
            limit_name,
            limit,
            observed,
            detail,
        })) => {
            return Ok(SpectralRunOutcome::Undetermined(
                UndeterminedCode::ResourceLimitExceeded,
                Some(archsig_ir::ResourceLimitInfo::new(
                    limit_name, limit, observed,
                )),
                detail,
            ));
        }
        Ok(Err(other)) => {
            return Ok(SpectralRunOutcome::Undetermined(
                UndeterminedCode::ApplicabilityConditionNotMet,
                None,
                other.to_string(),
            ));
        }
        Err(EvalError::Interrupted { signal, detail }) => {
            return Ok(SpectralRunOutcome::Interrupted(signal, detail));
        }
        Err(EvalError::Undetermined {
            code,
            limit_info,
            detail,
            ..
        }) => {
            return Ok(SpectralRunOutcome::Undetermined(code, limit_info, detail));
        }
        Err(other) => {
            return Ok(SpectralRunOutcome::Undetermined(
                UndeterminedCode::ApplicabilityConditionNotMet,
                None,
                other.to_string(),
            ));
        }
    };
    if !report.verified {
        return Ok(SpectralRunOutcome::Undetermined(
            UndeterminedCode::ApplicabilityConditionNotMet,
            None,
            "spectral comparison independent verification failed".to_owned(),
        ));
    }

    let locations = collect_op_entity_locations(ctx, snap_opt, &coarse_ops);
    let mismatch_finding = if !report.spectra_matched {
        let detail = WireJson::obj([
            (
                "math_clause",
                WireJson::Str(MathClause::AatCh16Thm16Dot32.stable_id().to_owned()),
            ),
            (
                "coarse_char_poly",
                WireJson::Str(report.coarse_char_poly.clone()),
            ),
            (
                "fine_char_poly",
                WireJson::Str(report.fine_char_poly.clone()),
            ),
            (
                "coarse_sqfree",
                WireJson::Str(report.coarse_sqfree_poly.clone()),
            ),
            (
                "fine_sqfree",
                WireJson::Str(report.fine_sqfree_poly.clone()),
            ),
            ("spectra_matched", WireJson::Bool(report.spectra_matched)),
            ("sqfree_matched", WireJson::Bool(report.sqfree_matched)),
            ("verified", WireJson::Bool(report.verified)),
        ]);
        Some(Finding {
            id: "f_spectral_mode_mismatch".to_owned(),
            kind: FindingKind::Obstruction,
            severity: Severity::Blocking,
            code: FindingCode::Domain(archsig_ir::DomainFindingCode::SpectralModeMismatch),
            title: format!(
                "粗・細パッチ間で線形遷移の固有モード特性が一致しません（粗: {}, 細: {}）",
                report.coarse_char_poly, report.fine_char_poly
            ),
            detail,
            locations,
        })
    } else {
        None
    };

    Ok(SpectralRunOutcome::Done {
        report_wire: report.to_json(),
        mismatch_finding,
    })
}

/// `plan-obs --interpretation` で不変条件ターゲットが空のとき、パラメータ付きモノドロミー診断が
/// 適用可能なら単独結果として完結させる。
#[allow(clippy::too_many_arguments)]
pub(crate) fn try_run_standalone_interpretation_monodromy(
    ctx: &CompileCtx<'_>,
    cache_key: &CommandCacheKey,
    canonical_args: &str,
    interp_id: &str,
    interp: &IrInterpretation,
    snap: &IrSnapshot,
    inputs_doc: &WireJson,
) -> IrResult<Option<(ResponseEnvelope, EvidenceDoc)>> {
    if let Some(hit) = try_load_cached_compute(ctx, cache_key)? {
        return Ok(Some(hit));
    }
    let mut backends = Vec::new();
    let mut findings = Vec::new();
    let mut certs = BTreeMap::new();
    match append_interpretation_spectral_monodromy(
        ctx,
        interp,
        snap,
        &mut backends,
        &mut findings,
        &mut certs,
    ) {
        Ok(ran) => {
            if !ran {
                return Ok(None);
            }
        }
        Err(EvalError::Interrupted { signal, detail }) => {
            return finalize_interrupted(
                ctx,
                "plan-obs",
                canonical_args,
                signal,
                detail,
                backends,
                inputs_doc.clone(),
            )
            .map(Some);
        }
        Err(EvalError::Undetermined {
            code,
            limit_info,
            detail,
            missing_slots,
            ..
        }) => {
            let slots =
                crate::shigure_bridge::slot_keys_to_missing_slots(ctx.ir, &snap.id, &missing_slots);
            return finalize_undetermined_outcome(
                ctx,
                Some(cache_key),
                UndeterminedOutcomeArgs {
                    command: "plan-obs",
                    canonical_args,
                    code,
                    detail,
                    backends_used: backends,
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    vacuously_true_empty_fiber: false,
                    missing_slots: slots,
                    next_actions: Vec::new(),
                    inputs_doc: inputs_doc.clone(),
                    limit_info,
                },
            )
            .map(Some);
        }
        Err(other) => {
            return finalize_undetermined_outcome(
                ctx,
                Some(cache_key),
                UndeterminedOutcomeArgs {
                    command: "plan-obs",
                    canonical_args,
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    detail: other.to_string(),
                    backends_used: backends,
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    vacuously_true_empty_fiber: false,
                    missing_slots: Vec::new(),
                    next_actions: Vec::new(),
                    inputs_doc: inputs_doc.clone(),
                    limit_info: None,
                },
            )
            .map(Some);
        }
    }

    let cands = if findings.is_empty() {
        vec![CandidateEntry {
            index: 0,
            kind: "spectral_monodromy_summary".to_owned(),
            label: format!("interpretation `{interp_id}` spectral monodromy global sections split"),
            cost: None,
            payload: certs
                .get("spectral_monodromy")
                .cloned()
                .unwrap_or(WireJson::Null),
        }]
    } else {
        Vec::new()
    };
    finalize_compute_outcome(
        ctx,
        Some(cache_key),
        ComputeOutcomeArgs {
            command: "plan-obs",
            canonical_args,
            verdict: Verdict::Established,
            interrupt_kind: None,
            summary: format!(
                "plan-obs --interpretation {interp_id}: established (spectral monodromy)"
            ),
            findings,
            candidates: cands,
            missing_slots: Vec::new(),
            next_actions: Vec::new(),
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            backends_used: backends,
            applicability_satisfied: true,
            bounded: false,
            vacuously_true_empty_fiber: false,
            reevaluation_verified: true,
            caveat: "parametric linear transition spectral monodromy evaluated".to_owned(),
            applicability_checks: Vec::new(),
            certificates: certs,
            reevaluation_doc: WireJson::obj([("checked", WireJson::Bool(true))]),
            inputs_doc: inputs_doc.clone(),
        },
    )
    .map(Some)
}

/// `plan-obs --interpretation` 実行時にパラメータ付き線形操作系のモノドロミー診断を実行する。
pub(crate) fn append_interpretation_spectral_monodromy(
    ctx: &CompileCtx<'_>,
    interp: &IrInterpretation,
    snap: &IrSnapshot,
    backends: &mut Vec<BackendKind>,
    findings: &mut Vec<Finding>,
    certs: &mut BTreeMap<String, WireJson>,
) -> Result<bool, EvalError> {
    let limits = ctx.ir.limits.clone();
    let mut reports_wire = Vec::new();
    let branch_locs: BTreeMap<&str, SourceLocation> = interp
        .branch_origins
        .iter()
        .filter_map(|(bid, prov)| provenance_to_location(prov).map(|loc| (bid.as_str(), loc)))
        .collect();

    for br in &interp.branches {
        let [param] = br.params.as_slice() else {
            continue;
        };
        if !matches!(param.1, ResolvedType::Q | ResolvedType::Z) {
            continue;
        }
        let param_name = &param.0;
        let mut field_polys = build_branch_field_polys(snap, &br.assigns, param_name);
        // operation ごとに entity 型のスナップショット個体と突き合わせる（無ガード線形自己準同型のみ）
        for op in ctx.ir.operation_system.operations.values() {
            if op.when_expr.is_some() || op.post_assigns.is_empty() {
                continue;
            }
            let [(ent_param, ent_ty)] = op.params.as_slice() else {
                continue;
            };
            let Some(ent_qname) = entity_or_arrow_qname(ent_ty) else {
                continue;
            };
            let Some(subj_ids) = snap.subjects_by_type.get(ent_qname) else {
                continue;
            };
            for sid in subj_ids {
                let Some(mat_qt) = extract_parametric_endomorphism(
                    ctx,
                    op,
                    ent_param,
                    ent_qname,
                    &snap.id,
                    sid,
                    param_name,
                    &mut field_polys,
                )?
                else {
                    continue;
                };
                // 診断環は Q（标数 != 2）なので diag_char_two は常に false
                let report = match run_shigure_guarded(ctx.ir, ctx.control, || {
                    analyze_parametric_monodromy_q(param_name, &mat_qt, false, &limits)
                }) {
                    Ok(Ok(r)) => r,
                    Ok(Err(AlgebraError::Cancelled { signal, detail })) => {
                        return Err(EvalError::interrupted(signal, detail));
                    }
                    Ok(Err(AlgebraError::ResourceLimitExceeded {
                        limit_name,
                        limit,
                        observed,
                        detail,
                    })) => {
                        return Err(EvalError::resource_limit(
                            ResourceLimitInfo::new(limit_name, limit, observed),
                            detail,
                        ));
                    }
                    Ok(Err(e)) => {
                        return Err(EvalError::undetermined(
                            UndeterminedCode::ApplicabilityConditionNotMet,
                            e.to_string(),
                        ));
                    }
                    Err(e) => return Err(e),
                };
                if !report.verified {
                    return Err(EvalError::undetermined(
                        UndeterminedCode::ApplicabilityConditionNotMet,
                        "spectral monodromy independent verification failed".to_owned(),
                    ));
                }
                reports_wire.push(report.to_json());
                if !report.global_mode_selectable {
                    let mut locs = Vec::new();
                    if let Some(loc) = branch_locs.get(br.id.as_str()) {
                        locs.push(loc.clone());
                    }
                    if let Some(subj) = snap.subjects.get(sid)
                        && let Some(loc) = provenance_to_location(&subj.provenance)
                    {
                        locs.push(loc);
                    }
                    let detail = WireJson::obj([
                        (
                            "math_clause",
                            WireJson::Str(MathClause::AatAppDPropDDot9.stable_id().to_owned()),
                        ),
                        ("param_var", WireJson::Str(param_name.clone())),
                        ("total_degree_z", WireJson::Nat(mat_qt.len() as u64)),
                        (
                            "separable_degree_z",
                            WireJson::Nat(report.separable_degree_z as u64),
                        ),
                        (
                            "discriminant",
                            WireJson::Str(report.discriminant_poly.clone()),
                        ),
                        (
                            "global_section_count",
                            WireJson::Nat(report.global_sections.len() as u64),
                        ),
                        (
                            "global_mode_selectable",
                            WireJson::Bool(report.global_mode_selectable),
                        ),
                        ("all_roots_split", WireJson::Bool(report.all_roots_split)),
                        ("verified", WireJson::Bool(report.verified)),
                    ]);
                    findings.push(Finding {
                        id: format!("f_spectral_monodromy_{}", findings.len()),
                        kind: FindingKind::Obstruction,
                        severity: Severity::Warning,
                        code: FindingCode::Domain(
                            archsig_ir::DomainFindingCode::SpectralMonodromyObstruction,
                        ),
                        title: format!(
                            "パラメータ `{param_name}` の変化に伴い操作 `{}` の線形遷移モードが入れ替わり、大域的に単一のモードを選べません（分岐 {}）",
                            op.name, br.id
                        ),
                        detail,
                        locations: locs,
                    });
                }
            }
        }
    }

    if reports_wire.is_empty() {
        return Ok(false);
    }
    if !backends.contains(&BackendKind::Diagnostics) {
        backends.push(BackendKind::Diagnostics);
    }
    certs.insert("spectral_monodromy".to_owned(), WireJson::Arr(reports_wire));
    Ok(true)
}

fn extract_endomorphism_q(ctx: &CompileCtx<'_>, op: &IrOperation) -> Option<Vec<Vec<Rat>>> {
    let [(ent_param, ent_ty)] = op.params.as_slice() else {
        return None;
    };
    let ent_qname = entity_or_arrow_qname(ent_ty)?;
    let ent_schema = ctx.ir.object_model.entities.get(ent_qname)?;
    let state_fields: Vec<String> = ent_schema
        .fields
        .iter()
        .filter(|f| matches!(f.ty, ResolvedType::Z | ResolvedType::Q))
        .map(|f| f.name.clone())
        .collect();
    if state_fields.is_empty() {
        return None;
    }

    let dummy_param = "__unused";
    let mut env = BTreeMap::new();
    for (i, f) in state_fields.iter().enumerate() {
        let mut coeffs = vec![Vec::new(); state_fields.len()];
        coeffs[i] = vec![Rat::one()];
        env.insert(
            f.clone(),
            AffInT {
                coeffs,
                constant: Vec::new(),
            },
        );
    }

    let d = state_fields.len();
    // デフォルトは恒等写像 e_i
    let mut rows: Vec<Vec<Rat>> = (0..d)
        .map(|i| {
            let mut r = vec![Rat::zero(); d];
            r[i] = Rat::one();
            r
        })
        .collect();

    for pa in &op.post_assigns {
        if pa.target != *ent_param {
            return None;
        }
        let row_idx = state_fields.iter().position(|f| f == &pa.field)?;
        let aff = lower_expr_aff_t(&pa.value, ent_param, dummy_param, &env, d).ok()?;
        if !aff.constant.is_empty() {
            return None;
        }
        let mut num_row = Vec::with_capacity(d);
        for c_t in aff.coeffs {
            if c_t.len() > 1 {
                return None;
            }
            num_row.push(c_t.first().cloned().unwrap_or_else(Rat::zero));
        }
        rows[row_idx] = num_row;
    }
    Some(rows)
}

fn build_branch_field_polys(
    snap: &IrSnapshot,
    assigns: &[(
        String,
        String,
        CheckedBranchVal,
        Option<archsig_lang::ast::archmap::SourceAnchor>,
        archsig_lang::span::Span,
    )],
    param_name: &str,
) -> BTreeMap<(String, String), Option<PolyT>> {
    let mut out = BTreeMap::new();
    for (sid, subj) in &snap.subjects {
        for (fname, fstate) in &subj.fields {
            if let FieldState::Known { value, .. } = fstate
                && let Some(r) = ir_val_to_rat(value)
            {
                let p = if r.is_zero() { Vec::new() } else { vec![r] };
                out.insert((sid.clone(), fname.clone()), Some(p));
            } else if matches!(fstate, FieldState::Missing { .. }) {
                out.insert((sid.clone(), fname.clone()), None);
            }
        }
    }
    for (sid, fname, val, _, _) in assigns {
        let p_opt = match val {
            CheckedBranchVal::Value(ve) => value_expr_to_poly_t(&ve.kind, param_name),
            CheckedBranchVal::Expr(te) => expr_to_poly_t(te, param_name),
        };
        if let Some(p) = p_opt {
            out.insert((sid.clone(), fname.clone()), Some(p));
        }
    }
    out
}

#[allow(clippy::too_many_arguments)]
fn extract_parametric_endomorphism(
    ctx: &CompileCtx<'_>,
    op: &IrOperation,
    ent_param: &str,
    ent_qname: &str,
    snap_id: &str,
    subj_id: &str,
    param_name: &str,
    field_polys: &mut BTreeMap<(String, String), Option<PolyT>>,
) -> Result<Option<Vec<Vec<PolyT>>>, EvalError> {
    let Some(ent_schema) = ctx.ir.object_model.entities.get(ent_qname) else {
        return Ok(None);
    };
    let mut state_set = BTreeSet::new();
    for pa in &op.post_assigns {
        if pa.target != ent_param {
            return Ok(None);
        }
        if ent_schema
            .fields
            .iter()
            .any(|f| f.name == pa.field && matches!(f.ty, ResolvedType::Z | ResolvedType::Q))
        {
            state_set.insert(pa.field.clone());
        }
    }
    if state_set.is_empty() {
        return Ok(None);
    }
    let state_fields: Vec<String> = state_set.into_iter().collect();
    let d = state_fields.len();

    let mut env = BTreeMap::new();
    for f in &ent_schema.fields {
        if let Some(idx) = state_fields.iter().position(|sf| sf == &f.name) {
            let mut coeffs = vec![Vec::new(); d];
            coeffs[idx] = vec![Rat::one()];
            env.insert(
                f.name.clone(),
                AffInT {
                    coeffs,
                    constant: Vec::new(),
                },
            );
        } else if let Some(Some(pt)) = field_polys.get(&(subj_id.to_owned(), f.name.clone())) {
            env.insert(
                f.name.clone(),
                AffInT {
                    coeffs: vec![Vec::new(); d],
                    constant: pt.clone(),
                },
            );
        }
    }

    let mut mat: Vec<Vec<PolyT>> = vec![vec![Vec::new(); d]; d];
    for (i, row) in mat.iter_mut().enumerate().take(d) {
        row[i] = vec![Rat::one()];
    }
    let mut has_param_dep = false;
    for pa in &op.post_assigns {
        let Some(row_idx) = state_fields.iter().position(|f| f == &pa.field) else {
            continue;
        };
        let aff = match lower_expr_aff_t(&pa.value, ent_param, param_name, &env, d) {
            Ok(a) => a,
            Err(LowerTError::Unobserved(field)) => {
                return Err(EvalError::undetermined_with_missing(
                    UndeterminedCode::UnobservedDependency,
                    format!("unobserved slot `{subj_id}.{field}` in spectral operation"),
                    BTreeSet::from([archsig_eval::SlotKey::new(snap_id, subj_id, field)]),
                ));
            }
            Err(LowerTError::NonLinearOrOutOfScope) => return Ok(None),
        };
        if !aff.constant.is_empty() {
            return Ok(None);
        }
        if aff.coeffs.iter().any(|p| p.len() > 1) {
            has_param_dep = true;
        }
        mat[row_idx] = aff.coeffs;
    }
    if !has_param_dep {
        return Ok(None);
    }
    Ok(Some(mat))
}

enum LowerTError {
    Unobserved(String),
    NonLinearOrOutOfScope,
}

fn lower_expr_aff_t(
    expr: &TypedExpr,
    ent_param: &str,
    param_name: &str,
    env: &BTreeMap<String, AffInT>,
    d: usize,
) -> Result<AffInT, LowerTError> {
    let zero_aff = |c: PolyT| AffInT {
        coeffs: vec![Vec::new(); d],
        constant: c,
    };
    match &expr.kind {
        TypedExprKind::Int(n) => {
            let r = Rat::from_int(n.clone());
            Ok(zero_aff(if r.is_zero() { Vec::new() } else { vec![r] }))
        }
        TypedExprKind::Rat { num, den } => {
            let r = Rat::new(num.clone(), den.clone()).ok_or(LowerTError::NonLinearOrOutOfScope)?;
            Ok(zero_aff(if r.is_zero() { Vec::new() } else { vec![r] }))
        }
        TypedExprKind::Var(v) if v == param_name => Ok(zero_aff(vec![Rat::zero(), Rat::one()])),
        TypedExprKind::FieldAccess {
            target,
            field,
            primed: false,
            ..
        } => {
            if let TypedExprKind::Var(tname) = &target.kind
                && tname == ent_param
            {
                if let Some(a) = env.get(field) {
                    return Ok(a.clone());
                }
                return Err(LowerTError::Unobserved(field.clone()));
            }
            Err(LowerTError::NonLinearOrOutOfScope)
        }
        TypedExprKind::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => {
            let a = lower_expr_aff_t(inner, ent_param, param_name, env, d)?;
            Ok(AffInT {
                coeffs: a.coeffs.into_iter().map(|p| pt_neg(&p)).collect(),
                constant: pt_neg(&a.constant),
            })
        }
        TypedExprKind::Binary { op, lhs, rhs } => {
            let la = lower_expr_aff_t(lhs, ent_param, param_name, env, d)?;
            let ra = lower_expr_aff_t(rhs, ent_param, param_name, env, d)?;
            match op {
                BinaryOp::Add => Ok(AffInT {
                    coeffs: la
                        .coeffs
                        .iter()
                        .zip(ra.coeffs.iter())
                        .map(|(x, y)| pt_add(x, y))
                        .collect(),
                    constant: pt_add(&la.constant, &ra.constant),
                }),
                BinaryOp::Sub => Ok(AffInT {
                    coeffs: la
                        .coeffs
                        .iter()
                        .zip(ra.coeffs.iter())
                        .map(|(x, y)| pt_sub(x, y))
                        .collect(),
                    constant: pt_sub(&la.constant, &ra.constant),
                }),
                BinaryOp::Mul => {
                    let l_is_param_only = la.coeffs.iter().all(Vec::is_empty);
                    let r_is_param_only = ra.coeffs.iter().all(Vec::is_empty);
                    if l_is_param_only {
                        Ok(AffInT {
                            coeffs: ra.coeffs.iter().map(|p| pt_mul(&la.constant, p)).collect(),
                            constant: pt_mul(&la.constant, &ra.constant),
                        })
                    } else if r_is_param_only {
                        Ok(AffInT {
                            coeffs: la.coeffs.iter().map(|p| pt_mul(p, &ra.constant)).collect(),
                            constant: pt_mul(&la.constant, &ra.constant),
                        })
                    } else {
                        Err(LowerTError::NonLinearOrOutOfScope)
                    }
                }
                _ => Err(LowerTError::NonLinearOrOutOfScope),
            }
        }
        _ => Err(LowerTError::NonLinearOrOutOfScope),
    }
}

fn expr_to_poly_t(expr: &TypedExpr, param_name: &str) -> Option<PolyT> {
    let dummy_env = BTreeMap::new();
    let aff = lower_expr_aff_t(expr, "__none", param_name, &dummy_env, 0).ok()?;
    Some(aff.constant)
}

fn ir_val_to_rat(val: &IrValue) -> Option<Rat> {
    match val {
        IrValue::Int(n) => Some(Rat::from_int(n.clone())),
        IrValue::Rat(r) => Rat::new(r.num().clone(), r.den().clone()),
        _ => None,
    }
}

fn value_expr_to_poly_t(kind: &ValueExprKind, param_name: &str) -> Option<PolyT> {
    match kind {
        ValueExprKind::Int(n) => {
            let r = Rat::from_int(n.clone());
            Some(if r.is_zero() { Vec::new() } else { vec![r] })
        }
        ValueExprKind::Rat { num, den } => {
            let r = Rat::new(num.clone(), den.clone())?;
            Some(if r.is_zero() { Vec::new() } else { vec![r] })
        }
        ValueExprKind::Ident(v) if v == param_name => Some(vec![Rat::zero(), Rat::one()]),
        ValueExprKind::Annotated { expr, .. } => value_expr_to_poly_t(&expr.kind, param_name),
        _ => None,
    }
}

fn pt_trim(p: &mut PolyT) {
    while p.last().is_some_and(Rat::is_zero) {
        p.pop();
    }
}

fn pt_neg(p: &[Rat]) -> PolyT {
    p.iter().map(Rat::neg_ref).collect()
}

fn pt_add(a: &[Rat], b: &[Rat]) -> PolyT {
    let mut out: PolyT = (0..a.len().max(b.len()))
        .map(|i| {
            a.get(i)
                .cloned()
                .unwrap_or_else(Rat::zero)
                .add_ref(&b.get(i).cloned().unwrap_or_else(Rat::zero))
        })
        .collect();
    pt_trim(&mut out);
    out
}

fn pt_sub(a: &[Rat], b: &[Rat]) -> PolyT {
    pt_add(a, &pt_neg(b))
}

fn pt_mul(a: &[Rat], b: &[Rat]) -> PolyT {
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }
    let mut out = vec![Rat::zero(); a.len() + b.len() - 1];
    for (i, ca) in a.iter().enumerate() {
        for (j, cb) in b.iter().enumerate() {
            out[i + j] = out[i + j].add_ref(&ca.mul_ref(cb));
        }
    }
    pt_trim(&mut out);
    out
}

fn collect_op_entity_locations(
    ctx: &CompileCtx<'_>,
    snap_opt: Option<&IrSnapshot>,
    ops: &[&IrOperation],
) -> Vec<SourceLocation> {
    let Some(snap) = snap_opt else {
        return Vec::new();
    };
    let _ = ctx;
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    for op in ops {
        for (_, ty) in &op.params {
            if let Some(ent_q) = entity_or_arrow_qname(ty)
                && let Some(ids) = snap.subjects_by_type.get(ent_q)
            {
                for id in ids {
                    if seen.insert(id.clone())
                        && let Some(subj) = snap.subjects.get(id)
                        && let Some(loc) = provenance_to_location(&subj.provenance)
                    {
                        out.push(loc);
                    }
                }
            }
        }
    }
    out
}
