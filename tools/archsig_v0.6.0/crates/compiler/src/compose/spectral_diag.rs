//! `compose --compare-reading` 用：
//! 線形操作系の特性多項式スペクトル根整合診断
//! （AAT 第16章 §16.13 構成16.31・定理16.32）。

use crate::poly_lower::entity_or_arrow_qname;
use crate::shigure_bridge::{CompileCtx, run_shigure_guarded};
use archsig_eval::EvalError;
use archsig_ir::model::{IrOperation, IrSnapshot};
use archsig_ir::{
    Finding, FindingCode, FindingKind, IrResult, Severity, SourceLocation, TypedExpr,
    TypedExprKind, UndeterminedCode, WireJson, provenance_to_location,
};
use archsig_lang::ast::expr::{BinaryOp, UnaryOp};
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::algebra::poly::AlgebraError;
use archsig_shigure::algebra::scalar::{Rat, RingCoeff};
use archsig_shigure::algebra::spectral_monodromy::compare_spectral_patches;
use archsig_shigure::ir::provenance::MathClause;
use std::collections::BTreeSet;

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

    let locations = collect_op_entity_locations(snap_opt, &coarse_ops);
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

fn lower_linear_q_form(
    expr: &TypedExpr,
    ent_param: &str,
    state_fields: &[String],
) -> Option<(Vec<Rat>, Rat)> {
    let d = state_fields.len();
    match &expr.kind {
        TypedExprKind::Int(n) => Some((vec![Rat::zero(); d], Rat::from_int(n.clone()))),
        TypedExprKind::Rat { num, den } => {
            let r = Rat::new(num.clone(), den.clone())?;
            Some((vec![Rat::zero(); d], r))
        }
        TypedExprKind::FieldAccess {
            target,
            field,
            primed: false,
            ..
        } => {
            let TypedExprKind::Var(tname) = &target.kind else {
                return None;
            };
            if tname != ent_param {
                return None;
            }
            let idx = state_fields.iter().position(|f| f == field)?;
            let mut row = vec![Rat::zero(); d];
            row[idx] = Rat::one();
            Some((row, Rat::zero()))
        }
        TypedExprKind::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => {
            let (coeffs, c) = lower_linear_q_form(inner, ent_param, state_fields)?;
            Some((coeffs.iter().map(Rat::neg_ref).collect(), c.neg_ref()))
        }
        TypedExprKind::Binary { op, lhs, rhs } => {
            let (lc, l0) = lower_linear_q_form(lhs, ent_param, state_fields)?;
            let (rc, r0) = lower_linear_q_form(rhs, ent_param, state_fields)?;
            match op {
                BinaryOp::Add => Some((
                    lc.iter().zip(&rc).map(|(x, y)| x.add_ref(y)).collect(),
                    l0.add_ref(&r0),
                )),
                BinaryOp::Sub => Some((
                    lc.iter().zip(&rc).map(|(x, y)| x.sub_ref(y)).collect(),
                    l0.sub_ref(&r0),
                )),
                BinaryOp::Mul => {
                    if lc.iter().all(Rat::is_zero) {
                        Some((rc.iter().map(|c| l0.mul_ref(c)).collect(), l0.mul_ref(&r0)))
                    } else if rc.iter().all(Rat::is_zero) {
                        Some((lc.iter().map(|c| c.mul_ref(&r0)).collect(), l0.mul_ref(&r0)))
                    } else {
                        None
                    }
                }
                _ => None,
            }
        }
        _ => None,
    }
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
        let (row, constant) = lower_linear_q_form(&pa.value, ent_param, &state_fields)?;
        if !constant.is_zero() {
            return None;
        }
        rows[row_idx] = row;
    }
    Some(rows)
}

fn collect_op_entity_locations(
    snap_opt: Option<&IrSnapshot>,
    ops: &[&IrOperation],
) -> Vec<SourceLocation> {
    let Some(snap) = snap_opt else {
        return Vec::new();
    };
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
