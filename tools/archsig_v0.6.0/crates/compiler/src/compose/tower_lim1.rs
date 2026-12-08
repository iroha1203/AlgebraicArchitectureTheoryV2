//! `compose --migrate` の反復連接列に対する Mittag–Leffler / $\lim^1$ 大域整合判定（第13章 定理13.5・命題13.7・命題13.9）。

use crate::compose::resolve_correspondence_ir;
use crate::poly_lower::{PolyLowerEnv, coeff_domain_from_stats, expr_to_poly, poly_to_affine_row};
use crate::shigure_bridge::{CompileCtx, run_shigure_guarded};
use archsig_common::canonical::Json;
use archsig_eval::EvalError;
use archsig_ir::{
    CoeffDomainStats, Finding, FindingKind, IrCorrClause, IrCorrespondence, IrResult, Severity,
    WireJson,
};
use archsig_shigure::algebra::ExprBindings;
use archsig_shigure::algebra::poly::{AlgebraError, VarOrder};
use archsig_shigure::algebra::tower_lim1::{
    PeriodicTowerSpec, TowerLim1Report, TowerLim1Status, TowerStepSpec, analyze_periodic_tower_lim1,
};
use archsig_shigure::ir::provenance::MathClause;
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use num_bigint::BigInt;
use std::collections::{BTreeMap, BTreeSet};

pub(crate) enum MigrateTowerOutcome {
    None,
    Interrupted(archsig_common::control::Signal, String),
    ResourceLimitExceeded(String),
    Undetermined(String),
    Report {
        report: Box<TowerLim1Report>,
        finding: Option<Finding>,
    },
}

/// `correspondences` 列が自己周期・循環塔（先頭左型 == 末尾右型）をなす場合、
/// 遷移関係から周期塔 `PeriodicTowerSpec` を抽出して $\lim^1$ 大域整合判定を実行する。
pub(crate) fn check_migrate_correspondence_tower(
    ctx: &CompileCtx<'_>,
    corr_names: &[String],
) -> IrResult<MigrateTowerOutcome> {
    if corr_names.is_empty() {
        return Ok(MigrateTowerOutcome::None);
    }
    let mut corrs = Vec::with_capacity(corr_names.len());
    for name in corr_names {
        corrs.push(resolve_correspondence_ir(ctx.ir, name)?);
    }
    let Some(spec) = extract_periodic_tower_from_corrs(ctx, &corrs) else {
        return Ok(MigrateTowerOutcome::None);
    };

    let limits = ctx.ir.limits.clone();
    match run_shigure_guarded(ctx.ir, ctx.control, || {
        analyze_periodic_tower_lim1(&spec, &limits)
    }) {
        Ok(Ok(report)) => {
            let finding = tower_report_to_finding(&report, Severity::Blocking);
            Ok(MigrateTowerOutcome::Report {
                report: Box::new(report),
                finding,
            })
        }
        Ok(Err(AlgebraError::Cancelled { signal, detail })) => {
            Ok(MigrateTowerOutcome::Interrupted(signal, detail))
        }
        Ok(Err(AlgebraError::ResourceLimitExceeded {
            limit_name, detail, ..
        })) => Ok(MigrateTowerOutcome::ResourceLimitExceeded(format!(
            "[{limit_name}] {detail}"
        ))),
        Ok(Err(other)) => Ok(MigrateTowerOutcome::Undetermined(other.to_string())),
        Err(EvalError::Interrupted { signal, detail }) => {
            Ok(MigrateTowerOutcome::Interrupted(signal, detail))
        }
        Err(EvalError::Undetermined { detail, .. }) => {
            Ok(MigrateTowerOutcome::Undetermined(detail))
        }
        Err(other) => Ok(MigrateTowerOutcome::Undetermined(other.to_string())),
    }
}

/// `TowerLim1Report` が障害を検出した場合、厳格スキーマ準拠の `tower_lim1_obstruction` `Finding` を生成する。
pub(crate) fn tower_report_to_finding(
    report: &TowerLim1Report,
    severity: Severity,
) -> Option<Finding> {
    let TowerLim1Status::ObstructionDetected {
        prime,
        cech_torsion_order,
        residue_class,
        cech_cover,
        projection_vector,
        scaling_factor,
        verified,
    } = &report.lim1_status
    else {
        return None;
    };
    let clause = report
        .math_clauses
        .iter()
        .find(|c| **c == MathClause::AatCh13Prop13Dot7)
        .copied()
        .unwrap_or(MathClause::AatCh13Thm13Dot5);
    Some(Finding {
        id: "f_tower_lim1_obstruction".to_owned(),
        kind: FindingKind::Obstruction,
        severity,
        code: "tower_lim1_obstruction".to_owned(),
        title: format!(
            "反復塔で全有限段可解ながら lim1 大域整合障害を検出 (p={prime}, Cech torsion={cech_torsion_order}, class={residue_class})"
        ),
        detail: WireJson::obj([
            ("kind", WireJson::Str("tower_lim1_obstruction".to_owned())),
            ("math_clause", WireJson::Str(clause.stable_id().to_owned())),
            ("period", WireJson::Nat(report.period as u64)),
            (
                "finite_stages_solvable",
                WireJson::Bool(report.finite_stages_solvable),
            ),
            (
                "mittag_leffler_holds",
                WireJson::Bool(report.mittag_leffler_holds),
            ),
            ("prime", WireJson::Nat(*prime)),
            ("cech_torsion_order", WireJson::Nat(*cech_torsion_order)),
            ("residue_class", WireJson::Str(residue_class.clone())),
            (
                "cech_cover",
                WireJson::Arr(vec![
                    WireJson::Str(cech_cover.0.clone()),
                    WireJson::Str(cech_cover.1.clone()),
                ]),
            ),
            (
                "projection_vector",
                WireJson::Arr(
                    projection_vector
                        .iter()
                        .cloned()
                        .map(WireJson::Str)
                        .collect(),
                ),
            ),
            ("scaling_factor", WireJson::Str(scaling_factor.clone())),
            ("verified", WireJson::Bool(*verified)),
        ]),
        locations: Vec::new(),
    })
}

pub(crate) fn shigure_json_to_wire(j: &Json) -> WireJson {
    match j {
        Json::Null => WireJson::Null,
        Json::Bool(b) => WireJson::Bool(*b),
        Json::Int(n) => WireJson::Int(*n),
        Json::Nat(n) => WireJson::Nat(*n),
        Json::Str(s) => WireJson::Str(s.clone()),
        Json::Arr(xs) => WireJson::Arr(xs.iter().map(shigure_json_to_wire).collect()),
        Json::Obj(m) => WireJson::Obj(
            m.iter()
                .map(|(k, v)| (k.clone(), shigure_json_to_wire(v)))
                .collect(),
        ),
        Json::NodeReferences(v) => WireJson::NodeReferences(v.clone()),
    }
}

fn collect_entity_scalar_fields(
    ctx: &CompileCtx<'_>,
    ty: &archsig_lang::check::schema::ResolvedType,
    stats: &mut CoeffDomainStats,
) -> Option<Vec<(String, archsig_lang::check::schema::ResolvedType)>> {
    let ent_qname = match ty {
        archsig_lang::check::schema::ResolvedType::Entity(q)
        | archsig_lang::check::schema::ResolvedType::Ref(q) => q.clone(),
        _ => return None,
    };
    let ent = ctx.ir.object_model.entities.get(&ent_qname)?;
    let mut scalar_fields = Vec::new();
    for f in &ent.fields {
        match &f.ty {
            archsig_lang::check::schema::ResolvedType::Z => {
                stats.has_typed_z = true;
                scalar_fields.push((f.name.clone(), f.ty.clone()));
            }
            archsig_lang::check::schema::ResolvedType::Q => {
                stats.has_q = true;
                scalar_fields.push((f.name.clone(), f.ty.clone()));
            }
            archsig_lang::check::schema::ResolvedType::Fp(p) => {
                stats.fp_moduli.insert(p.clone());
                scalar_fields.push((f.name.clone(), f.ty.clone()));
            }
            _ => {}
        }
    }
    (!scalar_fields.is_empty()).then_some(scalar_fields)
}

fn extract_periodic_tower_from_corrs(
    ctx: &CompileCtx<'_>,
    corrs: &[&IrCorrespondence],
) -> Option<PeriodicTowerSpec> {
    let first = corrs.first()?;
    let last = corrs.last()?;
    if first.left_params.len() != 1 || last.right_params.len() != 1 {
        return None;
    }
    let first_lty = &first.left_params[0].1;
    let last_rty = &last.right_params[0].1;
    if first_lty != last_rty {
        return None;
    }

    let mut stats = CoeffDomainStats::default();
    let mut per_step_fields = Vec::with_capacity(corrs.len());
    let mut expected_dim: Option<usize> = None;
    for (idx, c) in corrs.iter().enumerate() {
        if c.left_params.len() != 1 || c.right_params.len() != 1 {
            return None;
        }
        if idx > 0 && corrs[idx - 1].right_params[0].1 != c.left_params[0].1 {
            return None;
        }
        let lf = collect_entity_scalar_fields(ctx, &c.left_params[0].1, &mut stats)?;
        let rf = collect_entity_scalar_fields(ctx, &c.right_params[0].1, &mut stats)?;
        if lf.len() != rf.len() {
            return None;
        }
        if let Some(d0) = expected_dim {
            if lf.len() != d0 {
                return None;
            }
        } else {
            expected_dim = Some(lf.len());
        }
        per_step_fields.push((lf, rf));
    }
    let d = expected_dim?;
    let domain = coeff_domain_from_stats(&stats, "correspondence_tower").ok()?;

    let mut steps = Vec::with_capacity(corrs.len());
    for (c, (lf, rf)) in corrs.iter().zip(&per_step_fields) {
        let step = extract_step_from_corr(ctx, c, lf, rf, &domain)?;
        steps.push(step);
    }

    Some(PeriodicTowerSpec {
        domain,
        stage_dim: d,
        period_steps: steps,
        free_tail_dim: 0,
        degreewise_surjective: true,
    })
}

fn extract_step_from_corr(
    ctx: &CompileCtx<'_>,
    corr: &IrCorrespondence,
    left_fields: &[(String, archsig_lang::check::schema::ResolvedType)],
    right_fields: &[(String, archsig_lang::check::schema::ResolvedType)],
    domain: &CoeffDomain,
) -> Option<TowerStepSpec> {
    let d = left_fields.len();
    let l_param = corr.left_params.first()?.0.as_str();
    let r_param = corr.right_params.first()?.0.as_str();

    let mut var_names = Vec::with_capacity(2 * d);
    let mut field_vars = BTreeMap::new();
    for (fname, _) in left_fields {
        let ln = format!("__t_l_{fname}");
        field_vars.insert((l_param.to_owned(), fname.clone()), PolyExpr::param(&ln));
        var_names.push(ln);
    }
    for (fname, _) in right_fields {
        let rn = format!("__t_r_{fname}");
        field_vars.insert((r_param.to_owned(), fname.clone()), PolyExpr::param(&rn));
        var_names.push(rn);
    }

    let env = PolyLowerEnv {
        ir: ctx.ir,
        snapshot_id: None,
        module_name: &corr.module,
        domain: domain.clone(),
        var_polys: BTreeMap::new(),
        entity_params: BTreeSet::new(),
        field_vars,
        post_field_vars: BTreeMap::new(),
        arg_vars: BTreeMap::new(),
    };

    let mut relation_eqs: Vec<PolyExpr> = Vec::new();
    for cl in &corr.clauses {
        match cl {
            IrCorrClause::Map { left, right } => {
                let lp = expr_to_poly(left, &env, 0).ok()?;
                let rp = expr_to_poly(right, &env, 0).ok()?;
                relation_eqs.push(PolyExpr::diff(lp, rp));
            }
            IrCorrClause::Lift {
                target,
                field,
                expr,
                ..
            } if target == l_param => {
                let lhs = PolyExpr::param(format!("__t_l_{field}"));
                let rhs = expr_to_poly(expr, &env, 0).ok()?;
                relation_eqs.push(PolyExpr::diff(lhs, rhs));
            }
            _ => return None,
        }
    }
    if relation_eqs.len() != d {
        return None;
    }

    let var_order = VarOrder::new(var_names).ok()?;
    let bindings = ExprBindings::params_only(&var_order);
    let zero_lit = zero_lit_for_domain(domain)?;
    let mut matrix = vec![vec![zero_lit.clone(); d]; d];
    let mut forcing = vec![zero_lit.clone(); d];
    let mut assigned_rows = vec![false; d];

    for eq in &relation_eqs {
        let (row, rhs) = poly_to_affine_row(eq, var_order.vars(), domain).ok()?;
        let left_nz: Vec<usize> = (0..d).filter(|&i| !is_zero_lit(&row[i])).collect();
        let [coord] = left_nz.as_slice() else {
            return None;
        };
        let sign = if is_one_lit(&row[*coord], domain) {
            1i8
        } else if is_neg_one_lit(&row[*coord], domain) {
            -1i8
        } else {
            return None;
        };
        if assigned_rows[*coord] {
            return None;
        }
        assigned_rows[*coord] = true;
        // row[*coord]*c_n + row[d+j]*c_{n+1} = rhs
        // c_n - M_{coord, *} c_{n+1} = a_{coord} -> if sign == +1: M = -row[d+j], a = rhs
        forcing[*coord] = if sign == 1 {
            rhs
        } else {
            neg_lit_val(&rhs, domain)
        };
        for j in 0..d {
            let rj = &row[d + j];
            matrix[*coord][j] = if sign == 1 {
                neg_lit_val(rj, domain)
            } else {
                rj.clone()
            };
        }
    }
    if !assigned_rows.iter().all(|&b| b) {
        return None;
    }

    let _ = bindings;
    Some(TowerStepSpec { matrix, forcing })
}

pub(crate) fn zero_lit_for_domain(domain: &CoeffDomain) -> Option<ScalarLit> {
    match domain {
        CoeffDomain::Z => Some(ScalarLit::int(BigInt::from(0))),
        CoeffDomain::Q => ScalarLit::rat(BigInt::from(0), BigInt::from(1)),
        CoeffDomain::Fp(p) => ScalarLit::fp(BigInt::from(0), p.clone()),
    }
}

pub(crate) fn is_zero_lit(s: &ScalarLit) -> bool {
    match s {
        ScalarLit::Z(n) => n == &BigInt::from(0),
        ScalarLit::Q { num, .. } => num == &BigInt::from(0),
        ScalarLit::Fp { value, .. } => value == &num_bigint::BigUint::from(0u32),
    }
}

pub(crate) fn is_one_lit(s: &ScalarLit, domain: &CoeffDomain) -> bool {
    match (s, domain) {
        (ScalarLit::Z(n), CoeffDomain::Z) => n == &BigInt::from(1),
        (ScalarLit::Q { num, den }, CoeffDomain::Q) => {
            num == &BigInt::from(1) && den == &BigInt::from(1)
        }
        (ScalarLit::Fp { value, modulus }, CoeffDomain::Fp(p)) => {
            modulus == p && value == &num_bigint::BigUint::from(1u32)
        }
        _ => false,
    }
}

pub(crate) fn is_neg_one_lit(s: &ScalarLit, domain: &CoeffDomain) -> bool {
    match (s, domain) {
        (ScalarLit::Z(n), CoeffDomain::Z) => n == &BigInt::from(-1),
        (ScalarLit::Q { num, den }, CoeffDomain::Q) => {
            num == &BigInt::from(-1) && den == &BigInt::from(1)
        }
        (ScalarLit::Fp { value, modulus }, CoeffDomain::Fp(p)) => {
            modulus == p
                && (BigInt::from(value.clone()) + BigInt::from(1)) == BigInt::from(p.clone())
        }
        _ => false,
    }
}

pub(crate) fn neg_lit_val(s: &ScalarLit, domain: &CoeffDomain) -> ScalarLit {
    match (s, domain) {
        (ScalarLit::Z(n), CoeffDomain::Z) => ScalarLit::int(-n),
        (ScalarLit::Q { num, den }, CoeffDomain::Q) => {
            ScalarLit::rat(-num, den.clone()).unwrap_or_else(|| s.clone())
        }
        (ScalarLit::Fp { value, modulus: _ }, CoeffDomain::Fp(p)) => {
            ScalarLit::fp(-BigInt::from(value.clone()), p.clone()).unwrap_or_else(|| s.clone())
        }
        _ => s.clone(),
    }
}
