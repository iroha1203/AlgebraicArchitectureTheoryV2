//! 経路 5: `solve` が `Refuted` 時の自動診断＋`--diagnose`（`interaction` / `integer_obstruction` / `lift` / `artin`）。

use crate::shigure_bridge::{build_shigure_provenance, run_shigure_guarded, run_shigure_validated};
use crate::solve::lower::LoweredSolveProblem;
use archsig_common::control::Signal;
use archsig_eval::EvalError;
use archsig_ir::{
    BackendKind, Finding, FindingCode, FindingKind, IrResult, Severity, UndeterminedCode, WireJson,
};
use archsig_shigure::algebra::interaction::{
    analyze_coordinate_interaction, require_closed_for_interaction,
};
use archsig_shigure::algebra::linear::{AffineSolutionQ, solve_affine_q};
use archsig_shigure::algebra::poly::{AlgebraError, Poly, VarOrder, try_affine_rows};
use archsig_shigure::algebra::scalar::Rat;
use archsig_shigure::algebra::snf::SnfFactorizationZ;
use archsig_shigure::ir::artin::{ArtinTaskSpec, validate_artin_task};
use archsig_shigure::ir::change::NamedPoly;
use archsig_shigure::ir::int_obs::{
    IntObsComplexSpec, IntObsPeriodBoundSpec, IntObsRepairCheckSpec, IntObsTaskSpec,
    validate_int_obs_task,
};
use archsig_shigure::ir::lift::{LiftTaskSpec, SquareZeroSpec, validate_lift_task};
use archsig_shigure::ir::provenance::{MathClause, OriginKind, Provenance, SourceRef};
use archsig_shigure::ir::result::Verdict as ShVerdict;
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use archsig_shigure::{solve_artin_task, solve_integer_obstruction_task, solve_lift_task};
use num_bigint::BigInt;
use std::collections::BTreeMap;

pub(crate) struct DiagnoseInput<'a> {
    pub(crate) prob: &'a LoweredSolveProblem,
    pub(crate) var_order: &'a VarOrder,
    pub(crate) eqs_q: &'a [Poly<Rat>],
    pub(crate) z_affine: Option<(Vec<Vec<BigInt>>, Vec<BigInt>)>,
    pub(crate) has_open_conditions: bool,
    pub(crate) has_ineq: bool,
    pub(crate) explicit_diagnose: bool,
}

#[derive(Default)]
pub(crate) struct DiagnoseOutput {
    pub(crate) backends: Vec<BackendKind>,
    pub(crate) findings: Vec<Finding>,
    pub(crate) certificates: BTreeMap<String, WireJson>,
}

pub(crate) enum DiagnoseOutcome {
    Done(DiagnoseOutput),
    Interrupted { signal: Signal, detail: String },
}

pub(crate) fn diagnose_refuted(
    ctx: &crate::shigure_bridge::CompileCtx<'_>,
    input: DiagnoseInput<'_>,
) -> IrResult<DiagnoseOutcome> {
    let mut out = DiagnoseOutput::default();
    let mut prov = build_shigure_provenance(ctx.ir, vec![MathClause::G141F10F12]);
    if prov.origins.is_empty() {
        prov = Provenance::new(
            vec![SourceRef::new("solve_diagnose", OriginKind::StaticAnalysis)],
            vec![MathClause::G141F10F12],
        );
    }

    // 1. `interaction`（開条件や不等式を含む場合は閉条件へ丸めず非混同記録）
    if let Err(EvalError::Interrupted { signal, detail }) = run_interaction_diagnosis(
        ctx,
        input.prob,
        input.var_order,
        input.eqs_q,
        &input,
        &mut out,
    ) {
        return Ok(DiagnoseOutcome::Interrupted { signal, detail });
    }

    // 2. `integer_obstruction`（Z 上で有理可解・整数不可解な場合）
    if let Some((mat, rhs)) = &input.z_affine
        && let Err(EvalError::Interrupted { signal, detail }) =
            run_integer_obstruction_diagnosis(ctx, input.prob, mat, rhs, &prov, &mut out)
    {
        return Ok(DiagnoseOutcome::Interrupted { signal, detail });
    }

    // 3. `--diagnose` 指定時は `lift` と `artin` による高次/接障害診断および反復塔 lim1 診断を実行
    if input.explicit_diagnose {
        if let Err(EvalError::Interrupted { signal, detail }) =
            run_lift_and_artin_diagnosis(ctx, &input, &prov, &mut out)
        {
            return Ok(DiagnoseOutcome::Interrupted { signal, detail });
        }
        if let Err(err) = crate::solve::tower_diag::append_tower_lim1_diagnostics(
            ctx,
            input.prob,
            true,
            &mut out.backends,
            &mut out.findings,
            &mut out.certificates,
        ) {
            match err {
                EvalError::Interrupted { signal, detail } => {
                    return Ok(DiagnoseOutcome::Interrupted { signal, detail });
                }
                EvalError::Undetermined {
                    code,
                    detail,
                    missing_slots,
                    limit_info,
                    guarded_operations,
                } => {
                    if !out.backends.contains(&BackendKind::Diagnostics) {
                        out.backends.push(BackendKind::Diagnostics);
                    }
                    out.certificates.insert(
                        "tower_lim1".to_owned(),
                        WireJson::obj([
                            ("status", WireJson::Str("undetermined".to_owned())),
                            ("detail", WireJson::Str(detail.clone())),
                        ]),
                    );
                    out.findings.push(make_diag_undetermined_finding(
                        ctx,
                        DiagUndetFindingArgs {
                            id: "f_diag_tower_lim1_undet",
                            snap_id: &input.prob.snapshot_id,
                            code,
                            title: format!("tower lim1 diagnostic undetermined: {detail}"),
                            detail,
                            missing_slots: &missing_slots,
                            limit_info: limit_info.as_ref(),
                            guarded_operations,
                        },
                    ));
                }
                other => return Err(crate::shigure_bridge::eval_err_to_ir(other)),
            }
        }
        if let Err(err) = crate::solve::tor1_diag::append_derived_tor1_diagnostics(
            ctx,
            input.prob,
            &mut out.backends,
            &mut out.findings,
            &mut out.certificates,
        ) {
            match err {
                EvalError::Interrupted { signal, detail } => {
                    return Ok(DiagnoseOutcome::Interrupted { signal, detail });
                }
                EvalError::Undetermined {
                    code,
                    detail,
                    missing_slots,
                    limit_info,
                    guarded_operations,
                } => {
                    if !out.backends.contains(&BackendKind::Diagnostics) {
                        out.backends.push(BackendKind::Diagnostics);
                    }
                    out.certificates.insert(
                        "derived_tor1".to_owned(),
                        WireJson::obj([
                            ("status", WireJson::Str("undetermined".to_owned())),
                            ("detail", WireJson::Str(detail.clone())),
                        ]),
                    );
                    out.findings.push(make_diag_undetermined_finding(
                        ctx,
                        DiagUndetFindingArgs {
                            id: "f_diag_tor1_undet",
                            snap_id: &input.prob.snapshot_id,
                            code,
                            title: format!("derived Tor1 diagnostic undetermined: {detail}"),
                            detail,
                            missing_slots: &missing_slots,
                            limit_info: limit_info.as_ref(),
                            guarded_operations,
                        },
                    ));
                }
                other => return Err(crate::shigure_bridge::eval_err_to_ir(other)),
            }
        }
        if let Err(err) = crate::solve::syzygy_diag::append_linear_syzygy_diagnostics(
            ctx,
            input.prob,
            &mut out.backends,
            &mut out.findings,
            &mut out.certificates,
        ) {
            match err {
                EvalError::Interrupted { signal, detail } => {
                    return Ok(DiagnoseOutcome::Interrupted { signal, detail });
                }
                EvalError::Undetermined {
                    code,
                    detail,
                    missing_slots,
                    limit_info,
                    guarded_operations,
                } => {
                    if !out.backends.contains(&BackendKind::Diagnostics) {
                        out.backends.push(BackendKind::Diagnostics);
                    }
                    out.certificates.insert(
                        "linear_syzygy_agreement".to_owned(),
                        WireJson::obj([
                            ("status", WireJson::Str("undetermined".to_owned())),
                            ("detail", WireJson::Str(detail.clone())),
                        ]),
                    );
                    out.findings.push(make_diag_undetermined_finding(
                        ctx,
                        DiagUndetFindingArgs {
                            id: "f_diag_linear_syzygy_undet",
                            snap_id: &input.prob.snapshot_id,
                            code,
                            title: format!(
                                "linear syzygy agreement diagnostic undetermined: {detail}"
                            ),
                            detail,
                            missing_slots: &missing_slots,
                            limit_info: limit_info.as_ref(),
                            guarded_operations,
                        },
                    ));
                }
                other => return Err(crate::shigure_bridge::eval_err_to_ir(other)),
            }
        }
    }

    Ok(DiagnoseOutcome::Done(out))
}

fn run_interaction_diagnosis(
    ctx: &crate::shigure_bridge::CompileCtx<'_>,
    prob: &LoweredSolveProblem,
    var_order: &VarOrder,
    eqs_q: &[Poly<Rat>],
    input: &DiagnoseInput<'_>,
    out: &mut DiagnoseOutput,
) -> Result<(), EvalError> {
    if input.has_open_conditions {
        if let Err(reason) = require_closed_for_interaction(true) {
            out.certificates
                .insert("interaction".to_owned(), reason.to_json());
            if input.explicit_diagnose {
                out.findings.push(Finding {
                    id: "f_diag_open_inter".to_owned(),
                    kind: FindingKind::Obstruction,
                    severity: Severity::Info,
                    code: FindingCode::Undetermined(
                        UndeterminedCode::parse(reason.code())
                            .unwrap_or(UndeterminedCode::ApplicabilityConditionNotMet),
                    ),
                    title: "開条件（invertible）を含むため閉条件相互作用解析へ丸めません"
                        .to_owned(),
                    detail: crate::shigure_bridge::silence_reason_to_finding_detail(&reason, &[]),
                    locations: Vec::new(),
                });
            }
        }
        return Ok(());
    }

    if !eqs_q.is_empty() && !input.has_ineq {
        match run_shigure_guarded(ctx.ir, ctx.control, || {
            analyze_coordinate_interaction(eqs_q, var_order)
        }) {
            Ok(Ok(summary)) => {
                out.backends.push(BackendKind::Interaction);
                let wire = summary.to_json();
                out.certificates
                    .insert("interaction".to_owned(), wire.clone());
                let min_sub = summary
                    .minimal_failing_subsets
                    .iter()
                    .map(|s| format!("[{}]", s.join(", ")))
                    .collect::<Vec<_>>()
                    .join("; ");
                let title = if summary.minimal_failing_subsets.is_empty() {
                    let r_str = summary
                        .max_vanishing_subset_size
                        .map_or_else(|| "none".to_owned(), |r| r.to_string());
                    format!("{}: 座標面相互作用解析（r={r_str}）", prob.change_qname)
                } else {
                    format!("極小不成立変数部分族: {min_sub}")
                };
                out.findings.push(Finding {
                    id: "f_diag_interaction".to_owned(),
                    kind: FindingKind::Obstruction,
                    severity: Severity::Info,
                    code: FindingCode::Domain(archsig_ir::DomainFindingCode::InteractionAnalysis),
                    title,
                    detail: wire,
                    locations: Vec::new(),
                });
            }
            Ok(Err(AlgebraError::Cancelled { signal, detail })) => {
                return Err(EvalError::interrupted(signal, detail));
            }
            Ok(Err(_)) => {}
            Err(e @ EvalError::Interrupted { .. }) => return Err(e),
            Err(_) => {}
        }
    }

    // 等式制約ラベル単位の極小不整合部分族（線形矛盾時）
    if !input.has_ineq && eqs_q.len() > 1 && eqs_q.iter().all(Poly::is_affine) {
        let mus_labels = compute_affine_mus_labels(ctx, prob, eqs_q, var_order.len())?;
        if !mus_labels.is_empty() {
            out.certificates.insert(
                "minimal_unsatisfiable_constraints".to_owned(),
                WireJson::Arr(mus_labels.iter().cloned().map(WireJson::Str).collect()),
            );
            if !out.backends.contains(&BackendKind::Interaction) {
                out.backends.push(BackendKind::Interaction);
            }
        }
    }
    Ok(())
}

fn run_integer_obstruction_diagnosis(
    ctx: &crate::shigure_bridge::CompileCtx<'_>,
    prob: &LoweredSolveProblem,
    mat: &[Vec<BigInt>],
    rhs: &[BigInt],
    prov: &Provenance,
    out: &mut DiagnoseOutput,
) -> Result<(), EvalError> {
    let m = mat.len();
    let n = mat.first().map_or(0, Vec::len);
    if m == 0 || n == 0 || m > ctx.ir.limits.max_int_obs_dim || n > ctx.ir.limits.max_int_obs_dim {
        return Ok(());
    }

    // 有理可解かつ整数不可解の判定
    let mat_q: Vec<Vec<Rat>> = mat
        .iter()
        .map(|r| r.iter().map(|v| Rat::from_int(v.clone())).collect())
        .collect();
    let rhs_q: Vec<Rat> = rhs.iter().map(|v| Rat::from_int(v.clone())).collect();
    match run_shigure_guarded(ctx.ir, ctx.control, || solve_affine_q(&mat_q, &rhs_q, n)) {
        Ok(Ok(AffineSolutionQ::Consistent { .. })) => {}
        Ok(Err(AlgebraError::Cancelled { signal, detail })) => {
            return Err(EvalError::interrupted(signal, detail));
        }
        Err(e @ EvalError::Interrupted { .. }) => return Err(e),
        _ => return Ok(()),
    }

    let mut dims = vec![n, m];
    let mut diffs = BTreeMap::from([(
        0usize,
        mat.iter()
            .map(|r| r.iter().map(|v| ScalarLit::int(v.clone())).collect())
            .collect(),
    )]);

    // m >= 2 の場合は ker(mat^T) から忠実な d^1 (d^1 d^0 = 0 かつ d^1 rhs = 0) を導出し 2 段鎖複体を構成
    if m >= 2 {
        let mut mat_t = vec![vec![BigInt::from(0); m]; n];
        for (i, row) in mat.iter().enumerate() {
            for (j, val) in row.iter().enumerate() {
                mat_t[j][i] = val.clone();
            }
        }
        match run_shigure_guarded(ctx.ir, ctx.control, || {
            SnfFactorizationZ::compute(&mat_t, m)
        }) {
            Ok(Ok(snf_t))
                if !snf_t.kernel_basis.is_empty()
                    && snf_t.kernel_basis.len() <= ctx.ir.limits.max_int_obs_dim =>
            {
                let d1: Vec<Vec<ScalarLit>> = snf_t
                    .kernel_basis
                    .iter()
                    .map(|row| row.iter().map(|v| ScalarLit::int(v.clone())).collect())
                    .collect();
                dims.push(d1.len());
                diffs.insert(1usize, d1);
            }
            Ok(Err(AlgebraError::Cancelled { signal, detail })) => {
                return Err(EvalError::interrupted(signal, detail));
            }
            Err(e @ EvalError::Interrupted { .. }) => return Err(e),
            _ => {}
        }
    }

    let expose_patch_count = ctx
        .ir
        .visibility_cover
        .exposes
        .values()
        .filter(|ex| ex.module == prob.change_module)
        .count();
    let cocycle: Vec<ScalarLit> = rhs.iter().map(|v| ScalarLit::int(v.clone())).collect();
    let spec = IntObsTaskSpec {
        name: format!("solve_z_patches_{expose_patch_count}:{}", prob.change_qname),
        coeff_domain: CoeffDomain::Z,
        unobserved_slots: Vec::new(),
        complex: IntObsComplexSpec {
            name: format!("solve_z_complex_{expose_patch_count}_exposes"),
            dims,
            diffs,
        },
        target_complex: None,
        repair_check: Some(IntObsRepairCheckSpec {
            degree: 1,
            cocycle: cocycle.clone(),
        }),
        zero_reflection: None,
        period_bound: Some(IntObsPeriodBoundSpec {
            degree: 1,
            cocycle: Some(cocycle),
            cycle_basis: None,
        }),
    };
    let checked = match run_shigure_validated(ctx.ir, ctx.control, "diag_int_obs", || {
        validate_int_obs_task(spec, prov.clone())
    }) {
        Ok(c) => c,
        Err(e @ EvalError::Interrupted { .. }) => return Err(e),
        Err(_) => return Ok(()),
    };
    let sh_out = match run_shigure_guarded(ctx.ir, ctx.control, || {
        solve_integer_obstruction_task(&checked)
    }) {
        Ok(o) => o,
        Err(e @ EvalError::Interrupted { .. }) => return Err(e),
        Err(_) => return Ok(()),
    };

    if let Some(detail) = &sh_out.integer_obstruction() {
        out.backends.push(BackendKind::IntegerObstruction);
        let wire = detail.to_json();
        out.certificates
            .insert("integer_obstruction".to_owned(), wire.clone());

        let title = if let Some(rc) = &detail.repair_check {
            if let Some(pp) = rc.prime_power_checks.iter().find(|p| !p.solvable) {
                format!(
                    "有理可解・整数不可解障害（mod {}^{} = {} で局所非可解、SNF合意={}）",
                    pp.prime, pp.exponent, pp.modulus, rc.crt_agrees_with_snf
                )
            } else {
                format!(
                    "整数障害解析（g_n={}, 調和ノルム二乗={}）",
                    rc.g_n, rc.harmonic_norm_sq
                )
            }
        } else {
            "整数鎖複体障害解析".to_owned()
        };
        out.findings.push(Finding {
            id: "f_diag_int_obs".to_owned(),
            kind: FindingKind::Obstruction,
            severity: Severity::Blocking,
            code: FindingCode::Domain(archsig_ir::DomainFindingCode::IntegerPrimePowerUnsolvable),
            title,
            detail: wire,
            locations: Vec::new(),
        });
    }
    Ok(())
}

fn run_lift_and_artin_diagnosis(
    ctx: &crate::shigure_bridge::CompileCtx<'_>,
    input: &DiagnoseInput<'_>,
    prov: &Provenance,
    out: &mut DiagnoseOutput,
) -> Result<(), EvalError> {
    let prob = input.prob;
    if prob.search_vars.is_empty() || prob.equalities.is_empty() {
        return Ok(());
    }
    let lift_dom = match &prob.domain {
        CoeffDomain::Z => CoeffDomain::Q,
        d => d.clone(),
    };
    let laws: Vec<NamedPoly> = prob
        .equalities
        .iter()
        .map(|c| {
            let mut n = c.label.clone();
            if n.trim().is_empty() {
                n = "law".to_owned();
            }
            NamedPoly::new(n, lift_poly_expr_domain(&c.poly, &lift_dom))
        })
        .collect();
    let zero_lit = match &lift_dom {
        CoeffDomain::Fp(p) => match ScalarLit::fp(BigInt::from(0), p.clone()) {
            Some(s) => s,
            None => return Ok(()),
        },
        _ => match ScalarLit::rat(BigInt::from(0), BigInt::from(1)) {
            Some(s) => s,
            None => return Ok(()),
        },
    };
    let zero_poly = PolyExpr::constant(zero_lit.clone());
    let zero_params: BTreeMap<String, ScalarLit> = prob
        .search_vars
        .iter()
        .map(|v| (v.clone(), zero_lit.clone()))
        .collect();
    let total_laws = laws.len();
    let mut vanishing_laws = Vec::new();
    for np in laws {
        match crate::solve::restore::eval_poly_expr_at_checked(
            &np.expr,
            &zero_params,
            &lift_dom,
            ctx.ir.limits.max_bigint_bits,
            ctx.control,
        ) {
            Ok(v) if v == zero_lit => vanishing_laws.push(np),
            Err(e @ EvalError::Interrupted { .. }) => return Err(e),
            _ => {}
        }
    }
    if vanishing_laws.is_empty() {
        return Ok(());
    }
    let subset_note = if vanishing_laws.len() < total_laws {
        format!(
            "（原点零化部分族 {}/{} 式のみ）",
            vanishing_laws.len(),
            total_laws
        )
    } else {
        String::new()
    };

    let lift_spec = LiftTaskSpec {
        name: format!("diag_lift:{}", prob.change_qname),
        coeff_domain: lift_dom.clone(),
        variables: prob.search_vars.clone(),
        ring_params: Vec::new(),
        laws: vanishing_laws.clone(),
        extension: SquareZeroSpec::TruncatedPoly {
            var_name: "eps".to_owned(),
            base_degree: 0,
        },
        base_point: prob
            .search_vars
            .iter()
            .map(|v| (v.clone(), vec![zero_poly.clone()]))
            .collect(),
        ambient_lift: None,
        relative_reading: None,
        declaration_cover: None,
        affine_allowed: None,
        redundant_comparison: None,
        etale_descent: None,
        max_syzygy_pairs: None,
        provenance: prov.clone(),
    };
    match run_shigure_validated(ctx.ir, ctx.control, "diag_lift", || {
        validate_lift_task(lift_spec)
    })
    .and_then(|checked| run_shigure_guarded(ctx.ir, ctx.control, || solve_lift_task(&checked)))
    {
        Ok(sh_out) if !matches!(sh_out.verdict, ShVerdict::Undetermined(_)) => {
            if let Some(ld) = &sh_out.lift() {
                out.backends.push(BackendKind::Lift);
                let wire = ld.to_json();
                out.certificates.insert("lift".to_owned(), wire.clone());
                let detail = archsig_ir::finding_detail::subset_certificate_detail(
                    vanishing_laws.len(),
                    total_laws,
                    wire,
                );
                out.findings.push(Finding {
                    id: "f_diag_lift".to_owned(),
                    kind: FindingKind::Obstruction,
                    severity: Severity::Info,
                    code: FindingCode::Domain(archsig_ir::DomainFindingCode::SyzygyLiftDiagnosis),
                    title: format!("平方零拡大全 syzygy 持ち上げ診断を実行{subset_note}"),
                    detail,
                    locations: Vec::new(),
                });
            }
        }
        Err(e @ EvalError::Interrupted { .. }) => return Err(e),
        _ => {}
    }

    let artin_spec = ArtinTaskSpec {
        name: format!("diag_artin:{}", prob.change_qname),
        coeff_domain: lift_dom,
        obs_vars: prob.search_vars.clone(),
        obs_relations: Vec::new(),
        aux_defs: Vec::new(),
        extra_laws: vanishing_laws.clone(),
        base_point: prob
            .search_vars
            .iter()
            .map(|v| (v.clone(), zero_poly.clone()))
            .collect(),
        max_order: 3,
        max_artin_dim: None,
        composite_stage: None,
        base_change: None,
        non_noetherian_infinite: false,
        provenance: prov.clone(),
    };
    match run_shigure_validated(ctx.ir, ctx.control, "diag_artin", || {
        validate_artin_task(artin_spec)
    })
    .and_then(|checked| run_shigure_guarded(ctx.ir, ctx.control, || solve_artin_task(&checked)))
    {
        Ok(sh_out) if !matches!(sh_out.verdict, ShVerdict::Undetermined(_)) => {
            if let Some(ad) = &sh_out.artin() {
                out.backends.push(BackendKind::Artin);
                let wire = ad.to_json();
                out.certificates.insert("artin".to_owned(), wire.clone());
                let detail = archsig_ir::finding_detail::subset_certificate_detail(
                    vanishing_laws.len(),
                    total_laws,
                    wire,
                );
                out.findings.push(Finding {
                    id: "f_diag_artin".to_owned(),
                    kind: FindingKind::Obstruction,
                    severity: Severity::Info,
                    code: FindingCode::Domain(archsig_ir::DomainFindingCode::ArtinDetectionOrder),
                    title: {
                        let nu_str = ad
                            .detection_order_nu
                            .map_or_else(|| "none".to_owned(), |n| n.to_string());
                        format!("普遍 Artin 試験初回検出次数 ν={nu_str}{subset_note}")
                    },
                    detail,
                    locations: Vec::new(),
                });
            }
        }
        Err(e @ EvalError::Interrupted { .. }) => return Err(e),
        _ => {}
    }
    Ok(())
}

fn lift_poly_expr_domain(p: &PolyExpr, target: &CoeffDomain) -> PolyExpr {
    enum Frame<'a> {
        Visit(&'a PolyExpr),
        Memoize(usize),
        Neg,
        Add,
        Sub,
        Mul,
        Pow(u32),
    }

    let mut work = vec![Frame::Visit(p)];
    let mut vals: Vec<PolyExpr> = Vec::new();
    let mut memo: std::collections::HashMap<usize, PolyExpr> = std::collections::HashMap::new();
    while let Some(frame) = work.pop() {
        match frame {
            Frame::Visit(node) => match node {
                PolyExpr::Const(ScalarLit::Z(n)) if matches!(target, CoeffDomain::Q) => {
                    vals.push(PolyExpr::Const(ScalarLit::Q {
                        num: n.clone(),
                        den: BigInt::from(1),
                    }));
                }
                PolyExpr::ParamVar(v) | PolyExpr::ArgVar(v) | PolyExpr::StateVar(v) => {
                    vals.push(PolyExpr::StateVar(v.clone()));
                }
                PolyExpr::Neg(a) => {
                    let ptr = node as *const PolyExpr as usize;
                    if let Some(c) = memo.get(&ptr) {
                        vals.push(c.clone());
                    } else {
                        work.push(Frame::Memoize(ptr));
                        work.push(Frame::Neg);
                        work.push(Frame::Visit(a));
                    }
                }
                PolyExpr::Add(a, b) => {
                    let ptr = node as *const PolyExpr as usize;
                    if let Some(c) = memo.get(&ptr) {
                        vals.push(c.clone());
                    } else {
                        work.push(Frame::Memoize(ptr));
                        work.push(Frame::Add);
                        work.push(Frame::Visit(b));
                        work.push(Frame::Visit(a));
                    }
                }
                PolyExpr::Sub(a, b) => {
                    let ptr = node as *const PolyExpr as usize;
                    if let Some(c) = memo.get(&ptr) {
                        vals.push(c.clone());
                    } else {
                        work.push(Frame::Memoize(ptr));
                        work.push(Frame::Sub);
                        work.push(Frame::Visit(b));
                        work.push(Frame::Visit(a));
                    }
                }
                PolyExpr::Mul(a, b) => {
                    let ptr = node as *const PolyExpr as usize;
                    if let Some(c) = memo.get(&ptr) {
                        vals.push(c.clone());
                    } else {
                        work.push(Frame::Memoize(ptr));
                        work.push(Frame::Mul);
                        work.push(Frame::Visit(b));
                        work.push(Frame::Visit(a));
                    }
                }
                PolyExpr::Pow(a, e) => {
                    let ptr = node as *const PolyExpr as usize;
                    if let Some(c) = memo.get(&ptr) {
                        vals.push(c.clone());
                    } else {
                        work.push(Frame::Memoize(ptr));
                        work.push(Frame::Pow(*e));
                        work.push(Frame::Visit(a));
                    }
                }
                other => vals.push(other.clone()),
            },
            Frame::Memoize(ptr) => {
                if let Some(top) = vals.last() {
                    memo.insert(ptr, top.clone());
                }
            }
            Frame::Neg => {
                let a = vals.pop().expect("lift neg");
                vals.push(PolyExpr::negate(a));
            }
            Frame::Add => {
                let b = vals.pop().expect("lift add rhs");
                let a = vals.pop().expect("lift add lhs");
                vals.push(PolyExpr::sum(a, b));
            }
            Frame::Sub => {
                let b = vals.pop().expect("lift sub rhs");
                let a = vals.pop().expect("lift sub lhs");
                vals.push(PolyExpr::diff(a, b));
            }
            Frame::Mul => {
                let b = vals.pop().expect("lift mul rhs");
                let a = vals.pop().expect("lift mul lhs");
                vals.push(PolyExpr::prod(a, b));
            }
            Frame::Pow(e) => {
                let a = vals.pop().expect("lift pow");
                vals.push(PolyExpr::pow(a, e));
            }
        }
    }
    vals.pop().unwrap_or_else(|| p.clone())
}

fn compute_affine_mus_labels(
    ctx: &crate::shigure_bridge::CompileCtx<'_>,
    prob: &LoweredSolveProblem,
    eqs_q: &[Poly<Rat>],
    num_vars: usize,
) -> Result<Vec<String>, EvalError> {
    let Some((mat, rhs)) = try_affine_rows(eqs_q, num_vars) else {
        return Ok(Vec::new());
    };

    let mut keep = vec![true; mat.len()];
    for i in 0..mat.len() {
        keep[i] = false;
        let sub_m: Vec<Vec<Rat>> = mat
            .iter()
            .enumerate()
            .filter(|(j, _)| keep[*j])
            .map(|(_, r)| r.clone())
            .collect();
        let sub_b: Vec<Rat> = rhs
            .iter()
            .enumerate()
            .filter(|(j, _)| keep[*j])
            .map(|(_, b)| b.clone())
            .collect();
        match run_shigure_guarded(ctx.ir, ctx.control, || {
            solve_affine_q(&sub_m, &sub_b, num_vars)
        }) {
            Ok(Ok(AffineSolutionQ::Consistent { .. })) => {
                keep[i] = true;
            }
            Ok(Ok(AffineSolutionQ::Inconsistent { .. })) => {}
            Ok(Err(AlgebraError::Cancelled { signal, detail })) => {
                return Err(EvalError::interrupted(signal, detail));
            }
            Err(e @ EvalError::Interrupted { .. }) => return Err(e),
            Ok(Err(_)) | Err(_) => return Ok(Vec::new()),
        }
    }
    Ok(keep
        .iter()
        .enumerate()
        .filter(|(_, k)| **k)
        .filter_map(|(i, _)| prob.equalities.get(i).map(|c| c.label.clone()))
        .collect())
}

struct DiagUndetFindingArgs<'a> {
    id: &'a str,
    snap_id: &'a str,
    code: UndeterminedCode,
    title: String,
    detail: String,
    missing_slots: &'a std::collections::BTreeSet<archsig_eval::SlotKey>,
    limit_info: Option<&'a archsig_ir::ResourceLimitInfo>,
    guarded_operations: Vec<String>,
}

fn make_diag_undetermined_finding(
    ctx: &crate::shigure_bridge::CompileCtx<'_>,
    args: DiagUndetFindingArgs<'_>,
) -> Finding {
    let mut finding = if args.code == UndeterminedCode::ResourceLimitExceeded
        && let Some(info) = args.limit_info
    {
        crate::shigure_bridge::make_resource_limit_finding(args.id, args.title, args.detail, info)
    } else if args.code == UndeterminedCode::GuardedOperationRequiresModelCheck {
        crate::shigure_bridge::make_guarded_undetermined_finding(
            args.id,
            args.title,
            args.detail,
            args.guarded_operations,
            Some(args.snap_id),
        )
    } else {
        let slots = crate::shigure_bridge::slot_keys_to_missing_slots(
            ctx.ir,
            args.snap_id,
            args.missing_slots,
        );
        crate::shigure_bridge::make_undetermined_finding(
            args.id,
            args.code,
            args.title,
            args.detail,
            &slots,
        )
    };
    finding.severity = Severity::Info;
    finding
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::shigure_bridge::CompileCtx;
    use archsig_common::control::Control;
    use archsig_ir::{ResourceLimitInfo, SourceFreshness};
    use archsig_lang::check::check_bundle;
    use archsig_lang::parser::{
        archmap::parse_archmap_file, law::parse_law_file, schema::parse_schema_file,
        workspace::parse_workspace_file,
    };
    use archsig_lang::span::SourceFile;

    #[test]
    fn diag_undetermined_finding_satisfies_schema_for_all_variants() {
        let ws = "workspace T {\n  root \".\";\n  schemas [\"a.atoms\"];\n  laws [\"a.law\"];\n  maps [\"a.archmap\"];\n}\n"
            .to_owned();
        let f0 = SourceFile::new(0, "archsig.workspace".to_owned(), ws);
        let f1 = SourceFile::new(
            1,
            "a.atoms".to_owned(),
            "schema S version 1 { entity E \"e\" { a: Z \"a\"; } }\n".to_owned(),
        );
        let f2 = SourceFile::new(
            2,
            "a.law".to_owned(),
            "law L using S { invariant required ok(x: E) { x.a == 0 } }\n".to_owned(),
        );
        let f3 = SourceFile::new(
            3,
            "a.archmap".to_owned(),
            "archmap M using S {\n  origin o1 observed via static_analysis @ \"a.rs:1\";\n  snapshot s1 by o1 { subject e1: E { a = 0; } }\n}\n"
                .to_owned(),
        );
        let bundle = check_bundle(
            vec![f0.clone(), f1.clone(), f2.clone(), f3.clone()],
            &parse_workspace_file(&f0).unwrap(),
            &[parse_schema_file(&f1).unwrap()],
            &[parse_law_file(&f2).unwrap()],
            &[parse_archmap_file(&f3).unwrap()],
            None,
        )
        .unwrap();
        let ir = archsig_ir::lower_bundle(&bundle, None).unwrap();
        let ctl = Control::unlimited();
        let ctx = CompileCtx {
            ir: &ir,
            state_dir: None,
            control: &ctl,
            no_cache: true,
            no_fsync: false,
            source_freshness: SourceFreshness::Fresh,
        };

        let lim = ResourceLimitInfo::new("max_coeff_bits", 32, 64);
        let f_lim = make_diag_undetermined_finding(
            &ctx,
            DiagUndetFindingArgs {
                id: "f_diag_tower_lim1_undet",
                snap_id: "s1",
                code: UndeterminedCode::ResourceLimitExceeded,
                title: "limit exceeded".to_owned(),
                detail: "max_coeff_bits exceeded".to_owned(),
                missing_slots: &std::collections::BTreeSet::new(),
                limit_info: Some(&lim),
                guarded_operations: Vec::new(),
            },
        );
        assert_eq!(f_lim.severity, Severity::Info);
        archsig_ir::finding_detail::validate_finding_detail(&f_lim)
            .expect("limit finding must validate");

        let mut missing = std::collections::BTreeSet::new();
        missing.insert(archsig_eval::SlotKey::new("s1", "e1", "a"));
        let f_unobs = make_diag_undetermined_finding(
            &ctx,
            DiagUndetFindingArgs {
                id: "f_diag_tower_lim1_undet",
                snap_id: "s1",
                code: UndeterminedCode::UnobservedDependency,
                title: "unobserved".to_owned(),
                detail: "slot s1.e1.a missing".to_owned(),
                missing_slots: &missing,
                limit_info: None,
                guarded_operations: Vec::new(),
            },
        );
        archsig_ir::finding_detail::validate_finding_detail(&f_unobs)
            .expect("unobserved finding must validate");

        let f_guard = make_diag_undetermined_finding(
            &ctx,
            DiagUndetFindingArgs {
                id: "f_diag_tower_lim1_undet",
                snap_id: "s1",
                code: UndeterminedCode::GuardedOperationRequiresModelCheck,
                title: "guarded".to_owned(),
                detail: "guarded op".to_owned(),
                missing_slots: &std::collections::BTreeSet::new(),
                limit_info: None,
                guarded_operations: vec!["L.step".to_owned()],
            },
        );
        archsig_ir::finding_detail::validate_finding_detail(&f_guard)
            .expect("guarded finding must validate");
    }
}
