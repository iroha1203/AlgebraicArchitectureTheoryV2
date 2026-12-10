//! Stage B-4 `plan-obs --from-trace` 補助：行列演算・Law モジュール最小実現構築・Span 非依存引数キー。

use crate::plan_obs::PlanObsRequest;
use crate::plan_obs::hankel::build_hankel_from_trace;
use crate::poly_lower::{PolyLowerEnv, expr_to_poly, int_to_scalar, poly_to_affine_row};
use crate::shigure_bridge::{
    CompileCtx, eval_err_to_ir, map_silence_reason, parse_scalar_lit_str, run_shigure_guarded,
    run_shigure_validated, slot_keys_to_missing_slots,
};
use crate::triage::resolve_named_decl;
use archsig_common::control::Signal;
use archsig_ir::model::{FieldState, IrTrace};
use archsig_ir::{IrError, IrExposeClause, MissingSlot, NextAction, UndeterminedCode};
use archsig_lang::ast::archmap::{ValueExpr, ValueExprKind};
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::ir::HankelSynthesisDetail;
use archsig_shigure::ir::hankel::{
    HankelRealizationBodySpec, HankelSortSpec, validate_hankel_task,
};
use archsig_shigure::ir::provenance::Provenance;
use archsig_shigure::ir::term::{CoeffDomain, PolyExpr, ScalarLit};
use archsig_shigure::solve_hankel_realization_task;
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::Zero;
use std::collections::{BTreeMap, BTreeSet};

/// Span を除外した [`ValueExpr`] の正規化キーを返す（トレースステップ引数の同値比較用）。
pub(crate) fn value_expr_canonical_key(ve: &ValueExpr) -> String {
    match &ve.kind {
        ValueExprKind::Missing => "missing".to_owned(),
        ValueExprKind::Unit => "unit".to_owned(),
        ValueExprKind::Bool(b) => format!("bool:{b}"),
        ValueExprKind::String(s) => format!("str:{s:?}"),
        ValueExprKind::Int(n) => format!("int:{n}"),
        ValueExprKind::Rat { num, den } => format!("rat:{num}/{den}"),
        ValueExprKind::Fp(fp) => format!("fp:{}:{}", fp.value, fp.modulus),
        ValueExprKind::SnapRef { snapshot, subject } => format!("snap:{snapshot}.{subject}"),
        ValueExprKind::Ident(id) => format!("ident:{id}"),
        ValueExprKind::None => "none".to_owned(),
        ValueExprKind::Some(inner) => format!("some({})", value_expr_canonical_key(inner)),
        ValueExprKind::Annotated { expr, .. } => value_expr_canonical_key(expr),
        ValueExprKind::Tuple(items) => {
            let inner: Vec<String> = items.iter().map(value_expr_canonical_key).collect();
            format!("tuple({})", inner.join(","))
        }
        ValueExprKind::List(items) => {
            let inner: Vec<String> = items.iter().map(value_expr_canonical_key).collect();
            format!("list[{}]", inner.join(","))
        }
        ValueExprKind::Set(items) => {
            let inner: Vec<String> = items.iter().map(value_expr_canonical_key).collect();
            format!("set{{{}}}", inner.join(","))
        }
        ValueExprKind::Map(pairs) => {
            let inner: Vec<String> = pairs
                .iter()
                .map(|(k, v)| {
                    format!(
                        "{}=>{}",
                        value_expr_canonical_key(k),
                        value_expr_canonical_key(v)
                    )
                })
                .collect();
            format!("map{{{}}}", inner.join(","))
        }
        ValueExprKind::Ctor { path, args } => {
            let inner: Vec<String> = args.iter().map(value_expr_canonical_key).collect();
            format!("ctor:{}({})", path.joined(), inner.join(","))
        }
        ValueExprKind::Fn { params, .. } => format!("fn({})", params.len()),
    }
}

pub(crate) fn eval_body_path(
    body: &HankelRealizationBodySpec,
    sort: &str,
    fwd_ops: &[String],
    domain: &CoeffDomain,
) -> Option<Vec<ScalarLit>> {
    let inp = body.inputs.get(sort)?;
    let out_m = body.outputs.get(sort)?;
    let mut vec: Vec<ScalarLit> = inp.iter().filter_map(|r| r.first().cloned()).collect();
    for op_name in fwd_ops {
        let a = body.op_matrices.get(op_name)?;
        vec = mat_vec_mul(a, &vec, domain)?;
    }
    mat_vec_mul(out_m, &vec, domain)
}

pub(crate) fn mat_vec_mul(
    mat: &[Vec<ScalarLit>],
    vec: &[ScalarLit],
    domain: &CoeffDomain,
) -> Option<Vec<ScalarLit>> {
    let zero = int_to_scalar(&BigInt::zero(), domain).ok()?;
    let mut res = Vec::with_capacity(mat.len());
    for row in mat {
        if row.len() != vec.len() {
            return None;
        }
        let mut acc = zero.clone();
        for (a, x) in row.iter().zip(vec) {
            let prod = scalar_mul(a, x, domain)?;
            acc = scalar_add(&acc, &prod, domain)?;
        }
        res.push(acc);
    }
    Some(res)
}

fn scalar_add(a: &ScalarLit, b: &ScalarLit, domain: &CoeffDomain) -> Option<ScalarLit> {
    match (domain, a, b) {
        (CoeffDomain::Z, ScalarLit::Z(x), ScalarLit::Z(y)) => Some(ScalarLit::Z(x + y)),
        (CoeffDomain::Q, ScalarLit::Q { num: n1, den: d1 }, ScalarLit::Q { num: n2, den: d2 }) => {
            ScalarLit::rat(n1 * d2 + n2 * d1, d1 * d2)
        }
        (CoeffDomain::Fp(p), ScalarLit::Fp { value: v1, .. }, ScalarLit::Fp { value: v2, .. }) => {
            let m = BigInt::from(p.clone());
            ScalarLit::fp(
                (BigInt::from(v1.clone()) + BigInt::from(v2.clone())).mod_floor(&m),
                p.clone(),
            )
        }
        _ => None,
    }
}

fn scalar_mul(a: &ScalarLit, b: &ScalarLit, domain: &CoeffDomain) -> Option<ScalarLit> {
    match (domain, a, b) {
        (CoeffDomain::Z, ScalarLit::Z(x), ScalarLit::Z(y)) => Some(ScalarLit::Z(x * y)),
        (CoeffDomain::Q, ScalarLit::Q { num: n1, den: d1 }, ScalarLit::Q { num: n2, den: d2 }) => {
            ScalarLit::rat(n1 * n2, d1 * d2)
        }
        (CoeffDomain::Fp(p), ScalarLit::Fp { value: v1, .. }, ScalarLit::Fp { value: v2, .. }) => {
            let m = BigInt::from(p.clone());
            ScalarLit::fp(
                (BigInt::from(v1.clone()) * BigInt::from(v2.clone())).mod_floor(&m),
                p.clone(),
            )
        }
        _ => None,
    }
}

pub(crate) struct CompareTargetUndet {
    pub code: UndeterminedCode,
    pub detail: String,
    pub missing_slots: Vec<MissingSlot>,
    pub next_actions: Vec<NextAction>,
    pub limit_info: Option<archsig_ir::ResourceLimitInfo>,
    pub guarded_operations: Vec<String>,
}

pub(crate) enum CompareTargetErr {
    Interrupted {
        signal: Signal,
        detail: String,
    },
    Guarded {
        guarded_operations: Vec<String>,
        law_module: String,
        detail: String,
    },
    Undetermined(Box<CompareTargetUndet>),
    Fatal(IrError),
}

impl CompareTargetErr {
    pub(crate) fn undetermined(code: UndeterminedCode, detail: String) -> Self {
        Self::Undetermined(Box::new(CompareTargetUndet {
            code,
            detail,
            missing_slots: Vec::new(),
            next_actions: Vec::new(),
            limit_info: None,
            guarded_operations: Vec::new(),
        }))
    }
}

pub(crate) struct CompareTargetArgs<'a> {
    pub cmp_id: &'a str,
    pub sorts: &'a [HankelSortSpec],
    pub required_op_names: &'a BTreeSet<String>,
    pub trace: &'a IrTrace,
    pub domain: &'a CoeffDomain,
    pub req: &'a PlanObsRequest,
    pub prov: &'a Provenance,
}

pub(crate) fn synthesize_compare_target(
    ctx: &CompileCtx<'_>,
    args: CompareTargetArgs<'_>,
) -> Result<HankelRealizationBodySpec, CompareTargetErr> {
    let CompareTargetArgs {
        cmp_id,
        sorts,
        required_op_names,
        trace,
        domain,
        req,
        prov,
    } = args;
    if let Some(cmp_trace) = ctx.ir.operation_system.traces.get(cmp_id) {
        let cmp_domain =
            crate::plan_obs::hankel::infer_trace_coeff_domain(&cmp_trace.observing, cmp_trace)
                .map_err(|d| {
                    CompareTargetErr::undetermined(UndeterminedCode::UnsupportedCoeffRing, d)
                })?;
        if cmp_domain != *domain {
            return Err(CompareTargetErr::undetermined(
                UndeterminedCode::UnsupportedCoeffRing,
                format!(
                    "comparison trace `{cmp_id}` has coefficient domain `{cmp_domain}`, incompatible with primary trace domain `{domain}`"
                ),
            ));
        }
        let built = build_hankel_from_trace(ctx.ir, cmp_trace, domain, req).map_err(|d| {
            CompareTargetErr::undetermined(UndeterminedCode::ApplicabilityConditionNotMet, d)
        })?;
        if !built.table_conflicts.is_empty() {
            return Err(CompareTargetErr::undetermined(
                UndeterminedCode::ApplicabilityConditionNotMet,
                format!("comparison trace `{cmp_id}` has conflicting entries"),
            ));
        }
        let checked = run_shigure_validated(
            ctx.ir,
            ctx.control,
            &format!("comparison trace `{cmp_id}` validation"),
            || validate_hankel_task(built.spec, prov.clone()),
        )
        .map_err(|e| match e {
            archsig_eval::EvalError::Interrupted { signal, detail } => {
                CompareTargetErr::Interrupted { signal, detail }
            }
            archsig_eval::EvalError::Undetermined { code, detail, .. } => {
                CompareTargetErr::undetermined(code, detail)
            }
            other => CompareTargetErr::undetermined(
                UndeterminedCode::ApplicabilityConditionNotMet,
                format!("comparison trace `{cmp_id}` validation failed: {other}"),
            ),
        })?;
        let out = run_shigure_guarded(ctx.ir, ctx.control, || {
            solve_hankel_realization_task(&checked)
        })
        .map_err(|e| match e {
            archsig_eval::EvalError::Interrupted { signal, detail } => {
                CompareTargetErr::Interrupted { signal, detail }
            }
            other => CompareTargetErr::Fatal(eval_err_to_ir(other)),
        })?;
        if let archsig_shigure::ir::result::Verdict::Undetermined(reason) = &out.verdict {
            let limit_info = crate::shigure_bridge::silence_reason_limit_info(reason);
            let (code, detail, next_actions) = map_silence_reason(reason);
            let guarded_operations =
                crate::shigure_bridge::silence_reason_guarded_operations(reason).to_vec();
            let raw_slots = crate::shigure_bridge::silence_reason_unobserved_slots(reason);
            let keys = crate::shigure_bridge::raw_slots_to_keys(req.snapshot.as_deref(), raw_slots);
            let snap_ref = req
                .snapshot
                .as_deref()
                .or_else(|| keys.iter().next().map(|k| k.snapshot.as_str()))
                .unwrap_or("");
            let missing_slots =
                crate::shigure_bridge::slot_keys_to_missing_slots(ctx.ir, snap_ref, &keys);
            return Err(CompareTargetErr::Undetermined(Box::new(
                CompareTargetUndet {
                    code,
                    detail,
                    missing_slots,
                    next_actions,
                    limit_info,
                    guarded_operations,
                },
            )));
        }
        if matches!(out.verdict, archsig_shigure::ir::result::Verdict::Refuted) {
            return Err(CompareTargetErr::undetermined(
                UndeterminedCode::ApplicabilityConditionNotMet,
                format!("comparison trace `{cmp_id}` itself refuted Hankel realization"),
            ));
        }
        let synth = out
            .hankel_realization()
            .and_then(|h| h.synthesis.as_ref())
            .ok_or_else(|| {
                CompareTargetErr::undetermined(
                    UndeterminedCode::ApplicabilityConditionNotMet,
                    format!("comparison trace `{cmp_id}` did not yield a realization"),
                )
            })?;
        let right_body = synthesis_to_body_spec(synth, domain).ok_or_else(|| {
            CompareTargetErr::undetermined(
                UndeterminedCode::ApplicabilityConditionNotMet,
                format!("failed to parse realization matrices for `{cmp_id}`"),
            )
        })?;
        for (sort_name, fwd_ops, expected_vec) in &built.extra_long_entries {
            let matched = eval_body_path(&right_body, sort_name, fwd_ops, domain)
                .is_some_and(|pred| pred == *expected_vec);
            if !matched {
                return Err(CompareTargetErr::undetermined(
                    UndeterminedCode::ApplicabilityConditionNotMet,
                    format!(
                        "comparison trace `{cmp_id}` word [{}] > 2N-1 refutes bounded realization",
                        fwd_ops.join(", ")
                    ),
                ));
            }
        }
        return Ok(right_body);
    }

    let mod_ops: Vec<_> = ctx
        .ir
        .operation_system
        .operations
        .values()
        .filter(|op| op.module == cmp_id)
        .collect();
    if mod_ops.is_empty() {
        return Err(CompareTargetErr::undetermined(
            UndeterminedCode::ApplicabilityConditionNotMet,
            format!("`--compare {cmp_id}` matches neither a trace ID nor a Law module"),
        ));
    }

    build_law_module_realization(ctx, &mod_ops, sorts, required_op_names, trace, req, domain)
}

pub(crate) fn build_law_module_realization(
    ctx: &CompileCtx<'_>,
    mod_ops: &[&archsig_ir::model::IrOperation],
    sorts: &[HankelSortSpec],
    required_op_names: &BTreeSet<String>,
    trace: &IrTrace,
    req: &PlanObsRequest,
    domain: &CoeffDomain,
) -> Result<HankelRealizationBodySpec, CompareTargetErr> {
    let mut guarded_operations: Vec<String> = mod_ops
        .iter()
        .filter(|op| op.is_guarded)
        .map(|op| op.qname.clone())
        .collect();
    guarded_operations.sort();
    guarded_operations.dedup();
    if !guarded_operations.is_empty() {
        let law_module = mod_ops
            .iter()
            .find(|op| op.is_guarded)
            .map(|op| op.module.clone())
            .unwrap_or_else(|| "<MOD>".to_owned());
        return Err(CompareTargetErr::Guarded {
            detail: format!(
                "operation(s) `{}` in Law module `{law_module}` are guarded and require bounded model checking",
                guarded_operations.join(", ")
            ),
            guarded_operations,
            law_module,
        });
    }

    let snap = resolve_law_compare_snapshot(ctx, req)?;
    let zero = int_to_scalar(&BigInt::zero(), domain).map_err(|e| {
        CompareTargetErr::undetermined(UndeterminedCode::UnsupportedCoeffRing, e.message())
    })?;
    let one = int_to_scalar(&BigInt::from(1), domain).map_err(|e| {
        CompareTargetErr::undetermined(UndeterminedCode::UnsupportedCoeffRing, e.message())
    })?;

    let mut inputs = BTreeMap::new();
    let mut outputs = BTreeMap::new();
    let mut op_matrices = BTreeMap::new();

    for sort_spec in sorts {
        let ent_qname = &sort_spec.name;
        let entity = ctx
            .ir
            .object_model
            .entities
            .get(ent_qname)
            .or_else(|| {
                ctx.ir
                    .object_model
                    .entities
                    .iter()
                    .find(|(k, _)| k.ends_with(&format!(".{ent_qname}")))
                    .map(|(_, v)| v)
            })
            .ok_or_else(|| {
                CompareTargetErr::undetermined(
                    UndeterminedCode::ApplicabilityConditionNotMet,
                    format!("entity `{ent_qname}` not found for Law module comparison"),
                )
            })?;

        let state_fields: Vec<String> = entity
            .fields
            .iter()
            .filter(|f| {
                matches!(
                    f.ty,
                    ResolvedType::Z | ResolvedType::Q | ResolvedType::Fp(_)
                )
            })
            .map(|f| f.name.clone())
            .collect();
        if state_fields.is_empty() || state_fields.len() != sort_spec.state_dim {
            return Err(CompareTargetErr::undetermined(
                UndeterminedCode::ApplicabilityConditionNotMet,
                format!(
                    "Law module state fields count ({}) on `{ent_qname}` must match state_dim ({})",
                    state_fields.len(),
                    sort_spec.state_dim
                ),
            ));
        }

        let b_vec =
            read_snapshot_initial_state(ctx.ir, snap, trace, ent_qname, &state_fields, domain)?;
        let n = state_fields.len();
        let inputs_m: Vec<Vec<ScalarLit>> = b_vec.into_iter().map(|v| vec![v]).collect();
        let outputs_m = build_law_output_matrix(LawOutputMatrixArgs {
            ctx,
            req,
            ent_qname,
            state_fields: &state_fields,
            output_dim: sort_spec.output_dim,
            domain,
            zero: &zero,
            one: &one,
        })?;

        inputs.insert(ent_qname.clone(), inputs_m);
        outputs.insert(ent_qname.clone(), outputs_m);

        for op in mod_ops {
            let matches_this_sort = op
                .params
                .iter()
                .any(|(_, t)| param_matches_sort(t, ent_qname));
            if !matches_this_sort {
                continue;
            }
            if op.params.len() != 1 {
                return Err(CompareTargetErr::undetermined(
                    UndeterminedCode::ApplicabilityConditionNotMet,
                    format!(
                        "multi-parameter operation `{}` cannot be lowered to a unary linear Hankel operator",
                        op.qname
                    ),
                ));
            }
            let ent_param = &op.params[0].0;
            let mut field_vars = BTreeMap::new();
            for f in &state_fields {
                field_vars.insert(
                    (ent_param.clone(), f.clone()),
                    PolyExpr::StateVar(f.clone()),
                );
            }
            let mut ep = BTreeSet::new();
            ep.insert(ent_param.clone());
            let env = PolyLowerEnv {
                ir: ctx.ir,
                snapshot_id: None,
                module_name: &op.module,
                domain: domain.clone(),
                var_polys: BTreeMap::new(),
                entity_params: ep,
                field_vars,
                post_field_vars: BTreeMap::new(),
                arg_vars: BTreeMap::new(),
            };

            let mut rows = vec![vec![zero.clone(); n]; n];
            for (i, row) in rows.iter_mut().enumerate() {
                row[i] = one.clone();
            }
            for pa in &op.post_assigns {
                if &pa.target != ent_param {
                    return Err(CompareTargetErr::undetermined(
                        UndeterminedCode::ApplicabilityConditionNotMet,
                        format!(
                            "operation `{}` mutates unexpected target `{}` != `{ent_param}`",
                            op.qname, pa.target
                        ),
                    ));
                }
                let Some(pos) = state_fields.iter().position(|f| f == &pa.field) else {
                    return Err(CompareTargetErr::undetermined(
                        UndeterminedCode::ApplicabilityConditionNotMet,
                        format!(
                            "operation `{}` mutates non-scalar field `{}.{}` unsupported in linear Hankel comparison",
                            op.qname, pa.target, pa.field
                        ),
                    ));
                };
                let poly = expr_to_poly(&pa.value, &env, 0).map_err(|e| {
                    CompareTargetErr::undetermined(
                        UndeterminedCode::ApplicabilityConditionNotMet,
                        format!(
                            "non-polynomial op `{}` post-assign: {}",
                            op.qname,
                            e.message()
                        ),
                    )
                })?;
                let (coeffs, const_neg) = poly_to_affine_row(&poly, &state_fields, domain)
                    .map_err(|e| {
                        CompareTargetErr::undetermined(
                            UndeterminedCode::ApplicabilityConditionNotMet,
                            format!("non-linear op `{}` post-assign: {}", op.qname, e.message()),
                        )
                    })?;
                if const_neg != zero {
                    return Err(CompareTargetErr::undetermined(
                        UndeterminedCode::ApplicabilityConditionNotMet,
                        format!(
                            "affine constant offset in `{}` requires homogeneous linear operator for Hankel comparison",
                            op.qname
                        ),
                    ));
                }
                rows[pos] = coeffs;
            }
            let op_key = if required_op_names.contains(&op.qname) {
                op.qname.clone()
            } else {
                op.name.clone()
            };
            op_matrices.insert(op_key, rows);
        }
    }

    Ok(HankelRealizationBodySpec {
        inputs,
        outputs,
        op_matrices,
    })
}

fn resolve_law_compare_snapshot<'a>(
    ctx: &'a CompileCtx<'_>,
    req: &PlanObsRequest,
) -> Result<&'a archsig_ir::model::IrSnapshot, CompareTargetErr> {
    if let Some(sid) = req.snapshot.as_deref() {
        return ctx.ir.object_model.snapshots.get(sid).ok_or_else(|| {
            CompareTargetErr::undetermined(
                UndeterminedCode::ApplicabilityConditionNotMet,
                format!("snapshot `{sid}` not found for `--compare` Law module realization"),
            )
        });
    }
    if ctx.ir.object_model.snapshots.len() == 1
        && let Some(snap) = ctx.ir.object_model.snapshots.values().next()
    {
        return Ok(snap);
    }
    Err(CompareTargetErr::undetermined(
        UndeterminedCode::ApplicabilityConditionNotMet,
        "Law module `--compare` requires an explicit `--snapshot` initial state (zero or multiple snapshots found)"
            .to_owned(),
    ))
}

fn read_snapshot_initial_state(
    ir: &archsig_ir::UnifiedIr,
    snap: &archsig_ir::model::IrSnapshot,
    trace: &IrTrace,
    ent_qname: &str,
    fields: &[String],
    domain: &CoeffDomain,
) -> Result<Vec<ScalarLit>, CompareTargetErr> {
    let subj = if let Some(sid) = trace.subject.as_deref() {
        let s = snap.subjects.get(sid).ok_or_else(|| {
            CompareTargetErr::undetermined(
                UndeterminedCode::ApplicabilityConditionNotMet,
                format!("trace subject `{sid}` not found in snapshot `{}`", snap.id),
            )
        })?;
        if !sort_matches_type(&s.type_qname, ent_qname) {
            return Err(CompareTargetErr::undetermined(
                UndeterminedCode::ApplicabilityConditionNotMet,
                format!(
                    "trace subject `{sid}` has type `{}` instead of `{ent_qname}`",
                    s.type_qname
                ),
            ));
        }
        s
    } else {
        let matches: Vec<_> = snap
            .subjects
            .values()
            .filter(|s| sort_matches_type(&s.type_qname, ent_qname))
            .collect();
        if matches.len() != 1 {
            return Err(CompareTargetErr::undetermined(
                UndeterminedCode::ApplicabilityConditionNotMet,
                format!(
                    "snapshot `{}` has {} subject(s) of type `{ent_qname}`; require unique subject or `on` subject binding",
                    snap.id,
                    matches.len()
                ),
            ));
        }
        matches[0]
    };

    let mut missing_keys = BTreeSet::new();
    let mut out = Vec::with_capacity(fields.len());
    for f in fields {
        match subj.fields.get(f) {
            Some(FieldState::Known { value, ty, .. }) => {
                let lit = crate::poly_lower::scalar_from_typed_ir_value(value, ty, domain)
                    .ok_or_else(|| {
                        CompareTargetErr::undetermined(
                            UndeterminedCode::UnsupportedCoeffRing,
                            format!(
                                "initial state `{}.{}.{f}` incompatible with trace coeff domain",
                                snap.id, subj.id
                            ),
                        )
                    })?;
                out.push(lit);
            }
            Some(FieldState::Missing { .. }) | None => {
                missing_keys.insert(archsig_eval::SlotKey::new(&snap.id, &subj.id, f));
            }
        }
    }
    if !missing_keys.is_empty() {
        return Err(CompareTargetErr::Undetermined(Box::new(
            CompareTargetUndet {
                code: UndeterminedCode::UnobservedDependency,
                detail: format!(
                    "initial state slot(s) missing on `{}.{}` for `--compare` Law module",
                    snap.id, subj.id
                ),
                missing_slots: slot_keys_to_missing_slots(
                    ir,
                    &snap.id,
                    &missing_keys.into_iter().collect(),
                ),
                next_actions: Vec::new(),
                limit_info: None,
                guarded_operations: Vec::new(),
            },
        )));
    }
    Ok(out)
}

struct LawOutputMatrixArgs<'a> {
    ctx: &'a CompileCtx<'a>,
    req: &'a PlanObsRequest,
    ent_qname: &'a str,
    state_fields: &'a [String],
    output_dim: usize,
    domain: &'a CoeffDomain,
    zero: &'a ScalarLit,
    one: &'a ScalarLit,
}

fn build_law_output_matrix(
    args: LawOutputMatrixArgs<'_>,
) -> Result<Vec<Vec<ScalarLit>>, CompareTargetErr> {
    let LawOutputMatrixArgs {
        ctx,
        req,
        ent_qname,
        state_fields,
        output_dim,
        domain,
        zero,
        one,
    } = args;
    let n = state_fields.len();
    if !req.exposes.is_empty() {
        let mut rows = Vec::new();
        for ex_name in &req.exposes {
            let (_, exp) = resolve_named_decl(&ctx.ir.visibility_cover.exposes, ex_name, "expose")
                .map_err(CompareTargetErr::Fatal)?;
            if exp.when_expr.is_some() {
                return Err(CompareTargetErr::undetermined(
                    UndeterminedCode::ApplicabilityConditionNotMet,
                    format!(
                        "guarded expose `{}` cannot be lowered to a static linear Hankel output matrix",
                        exp.qname
                    ),
                ));
            }
            if exp.params.len() != 1 {
                return Err(CompareTargetErr::undetermined(
                    UndeterminedCode::ApplicabilityConditionNotMet,
                    format!(
                        "multi-parameter expose `{}` unsupported for single-sort Hankel output projection",
                        exp.qname
                    ),
                ));
            }
            if !param_matches_sort(&exp.params[0].1, ent_qname) {
                continue;
            }
            let ent_param = &exp.params[0].0;
            let mut field_vars = BTreeMap::new();
            for f in state_fields {
                field_vars.insert(
                    (ent_param.clone(), f.clone()),
                    PolyExpr::StateVar(f.clone()),
                );
            }
            let mut ep = BTreeSet::new();
            ep.insert(ent_param.clone());
            let env = PolyLowerEnv {
                ir: ctx.ir,
                snapshot_id: None,
                module_name: &exp.module,
                domain: domain.clone(),
                var_polys: BTreeMap::new(),
                entity_params: ep,
                field_vars,
                post_field_vars: BTreeMap::new(),
                arg_vars: BTreeMap::new(),
            };
            for clause in &exp.clauses {
                match clause {
                    IrExposeClause::Reads(exprs) => {
                        for expr in exprs {
                            let poly = expr_to_poly(expr, &env, 0).map_err(|e| {
                                CompareTargetErr::undetermined(
                                    UndeterminedCode::ApplicabilityConditionNotMet,
                                    format!(
                                        "non-polynomial `reads` in expose `{}`: {}",
                                        exp.qname,
                                        e.message()
                                    ),
                                )
                            })?;
                            let (coeffs, const_neg) =
                                poly_to_affine_row(&poly, state_fields, domain).map_err(|e| {
                                    CompareTargetErr::undetermined(
                                        UndeterminedCode::ApplicabilityConditionNotMet,
                                        format!(
                                            "non-linear `reads` in expose `{}`: {}",
                                            exp.qname,
                                            e.message()
                                        ),
                                    )
                                })?;
                            if const_neg != *zero {
                                return Err(CompareTargetErr::undetermined(
                                    UndeterminedCode::ApplicabilityConditionNotMet,
                                    format!(
                                        "affine constant offset in expose `{}` `reads` unsupported for linear Hankel output projection",
                                        exp.qname
                                    ),
                                ));
                            }
                            rows.push(coeffs);
                        }
                    }
                    IrExposeClause::OptionalReads { .. } => {
                        return Err(CompareTargetErr::undetermined(
                            UndeterminedCode::ApplicabilityConditionNotMet,
                            format!(
                                "`optional reads` in expose `{}` unsupported for static linear Hankel output projection",
                                exp.qname
                            ),
                        ));
                    }
                    IrExposeClause::ObserveCost { .. } => {}
                }
            }
        }
        if rows.len() != output_dim {
            return Err(CompareTargetErr::undetermined(
                UndeterminedCode::ApplicabilityConditionNotMet,
                format!(
                    "`--expose` projection yielded {} output row(s) on `{ent_qname}`, expected output_dim {output_dim}",
                    rows.len()
                ),
            ));
        }
        return Ok(rows);
    }

    if n != output_dim {
        return Err(CompareTargetErr::undetermined(
            UndeterminedCode::ApplicabilityConditionNotMet,
            format!(
                "Law module `{ent_qname}` has {n} scalar state fields vs trace output_dim {output_dim}; pass `--expose` to select observed outputs"
            ),
        ));
    }
    let mut outputs_m = vec![vec![zero.clone(); n]; output_dim];
    for (r_idx, row) in outputs_m.iter_mut().enumerate() {
        row[r_idx] = one.clone();
    }
    Ok(outputs_m)
}

fn param_matches_sort(ty: &ResolvedType, sort: &str) -> bool {
    let qn = match ty {
        ResolvedType::Entity(q) | ResolvedType::Ref(q) | ResolvedType::Arrow(q) => q.as_str(),
        ResolvedType::Owned { target, .. } => target.as_str(),
        _ => return false,
    };
    sort_matches_type(qn, sort)
}

fn sort_matches_type(a: &str, b: &str) -> bool {
    a == b || a.ends_with(&format!(".{b}")) || b.ends_with(&format!(".{a}"))
}

pub(crate) fn value_expr_to_scalar_vec(
    ve: &ValueExpr,
    domain: &CoeffDomain,
) -> Option<Vec<ScalarLit>> {
    match &ve.kind {
        ValueExprKind::Int(n) => int_to_scalar(n, domain).ok().map(|s| vec![s]),
        ValueExprKind::Bool(b) => int_to_scalar(&i64::from(*b).into(), domain)
            .ok()
            .map(|s| vec![s]),
        ValueExprKind::Rat { num, den } => match domain {
            CoeffDomain::Q => ScalarLit::rat(num.clone(), den.clone()).map(|s| vec![s]),
            CoeffDomain::Z if *den == BigInt::from(1) => Some(vec![ScalarLit::int(num.clone())]),
            _ => None,
        },
        ValueExprKind::Fp(fp) => match domain {
            CoeffDomain::Fp(m) if *m == fp.modulus => {
                ScalarLit::fp(fp.value.clone(), m.clone()).map(|s| vec![s])
            }
            _ => None,
        },
        ValueExprKind::Tuple(items) | ValueExprKind::List(items) => {
            let mut out = Vec::with_capacity(items.len());
            for it in items {
                out.extend(value_expr_to_scalar_vec(it, domain)?);
            }
            Some(out)
        }
        ValueExprKind::Annotated { expr, .. } => value_expr_to_scalar_vec(expr, domain),
        _ => None,
    }
}

pub(crate) fn synthesis_to_body_spec(
    synth: &HankelSynthesisDetail,
    domain: &CoeffDomain,
) -> Option<HankelRealizationBodySpec> {
    let mut inputs = BTreeMap::new();
    let mut outputs = BTreeMap::new();
    let mut op_matrices = BTreeMap::new();

    for sr in &synth.reconstructed_sorts {
        inputs.insert(sr.sort.clone(), parse_matrix(&sr.input_matrix, domain)?);
        outputs.insert(sr.sort.clone(), parse_matrix(&sr.output_matrix, domain)?);
    }
    for op in &synth.reconstructed_ops {
        op_matrices.insert(op.op.clone(), parse_matrix(&op.matrix, domain)?);
    }
    Some(HankelRealizationBodySpec {
        inputs,
        outputs,
        op_matrices,
    })
}

fn parse_matrix(raw: &[Vec<String>], domain: &CoeffDomain) -> Option<Vec<Vec<ScalarLit>>> {
    raw.iter()
        .map(|row| {
            row.iter()
                .map(|cell| parse_scalar_lit_str(cell, domain))
                .collect::<Option<Vec<_>>>()
        })
        .collect()
}
