//! 基本 Evaluator・全称展開・`--eval` / `--bind` / スナップショット解決。

use crate::error::{EvalError, EvalResult};
use crate::expr::{EvalCtx, GuardedEval, eval_guarded_formula_classified, eval_view_call};
use crate::overlay::SnapshotOverlay;
use crate::value_ops::{EvalTrace, EvalVal, SlotKey, format_ir_value};
use archsig_common::control::{Checkpoint, Control};
use archsig_ir::{
    IrInvariant, IrValue, IrView, SourceLocation, UndeterminedCode, UnifiedIr,
    provenance_to_location,
};
use archsig_lang::ast::law::InvariantRole;
use archsig_lang::ast::types::{PrimitiveType, TypeExpr, TypeExprKind};
use archsig_lang::check::archmap::DefaultSnapshotResolution;
use archsig_lang::check::schema::ResolvedType;
use num_bigint::BigInt;
use std::collections::{BTreeMap, BTreeSet};

/// 基本評価の入力オプション。
#[derive(Clone, Debug, Default)]
pub struct VerifyEvalOptions {
    pub snapshot: Option<String>,
    pub targets: Vec<String>,
    pub bindings: BTreeMap<String, (String, String)>,
    pub overlay: Option<SnapshotOverlay>,
}

/// `--eval <view>` の実行結果。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ViewEvalOutcome {
    pub view_qname: String,
    pub snapshot_id: String,
    pub value: EvalVal,
    pub locations: Vec<SourceLocation>,
}

/// 不変条件 1 件の評価結果。
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InvariantStatus {
    Established {
        checked_tuples: usize,
        not_applicable_tuples: usize,
    },
    Refuted {
        bindings: BTreeMap<String, IrValue>,
        detail: String,
        locations: Vec<SourceLocation>,
    },
    Undetermined {
        code: UndeterminedCode,
        missing_slots: BTreeSet<SlotKey>,
        detail: String,
        locations: Vec<SourceLocation>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InvariantEvalOutcome {
    pub qname: String,
    pub role: InvariantRole,
    pub status: InvariantStatus,
}

/// `--snapshot` 省略時に `UnifiedIr.object_model.default_snapshot` を規約通りに解決する。
pub fn resolve_target_snapshot<'a>(
    ir: &'a UnifiedIr,
    explicit: Option<&'a str>,
) -> EvalResult<String> {
    if let Some(sid) = explicit {
        if !ir.object_model.snapshots.contains_key(sid) {
            return Err(EvalError::usage(format!("unknown snapshot `{sid}`")));
        }
        return Ok(sid.to_owned());
    }
    match &ir.object_model.default_snapshot {
        DefaultSnapshotResolution::Unique(id) => Ok(id.clone()),
        DefaultSnapshotResolution::Ambiguous(ids) => Err(EvalError::usage(format!(
            "ambiguous default snapshot across branches [{}]; pass `--snapshot`",
            ids.join(", ")
        ))),
        DefaultSnapshotResolution::None => Err(EvalError::usage(
            "workspace has no snapshot to select; pass `--snapshot`",
        )),
    }
}

/// 対象 Law の短い名前または完全修飾名を IR 内の `IrInvariant` へ解決する。
pub fn resolve_invariant<'a>(ir: &'a UnifiedIr, target: &str) -> EvalResult<&'a IrInvariant> {
    if let Some(inv) = ir.constraint_system.invariants.get(target) {
        return Ok(inv);
    }
    let matches: Vec<&IrInvariant> = ir
        .constraint_system
        .invariants
        .values()
        .filter(|i| i.name == target)
        .collect();
    match matches.len() {
        1 => Ok(matches[0]),
        0 => Err(EvalError::usage(format!(
            "unknown invariant target `{target}`"
        ))),
        _ => Err(EvalError::usage(format!(
            "ambiguous invariant target `{target}`; use `Module.name`"
        ))),
    }
}

/// 対象 `view` を短い名前または完全修飾名から解決する。
pub fn resolve_view_decl<'a>(ir: &'a UnifiedIr, target: &str) -> EvalResult<&'a IrView> {
    if let Some(v) = ir.visibility_cover.views.get(target) {
        return Ok(v);
    }
    let matches: Vec<&IrView> = ir
        .visibility_cover
        .views
        .values()
        .filter(|v| v.name == target)
        .collect();
    match matches.len() {
        1 => Ok(matches[0]),
        0 => Err(EvalError::usage(format!("unknown view target `{target}`"))),
        _ => Err(EvalError::usage(format!(
            "ambiguous view target `{target}`; use `Module.name`"
        ))),
    }
}

/// `--eval <view>` を指定スナップショット＋`--bind` 下で評価する。
pub fn evaluate_view(
    ir: &UnifiedIr,
    view_target: &str,
    opts: &VerifyEvalOptions,
    control: Option<&Control>,
) -> EvalResult<ViewEvalOutcome> {
    let snap_id = resolve_target_snapshot(ir, opts.snapshot.as_deref())?;
    let view = resolve_view_decl(ir, view_target)?;
    let snap = &ir.object_model.snapshots[&snap_id];
    let mut trace = EvalTrace::default();
    let mut args = Vec::with_capacity(view.params.len());
    for (pname, pty) in &view.params {
        let (bsnap, bsubj) = opts.bindings.get(pname).ok_or_else(|| {
            EvalError::usage(format!(
                "`--eval {}` requires `--bind {pname}=@<snapshot>/<subject>`",
                view.qname
            ))
        })?;
        let s = ir
            .object_model
            .snapshots
            .get(bsnap)
            .ok_or_else(|| EvalError::usage(format!("unknown bound snapshot `{bsnap}`")))?;
        let subj = s.subjects.get(bsubj).ok_or_else(|| {
            EvalError::usage(format!("unknown bound subject `{bsubj}` in `{bsnap}`"))
        })?;
        check_bound_subject_type(pname, bsnap, bsubj, &subj.type_qname, pty)?;
        trace.record(&subj.provenance);
        args.push(EvalVal::Known(IrValue::SubjectRef {
            snapshot: bsnap.clone(),
            subject: bsubj.clone(),
        }));
    }
    let ctx = EvalCtx {
        ir,
        snapshot_id: &snap_id,
        overlay: opts.overlay.as_ref(),
        post_overlay: None,
        module_name: &view.module,
        using_schemas: &snap.using_schemas,
        control,
    };
    let value = eval_view_call(&ctx, view, &args, &mut trace, 0)?;
    Ok(ViewEvalOutcome {
        view_qname: view.qname.clone(),
        snapshot_id: snap_id,
        value,
        locations: trace.to_locations(),
    })
}

/// 全 `required`（または `--target` 指定）不変条件を基本 Evaluator で検証する。
pub fn evaluate_invariants(
    ir: &UnifiedIr,
    opts: &VerifyEvalOptions,
    control: Option<&Control>,
) -> EvalResult<Vec<InvariantEvalOutcome>> {
    let snap_id = resolve_target_snapshot(ir, opts.snapshot.as_deref())?;
    let snap = &ir.object_model.snapshots[&snap_id];
    let selected: Vec<&IrInvariant> = if opts.targets.is_empty() {
        ir.constraint_system
            .invariants
            .values()
            .filter(|i| i.role == InvariantRole::Required)
            .collect()
    } else {
        let mut out = Vec::with_capacity(opts.targets.len());
        for t in &opts.targets {
            out.push(resolve_invariant(ir, t)?);
        }
        out
    };

    let mut results = Vec::with_capacity(selected.len());
    for inv in selected {
        let status =
            evaluate_single_invariant(ir, &snap_id, &snap.using_schemas, inv, opts, control)?;
        results.push(InvariantEvalOutcome {
            qname: inv.qname.clone(),
            role: inv.role,
            status,
        });
    }
    Ok(results)
}

fn evaluate_single_invariant(
    ir: &UnifiedIr,
    snap_id: &str,
    using_schemas: &[String],
    inv: &IrInvariant,
    opts: &VerifyEvalOptions,
    control: Option<&Control>,
) -> EvalResult<InvariantStatus> {
    if !inv.scalar_params.is_empty() {
        return Ok(InvariantStatus::Undetermined {
            code: UndeterminedCode::FiniteEnumerationOutOfScope,
            missing_slots: BTreeSet::new(),
            detail: format!(
                "invariant `{}` requires symbolic scalar parameter(s); use `--future-req` or `--all-words`",
                inv.qname
            ),
            locations: Vec::new(),
        });
    }

    let mut param_domains: Vec<(String, Vec<IrValue>)> =
        Vec::with_capacity(inv.entity_params.len());
    let snap = &ir.object_model.snapshots[snap_id];
    for (pname, pty) in &inv.entity_params {
        if let Some((bsnap, bsubj)) = opts.bindings.get(pname) {
            let bs = ir
                .object_model
                .snapshots
                .get(bsnap)
                .ok_or_else(|| EvalError::usage(format!("unknown bound snapshot `{bsnap}`")))?;
            let subj = bs.subjects.get(bsubj).ok_or_else(|| {
                EvalError::usage(format!("unknown bound subject `{bsubj}` in `{bsnap}`"))
            })?;
            check_bound_subject_type(pname, bsnap, bsubj, &subj.type_qname, pty)?;
            param_domains.push((
                pname.clone(),
                vec![IrValue::SubjectRef {
                    snapshot: bsnap.clone(),
                    subject: bsubj.clone(),
                }],
            ));
        } else {
            let candidates = matching_subjects(snap, pty, snap_id)?;
            param_domains.push((pname.clone(), candidates));
        }
    }

    let mut total_tuples = 1usize;
    let max_pts = ir.limits.max_enum_points;
    for (_, vals) in &param_domains {
        total_tuples = total_tuples.saturating_mul(vals.len());
        if total_tuples > max_pts {
            return Ok(InvariantStatus::Undetermined {
                code: UndeterminedCode::ResourceLimitExceeded,
                missing_slots: BTreeSet::new(),
                detail: format!(
                    "invariant `{}` universal expansion {} exceeds max_enum_points={max_pts}",
                    inv.qname, total_tuples
                ),
                locations: Vec::new(),
            });
        }
    }

    let ctx = EvalCtx {
        ir,
        snapshot_id: snap_id,
        overlay: opts.overlay.as_ref(),
        post_overlay: None,
        module_name: &inv.module,
        using_schemas,
        control,
    };

    let mut env = BTreeMap::new();
    let mut rstate = TupleEvalAcc {
        ctx: &ctx,
        inv,
        domains: &param_domains,
        control,
        checked: 0,
        not_applicable: 0,
        missing_acc: BTreeSet::new(),
        unknown_locs: BTreeSet::new(),
    };
    let outcome = recurse_tuples(&mut rstate, 0, &mut env)?;
    let checked = rstate.checked;
    let not_applicable = rstate.not_applicable;
    let missing_acc = rstate.missing_acc;
    let unknown_locs = rstate.unknown_locs;

    if let Some((counter_env, trace)) = outcome {
        let mut pretty_binds = BTreeMap::new();
        for (k, v) in counter_env {
            if let Some(iv) = v.into_ir_value() {
                pretty_binds.insert(k, iv);
            }
        }
        return Ok(InvariantStatus::Refuted {
            detail: format!(
                "invariant `{}` violated at {}",
                inv.qname,
                pretty_binds
                    .iter()
                    .map(|(k, v)| format!("{k}={}", format_ir_value(v)))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            bindings: pretty_binds,
            locations: trace.to_locations(),
        });
    }

    if !missing_acc.is_empty() {
        let locs: Vec<SourceLocation> = unknown_locs
            .iter()
            .filter_map(provenance_to_location)
            .collect();
        return Ok(InvariantStatus::Undetermined {
            code: UndeterminedCode::UnobservedDependency,
            missing_slots: missing_acc,
            detail: format!("invariant `{}` depends on missing slot(s)", inv.qname),
            locations: locs,
        });
    }

    Ok(InvariantStatus::Established {
        checked_tuples: checked,
        not_applicable_tuples: not_applicable,
    })
}

struct TupleEvalAcc<'a> {
    ctx: &'a EvalCtx<'a>,
    inv: &'a IrInvariant,
    domains: &'a [(String, Vec<IrValue>)],
    control: Option<&'a Control>,
    checked: usize,
    not_applicable: usize,
    missing_acc: BTreeSet<SlotKey>,
    unknown_locs: BTreeSet<archsig_ir::ProvenanceRef>,
}

fn recurse_tuples(
    acc: &mut TupleEvalAcc<'_>,
    idx: usize,
    env: &mut BTreeMap<String, EvalVal>,
) -> EvalResult<Option<(BTreeMap<String, EvalVal>, EvalTrace)>> {
    if let Some(ctl) = acc.control {
        ctl.checkpoint(Checkpoint::FiniteIteration)
            .map_err(|s| EvalError::interrupted(s, "invariant evaluation cancelled"))?;
    }
    if idx == acc.domains.len() {
        let mut trace = EvalTrace::default();
        let val = match eval_guarded_formula_classified(
            acc.ctx,
            acc.inv.raw_ast.when_expr.as_ref(),
            &acc.inv.raw_ast.body,
            env,
            &mut trace,
        )? {
            GuardedEval::NotApplicable => {
                acc.not_applicable += 1;
                return Ok(None);
            }
            GuardedEval::UnknownGuard { missing_slots } => {
                acc.missing_acc.extend(missing_slots);
                acc.unknown_locs.extend(trace.accessed_provenances);
                return Ok(None);
            }
            GuardedEval::Evaluated(v) => {
                acc.checked += 1;
                v
            }
        };
        match val {
            EvalVal::Known(IrValue::Bool(true)) => return Ok(None),
            EvalVal::Known(IrValue::Bool(false)) => {
                return Ok(Some((env.clone(), trace)));
            }
            EvalVal::Unknown { missing_slots } => {
                acc.missing_acc.extend(missing_slots);
                acc.unknown_locs.extend(trace.accessed_provenances);
                return Ok(None);
            }
            _ => {
                return Err(EvalError::invalid(format!(
                    "invariant `{}` must evaluate to Bool",
                    acc.inv.qname
                )));
            }
        }
    }

    let (pname, vals) = &acc.domains[idx];
    for val in vals {
        env.insert(pname.clone(), EvalVal::Known(val.clone()));
        if let Some(found) = recurse_tuples(acc, idx + 1, env)? {
            return Ok(Some(found));
        }
    }
    env.remove(pname);
    Ok(None)
}

fn check_bound_subject_type(
    pname: &str,
    bsnap: &str,
    bsubj: &str,
    actual_type: &str,
    expected_ty: &ResolvedType,
) -> EvalResult<()> {
    let expected_q = match expected_ty {
        ResolvedType::Entity(q)
        | ResolvedType::Ref(q)
        | ResolvedType::Owned { target: q, .. }
        | ResolvedType::Arrow(q) => q.as_str(),
        other => {
            return Err(EvalError::usage(format!(
                "`--bind {pname}=@{bsnap}/{bsubj}` expected entity/arrow parameter, found `{other:?}`"
            )));
        }
    };
    if actual_type != expected_q {
        return Err(EvalError::usage(format!(
            "`--bind {pname}=@{bsnap}/{bsubj}` has type `{actual_type}`, expected `{expected_q}`"
        )));
    }
    Ok(())
}

fn matching_subjects(
    snap: &archsig_ir::IrSnapshot,
    ty: &ResolvedType,
    snap_id: &str,
) -> EvalResult<Vec<IrValue>> {
    let target_q = match ty {
        ResolvedType::Entity(q)
        | ResolvedType::Ref(q)
        | ResolvedType::Owned { target: q, .. }
        | ResolvedType::Arrow(q) => q.as_str(),
        other => {
            return Err(EvalError::invalid(format!(
                "expected entity/arrow parameter type, got `{other:?}`"
            )));
        }
    };
    Ok(snap
        .subjects
        .iter()
        .filter(|(_, s)| s.type_qname == target_q)
        .map(|(id, _)| IrValue::SubjectRef {
            snapshot: snap_id.to_owned(),
            subject: id.clone(),
        })
        .collect())
}

/// 有限型・エンティティ型の値集合を列挙する（量化式 `QuantDomain::Type` 用）。
pub fn enumerate_domain_values(
    ir: &UnifiedIr,
    snapshot_id: &str,
    ty: &ResolvedType,
    control: Option<&Control>,
) -> EvalResult<Vec<IrValue>> {
    if let Some(ctl) = control {
        ctl.checkpoint(Checkpoint::FiniteIteration)
            .map_err(|s| EvalError::interrupted(s, "domain enumeration cancelled"))?;
    }
    let max_pts = ir.limits.max_enum_points;
    match ty {
        ResolvedType::Unit => Ok(vec![IrValue::Unit]),
        ResolvedType::Bool => Ok(vec![IrValue::Bool(false), IrValue::Bool(true)]),
        ResolvedType::Fp(p) => {
            let max_fp = ir.limits.max_fp_points.min(max_pts);
            let p_usize = usize::try_from(p).unwrap_or(usize::MAX);
            if p_usize > max_fp {
                return Err(EvalError::Undetermined {
                    code: UndeterminedCode::ResourceLimitExceeded,
                    detail: format!("Fp({p}) exceeds max_fp_points={max_fp}"),
                    missing_slots: BTreeSet::new(),
                });
            }
            Ok((0..p_usize)
                .map(|v| IrValue::Fp {
                    value: BigInt::from(v),
                    modulus: p.clone(),
                })
                .collect())
        }
        ResolvedType::Data(dq) => {
            let dt = ir
                .object_model
                .data_types
                .get(dq)
                .ok_or_else(|| EvalError::usage(format!("unknown data type `{dq}`")))?;
            if !dt.is_finite {
                return Err(EvalError::undetermined(
                    UndeterminedCode::FiniteEnumerationOutOfScope,
                    format!("data type `{dq}` is not finite"),
                ));
            }
            Ok(dt
                .ctors
                .iter()
                .map(|c| IrValue::Ctor {
                    path: c.qname.clone(),
                    args: Vec::new(),
                })
                .collect())
        }
        ResolvedType::Option(inner) => {
            let mut vals = vec![IrValue::None];
            for iv in enumerate_domain_values(ir, snapshot_id, inner, control)? {
                vals.push(IrValue::Some(Box::new(iv)));
            }
            Ok(vals)
        }
        ResolvedType::Entity(_)
        | ResolvedType::Ref(_)
        | ResolvedType::Owned { .. }
        | ResolvedType::Arrow(_) => {
            let snap = &ir.object_model.snapshots[snapshot_id];
            matching_subjects(snap, ty, snapshot_id)
        }
        other => Err(EvalError::undetermined(
            UndeterminedCode::FiniteEnumerationOutOfScope,
            format!("cannot finitely enumerate type `{other:?}`"),
        )),
    }
}

/// AST `TypeExpr` を `UnifiedIr` 上で `ResolvedType` へ簡易解決する（`QuantDomain::Type` 用）。
pub fn resolve_quant_type(
    ty: &TypeExpr,
    using_schemas: &[String],
    ir: &UnifiedIr,
) -> EvalResult<ResolvedType> {
    match &ty.kind {
        TypeExprKind::Primitive(p) => Ok(match p {
            PrimitiveType::Unit => ResolvedType::Unit,
            PrimitiveType::Bool => ResolvedType::Bool,
            PrimitiveType::Text => ResolvedType::Text,
            PrimitiveType::Z => ResolvedType::Z,
            PrimitiveType::Q => ResolvedType::Q,
            PrimitiveType::Fp(m) => ResolvedType::Fp(m.clone()),
        }),
        TypeExprKind::Option(inner) => Ok(ResolvedType::Option(Box::new(resolve_quant_type(
            inner,
            using_schemas,
            ir,
        )?))),
        TypeExprKind::Ref(tr) | TypeExprKind::Named(tr) => {
            let joined = tr.joined();
            let candidates: Vec<String> = if joined.contains('.') {
                vec![joined.clone()]
            } else {
                using_schemas
                    .iter()
                    .map(|s| format!("{s}.{joined}"))
                    .collect()
            };
            for c in candidates {
                if ir.object_model.entities.contains_key(&c) {
                    return Ok(ResolvedType::Entity(c));
                }
                if ir.object_model.arrows.contains_key(&c) {
                    return Ok(ResolvedType::Arrow(c));
                }
                if ir.object_model.data_types.contains_key(&c) {
                    return Ok(ResolvedType::Data(c));
                }
            }
            Err(EvalError::usage(format!(
                "unknown type `{joined}` in quantifier"
            )))
        }
        other => Err(EvalError::usage(format!(
            "unsupported quantifier domain type `{other:?}`"
        ))),
    }
}
