//! `verify` パス 2（`partial`）用のタスク低下・`SnapshotOverlay`・`when` ガード正規化ヘルパ。

use crate::poly_lower::{
    PolyLowerEnv, detect_coeff_domain, formula_to_poly_equations, poly_to_affine_row,
    scalar_from_typed_ir_value,
};
use crate::shigure_bridge::{CompileCtx, build_shigure_provenance};
use archsig_eval::{
    EvalCtx, EvalTrace, EvalVal, SlotKey, VerifyEvalOptions, enumerate_domain_values, eval_expr,
    eval_guarded_formula, slot_key_to_ir_type,
};
use archsig_ir::{
    BinaryOp, ExprClass, FieldState, InvariantRole, IrInvariant, IrSnapshot, IrSubject, IrValue,
    MissingSlot, ResourceLimitInfo, TypedExpr, TypedExprKind, UnaryOp, UnifiedIr,
    provenance_to_location,
};
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::ir::partial::{
    AffinePartialPresentation, FinitePartialPresentation, PartialEvalLawSpec, PartialFormula,
    PartialRepresentation, PartialSlotDecl, PartialTaskSpec, PartialTerm,
};
use archsig_shigure::ir::provenance::MathClause;
use archsig_shigure::ir::term::ScalarLit;
use std::collections::{BTreeMap, BTreeSet};

/// 個体・フィールドに対する `SnapshotOverlay` 適用後の実効状態。
pub(crate) enum EffectiveField<'a> {
    Missing {
        ty: &'a ResolvedType,
    },
    Known {
        value: &'a IrValue,
        ty: &'a ResolvedType,
    },
}

/// 単一対象 `(inv, subject_bind)` に対する事前評価結果。
pub(crate) enum PartialSubjectPrep {
    VacuousTrue,
    AlreadyTrue,
    AlreadyFalse {
        detail: String,
    },
    MissingInWhen {
        missing_slots: BTreeSet<SlotKey>,
    },
    Interrupted {
        signal: archsig_common::control::Signal,
        detail: String,
    },
    Undetermined(Box<PartialPrepUndet>),
    Compiled(Box<PartialTaskSpec>),
}

pub(crate) struct PartialPrepUndet {
    pub(crate) code: archsig_ir::UndeterminedCode,
    pub(crate) limit_info: Option<ResourceLimitInfo>,
    pub(crate) detail: String,
    pub(crate) missing_slots: BTreeSet<SlotKey>,
    pub(crate) guarded_operations: Vec<String>,
}

enum PartialLowerErr {
    Unsupported(String),
    Interrupted(archsig_common::control::Signal, String),
    Undetermined(Box<PartialPrepUndet>),
}

impl PartialLowerErr {
    fn from_eval(err: archsig_eval::EvalError) -> Self {
        match err {
            archsig_eval::EvalError::Interrupted { signal, detail } => {
                Self::Interrupted(signal, detail)
            }
            archsig_eval::EvalError::Undetermined {
                code,
                limit_info,
                detail,
                missing_slots,
                guarded_operations,
            } => Self::Undetermined(Box::new(PartialPrepUndet {
                code,
                limit_info,
                detail,
                missing_slots,
                guarded_operations,
            })),
            other => Self::Unsupported(other.to_string()),
        }
    }

    fn from_poly_lower(
        snap_id: &str,
        err: crate::poly_lower::PolyLowerError,
        context: &str,
    ) -> Self {
        use crate::poly_lower::PolyLowerError;
        match err {
            PolyLowerError::NonPolynomial(_)
            | PolyLowerError::EqualityExpected(_)
            | PolyLowerError::Nonlinear(_) => Self::Unsupported(err.message()),
            other => Self::from_eval(crate::shigure_bridge::poly_lower_err_to_eval_err(
                Some(snap_id),
                other,
                archsig_ir::UndeterminedCode::UnsupportedCompletionClass,
                context,
            )),
        }
    }
}

fn eval_err_to_partial_prep(err: archsig_eval::EvalError) -> Result<PartialSubjectPrep, String> {
    match PartialLowerErr::from_eval(err) {
        PartialLowerErr::Interrupted(signal, detail) => {
            Ok(PartialSubjectPrep::Interrupted { signal, detail })
        }
        PartialLowerErr::Undetermined(u) => Ok(PartialSubjectPrep::Undetermined(u)),
        PartialLowerErr::Unsupported(s) => Err(s),
    }
}

pub(crate) fn effective_field_state<'a>(
    snap_id: &str,
    subj: &'a IrSubject,
    field: &str,
    opts: &'a VerifyEvalOptions,
) -> Option<EffectiveField<'a>> {
    let ty = match subj.fields.get(field)? {
        FieldState::Known { ty, .. } | FieldState::Missing { ty } => ty,
    };
    if let Some(ov) = &opts.overlay
        && (ov.snapshot_id.is_none() || ov.snapshot_id.as_deref() == Some(snap_id))
        && let Some(entry) = ov.get_override(&subj.id, field)
    {
        return match entry {
            archsig_ir::OverlayEntry::Missing => Some(EffectiveField::Missing { ty }),
            archsig_ir::OverlayEntry::Known(other) => {
                Some(EffectiveField::Known { value: other, ty })
            }
        };
    }
    match subj.fields.get(field)? {
        FieldState::Missing { ty } => Some(EffectiveField::Missing { ty }),
        FieldState::Known { value, ty, .. } => Some(EffectiveField::Known { value, ty }),
    }
}

pub(crate) type SubjectBindingList = Vec<Option<(String, String)>>;

/// 対象不変条件が参照し得る個体割り当てリスト（全対象個体を走査、複数パラメータ等は `None`）を返す。
pub(crate) fn resolve_subject_bindings(
    snap: &IrSnapshot,
    inv: &IrInvariant,
    opts: &VerifyEvalOptions,
    max_pts: usize,
) -> Result<SubjectBindingList, (ResourceLimitInfo, String)> {
    if inv.entity_params.is_empty() {
        return Ok(vec![None]);
    }
    if inv.entity_params.len() != 1 {
        return Ok(vec![None]);
    }
    let (pname, pty) = &inv.entity_params[0];
    if let Some((_, sid)) = opts.bindings.get(pname) {
        return Ok(vec![Some((pname.clone(), sid.clone()))]);
    }
    let tq = match pty {
        ResolvedType::Entity(q)
        | ResolvedType::Ref(q)
        | ResolvedType::Owned { target: q, .. }
        | ResolvedType::Arrow(q) => q.as_str(),
        _ => return Ok(vec![None]),
    };
    let matching: Vec<Option<(String, String)>> = snap
        .subjects
        .iter()
        .filter(|(_, s)| s.type_qname == tq)
        .map(|(k, _)| Some((pname.clone(), k.clone())))
        .collect();
    if matching.is_empty() {
        return Ok(vec![]);
    }
    if matching.len() > max_pts {
        return Err((
            ResourceLimitInfo::new("max_enum_points", max_pts as u64, matching.len() as u64),
            format!(
                "subject count {} exceeds max_enum_points={max_pts} in partial solver",
                matching.len()
            ),
        ));
    }
    Ok(matching)
}

pub(crate) fn prepare_invariant_for_subject(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    inv: &IrInvariant,
    subject_bind: Option<&(String, String)>,
    opts: &VerifyEvalOptions,
) -> Result<PartialSubjectPrep, String> {
    let snap = &ctx.ir.object_model.snapshots[snap_id];
    let eval_ctx = EvalCtx {
        ir: ctx.ir,
        snapshot_id: snap_id,
        overlay: opts.overlay.as_ref(),
        post_overlay: None,
        module_name: &inv.module,
        using_schemas: &snap.using_schemas,
        control: Some(ctx.control),
        excluded_subjects: None,
    };
    let mut env = BTreeMap::new();
    if let Some((pname, sid)) = subject_bind {
        env.insert(
            pname.clone(),
            EvalVal::Known(IrValue::SubjectRef {
                snapshot: snap_id.to_owned(),
                subject: sid.clone(),
            }),
        );
    }
    let mut trace = EvalTrace::default();
    if let Some(w) = &inv.when_expr {
        match eval_expr(&eval_ctx, w, &env, &mut trace, 0) {
            Ok(EvalVal::Known(IrValue::Bool(false))) => return Ok(PartialSubjectPrep::VacuousTrue),
            Ok(EvalVal::Known(IrValue::Bool(true))) => {}
            Ok(EvalVal::Unknown { missing_slots }) => {
                return Ok(PartialSubjectPrep::MissingInWhen { missing_slots });
            }
            Ok(_) => {}
            Err(e) => return eval_err_to_partial_prep(e),
        }
    }
    if subject_bind.is_some() || inv.entity_params.is_empty() {
        let mut gtrace = EvalTrace::default();
        match eval_guarded_formula(
            &eval_ctx,
            inv.when_expr.as_ref(),
            &inv.body,
            &env,
            &mut gtrace,
        ) {
            Ok(EvalVal::Known(IrValue::Bool(true))) => return Ok(PartialSubjectPrep::AlreadyTrue),
            Ok(EvalVal::Known(IrValue::Bool(false))) => {
                let target_desc = subject_bind
                    .map(|(p, s)| format!("{p}={s}"))
                    .unwrap_or_else(|| "ground".to_owned());
                return Ok(PartialSubjectPrep::AlreadyFalse {
                    detail: format!("invariant `{}` falsified at ({target_desc})", inv.qname),
                });
            }
            Ok(EvalVal::Unknown { .. } | EvalVal::Known(_) | EvalVal::LitInt(_)) => {}
            Err(e) => return eval_err_to_partial_prep(e),
        }
    }

    match compile_subject_spec(ctx, snap_id, inv, subject_bind, opts) {
        Ok(p) => Ok(p),
        Err(PartialLowerErr::Interrupted(signal, detail)) => {
            Ok(PartialSubjectPrep::Interrupted { signal, detail })
        }
        Err(PartialLowerErr::Undetermined(u)) => Ok(PartialSubjectPrep::Undetermined(u)),
        Err(PartialLowerErr::Unsupported(s)) => Err(s),
    }
}

fn compile_subject_spec(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    inv: &IrInvariant,
    subject_bind: Option<&(String, String)>,
    opts: &VerifyEvalOptions,
) -> Result<PartialSubjectPrep, PartialLowerErr> {
    let prov = build_shigure_provenance(ctx.ir, vec![MathClause::AatCh18Def18Dot1]);
    let snap = &ctx.ir.object_model.snapshots[snap_id];

    match &inv.expr_class {
        ExprClass::Finite => {
            let mut sorts: BTreeMap<String, Vec<String>> = BTreeMap::new();
            sorts.insert(
                "Bool".to_owned(),
                vec!["false".to_owned(), "true".to_owned()],
            );
            let mut slots = Vec::new();
            let mut slot_names: BTreeMap<(String, String), String> = BTreeMap::new();

            if let Some((pname, sid)) = subject_bind
                && let Some(subj) = snap.subjects.get(sid)
            {
                for fname in subj.fields.keys() {
                    if !inv
                        .support_fields
                        .contains(&(subj.type_qname.clone(), fname.clone()))
                    {
                        continue;
                    }
                    if let Some(EffectiveField::Missing { ty }) =
                        effective_field_state(snap_id, subj, fname, opts)
                    {
                            let vals = match enumerate_domain_values(
                                ctx.ir,
                                snap_id,
                                ty,
                                Some(ctx.control),
                            ) {
                                Ok(v) => v,
                                Err(e) => return Err(PartialLowerErr::from_eval(e)),
                            };
                        let sort_name = format!("{pname}_{fname}_sort");
                        let str_vals: Vec<String> = vals
                            .iter()
                            .map(|v| format_partial_ir_value(ctx.ir, v))
                            .collect();
                        sorts.insert(sort_name.clone(), str_vals.clone());
                        let slot_id = format!("{sid}.{fname}");
                        slots.push(PartialSlotDecl {
                            name: slot_id.clone(),
                            sort: sort_name,
                            domain_values: str_vals,
                        });
                        slot_names.insert((pname.clone(), fname.clone()), slot_id);
                    }
                }
            }
            // 未確認 candidate を確定事実レコードとして混入させない（candidate は `triage` 専用）。
            let eval_law = lower_finite_law(ctx, snap_id, inv, subject_bind, &slot_names, opts)?;
            let inv_missing_slots = crate::partial_quantifier::collect_inv_missing_slots(
                ctx,
                snap_id,
                inv,
                opts.overlay.as_ref(),
            );
            let quantifier_spec = match crate::partial_quantifier::build_verify_quantifier_spec(
                ctx,
                snap_id,
                std::slice::from_ref(&inv.qname),
                &inv_missing_slots,
                opts.overlay.as_ref(),
            ) {
                Ok(crate::partial_quantifier::QuantifierBuildOutcome::Ready(spec)) => Some(spec),
                Ok(crate::partial_quantifier::QuantifierBuildOutcome::Interrupted(
                    signal,
                    detail,
                )) => {
                    return Ok(PartialSubjectPrep::Interrupted { signal, detail });
                }
                Ok(crate::partial_quantifier::QuantifierBuildOutcome::Unavailable) | Err(_) => None,
            };
            let open_domain = crate::verify::open_domain::build_partial_open_domain_spec(
                ctx.ir, snap_id, inv, None,
            );
            Ok(PartialSubjectPrep::Compiled(Box::new(PartialTaskSpec {
                name: inv.qname.clone(),
                representation: PartialRepresentation::FiniteTable(FinitePartialPresentation {
                    sorts,
                    operations: Vec::new(),
                    relations: Vec::new(),
                    slots,
                    background_constraints: Vec::new(),
                    records: Vec::new(),
                    max_completions: ctx.ir.limits.max_completions,
                }),
                eval_laws: vec![eval_law],
                quantifier_spec,
                open_domain,
                provenance: prov,
                undeclared_unobserved_slots: Vec::new(),
            })))
        }
        ExprClass::AffineZ | ExprClass::AffineQ | ExprClass::AffineFp(_) => {
            let all_params: Vec<(String, ResolvedType)> = inv
                .entity_params
                .iter()
                .chain(inv.scalar_params.iter())
                .cloned()
                .collect();
            let domain = detect_coeff_domain(&[&inv.body], &all_params, ctx.ir, &inv.module)
                .map_err(|e| PartialLowerErr::from_poly_lower(snap_id, e, &inv.qname))?;
            let Some((pname, sid)) = subject_bind else {
                return Err(PartialLowerErr::Unsupported(
                    "affine partial requires concrete entity subject".to_owned(),
                ));
            };
            let subj = snap.subjects.get(sid).ok_or_else(|| {
                PartialLowerErr::Unsupported(format!("unknown subject `{sid}` in `{snap_id}`"))
            })?;

            let mut coord_names = Vec::new();
            let mut field_vars = BTreeMap::new();
            let mut known_facts: Vec<(String, ScalarLit)> = Vec::new();
            let zero_lit = crate::poly_lower::int_to_scalar(&0.into(), &domain)
                .map_err(|e| PartialLowerErr::from_poly_lower(snap_id, e, &inv.qname))?;

            for fname in subj.fields.keys() {
                let Some(eff) = effective_field_state(snap_id, subj, fname, opts) else {
                    continue;
                };
                let fty = match eff {
                    EffectiveField::Missing { ty } | EffectiveField::Known { ty, .. } => ty,
                };
                if !matches!(fty, ResolvedType::Z | ResolvedType::Q | ResolvedType::Fp(_)) {
                    continue;
                }
                let vname = format!("{sid}.{fname}");
                coord_names.push(vname.clone());
                field_vars.insert(
                    (pname.to_owned(), fname.clone()),
                    archsig_shigure::ir::term::PolyExpr::state(vname.clone()),
                );
                if let EffectiveField::Known { value, ty } = eff
                    && let Some(lit) = scalar_from_typed_ir_value(value, ty, &domain)
                {
                    known_facts.push((vname, lit));
                }
            }
            if coord_names.is_empty() {
                return Err(PartialLowerErr::Unsupported(
                    "no affine coordinates found".to_owned(),
                ));
            }

            let one_lit = crate::poly_lower::int_to_scalar(&1.into(), &domain)
                .map_err(|e| PartialLowerErr::from_poly_lower(snap_id, e, &inv.qname))?;
            let mut record_rows = Vec::new();
            // 例 18.2: 補完レコードには確定済みの観測値のみを入れ、評価対象 Law は絶対に入れない
            for (var_name, lit) in known_facts {
                if let Some(col_idx) = coord_names.iter().position(|c| c == &var_name) {
                    let mut row = vec![zero_lit.clone(); coord_names.len()];
                    row[col_idx] = one_lit.clone();
                    record_rows.push((format!("obs_{var_name}"), row, lit));
                }
            }

            let p_env = PolyLowerEnv {
                ir: ctx.ir,
                snapshot_id: Some(snap_id),
                module_name: &inv.module,
                domain: domain.clone(),
                var_polys: BTreeMap::new(),
                entity_params: BTreeSet::new(),
                field_vars,
                post_field_vars: BTreeMap::new(),
                arg_vars: BTreeMap::new(),
            };
            let polys = formula_to_poly_equations(&inv.body, &p_env)
                .map_err(|e| PartialLowerErr::from_poly_lower(snap_id, e, &inv.qname))?;
            let mut eval_equations = Vec::new();
            for (ei, p) in polys.iter().enumerate() {
                let (coeffs, rhs) = poly_to_affine_row(p, &coord_names, &domain)
                    .map_err(|e| PartialLowerErr::from_poly_lower(snap_id, e, &inv.qname))?;
                eval_equations.push((format!("eval_{ei}"), coeffs, rhs));
            }
            let affine_restriction = crate::verify::open_domain::build_affine_restriction_spec(
                domain.clone(),
                coord_names.len(),
                &eval_equations,
                &record_rows,
            );
            let open_domain = crate::verify::open_domain::build_partial_open_domain_spec(
                ctx.ir,
                snap_id,
                inv,
                affine_restriction,
            );
            Ok(PartialSubjectPrep::Compiled(Box::new(PartialTaskSpec {
                name: inv.qname.clone(),
                representation: PartialRepresentation::Affine(AffinePartialPresentation {
                    coeff_domain: domain,
                    coord_names: coord_names.clone(),
                    x0: vec![zero_lit; coord_names.len()],
                    direction_t: vec![Vec::new(); coord_names.len()],
                    background_rows: Vec::new(),
                    record_rows,
                    eval_equations,
                }),
                eval_laws: Vec::new(),
                quantifier_spec: None,
                open_domain,
                provenance: prov,
                undeclared_unobserved_slots: Vec::new(),
            })))
        }
        other => Ok(PartialSubjectPrep::Compiled(Box::new(PartialTaskSpec {
            name: inv.qname.clone(),
            representation: PartialRepresentation::UnsupportedClass {
                description: format!(
                    "expression class `{}` is not finite or affine",
                    other.label()
                ),
            },
            eval_laws: Vec::new(),
            quantifier_spec: None,
            open_domain: None,
            provenance: prov,
            undeclared_unobserved_slots: Vec::new(),
        }))),
    }
}

fn lower_finite_law(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    inv: &IrInvariant,
    subject_bind: Option<&(String, String)>,
    slot_names: &BTreeMap<(String, String), String>,
    opts: &VerifyEvalOptions,
) -> Result<PartialEvalLawSpec, PartialLowerErr> {
    let ant = match &inv.when_expr {
        Some(w) => Some(expr_to_partial_formula(
            ctx,
            snap_id,
            &inv.module,
            w,
            subject_bind,
            slot_names,
            opts,
        )?),
        None => None,
    };
    let conc = expr_to_partial_formula(
        ctx,
        snap_id,
        &inv.module,
        &inv.body,
        subject_bind,
        slot_names,
        opts,
    )?;
    Ok(PartialEvalLawSpec {
        name: inv.qname.clone(),
        antecedent: ant,
        conclusion: conc,
        is_required_law: inv.role == InvariantRole::Required,
    })
}

fn expr_to_partial_formula(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    module_name: &str,
    expr: &TypedExpr,
    subject_bind: Option<&(String, String)>,
    slot_names: &BTreeMap<(String, String), String>,
    opts: &VerifyEvalOptions,
) -> Result<PartialFormula, PartialLowerErr> {
    match &expr.kind {
        TypedExprKind::Unary {
            op: UnaryOp::Not,
            expr: inner,
        } => Ok(PartialFormula::Not(Box::new(expr_to_partial_formula(
            ctx,
            snap_id,
            module_name,
            inner,
            subject_bind,
            slot_names,
            opts,
        )?))),
        TypedExprKind::Binary { op, lhs, rhs } => match op {
            BinaryOp::And => Ok(PartialFormula::And(vec![
                expr_to_partial_formula(
                    ctx,
                    snap_id,
                    module_name,
                    lhs,
                    subject_bind,
                    slot_names,
                    opts,
                )?,
                expr_to_partial_formula(
                    ctx,
                    snap_id,
                    module_name,
                    rhs,
                    subject_bind,
                    slot_names,
                    opts,
                )?,
            ])),
            BinaryOp::Or => Ok(PartialFormula::Or(vec![
                expr_to_partial_formula(
                    ctx,
                    snap_id,
                    module_name,
                    lhs,
                    subject_bind,
                    slot_names,
                    opts,
                )?,
                expr_to_partial_formula(
                    ctx,
                    snap_id,
                    module_name,
                    rhs,
                    subject_bind,
                    slot_names,
                    opts,
                )?,
            ])),
            BinaryOp::Implies => Ok(PartialFormula::Or(vec![
                PartialFormula::Not(Box::new(expr_to_partial_formula(
                    ctx,
                    snap_id,
                    module_name,
                    lhs,
                    subject_bind,
                    slot_names,
                    opts,
                )?)),
                expr_to_partial_formula(
                    ctx,
                    snap_id,
                    module_name,
                    rhs,
                    subject_bind,
                    slot_names,
                    opts,
                )?,
            ])),
            BinaryOp::Eq => Ok(PartialFormula::Eq(
                expr_to_partial_term(
                    ctx,
                    snap_id,
                    module_name,
                    lhs,
                    subject_bind,
                    slot_names,
                    opts,
                )?,
                expr_to_partial_term(
                    ctx,
                    snap_id,
                    module_name,
                    rhs,
                    subject_bind,
                    slot_names,
                    opts,
                )?,
            )),
            BinaryOp::NotEq => Ok(PartialFormula::Not(Box::new(PartialFormula::Eq(
                expr_to_partial_term(
                    ctx,
                    snap_id,
                    module_name,
                    lhs,
                    subject_bind,
                    slot_names,
                    opts,
                )?,
                expr_to_partial_term(
                    ctx,
                    snap_id,
                    module_name,
                    rhs,
                    subject_bind,
                    slot_names,
                    opts,
                )?,
            )))),
            _ => Err(PartialLowerErr::Unsupported(
                "unsupported binary op in finite partial formula".to_owned(),
            )),
        },
        _ => {
            let t = expr_to_partial_term(
                ctx,
                snap_id,
                module_name,
                expr,
                subject_bind,
                slot_names,
                opts,
            )?;
            Ok(PartialFormula::Eq(t, PartialTerm::Const("true".to_owned())))
        }
    }
}

fn expr_to_partial_term(
    ctx: &CompileCtx<'_>,
    snap_id: &str,
    module_name: &str,
    expr: &TypedExpr,
    subject_bind: Option<&(String, String)>,
    slot_names: &BTreeMap<(String, String), String>,
    opts: &VerifyEvalOptions,
) -> Result<PartialTerm, PartialLowerErr> {
    if let TypedExprKind::FieldAccess { target, field, .. } = &expr.kind
        && let TypedExprKind::Var(pname) = &target.kind
    {
        if let Some(slot_id) = slot_names.get(&(pname.clone(), field.clone())) {
            return Ok(PartialTerm::Slot(slot_id.clone()));
        }
        if let Some((bp, sid)) = subject_bind
            && bp == pname
            && let Some(subj) = ctx.ir.object_model.snapshots[snap_id].subjects.get(sid)
            && let Some(EffectiveField::Known { value, .. }) =
                effective_field_state(snap_id, subj, field, opts)
        {
            return Ok(PartialTerm::Const(format_partial_ir_value(ctx.ir, value)));
        }
    }
    let snap = &ctx.ir.object_model.snapshots[snap_id];
    let eval_ctx = EvalCtx {
        ir: ctx.ir,
        snapshot_id: snap_id,
        overlay: opts.overlay.as_ref(),
        post_overlay: None,
        module_name,
        using_schemas: &snap.using_schemas,
        control: Some(ctx.control),
        excluded_subjects: None,
    };
    let mut env = BTreeMap::new();
    if let Some((bp, sid)) = subject_bind {
        env.insert(
            bp.clone(),
            EvalVal::Known(IrValue::SubjectRef {
                snapshot: snap_id.to_owned(),
                subject: sid.clone(),
            }),
        );
    }
    let mut trace = EvalTrace::default();
    let val = eval_expr(&eval_ctx, expr, &env, &mut trace, 0)
        .map_err(PartialLowerErr::from_eval)?;
    match val.into_ir_value() {
        Some(iv) => Ok(PartialTerm::Const(format_partial_ir_value(ctx.ir, &iv))),
        None => Err(PartialLowerErr::Unsupported(
            "expression resolved to unknown without slot mapping".to_owned(),
        )),
    }
}

fn format_partial_ir_value(ir: &UnifiedIr, val: &IrValue) -> String {
    match val {
        IrValue::Some(inner) => format!("some({})", format_partial_ir_value(ir, inner)),
        IrValue::Tuple(xs) => format!(
            "({})",
            xs.iter()
                .map(|x| format_partial_ir_value(ir, x))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        IrValue::List(xs) => format!(
            "[{}]",
            xs.iter()
                .map(|x| format_partial_ir_value(ir, x))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        IrValue::Set(xs) => format!(
            "{{{}}}",
            xs.iter()
                .map(|x| format_partial_ir_value(ir, x))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        IrValue::Map(ps) => format!(
            "{{{}}}",
            ps.iter()
                .map(|(k, v)| format!(
                    "{}: {}",
                    format_partial_ir_value(ir, k),
                    format_partial_ir_value(ir, v)
                ))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        IrValue::Ctor { path, args } => {
            let suffix = format!(".{path}");
            let canon = ir
                .object_model
                .data_types
                .values()
                .flat_map(|dt| dt.ctors.iter())
                .find(|c| c.qname == *path || c.qname.ends_with(&suffix))
                .map_or_else(|| path.clone(), |c| c.qname.clone());
            if args.is_empty() {
                canon
            } else {
                format!(
                    "{canon}({})",
                    args.iter()
                        .map(|a| format_partial_ir_value(ir, a))
                        .collect::<Vec<_>>()
                        .join(", ")
                )
            }
        }
        other => archsig_eval::format_ir_value(other),
    }
}

pub(crate) fn build_missing_slot_entries(
    ir: &UnifiedIr,
    missing: &BTreeSet<SlotKey>,
) -> Vec<MissingSlot> {
    missing
        .iter()
        .map(|key| {
            let locs = ir
                .object_model
                .snapshots
                .get(&key.snapshot)
                .and_then(|s| s.subjects.get(&key.subject))
                .and_then(|subj| provenance_to_location(&subj.provenance))
                .into_iter()
                .collect();
            MissingSlot {
                snapshot: key.snapshot.clone(),
                subject: key.subject.clone(),
                field: key.display_field(),
                field_type: slot_key_to_ir_type(ir, key),
                suggested_locations: locs,
            }
        })
        .collect()
}

pub(crate) fn collect_snapshot_locations(
    ir: &UnifiedIr,
    missing: &BTreeSet<SlotKey>,
) -> Vec<archsig_ir::SourceLocation> {
    missing
        .iter()
        .filter_map(|k| {
            ir.object_model
                .snapshots
                .get(&k.snapshot)?
                .subjects
                .get(&k.subject)
        })
        .filter_map(|subj| provenance_to_location(&subj.provenance))
        .collect()
}

pub(crate) fn collect_subject_locations(
    ir: &UnifiedIr,
    snap_id: &str,
    inv: &IrInvariant,
    subject_bind: Option<&(String, String)>,
) -> Vec<archsig_ir::SourceLocation> {
    let Some(snap) = ir.object_model.snapshots.get(snap_id) else {
        return Vec::new();
    };
    let push_subj_locs = |subj: &archsig_ir::IrSubject,
                          seen: &mut BTreeSet<(String, usize, usize)>,
                          locs: &mut Vec<archsig_ir::SourceLocation>| {
        let mut added = false;
        for (tq, fname) in &inv.support_fields {
            if tq == &subj.type_qname
                && let Some(archsig_ir::FieldState::Known { provenance, .. }) =
                    subj.fields.get(fname)
                && let Some(loc) = provenance_to_location(provenance)
            {
                if seen.insert((loc.path.clone(), loc.line_start, loc.line_end)) {
                    locs.push(loc);
                }
                added = true;
            }
        }
        if (!added || subj.provenance.anchor_path.is_some())
            && let Some(loc) = provenance_to_location(&subj.provenance)
            && seen.insert((loc.path.clone(), loc.line_start, loc.line_end))
        {
            locs.push(loc);
        }
    };
    let mut seen = BTreeSet::new();
    let mut locs = Vec::new();
    if let Some((_, sid)) = subject_bind {
        if let Some(subj) = snap.subjects.get(sid) {
            push_subj_locs(subj, &mut seen, &mut locs);
        }
        return locs;
    }
    let support_types: BTreeSet<&str> = inv
        .support_fields
        .iter()
        .map(|(tq, _)| tq.as_str())
        .collect();
    for subj in snap.subjects.values() {
        if support_types.is_empty() || support_types.contains(subj.type_qname.as_str()) {
            push_subj_locs(subj, &mut seen, &mut locs);
        }
    }
    locs
}
