//! `compose --assemble` 用操作自然性実評価検査・跨エンティティ統合 IR 構成。

use crate::compose::assemble_eval::AssembledSubject;
use archsig_eval::EvalError;
use archsig_eval::expr::{EvalCtx, eval_expr};
use archsig_eval::value_ops::{EvalTrace, EvalVal, SlotKey, format_ir_value, values_equal};
use archsig_ir::{
    FieldState, IrCorrClause, IrCorrespondence, IrOperation, IrSnapshot, IrSubject, IrValue,
    SnapshotOverlay, UndeterminedCode, UnifiedIr,
};
use std::collections::{BTreeMap, BTreeSet};

pub(crate) enum NaturalityOutcome {
    Refuted(String),
    Undetermined {
        code: UndeterminedCode,
        detail: String,
        missing_slots: BTreeSet<SlotKey>,
    },
}

fn resolve_ir_op<'a>(ir: &'a UnifiedIr, module: &str, op_name: &str) -> Option<&'a IrOperation> {
    archsig_ir::resolve_named_decl_in_module(
        &ir.operation_system.operations,
        module,
        op_name,
        "operation",
    )
    .ok()
    .map(|(_, op)| op)
}

enum OpSequenceOutcome {
    Ready(SnapshotOverlay),
    Undetermined {
        code: UndeterminedCode,
        detail: String,
        missing_slots: BTreeSet<SlotKey>,
    },
}

fn eval_op_sequence(
    ir: &UnifiedIr,
    snap_id: &str,
    oid: &str,
    ops: &[&IrOperation],
    control: &archsig_common::control::Control,
) -> Result<OpSequenceOutcome, EvalError> {
    let Some(_snap) = ir.object_model.snapshots.get(snap_id) else {
        return Ok(OpSequenceOutcome::Undetermined {
            code: UndeterminedCode::ApplicabilityConditionNotMet,
            detail: format!("unknown snapshot `{snap_id}`"),
            missing_slots: BTreeSet::new(),
        });
    };
    let mut cur_ov = SnapshotOverlay::for_snapshot(snap_id);
    for op in ops {
        if op.params.len() != 1 || op.params[0].1.target_qname().is_none() {
            return Ok(OpSequenceOutcome::Undetermined {
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                detail: format!(
                    "operation `{}` has scalar parameters requiring symbolic naturality verification",
                    op.qname
                ),
                missing_slots: BTreeSet::new(),
            });
        }
        let ep = &op.params[0].0;
        let ectx = EvalCtx {
            ir,
            snapshot_id: snap_id,
            overlay: Some(&cur_ov),
            post_overlay: None,
            control: Some(control),
            excluded_subjects: None,
        };
        let env = BTreeMap::from([(
            ep.clone(),
            EvalVal::Known(IrValue::SubjectRef {
                snapshot: snap_id.to_owned(),
                subject: oid.to_owned(),
            }),
        )]);
        let mut tr = EvalTrace::default();
        if let Some(w) = &op.when_expr {
            match eval_expr(&ectx, w, &env, &mut tr, 0)? {
                EvalVal::Known(IrValue::Bool(true)) => {}
                EvalVal::Known(IrValue::Bool(false)) => continue,
                EvalVal::Unknown { missing_slots } => {
                    return Ok(OpSequenceOutcome::Undetermined {
                        code: UndeterminedCode::UnobservedDependency,
                        detail: format!("guard on `{}` observed missing slot", op.qname),
                        missing_slots,
                    });
                }
                _ => {}
            }
        }
        let mut next_ov = cur_ov.clone();
        for pa in &op.post_assigns {
            match eval_expr(&ectx, &pa.value, &env, &mut tr, 0)? {
                EvalVal::Known(v) => {
                    next_ov.insert_known((oid.to_owned(), pa.field.clone()), v);
                }
                EvalVal::Unknown { missing_slots } => {
                    return Ok(OpSequenceOutcome::Undetermined {
                        code: UndeterminedCode::UnobservedDependency,
                        detail: format!(
                            "post_assign on `{}.{}` observed missing slot",
                            op.qname, pa.field
                        ),
                        missing_slots,
                    });
                }
            }
        }
        cur_ov = next_ov;
    }
    Ok(OpSequenceOutcome::Ready(cur_ov))
}

pub(crate) fn check_translate_naturality(
    ir: &UnifiedIr,
    snap_ids: &[String],
    assembled_subjects: &BTreeMap<String, AssembledSubject>,
    corrs: &[&IrCorrespondence],
    control: &archsig_common::control::Control,
) -> Result<Option<NaturalityOutcome>, EvalError> {
    let snap_order: BTreeMap<&str, usize> = snap_ids
        .iter()
        .enumerate()
        .map(|(i, s)| (s.as_str(), i))
        .collect();
    for c in corrs {
        let mut map_clauses = Vec::new();
        let mut translates = Vec::new();
        for cl in &c.clauses {
            match cl {
                IrCorrClause::Map { left, right } => map_clauses.push((left, right)),
                IrCorrClause::Translate { from_op, to_ops } => translates.push((from_op, to_ops)),
                _ => {}
            }
        }
        if translates.is_empty() {
            continue;
        }
        let lp_name = c.left_params.first().map(|(n, _)| n.as_str());
        let rp_name = c.right_params.first().map(|(n, _)| n.as_str());
        let ltq = c.params.first().and_then(|(_, t)| t.target_qname());
        let rtq = c.right_params.first().and_then(|(_, t)| t.target_qname());

        for (from_op, to_ops) in translates {
            let Some(f_ir) = resolve_ir_op(ir, &c.module, from_op) else {
                return Ok(Some(NaturalityOutcome::Undetermined {
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    detail: format!(
                        "correspondence `{}` translate references unknown operation `{from_op}`",
                        c.qname
                    ),
                    missing_slots: BTreeSet::new(),
                }));
            };
            let mut t_irs = Vec::with_capacity(to_ops.len());
            for target in to_ops {
                let Some(t_ir) = resolve_ir_op(ir, &c.module, target) else {
                    return Ok(Some(NaturalityOutcome::Undetermined {
                        code: UndeterminedCode::ApplicabilityConditionNotMet,
                        detail: format!(
                            "correspondence `{}` translate targets unknown operation `{target}`",
                            c.qname
                        ),
                        missing_slots: BTreeSet::new(),
                    }));
                };
                t_irs.push(t_ir);
            }

            if map_clauses.is_empty() {
                continue;
            }
            let (Some(ln), Some(rn)) = (lp_name, rp_name) else {
                continue;
            };
            for asub in assembled_subjects.values() {
                for (sl, ol) in &asub.members {
                    let Some(subj_l) = ir
                        .object_model
                        .snapshots
                        .get(sl)
                        .and_then(|s| s.subjects.get(ol))
                    else {
                        continue;
                    };
                    if ltq.is_some_and(|t| subj_l.type_qname != t) {
                        continue;
                    }
                    for (sr, or_id) in &asub.members {
                        if (sl, ol) == (sr, or_id) {
                            continue;
                        }
                        // 左右同型 (`ltq == rtq`) の場合はスナップショット指定順の一方向のみ評価し、
                        // 非対称な `from_op -> to_ops` を逆向きに当てない。
                        if ltq == rtq {
                            let pl = snap_order.get(sl.as_str()).copied().unwrap_or(usize::MAX);
                            let pr = snap_order.get(sr.as_str()).copied().unwrap_or(usize::MAX);
                            if pl > pr || (pl == pr && ol >= or_id) {
                                continue;
                            }
                        }
                        let Some(subj_r) = ir
                            .object_model
                            .snapshots
                            .get(sr)
                            .and_then(|s| s.subjects.get(or_id))
                        else {
                            continue;
                        };
                        if rtq.is_some_and(|t| subj_r.type_qname != t) {
                            continue;
                        }
                        let ov_l = match eval_op_sequence(ir, sl, ol, &[f_ir], control)? {
                            OpSequenceOutcome::Ready(o) => o,
                            OpSequenceOutcome::Undetermined {
                                code,
                                detail,
                                missing_slots,
                            } => {
                                return Ok(Some(NaturalityOutcome::Undetermined {
                                    code,
                                    detail,
                                    missing_slots,
                                }));
                            }
                        };
                        let ov_r = match eval_op_sequence(ir, sr, or_id, &t_irs, control)? {
                            OpSequenceOutcome::Ready(o) => o,
                            OpSequenceOutcome::Undetermined {
                                code,
                                detail,
                                missing_slots,
                            } => {
                                return Ok(Some(NaturalityOutcome::Undetermined {
                                    code,
                                    detail,
                                    missing_slots,
                                }));
                            }
                        };
                        let _sl_snap = &ir.object_model.snapshots[sl];
                        let _sr_snap = &ir.object_model.snapshots[sr];
                        let ectx_l = EvalCtx {
                            ir,
                            snapshot_id: sl,
                            overlay: Some(&ov_l),
                            post_overlay: None,
                            control: Some(control),
                            excluded_subjects: None,
                        };
                        let ectx_r = EvalCtx {
                            ir,
                            snapshot_id: sr,
                            overlay: Some(&ov_r),
                            post_overlay: None,
                            control: Some(control),
                            excluded_subjects: None,
                        };
                        let env_l = BTreeMap::from([(
                            ln.to_owned(),
                            EvalVal::Known(IrValue::SubjectRef {
                                snapshot: sl.clone(),
                                subject: ol.clone(),
                            }),
                        )]);
                        let env_r = BTreeMap::from([(
                            rn.to_owned(),
                            EvalVal::Known(IrValue::SubjectRef {
                                snapshot: sr.clone(),
                                subject: or_id.clone(),
                            }),
                        )]);
                        let mut tr_l = EvalTrace::default();
                        let mut tr_r = EvalTrace::default();
                        for (lexpr, rexpr) in &map_clauses {
                            let vl = eval_expr(&ectx_l, lexpr, &env_l, &mut tr_l, 0)?;
                            let vr = eval_expr(&ectx_r, rexpr, &env_r, &mut tr_r, 0)?;
                            match (vl, vr) {
                                (EvalVal::Known(a), EvalVal::Known(b)) => {
                                    if !values_equal(&a, &b) {
                                        return Ok(Some(NaturalityOutcome::Refuted(format!(
                                            "operation `{}` naturality mismatch against `[{}]` between `{sl}.{ol}` ({}) and `{sr}.{or_id}` ({})",
                                            from_op,
                                            to_ops.join(", "),
                                            format_ir_value(&a),
                                            format_ir_value(&b)
                                        ))));
                                    }
                                }
                                (left, right) => {
                                    let mut missing_slots = BTreeSet::new();
                                    if let EvalVal::Unknown { missing_slots: ms } = left {
                                        missing_slots.extend(ms);
                                    }
                                    if let EvalVal::Unknown { missing_slots: ms } = right {
                                        missing_slots.extend(ms);
                                    }
                                    return Ok(Some(NaturalityOutcome::Undetermined {
                                        code: UndeterminedCode::UnobservedDependency,
                                        detail: format!(
                                            "naturality check for `{}` observed missing slot",
                                            c.qname
                                        ),
                                        missing_slots,
                                    }));
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    Ok(None)
}

pub(crate) fn build_assembled_ir(
    ir: &UnifiedIr,
    snap_ids: &[String],
    assembled_subjects: &BTreeMap<String, AssembledSubject>,
) -> (UnifiedIr, String) {
    let mut out = ir.clone();
    let synth_id = "__assembled".to_owned();
    let mut using_schemas = Vec::new();
    for sid in snap_ids {
        if let Some(snap) = ir.object_model.snapshots.get(sid) {
            for s in &snap.using_schemas {
                if !using_schemas.contains(s) {
                    using_schemas.push(s.clone());
                }
            }
        }
    }

    let mut subjects = BTreeMap::new();
    for (rep, asub) in assembled_subjects {
        let mut by_type: BTreeMap<String, Vec<(&String, &String)>> = BTreeMap::new();
        for (sid, oid) in &asub.members {
            if let Some(orig) = ir
                .object_model
                .snapshots
                .get(sid)
                .and_then(|s| s.subjects.get(oid))
            {
                by_type
                    .entry(orig.type_qname.clone())
                    .or_default()
                    .push((sid, oid));
            }
        }
        let multi_type = by_type.len() > 1;
        for (tidx, (type_qname, members_of_type)) in by_type.into_iter().enumerate() {
            let subj_key = if multi_type {
                format!("{rep}#t{tidx}")
            } else {
                rep.clone()
            };
            let mut provenance = archsig_ir::ProvenanceRef {
                origin_id: "assembled".to_owned(),
                origin_mode: archsig_lang::ast::archmap::OriginMode::Observed,
                origin_kind: archsig_lang::ast::archmap::OriginKind::StaticAnalysis,
                anchor_path: None,
                range_label: None,
                byte_span: None,
                line_start: None,
                line_end: None,
            };
            let mut first_prov = true;
            let mut fields = BTreeMap::new();
            for (sid, oid) in members_of_type {
                let Some(orig_subj) = ir
                    .object_model
                    .snapshots
                    .get(sid)
                    .and_then(|s| s.subjects.get(oid))
                else {
                    continue;
                };
                if first_prov {
                    provenance = orig_subj.provenance.clone();
                    first_prov = false;
                }
                for (fname, fstate) in &orig_subj.fields {
                    let should_insert = !fields.contains_key(fname)
                        || (fields.get(fname).is_some_and(FieldState::is_missing)
                            && !fstate.is_missing());
                    if should_insert {
                        let eff = if !multi_type && let Some(val) = asub.fields.get(fname) {
                            FieldState::Known {
                                ty: match fstate {
                                    FieldState::Known { ty, .. } | FieldState::Missing { ty } => {
                                        ty.clone()
                                    }
                                },
                                value: val.clone(),
                                provenance: match fstate {
                                    FieldState::Known { provenance, .. } => provenance.clone(),
                                    FieldState::Missing { .. } => orig_subj.provenance.clone(),
                                },
                            }
                        } else {
                            match fstate {
                                FieldState::Known {
                                    value,
                                    ty,
                                    provenance,
                                } => FieldState::Known {
                                    value: value.resolve_self_snap(sid).into_owned(),
                                    ty: ty.clone(),
                                    provenance: provenance.clone(),
                                },
                                FieldState::Missing { ty } => {
                                    FieldState::Missing { ty: ty.clone() }
                                }
                            }
                        };
                        fields.insert(fname.clone(), eff);
                    }
                }
            }
            if let Some(ent) = ir.object_model.entities.get(&type_qname) {
                for fdecl in &ent.fields {
                    fields
                        .entry(fdecl.name.clone())
                        .or_insert_with(|| FieldState::Missing {
                            ty: fdecl.ty.clone(),
                        });
                }
            }
            subjects.insert(
                subj_key.clone(),
                std::sync::Arc::new(IrSubject {
                    id: subj_key,
                    type_qname,
                    is_arrow: false,
                    owned_by: None,
                    children: BTreeSet::new(),
                    arrow_endpoints: None,
                    provenance,
                    fields,
                    missing_map_keys: BTreeMap::new(),
                }),
            );
        }
    }

    let subjects_by_type = archsig_ir::IrSnapshot::build_subjects_by_type(&subjects);
    out.object_model.snapshots.insert(
        synth_id.clone(),
        IrSnapshot {
            id: synth_id.clone(),
            mode: archsig_lang::ast::archmap::OriginMode::Observed,
            extends: None,
            provenance: archsig_ir::ProvenanceRef {
                origin_id: "assembled".to_owned(),
                origin_mode: archsig_lang::ast::archmap::OriginMode::Observed,
                origin_kind: archsig_lang::ast::archmap::OriginKind::StaticAnalysis,
                anchor_path: None,
                range_label: None,
                byte_span: None,
                line_start: None,
                line_end: None,
            },
            using_schemas,
            subjects,
            subjects_by_type,
            completes: Vec::new(),
        },
    );
    (out, synth_id)
}
