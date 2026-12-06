//! 未観測スロットの必要観測計画（`needed` / `observe`）と対応表十分性検査（`check-fibers`）。

use crate::error::{EvalError, EvalResult};
use crate::expr::{EvalCtx, eval_expr};
use crate::value_ops::{EvalTrace, EvalVal, SlotKey, format_ir_value, values_equal};
use crate::verify_eval::{
    InvariantStatus, VerifyEvalOptions, evaluate_invariants, resolve_invariant,
    resolve_target_snapshot, resolve_view_decl,
};
use archsig_common::control::{Checkpoint, Control};
use archsig_ir::model::IrExpose;
use archsig_ir::{FieldState, IrRat, IrValue, SourceLocation, UnifiedIr, provenance_to_location};
use archsig_lang::ast::law::ExposeClause;
use std::collections::{BTreeMap, BTreeSet};

/// 追加観測候補（費用順・由来付き）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ObservationSuggestion {
    pub snapshot: String,
    pub subject: String,
    pub field: String,
    pub observe_cost: IrRat,
    pub suggested_locations: Vec<SourceLocation>,
}

/// `plan-obs --from <handle>` 用の必要観測計画。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NeededObsOutcome {
    pub snapshot_id: String,
    pub missing_slots: Vec<ObservationSuggestion>,
    pub minimal_for_feasibility: Vec<SlotKey>,
    pub minimal_for_assignment: Vec<SlotKey>,
}

/// `--check-fibers` における分離反例対。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FiberCounterexamplePair {
    pub expose_values: BTreeMap<String, Vec<IrValue>>,
    pub true_subject: String,
    pub false_subject: String,
    pub locations: Vec<SourceLocation>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FiberCheckStatus {
    Established {
        checked_subjects: usize,
    },
    Refuted {
        counterexamples: Vec<FiberCounterexamplePair>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FiberCheckOutcome {
    pub snapshot_id: String,
    pub target_qname: String,
    pub observers: Vec<String>,
    pub status: FiberCheckStatus,
}

/// Law の `observe_cost`（既定 1）を参照し、不足スロットの費用順観測計画を算出する。
pub fn plan_needed_observations(
    ir: &UnifiedIr,
    snapshot_opt: Option<&str>,
    missing_slots: &BTreeSet<SlotKey>,
    targets: &[String],
    _control: Option<&Control>,
) -> EvalResult<NeededObsOutcome> {
    let snap_id = resolve_target_snapshot(ir, snapshot_opt)?;
    let snap = &ir.object_model.snapshots[&snap_id];

    let mut suggestions = Vec::new();
    for (s, subj_id, field) in missing_slots {
        let Some(subj) = ir
            .object_model
            .snapshots
            .get(s)
            .and_then(|sn| sn.subjects.get(subj_id))
        else {
            continue;
        };
        let cost = find_observe_cost(ir, &subj.type_qname, field);
        let locs = provenance_to_location(&subj.provenance)
            .into_iter()
            .collect();
        suggestions.push(ObservationSuggestion {
            snapshot: s.clone(),
            subject: subj_id.clone(),
            field: field.clone(),
            observe_cost: cost,
            suggested_locations: locs,
        });
    }
    suggestions.sort_by(|a, b| {
        a.observe_cost
            .cmp(&b.observe_cost)
            .then_with(|| a.subject.cmp(&b.subject))
            .then_with(|| a.field.cmp(&b.field))
    });

    let _ = targets;
    let minimal_for_feasibility: Vec<SlotKey> = suggestions
        .iter()
        .take(1)
        .map(|s| (s.snapshot.clone(), s.subject.clone(), s.field.clone()))
        .collect();
    let minimal_for_assignment: Vec<SlotKey> = suggestions
        .iter()
        .map(|s| (s.snapshot.clone(), s.subject.clone(), s.field.clone()))
        .collect();

    let _ = snap;
    Ok(NeededObsOutcome {
        snapshot_id: snap_id,
        missing_slots: suggestions,
        minimal_for_feasibility,
        minimal_for_assignment,
    })
}

fn find_observe_cost(ir: &UnifiedIr, type_qname: &str, field: &str) -> IrRat {
    for ch in ir.change_model.changes.values() {
        if ch
            .observe_cost_fields
            .contains(&(type_qname.to_owned(), field.to_owned()))
        {
            for cl in &ch.raw_ast.clauses {
                if let archsig_lang::ast::law::ChangeClause::ObserveCost { cost, .. } = cl {
                    return match cost {
                        archsig_lang::ast::types::RatOrIntLit::Int(n) => {
                            IrRat::new(n.clone(), 1.into())
                        }
                        archsig_lang::ast::types::RatOrIntLit::Rat { num, den } => {
                            IrRat::new(num.clone(), den.clone())
                        }
                    };
                }
            }
        }
    }
    for ex in ir.visibility_cover.exposes.values() {
        for opt in &ex.optional_reads {
            if opt
                .fields
                .contains(&(type_qname.to_owned(), field.to_owned()))
                && let Some(c) = &opt.cost
            {
                return c.clone();
            }
        }
    }
    IrRat::new(1.into(), 1.into())
}

/// `expose` / `view` の公開観測が `--target` 判定を十分分離するかを検査する（`check-fibers`）。
pub fn check_fiber_sufficiency(
    ir: &UnifiedIr,
    snapshot_opt: Option<&str>,
    observers: &[String],
    target_inv: &str,
    control: Option<&Control>,
) -> EvalResult<FiberCheckOutcome> {
    let snap_id = resolve_target_snapshot(ir, snapshot_opt)?;
    let snap = &ir.object_model.snapshots[&snap_id];
    let inv = resolve_invariant(ir, target_inv)?;
    if inv.entity_params.len() != 1 || !inv.scalar_params.is_empty() {
        return Err(EvalError::usage(format!(
            "`--check-fibers` target `{}` must have a single entity parameter",
            inv.qname
        )));
    }
    let (param_name, _) = &inv.entity_params[0];

    type ObsEntry = (String, bool, Vec<SourceLocation>);
    let mut obs_buckets: BTreeMap<Vec<IrValue>, Vec<ObsEntry>> = BTreeMap::new();
    let mut checked_subjects = 0usize;

    for sid in snap.subjects.keys() {
        if let Some(ctl) = control {
            ctl.checkpoint(Checkpoint::FiniteIteration)
                .map_err(|s| EvalError::interrupted(s, "check-fibers cancelled"))?;
        }
        let mut bindings = BTreeMap::new();
        bindings.insert(param_name.clone(), (snap_id.clone(), sid.clone()));
        let eval_res = evaluate_invariants(
            ir,
            &VerifyEvalOptions {
                snapshot: Some(snap_id.clone()),
                targets: vec![inv.qname.clone()],
                bindings,
                overlay: None,
            },
            control,
        )?;
        let Some(first) = eval_res.first() else {
            continue;
        };
        let holds = match &first.status {
            InvariantStatus::Established { .. } => true,
            InvariantStatus::Refuted { .. } => false,
            InvariantStatus::Undetermined { .. } => continue,
        };
        checked_subjects += 1;

        let mut key = Vec::new();
        let mut trace = EvalTrace::default();
        let mut all_known = true;
        for obs_name in observers {
            if let Ok(ex) = resolve_expose_decl(ir, obs_name) {
                match eval_expose_for_subject(ir, &snap_id, sid, ex, &mut trace, control)? {
                    Some(vs) => key.extend(vs),
                    None => all_known = false,
                }
            } else {
                let v = resolve_view_decl(ir, obs_name)?;
                if v.params.len() != 1 {
                    return Err(EvalError::usage(format!(
                        "`--check-fibers` view `{}` must take 1 entity parameter",
                        v.qname
                    )));
                }
                let ctx = EvalCtx {
                    ir,
                    snapshot_id: &snap_id,
                    overlay: None,
                    post_overlay: None,
                    module_name: &v.module,
                    using_schemas: &snap.using_schemas,
                    control,
                };
                let mut env = BTreeMap::new();
                env.insert(
                    v.params[0].0.clone(),
                    EvalVal::Known(IrValue::SubjectRef {
                        snapshot: snap_id.clone(),
                        subject: sid.clone(),
                    }),
                );
                let val = eval_expr(&ctx, &v.raw_ast.body, &env, &mut trace, 0)?;
                if let Some(iv) = val.into_ir_value() {
                    key.push(iv);
                } else {
                    all_known = false;
                }
            }
        }
        if all_known {
            obs_buckets
                .entry(key)
                .or_default()
                .push((sid.clone(), holds, trace.to_locations()));
        }
    }

    let mut counterexamples = Vec::new();
    for (k, items) in obs_buckets {
        let t_item = items.iter().find(|(_, h, _)| *h);
        let f_item = items.iter().find(|(_, h, _)| !*h);
        if let (Some((ts, _, tlocs)), Some((fs, _, flocs))) = (t_item, f_item) {
            let mut locs = tlocs.clone();
            locs.extend(flocs.clone());
            let mut ev = BTreeMap::new();
            ev.insert(observers.join(","), k);
            counterexamples.push(FiberCounterexamplePair {
                expose_values: ev,
                true_subject: ts.clone(),
                false_subject: fs.clone(),
                locations: locs,
            });
        }
    }

    let status = if counterexamples.is_empty() {
        FiberCheckStatus::Established { checked_subjects }
    } else {
        FiberCheckStatus::Refuted { counterexamples }
    };

    Ok(FiberCheckOutcome {
        snapshot_id: snap_id,
        target_qname: inv.qname.clone(),
        observers: observers.to_vec(),
        status,
    })
}

fn resolve_expose_decl<'a>(ir: &'a UnifiedIr, target: &str) -> EvalResult<&'a IrExpose> {
    if let Some(e) = ir.visibility_cover.exposes.get(target) {
        return Ok(e);
    }
    let matches: Vec<&IrExpose> = ir
        .visibility_cover
        .exposes
        .values()
        .filter(|e| e.name == target)
        .collect();
    match matches.len() {
        1 => Ok(matches[0]),
        0 => Err(EvalError::usage(format!("unknown expose `{target}`"))),
        _ => Err(EvalError::usage(format!("ambiguous expose `{target}`"))),
    }
}

fn eval_expose_for_subject(
    ir: &UnifiedIr,
    snap_id: &str,
    subj_id: &str,
    ex: &IrExpose,
    trace: &mut EvalTrace,
    control: Option<&Control>,
) -> EvalResult<Option<Vec<IrValue>>> {
    let snap = &ir.object_model.snapshots[snap_id];
    let Some((pname, _)) = ex.params.first() else {
        return Ok(Some(Vec::new()));
    };
    let ctx = EvalCtx {
        ir,
        snapshot_id: snap_id,
        overlay: None,
        post_overlay: None,
        module_name: &ex.module,
        using_schemas: &snap.using_schemas,
        control,
    };
    let mut env = BTreeMap::new();
    env.insert(
        pname.clone(),
        EvalVal::Known(IrValue::SubjectRef {
            snapshot: snap_id.to_owned(),
            subject: subj_id.to_owned(),
        }),
    );
    let mut vals = Vec::new();
    for cl in &ex.raw_ast.clauses {
        if let ExposeClause::Reads { exprs, .. } = cl {
            for e in exprs {
                let v = eval_expr(&ctx, e, &env, trace, 0)?;
                let Some(iv) = v.into_ir_value() else {
                    return Ok(None);
                };
                vals.push(iv);
            }
        }
    }
    Ok(Some(vals))
}

/// 補助: `FieldState` と観測値比較ユーティリティの再公開。
pub fn describe_slot_value(fs: &FieldState) -> String {
    match fs {
        FieldState::Known { value, .. } => format_ir_value(value),
        FieldState::Missing { .. } => "missing".to_owned(),
    }
}

pub fn check_pair_distinct(a: &[IrValue], b: &[IrValue]) -> bool {
    a.len() != b.len() || a.iter().zip(b.iter()).any(|(x, y)| !values_equal(x, y))
}
