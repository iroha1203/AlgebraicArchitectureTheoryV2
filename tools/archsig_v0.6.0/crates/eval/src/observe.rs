//! 未観測スロットの必要観測計画（`needed` / `observe`）。

use crate::error::EvalResult;
use crate::value_ops::SlotKey;
use crate::verify_eval::{resolve_invariant, resolve_target_snapshot};
use archsig_common::control::Control;
use archsig_ir::{
    IrChangeClause, IrExposeClause, IrRat, SourceLocation, TypedExpr, TypedExprKind, UnifiedIr,
    provenance_to_location, visit_typed_expr,
};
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

/// Law の `observe_cost`（既定 1）を参照し、不足スロットの費用順観測計画を算出する。
pub fn plan_needed_observations(
    ir: &UnifiedIr,
    snapshot_opt: Option<&str>,
    missing_slots: &BTreeSet<SlotKey>,
    targets: &[String],
    _control: Option<&Control>,
) -> EvalResult<NeededObsOutcome> {
    let snap_id = resolve_target_snapshot(ir, snapshot_opt)?;
    let _snap = &ir.object_model.snapshots[&snap_id];

    let mut target_fields: BTreeSet<(String, String)> = BTreeSet::new();
    for t in targets {
        let inv = resolve_invariant(ir, t)?;
        target_fields.extend(inv.support_fields.iter().cloned());
    }

    let costs = collect_field_observe_costs(ir);
    let mut suggestions = Vec::new();
    for key in missing_slots {
        let Some(subj) = ir
            .object_model
            .snapshots
            .get(&key.snapshot)
            .and_then(|sn| sn.subjects.get(&key.subject))
        else {
            continue;
        };
        if !target_fields.is_empty()
            && !target_fields.contains(&(subj.type_qname.clone(), key.field.clone()))
        {
            continue;
        }
        let cost = costs
            .lookup(&subj.type_qname, &key.field)
            .cloned()
            .unwrap_or_else(|| IrRat::from_int(1.into()));
        let locs = provenance_to_location(&subj.provenance)
            .into_iter()
            .collect();
        suggestions.push(ObservationSuggestion {
            snapshot: key.snapshot.clone(),
            subject: key.subject.clone(),
            field: key.display_field(),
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

    let key_for_suggestion = |sug: &ObservationSuggestion| -> SlotKey {
        missing_slots
            .iter()
            .find(|k| {
                k.snapshot == sug.snapshot
                    && k.subject == sug.subject
                    && k.display_field() == sug.field
            })
            .cloned()
            .unwrap_or_else(|| SlotKey::from_display_field(&sug.snapshot, &sug.subject, &sug.field))
    };
    let minimal_for_feasibility: Vec<SlotKey> =
        suggestions.iter().take(1).map(key_for_suggestion).collect();
    let minimal_for_assignment: Vec<SlotKey> =
        suggestions.iter().map(key_for_suggestion).collect();

    Ok(NeededObsOutcome {
        snapshot_id: snap_id,
        missing_slots: suggestions,
        minimal_for_feasibility,
        minimal_for_assignment,
    })
}

/// フィールドごとの `observe_cost` 辞書。
#[derive(Clone, Debug, Default)]
pub struct FieldObserveCosts {
    pub by_type_field: BTreeMap<(String, String), IrRat>,
}

impl FieldObserveCosts {
    pub fn lookup(&self, type_qname: &str, field: &str) -> Option<&IrRat> {
        if type_qname.is_empty() {
            return None;
        }
        if let Some(c) = self
            .by_type_field
            .get(&(type_qname.to_owned(), field.to_owned()))
        {
            return Some(c);
        }
        let short = type_qname.rsplit('.').next().unwrap_or(type_qname);
        self.by_type_field
            .get(&(short.to_owned(), field.to_owned()))
    }
}

fn record_expr_cost(expr: &TypedExpr, cost: &IrRat, out: &mut FieldObserveCosts) {
    visit_typed_expr(expr, &mut |node| {
        if let TypedExprKind::FieldAccess {
            owner_type_qname,
            field,
            ..
        } = &node.kind
        {
            out.by_type_field
                .entry((owner_type_qname.clone(), field.clone()))
                .or_insert_with(|| cost.clone());
        }
    });
}

/// `view` / `expose` / `change` に宣言された `observe_cost` を統合収集する。
pub fn collect_field_observe_costs(ir: &UnifiedIr) -> FieldObserveCosts {
    let mut out = FieldObserveCosts::default();

    for v in ir.visibility_cover.views.values() {
        if let Some(cost) = &v.observe_cost {
            for (ent, fld) in &v.support_fields {
                out.by_type_field
                    .entry((ent.clone(), fld.clone()))
                    .or_insert_with(|| cost.clone());
            }
        }
    }
    for ex in ir.visibility_cover.exposes.values() {
        for cl in &ex.clauses {
            match cl {
                IrExposeClause::ObserveCost { expr, cost } => {
                    record_expr_cost(expr, cost, &mut out);
                }
                IrExposeClause::OptionalReads {
                    expr,
                    cost: Some(c),
                } => {
                    record_expr_cost(expr, c, &mut out);
                }
                _ => {}
            }
        }
    }
    for ch in ir.change_model.changes.values() {
        for cl in &ch.clauses {
            if let IrChangeClause::ObserveCost { expr, cost } = cl {
                record_expr_cost(expr, cost, &mut out);
            }
        }
    }
    out
}
