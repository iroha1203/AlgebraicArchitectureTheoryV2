//! Group E (E1 — 定理 23.1, E2 — 定理 22.2 / 22.5・定理 23.2):
//! `compose --assemble` 向けの操作グラフ有限決定診断と、局所観測表からの大域モデル・全射・双方向比較同型復元。

use crate::compose::assemble_eval::AssembledSubject;
use crate::plan_obs::op_graph::induce_op_graph_from_ir;
use crate::shigure_bridge::{CompileCtx, run_shigure_guarded};
use archsig_ir::{FieldState, UnifiedIr, WireJson};
use archsig_lang::check::schema::ResolvedType;
use archsig_shigure::solver::op_graph_det::analyze_op_graph_determination;
use archsig_shigure::solver::part7_recon::{
    LocalTableFragment, enumerate_finite_morphisms_and_isos, reconstruct_model_from_local_tables,
};
use std::collections::{BTreeMap, BTreeSet};

/// `compose --assemble` の証跡へ以下を付与する:
/// 1. `certificates["op_graph_determination"]`（定理 23.1: 操作グラフ $G$ と観測集合 $F$ の分離・延長診断）
/// 2. `certificates["local_table_reconstruction"]`（定理 22.2 / 22.5・23.2: 局所表断片からの大域モデル・全射・双方向比較同型）
pub(crate) fn attach_assemble_part7_certs(
    ctx: &CompileCtx<'_>,
    snapshots: &[String],
    assembled_subjects: &BTreeMap<String, AssembledSubject>,
    synth_ir: &UnifiedIr,
    synth_snap: &str,
    certs: &mut BTreeMap<String, WireJson>,
) -> Result<(), archsig_eval::EvalError> {
    // 1. 操作グラフ有限決定（定理 23.1）
    match induce_op_graph_from_ir(synth_ir, Some(synth_snap), None, &[]) {
        Ok(induced) => {
            if let Ok(det) = run_shigure_guarded(ctx.ir, ctx.control, || {
                analyze_op_graph_determination(&induced.input)
            })? {
                certs.insert("op_graph_determination".to_owned(), det.to_json());
            }
        }
        Err((code, detail)) => {
            certs.insert(
                "op_graph_determination".to_owned(),
                WireJson::obj([
                    ("theorem", WireJson::Str("SHIGURE_Thm_23.1".to_owned())),
                    ("applicable", WireJson::Bool(false)),
                    ("reason_code", WireJson::Str(code.as_str().to_owned())),
                    ("detail", WireJson::Str(detail)),
                ]),
            );
        }
    }

    // 2. 局所観測表からの大域モデル・全射・双方向比較同型復元（定理 22.2 / 22.5・23.2）
    let local_recon = build_local_table_reconstruction_cert(ctx, snapshots, assembled_subjects)?;
    certs.insert("local_table_reconstruction".to_owned(), local_recon);
    Ok(())
}

fn entity_carrier_is_finite(ir: &UnifiedIr, type_qname: &str) -> bool {
    let Some(ent) = ir.object_model.entities.get(type_qname) else {
        return false;
    };
    ent.fields.iter().all(|f| match &f.ty {
        ResolvedType::Bool | ResolvedType::Fp(_) | ResolvedType::Data(_) => true,
        ResolvedType::Option(inner) => {
            matches!(
                inner.as_ref(),
                ResolvedType::Bool | ResolvedType::Fp(_) | ResolvedType::Data(_)
            )
        }
        ResolvedType::Z | ResolvedType::Q | ResolvedType::Text => false,
        ResolvedType::Entity(_) | ResolvedType::Ref(_) | ResolvedType::Owned { .. } => true,
        _ => false,
    })
}

fn build_local_table_reconstruction_cert(
    ctx: &CompileCtx<'_>,
    snapshots: &[String],
    assembled_subjects: &BTreeMap<String, AssembledSubject>,
) -> Result<WireJson, archsig_eval::EvalError> {
    let mut infinite_entities = BTreeSet::new();
    for asub in assembled_subjects.values() {
        let type_qname = asub.members.iter().find_map(|(sid, oid)| {
            ctx.ir
                .object_model
                .snapshots
                .get(sid)
                .and_then(|s| s.subjects.get(oid))
                .map(|su| su.type_qname.as_str())
        });
        if let Some(tq) = type_qname
            && !entity_carrier_is_finite(ctx.ir, tq)
        {
            infinite_entities.insert(tq.to_owned());
        }
    }
    if !infinite_entities.is_empty() {
        return Ok(WireJson::obj([
            ("theorem", WireJson::Str("SHIGURE_Thm_22.2_23.2".to_owned())),
            ("applicable", WireJson::Bool(false)),
            (
                "reason_code",
                WireJson::Str("infinite_carrier_out_of_scope".to_owned()),
            ),
            (
                "infinite_entities",
                WireJson::Arr(infinite_entities.into_iter().map(WireJson::Str).collect()),
            ),
            (
                "detail",
                WireJson::Str(
                    "finite-carrier local-table morphism enumeration is skipped fail-closed because assembled entities include infinite scalar carrier types (Z/Q/Text)"
                        .to_owned(),
                ),
            ),
        ]));
    }

    // 同値類代表マップ: (snap_id, orig_subj_id) -> assembled_rep_id
    let mut member_to_rep: BTreeMap<(&str, &str), &str> = BTreeMap::new();
    for (rep, asub) in assembled_subjects {
        for (sid, oid) in &asub.members {
            member_to_rep.insert((sid.as_str(), oid.as_str()), rep.as_str());
        }
    }

    // 各入力スナップショットを局所観測表断片（LocalTableFragment）として構成する
    let mut fragments: Vec<LocalTableFragment> = Vec::with_capacity(snapshots.len());
    let mut required_rels: BTreeSet<String> = BTreeSet::new();
    let mut required_ops: BTreeSet<String> = BTreeSet::new();

    for sid in snapshots {
        let Some(snap) = ctx.ir.object_model.snapshots.get(sid) else {
            continue;
        };
        let mut observed_elems = BTreeSet::new();
        let mut op_entries = BTreeMap::new();
        let mut rel_entries = BTreeMap::new();
        for (oid, subj) in &snap.subjects {
            let Some(&rep) = member_to_rep.get(&(sid.as_str(), oid.as_str())) else {
                continue;
            };
            observed_elems.insert(rep.to_owned());
            for (fname, fstate) in &subj.fields {
                if let FieldState::Known { value, .. } = fstate {
                    match value {
                        archsig_ir::IrValue::Bool(b) => {
                            let rname = format!("field:{fname}");
                            required_rels.insert(rname.clone());
                            rel_entries.insert((rname, rep.to_owned()), *b);
                        }
                        archsig_ir::IrValue::Ctor { path, args } if args.is_empty() => {
                            let rname = format!("field:{fname}=={path}");
                            required_rels.insert(rname.clone());
                            rel_entries.insert((rname, rep.to_owned()), true);
                        }
                        archsig_ir::IrValue::SelfSubjectRef(target) => {
                            if let Some(&t_rep) =
                                member_to_rep.get(&(sid.as_str(), target.as_str()))
                            {
                                let oname = format!("ref:{fname}");
                                required_ops.insert(oname.clone());
                                op_entries.insert((oname, rep.to_owned()), t_rep.to_owned());
                            }
                        }
                        archsig_ir::IrValue::SubjectRef {
                            snapshot: tsnap,
                            subject: target,
                        } => {
                            if let Some(&t_rep) =
                                member_to_rep.get(&(tsnap.as_str(), target.as_str()))
                            {
                                let oname = format!("ref:{fname}");
                                required_ops.insert(oname.clone());
                                op_entries.insert((oname, rep.to_owned()), t_rep.to_owned());
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        fragments.push(LocalTableFragment {
            fragment_id: sid.clone(),
            observed_elems: observed_elems.into_iter().collect(),
            op_entries,
            rel_entries,
        });
    }

    let req_ops_vec: Vec<String> = required_ops.into_iter().collect();
    let req_rels_vec: Vec<String> = required_rels.into_iter().collect();
    let recon = run_shigure_guarded(ctx.ir, ctx.control, || {
        reconstruct_model_from_local_tables(
            "assembled_global",
            &req_ops_vec,
            &req_rels_vec,
            &fragments,
        )
    })?;

    let max_enum = ctx.ir.limits.max_enum_points.min(4096);
    let morph_json = if let Some(model) = &recon.model {
        match run_shigure_guarded(ctx.ir, ctx.control, || {
            enumerate_finite_morphisms_and_isos(model, model, max_enum)
        })? {
            Ok(m) => m.to_json(&model.carrier, &model.carrier),
            Err(msg) => WireJson::obj([
                ("applicable", WireJson::Bool(false)),
                ("detail", WireJson::Str(msg)),
            ]),
        }
    } else {
        WireJson::Null
    };

    Ok(WireJson::obj([
        ("theorem", WireJson::Str("SHIGURE_Thm_22.2_23.2".to_owned())),
        ("applicable", WireJson::Bool(true)),
        ("fragment_count", WireJson::Nat(fragments.len() as u64)),
        ("consistent", WireJson::Bool(recon.consistent)),
        ("total_defined", WireJson::Bool(recon.total_defined)),
        (
            "conflicts",
            WireJson::Arr(recon.conflicts.into_iter().map(WireJson::Str).collect()),
        ),
        (
            "missing_entries",
            WireJson::Arr(
                recon
                    .missing_entries
                    .into_iter()
                    .map(WireJson::Str)
                    .collect(),
            ),
        ),
        (
            "carrier",
            recon.model.as_ref().map_or(WireJson::Arr(Vec::new()), |m| {
                WireJson::Arr(m.carrier.iter().cloned().map(WireJson::Str).collect())
            }),
        ),
        ("endomorphisms_and_automorphisms", morph_json),
    ]))
}
