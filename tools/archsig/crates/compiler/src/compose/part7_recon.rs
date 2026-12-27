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

fn resolved_type_is_pure_finite_scalar(ir: &UnifiedIr, ty: &ResolvedType) -> bool {
    match ty {
        ResolvedType::Bool => true,
        ResolvedType::Fp(p) => *p <= num_bigint::BigUint::from(256u32),
        ResolvedType::Data(dq) => ir
            .object_model
            .data_types
            .get(dq)
            .is_some_and(|d| d.ctors.iter().all(|c| c.args.is_empty())),
        ResolvedType::Option(inner) => resolved_type_is_pure_finite_scalar(ir, inner),
        _ => false,
    }
}

fn resolved_type_is_finite_carrier_field(ir: &UnifiedIr, ty: &ResolvedType) -> bool {
    match ty {
        ResolvedType::Entity(_) | ResolvedType::Ref(_) | ResolvedType::Owned { .. } => true,
        _ => resolved_type_is_pure_finite_scalar(ir, ty),
    }
}

fn entity_carrier_is_finite(ir: &UnifiedIr, type_qname: &str) -> bool {
    let Some(ent) = ir.object_model.entities.get(type_qname) else {
        return false;
    };
    ent.fields
        .iter()
        .all(|f| resolved_type_is_finite_carrier_field(ir, &f.ty))
}

fn build_local_table_reconstruction_cert(
    ctx: &CompileCtx<'_>,
    snapshots: &[String],
    assembled_subjects: &BTreeMap<String, AssembledSubject>,
) -> Result<WireJson, archsig_eval::EvalError> {
    let mut infinite_entities = BTreeSet::new();
    let mut rep_type_qname: BTreeMap<&str, &str> = BTreeMap::new();
    for (rep, asub) in assembled_subjects {
        let type_qname = asub.members.iter().find_map(|(sid, oid)| {
            ctx.ir
                .object_model
                .snapshots
                .get(sid)
                .and_then(|s| s.subjects.get(oid))
                .map(|su| su.type_qname.as_str())
        });
        if let Some(tq) = type_qname {
            rep_type_qname.insert(rep.as_str(), tq);
            if !entity_carrier_is_finite(ctx.ir, tq) {
                infinite_entities.insert(tq.to_owned());
            }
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
                    "finite-carrier local-table morphism enumeration is skipped fail-closed because assembled entities include infinite, non-nullary, or optional-ref carrier types"
                        .to_owned(),
                ),
            ),
        ]));
    }

    // スキーマ宣言フィールド基準で、全メンバーにわたって未観測（Missing/未記録）のフィールドを検出する
    let mut schema_missing_entries: BTreeSet<String> = BTreeSet::new();
    for (rep, asub) in assembled_subjects {
        let Some(&tq) = rep_type_qname.get(rep.as_str()) else {
            continue;
        };
        let Some(ent) = ctx.ir.object_model.entities.get(tq) else {
            continue;
        };
        for f in &ent.fields {
            let has_known = asub.members.iter().any(|(sid, oid)| {
                ctx.ir
                    .object_model
                    .snapshots
                    .get(sid)
                    .and_then(|s| s.subjects.get(oid))
                    .and_then(|su| su.fields.get(&f.name))
                    .is_some_and(|fs| matches!(fs, FieldState::Known { .. }))
            });
            if !has_known {
                schema_missing_entries.insert(format!("field:{}.{}({rep})", tq, f.name));
            }
        }
    }

    // 同値類代表マップ: (snap_id, orig_subj_id) -> assembled_rep_id
    let mut member_to_rep: BTreeMap<(&str, &str), &str> = BTreeMap::new();
    for (rep, asub) in assembled_subjects {
        for (sid, oid) in &asub.members {
            member_to_rep.insert((sid.as_str(), oid.as_str()), rep.as_str());
        }
    }

    // Pass 1: 全スナップショットから各フィールドに出現する既知有限値ドメイン（enum / Fp / Option）を収集
    let mut field_known_value_tags: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut bool_fields: BTreeSet<String> = BTreeSet::new();
    let mut required_ops: BTreeSet<String> = BTreeSet::new();

    for sid in snapshots {
        let Some(snap) = ctx.ir.object_model.snapshots.get(sid) else {
            continue;
        };
        for (oid, subj) in &snap.subjects {
            if !member_to_rep.contains_key(&(sid.as_str(), oid.as_str())) {
                continue;
            }
            for (fname, fstate) in &subj.fields {
                if let FieldState::Known { value, .. } = fstate {
                    match value {
                        archsig_ir::IrValue::Bool(_) => {
                            bool_fields.insert(fname.clone());
                        }
                        archsig_ir::IrValue::SelfSubjectRef(target) => {
                            if member_to_rep.contains_key(&(sid.as_str(), target.as_str())) {
                                required_ops.insert(format!("ref:{fname}"));
                            }
                        }
                        archsig_ir::IrValue::SubjectRef {
                            snapshot: tsnap,
                            subject: target,
                        } => {
                            if member_to_rep.contains_key(&(tsnap.as_str(), target.as_str())) {
                                required_ops.insert(format!("ref:{fname}"));
                            }
                        }
                        other => {
                            let tag = finite_value_tag(other);
                            field_known_value_tags
                                .entry(fname.clone())
                                .or_default()
                                .insert(tag);
                        }
                    }
                }
            }
        }
    }

    // Pass 2: 各入力スナップショットを局所観測表断片（LocalTableFragment）として構成する
    // 既知値を持つ主体には、そのフィールドの全出現値タグに対し一致を true・不一致を false として明示記録する
    let mut fragments: Vec<LocalTableFragment> = Vec::with_capacity(snapshots.len());
    let mut required_rels: BTreeSet<String> = BTreeSet::new();
    for bf in &bool_fields {
        required_rels.insert(format!("field:{bf}"));
    }
    for (fname, tags) in &field_known_value_tags {
        for tag in tags {
            required_rels.insert(format!("field:{fname}=={tag}"));
        }
    }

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
                            rel_entries.insert((format!("field:{fname}"), rep.to_owned()), *b);
                        }
                        archsig_ir::IrValue::SelfSubjectRef(target) => {
                            if let Some(&t_rep) =
                                member_to_rep.get(&(sid.as_str(), target.as_str()))
                            {
                                op_entries.insert(
                                    (format!("ref:{fname}"), rep.to_owned()),
                                    t_rep.to_owned(),
                                );
                            }
                        }
                        archsig_ir::IrValue::SubjectRef {
                            snapshot: tsnap,
                            subject: target,
                        } => {
                            if let Some(&t_rep) =
                                member_to_rep.get(&(tsnap.as_str(), target.as_str()))
                            {
                                op_entries.insert(
                                    (format!("ref:{fname}"), rep.to_owned()),
                                    t_rep.to_owned(),
                                );
                            }
                        }
                        other => {
                            let my_tag = finite_value_tag(other);
                            if let Some(all_tags) = field_known_value_tags.get(fname) {
                                for tag in all_tags {
                                    rel_entries.insert(
                                        (format!("field:{fname}=={tag}"), rep.to_owned()),
                                        tag == &my_tag,
                                    );
                                }
                            }
                        }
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

    let mut all_missing: Vec<String> = recon.missing_entries;
    all_missing.extend(schema_missing_entries);
    all_missing.sort();
    all_missing.dedup();
    let total_defined = recon.total_defined && all_missing.is_empty();

    let max_enum = ctx.ir.limits.max_enum_points.min(4096);
    let morph_json = if recon.consistent
        && total_defined
        && let Some(model) = &recon.model
    {
        match run_shigure_guarded(ctx.ir, ctx.control, || {
            enumerate_finite_morphisms_and_isos(model, model, max_enum)
        })? {
            Ok(m) => m.to_json(&model.carrier, &model.carrier),
            Err(msg) => WireJson::obj([
                ("applicable", WireJson::Bool(false)),
                ("verified", WireJson::Bool(false)),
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
        ("total_defined", WireJson::Bool(total_defined)),
        (
            "conflicts",
            WireJson::Arr(recon.conflicts.into_iter().map(WireJson::Str).collect()),
        ),
        (
            "missing_entries",
            WireJson::Arr(all_missing.into_iter().map(WireJson::Str).collect()),
        ),
        (
            "carrier",
            if total_defined {
                recon.model.as_ref().map_or(WireJson::Arr(Vec::new()), |m| {
                    WireJson::Arr(m.carrier.iter().cloned().map(WireJson::Str).collect())
                })
            } else {
                WireJson::Arr(Vec::new())
            },
        ),
        ("endomorphisms_and_automorphisms", morph_json),
    ]))
}

fn finite_value_tag(val: &archsig_ir::IrValue) -> String {
    match val {
        archsig_ir::IrValue::Bool(b) => b.to_string(),
        archsig_ir::IrValue::Fp { value, modulus } => format!("{value}mod{modulus}"),
        archsig_ir::IrValue::Ctor { path, args } if args.is_empty() => path.clone(),
        archsig_ir::IrValue::None => "None".to_owned(),
        archsig_ir::IrValue::Some(inner) => format!("Some({})", finite_value_tag(inner)),
        other => archsig_ir::encode_ir_value(other).canonical(),
    }
}
