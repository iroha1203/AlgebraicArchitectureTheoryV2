//! 双方向精密 `DependencyGraph` と Čech 被覆（`VisibilityCover.cech_cover`）の構築（`computations.md §1, §2.6`）。

use crate::model::{
    CandidateFamily, CechCover, CechSimplex, ChangeModel, ConstraintSystem, CorrespondenceModel,
    DependencyGraph, FieldState, IrDeclKind, IrNode, ObjectModel, OperationSystem, VisibilityCover,
};
use crate::provenance::ProvenanceRef;
use std::collections::{BTreeMap, BTreeSet};

fn anchor_span_key(prov: &ProvenanceRef) -> Option<(String, String)> {
    let path = prov.anchor_path.as_ref()?;
    let label = if let Some(lbl) = &prov.range_label {
        lbl.clone()
    } else {
        match (prov.line_start, prov.line_end) {
            (Some(s), Some(e)) => format!("{s}-{e}"),
            (Some(s), None) => format!("{s}-{s}"),
            (None, _) => "file".to_owned(),
        }
    };
    Some((path.clone(), format!("{path}:{label}")))
}

fn add_provenance_anchor_edges(graph: &mut DependencyGraph, prov: &ProvenanceRef, target: IrNode) {
    if let Some((path, span_key)) = anchor_span_key(prov) {
        graph.add_edge(IrNode::Anchor(path), IrNode::Anchor(span_key.clone()));
        graph.add_edge(IrNode::Anchor(span_key), target);
    }
}

pub struct DepGraphInputs<'a> {
    pub object_model: &'a ObjectModel,
    pub operation_system: &'a OperationSystem,
    pub visibility_cover: &'a VisibilityCover,
    pub constraint_system: &'a ConstraintSystem,
    pub change_model: &'a ChangeModel,
    pub correspondence_model: &'a CorrespondenceModel,
    pub candidate_family: &'a CandidateFamily,
    pub decl_kind_lookup: &'a BTreeMap<String, IrDeclKind>,
}

/// 8 コンポーネント間の双方向精密依存グラフを構築する（無関係宣言の巻き込みゼロ）。
pub fn build_dependency_graph(inp: &DepGraphInputs<'_>) -> DependencyGraph {
    let mut graph = DependencyGraph::default();

    // 1. Anchor <-> Slot <-> TypeField（確定事実・精密由来のみ）
    for (snap_id, snap) in &inp.object_model.snapshots {
        for (subj_id, subj) in &snap.subjects {
            for (fname, fstate) in &subj.fields {
                let slot_node = IrNode::Slot {
                    snapshot: snap_id.clone(),
                    subject: subj_id.clone(),
                    field: fname.clone(),
                };
                match fstate {
                    FieldState::Known { provenance, .. } => {
                        add_provenance_anchor_edges(&mut graph, provenance, slot_node.clone());
                    }
                    FieldState::Missing { .. } => {
                        add_provenance_anchor_edges(
                            &mut graph,
                            &subj.provenance,
                            slot_node.clone(),
                        );
                    }
                }
                graph.add_edge(
                    slot_node,
                    IrNode::TypeField {
                        type_qname: subj.type_qname.clone(),
                        field: fname.clone(),
                    },
                );
            }
        }
    }

    // 2. Anchor -> Slot（候補の由来アンカー）
    for (snap_id, cands) in &inp.candidate_family.candidates_by_snapshot {
        for cand in cands {
            add_provenance_anchor_edges(
                &mut graph,
                &cand.provenance,
                IrNode::Slot {
                    snapshot: snap_id.clone(),
                    subject: cand.subject.clone(),
                    field: cand.field.clone(),
                },
            );
        }
    }

    // 3. View: TypeField -> View
    for (vq, view) in &inp.visibility_cover.views {
        let view_node = IrNode::LawDecl {
            kind: IrDeclKind::View,
            qname: vq.clone(),
        };
        for tf in &view.support_fields {
            graph.add_edge(
                IrNode::TypeField {
                    type_qname: tf.0.clone(),
                    field: tf.1.clone(),
                },
                view_node.clone(),
            );
        }
    }

    // 4. Expose: TypeField -> Expose
    for (eq, ex) in &inp.visibility_cover.exposes {
        let ex_node = IrNode::LawDecl {
            kind: IrDeclKind::Expose,
            qname: eq.clone(),
        };
        for tf in ex
            .reads_fields
            .iter()
            .chain(ex.when_fields.iter())
            .chain(ex.cost_fields.iter())
        {
            graph.add_edge(
                IrNode::TypeField {
                    type_qname: tf.0.clone(),
                    field: tf.1.clone(),
                },
                ex_node.clone(),
            );
        }
        for opt in &ex.optional_reads {
            for tf in &opt.fields {
                graph.add_edge(
                    IrNode::TypeField {
                        type_qname: tf.0.clone(),
                        field: tf.1.clone(),
                    },
                    ex_node.clone(),
                );
            }
        }
    }

    // 5. Invariant: TypeField -> Invariant
    for (iq, inv) in &inp.constraint_system.invariants {
        let inv_node = IrNode::LawDecl {
            kind: IrDeclKind::Invariant,
            qname: iq.clone(),
        };
        for tf in &inv.support_fields {
            graph.add_edge(
                IrNode::TypeField {
                    type_qname: tf.0.clone(),
                    field: tf.1.clone(),
                },
                inv_node.clone(),
            );
        }
    }

    // 6. Operation: TypeField -> Operation
    for (oq, op) in &inp.operation_system.operations {
        let op_node = IrNode::LawDecl {
            kind: IrDeclKind::Operation,
            qname: oq.clone(),
        };
        for tf in op.read_fields.iter().chain(op.mutated_fields.iter()) {
            graph.add_edge(
                IrNode::TypeField {
                    type_qname: tf.0.clone(),
                    field: tf.1.clone(),
                },
                op_node.clone(),
            );
        }
    }

    // 7. Change: TypeField -> Change, fixed_decls -> Change
    for (cq, ch) in &inp.change_model.changes {
        let ch_node = IrNode::LawDecl {
            kind: IrDeclKind::Change,
            qname: cq.clone(),
        };
        for tf in &ch.target_fields {
            graph.add_edge(
                IrNode::TypeField {
                    type_qname: tf.0.clone(),
                    field: tf.1.clone(),
                },
                ch_node.clone(),
            );
        }
        for dq in ch.fixed_decls.iter().chain(ch.referenced_views.iter()) {
            if let Some(&dk) = inp.decl_kind_lookup.get(dq) {
                graph.add_edge(
                    IrNode::LawDecl {
                        kind: dk,
                        qname: dq.clone(),
                    },
                    ch_node.clone(),
                );
            }
        }
    }

    // 8. Correspondence & Migration
    for (cq, corr) in &inp.correspondence_model.correspondences {
        let node = IrNode::LawDecl {
            kind: IrDeclKind::Correspondence,
            qname: cq.clone(),
        };
        for tf in &corr.support_fields {
            graph.add_edge(
                IrNode::TypeField {
                    type_qname: tf.0.clone(),
                    field: tf.1.clone(),
                },
                node.clone(),
            );
        }
        for dq in corr
            .preserved_decls
            .iter()
            .chain(corr.referenced_ops.iter())
            .chain(corr.referenced_views.iter())
        {
            if let Some(&dk) = inp.decl_kind_lookup.get(dq) {
                graph.add_edge(
                    IrNode::LawDecl {
                        kind: dk,
                        qname: dq.clone(),
                    },
                    node.clone(),
                );
            }
        }
    }
    for (mq, mig) in &inp.correspondence_model.migrations {
        let node = IrNode::LawDecl {
            kind: IrDeclKind::Migration,
            qname: mq.clone(),
        };
        for tf in &mig.target_fields {
            graph.add_edge(
                IrNode::TypeField {
                    type_qname: tf.0.clone(),
                    field: tf.1.clone(),
                },
                node.clone(),
            );
        }
        for dq in &mig.via_decls {
            if let Some(&dk) = inp.decl_kind_lookup.get(dq) {
                graph.add_edge(
                    IrNode::LawDecl {
                        kind: dk,
                        qname: dq.clone(),
                    },
                    node.clone(),
                );
            }
        }
    }

    // 9. Derived nodes (Čech cover & traces)
    for patch in inp.visibility_cover.cech_cover.patches.keys() {
        let derived = IrNode::Derived(format!("cech:{patch}"));
        if inp.visibility_cover.exposes.contains_key(patch) {
            graph.add_edge(
                IrNode::LawDecl {
                    kind: IrDeclKind::Expose,
                    qname: patch.clone(),
                },
                derived,
            );
        } else if let Some(inv_name) = patch.strip_prefix("auto:")
            && inp.constraint_system.invariants.contains_key(inv_name)
        {
            graph.add_edge(
                IrNode::LawDecl {
                    kind: IrDeclKind::Invariant,
                    qname: inv_name.to_owned(),
                },
                derived,
            );
        }
    }
    for (tid, tr) in &inp.operation_system.traces {
        let derived = IrNode::Derived(format!("trace:{tid}"));
        add_provenance_anchor_edges(&mut graph, &tr.provenance, derived);
    }

    graph
}

/// `expose` パッチ群（未宣言時は `invariant` 支持集合）から Čech 被覆を構築する（`computations.md §1`）。
pub fn build_cech_cover(
    exposes: &BTreeMap<String, crate::model::IrExpose>,
    invariants: &BTreeMap<String, crate::model::IrInvariant>,
) -> CechCover {
    let mut patches: BTreeMap<String, BTreeSet<(String, String)>> = BTreeMap::new();
    let auto_generated = exposes.is_empty();
    if auto_generated {
        for (iq, inv) in invariants {
            patches.insert(format!("auto:{iq}"), inv.support_fields.clone());
        }
    } else {
        for (eq, ex) in exposes {
            patches.insert(eq.clone(), ex.reads_fields.clone());
        }
    }

    let names: Vec<String> = patches.keys().cloned().collect();
    let mut edges = Vec::new();
    let mut faces = Vec::new();

    for i in 0..names.len() {
        for j in (i + 1)..names.len() {
            let shared_ij: BTreeSet<(String, String)> = patches[&names[i]]
                .intersection(&patches[&names[j]])
                .cloned()
                .collect();
            if !shared_ij.is_empty() {
                edges.push(CechSimplex {
                    patches: vec![names[i].clone(), names[j].clone()],
                    shared_fields: shared_ij.clone(),
                });
                for k in (j + 1)..names.len() {
                    let shared_ijk: BTreeSet<(String, String)> = shared_ij
                        .intersection(&patches[&names[k]])
                        .cloned()
                        .collect();
                    if !shared_ijk.is_empty() {
                        faces.push(CechSimplex {
                            patches: vec![names[i].clone(), names[j].clone(), names[k].clone()],
                            shared_fields: shared_ijk,
                        });
                    }
                }
            }
        }
    }

    CechCover {
        patches,
        edges,
        faces,
        auto_generated,
    }
}
