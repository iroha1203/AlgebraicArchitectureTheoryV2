//! 担当別スナップショット統合（`assemble` / `assemble_map`、3 担当以上・複数 correspondence・`--join` 対応）。

use crate::error::{EvalError, EvalResult};
use crate::expr::{EvalCtx, eval_expr};
use crate::value_ops::{EvalTrace, EvalVal, format_ir_value, values_equal};
use archsig_common::control::{Checkpoint, Control};
use archsig_ir::{
    FieldState, IrCorrClause, IrCorrespondence, IrValue, ProvenanceRef, SourceLocation,
    UndeterminedCode, UnifiedIr, provenance_to_location,
};
use archsig_lang::check::schema::ResolvedType;
use std::collections::{BTreeMap, BTreeSet};

fn type_qname_matches(actual: &str, pattern: &str) -> bool {
    actual == pattern
        || actual.rsplit('.').next() == Some(pattern)
        || actual.ends_with(&format!(".{pattern}"))
}

fn param_entity_qname(ty: &ResolvedType) -> Option<&str> {
    match ty {
        ResolvedType::Entity(q)
        | ResolvedType::Arrow(q)
        | ResolvedType::Ref(q)
        | ResolvedType::Owned { target: q, .. } => Some(q.as_str()),
        _ => None,
    }
}

/// 統合された全体モデルの等価クラスとフィールド状態。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AssembledSubject {
    pub representative_id: String,
    pub members: Vec<(String, String)>,
    pub fields: BTreeMap<String, IrValue>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AssembleStatus {
    Established {
        equivalence_classes: Vec<Vec<(String, String)>>,
        assembled_subjects: BTreeMap<String, AssembledSubject>,
        cech_overlap_count: usize,
    },
    Refuted {
        conflicts: Vec<String>,
        locations: Vec<SourceLocation>,
    },
    Undetermined {
        code: UndeterminedCode,
        detail: String,
        locations: Vec<SourceLocation>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AssembleOutcome {
    pub snapshots: Vec<String>,
    pub correspondences: Vec<String>,
    pub status: AssembleStatus,
}

/// 対象 `correspondence` を完全修飾または短縮名で解決する。
pub fn resolve_correspondence<'a>(
    ir: &'a UnifiedIr,
    target: &str,
) -> EvalResult<&'a IrCorrespondence> {
    if let Some(c) = ir.correspondence_model.correspondences.get(target) {
        return Ok(c);
    }
    let matches: Vec<&IrCorrespondence> = ir
        .correspondence_model
        .correspondences
        .values()
        .filter(|c| c.name == target)
        .collect();
    match matches.len() {
        1 => Ok(matches[0]),
        0 => Err(EvalError::usage(format!(
            "unknown correspondence `{target}`"
        ))),
        _ => Err(EvalError::usage(format!(
            "ambiguous correspondence `{target}`; use `Module.name`"
        ))),
    }
}

/// 2 つ以上（3 担当以上含む）のスナップショットと複数 `correspondence` から全体モデルを組立てる。
pub fn assemble_snapshots(
    ir: &UnifiedIr,
    snapshot_ids: &[String],
    corr_targets: &[String],
    join_eqs: &[(String, String)],
    control: Option<&Control>,
) -> EvalResult<AssembleOutcome> {
    if snapshot_ids.len() < 2 {
        return Err(EvalError::usage(
            "`compose --assemble` requires at least 2 `--snapshots`",
        ));
    }
    for sid in snapshot_ids {
        if !ir.object_model.snapshots.contains_key(sid) {
            return Err(EvalError::usage(format!("unknown snapshot `{sid}`")));
        }
    }
    let mut corrs = Vec::with_capacity(corr_targets.len());
    for ct in corr_targets {
        corrs.push(resolve_correspondence(ir, ct)?);
    }

    let mut nodes: Vec<(String, String)> = Vec::new();
    for sid in snapshot_ids {
        let snap = &ir.object_model.snapshots[sid];
        for subj_id in snap.subjects.keys() {
            nodes.push((sid.clone(), subj_id.clone()));
        }
    }
    let mut uf = UnionFind::new(nodes.len());
    let index_of: BTreeMap<(String, String), usize> = nodes
        .iter()
        .enumerate()
        .map(|(i, n)| (n.clone(), i))
        .collect();

    for (lhs, rhs) in join_eqs {
        if let Some((ls, lf)) = lhs.split_once('.')
            && let Some((rs, rf)) = rhs.split_once('.')
        {
            unify_by_key_pair(
                ir,
                snapshot_ids,
                &JoinKeyPair { ls, lf, rs, rf },
                &index_of,
                &mut uf,
                control,
            )?;
        }
    }

    for corr in &corrs {
        for (i, s1) in snapshot_ids.iter().enumerate() {
            for s2 in &snapshot_ids[i + 1..] {
                apply_correspondence_maps(ir, corr, s1, s2, &index_of, &mut uf, control)?;
                apply_correspondence_maps(ir, corr, s2, s1, &index_of, &mut uf, control)?;
            }
        }
    }

    let mut groups: BTreeMap<usize, Vec<(String, String)>> = BTreeMap::new();
    for (idx, node) in nodes.iter().enumerate() {
        let root = uf.find(idx);
        groups.entry(root).or_default().push(node.clone());
    }

    let mut conflicts = Vec::new();
    let mut conflict_locs = BTreeSet::new();
    let mut assembled_subjects = BTreeMap::new();
    let mut eq_classes = Vec::new();

    for members in groups.into_values() {
        let rep = members
            .iter()
            .map(|(s, id)| format!("{s}::{id}"))
            .collect::<Vec<_>>()
            .join("+");
        let mut merged_fields: BTreeMap<String, (IrValue, ProvenanceRef)> = BTreeMap::new();
        for (sid, subj_id) in &members {
            let subj = &ir.object_model.snapshots[sid].subjects[subj_id];
            for (fname, fstate) in &subj.fields {
                let FieldState::Known {
                    value, provenance, ..
                } = fstate
                else {
                    continue;
                };
                if let Some((prev_val, prev_prov)) = merged_fields.get(fname) {
                    if !values_equal(prev_val, value) {
                        conflicts.push(format!(
                            "field `{fname}` conflict across merged `{rep}`: {} vs {}",
                            format_ir_value(prev_val),
                            format_ir_value(value)
                        ));
                        conflict_locs.insert(prev_prov.clone());
                        conflict_locs.insert(provenance.clone());
                    }
                } else {
                    merged_fields.insert(fname.clone(), (value.clone(), provenance.clone()));
                }
            }
        }
        eq_classes.push(members.clone());
        assembled_subjects.insert(
            rep.clone(),
            AssembledSubject {
                representative_id: rep,
                members,
                fields: merged_fields
                    .into_iter()
                    .map(|(k, (v, _))| (k, v))
                    .collect(),
            },
        );
    }

    if !conflicts.is_empty() {
        let locs = conflict_locs
            .iter()
            .filter_map(provenance_to_location)
            .collect();
        return Ok(AssembleOutcome {
            snapshots: snapshot_ids.to_vec(),
            correspondences: corrs.iter().map(|c| c.qname.clone()).collect(),
            status: AssembleStatus::Refuted {
                conflicts,
                locations: locs,
            },
        });
    }

    // 2 担当以上で 1 つも同一視が発生せず対応写像が共有されなかった場合は公開不足の可能性を検査する
    let merged_pair_count = eq_classes.iter().filter(|g| g.len() > 1).count();
    if corrs.is_empty() || (join_eqs.is_empty() && merged_pair_count == 0 && !corrs.is_empty()) {
        return Ok(AssembleOutcome {
            snapshots: snapshot_ids.to_vec(),
            correspondences: corrs.iter().map(|c| c.qname.clone()).collect(),
            status: AssembleStatus::Undetermined {
                code: UndeterminedCode::VisibilityInsufficient,
                detail: "no shared subjects matched across snapshots via correspondence/join keys"
                    .to_owned(),
                locations: Vec::new(),
            },
        });
    }

    Ok(AssembleOutcome {
        snapshots: snapshot_ids.to_vec(),
        correspondences: corrs.iter().map(|c| c.qname.clone()).collect(),
        status: AssembleStatus::Established {
            equivalence_classes: eq_classes,
            assembled_subjects,
            cech_overlap_count: ir.visibility_cover.cech_cover.edges.len(),
        },
    })
}

fn apply_correspondence_maps(
    ir: &UnifiedIr,
    corr: &IrCorrespondence,
    s1: &str,
    s2: &str,
    index_of: &BTreeMap<(String, String), usize>,
    uf: &mut UnionFind,
    control: Option<&Control>,
) -> EvalResult<()> {
    let snap1 = &ir.object_model.snapshots[s1];
    let snap2 = &ir.object_model.snapshots[s2];
    let left_param = corr.left_params.first();
    let right_param = corr.right_params.first();
    let (Some((lp, lp_ty)), Some((rp, rp_ty))) = (left_param, right_param) else {
        return Ok(());
    };
    let left_tq = param_entity_qname(lp_ty);
    let right_tq = param_entity_qname(rp_ty);
    let mut left_vals: Vec<(String, Vec<IrValue>)> = Vec::new();
    let mut right_vals: Vec<(String, Vec<IrValue>)> = Vec::new();

    let ctx1 = EvalCtx {
        ir,
        snapshot_id: s1,
        overlay: None,
        post_overlay: None,
        module_name: &corr.module,
        using_schemas: &snap1.using_schemas,
        control,
        excluded_subjects: None,
    };
    let ctx2 = EvalCtx {
        ir,
        snapshot_id: s2,
        overlay: None,
        post_overlay: None,
        module_name: &corr.module,
        using_schemas: &snap2.using_schemas,
        control,
        excluded_subjects: None,
    };

    for (id1, subj1) in &snap1.subjects {
        if left_tq.is_some_and(|tq| subj1.type_qname != tq) {
            continue;
        }
        let mut keys = Vec::new();
        let mut env = BTreeMap::new();
        env.insert(
            lp.clone(),
            EvalVal::Known(IrValue::SubjectRef {
                snapshot: s1.to_owned(),
                subject: id1.clone(),
            }),
        );
        let mut trace = EvalTrace::default();
        let mut ok = true;
        for cl in &corr.clauses {
            if let IrCorrClause::Map { left, .. } = cl {
                match eval_expr(&ctx1, left, &env, &mut trace, 0) {
                    Ok(v) => {
                        if let Some(iv) = v.into_ir_value() {
                            keys.push(iv);
                        } else {
                            ok = false;
                        }
                    }
                    Err(e @ EvalError::Interrupted { .. }) => return Err(e),
                    Err(_) => ok = false,
                }
            }
        }
        if ok && !keys.is_empty() {
            left_vals.push((id1.clone(), keys));
        }
    }

    for (id2, subj2) in &snap2.subjects {
        if right_tq.is_some_and(|tq| subj2.type_qname != tq) {
            continue;
        }
        let mut keys = Vec::new();
        let mut env = BTreeMap::new();
        env.insert(
            rp.clone(),
            EvalVal::Known(IrValue::SubjectRef {
                snapshot: s2.to_owned(),
                subject: id2.clone(),
            }),
        );
        let mut trace = EvalTrace::default();
        let mut ok = true;
        for cl in &corr.clauses {
            if let IrCorrClause::Map { right, .. } = cl {
                match eval_expr(&ctx2, right, &env, &mut trace, 0) {
                    Ok(v) => {
                        if let Some(iv) = v.into_ir_value() {
                            keys.push(iv);
                        } else {
                            ok = false;
                        }
                    }
                    Err(e @ EvalError::Interrupted { .. }) => return Err(e),
                    Err(_) => ok = false,
                }
            }
        }
        if ok && !keys.is_empty() {
            right_vals.push((id2.clone(), keys));
        }
    }

    for (id1, k1) in &left_vals {
        for (id2, k2) in &right_vals {
            if let Some(ctl) = control {
                ctl.checkpoint(Checkpoint::FiniteIteration)
                    .map_err(|s| EvalError::interrupted(s, "assemble cancelled"))?;
            }
            if k1.len() == k2.len() && k1.iter().zip(k2.iter()).all(|(a, b)| values_equal(a, b)) {
                uf.union(
                    index_of[&(s1.to_owned(), id1.clone())],
                    index_of[&(s2.to_owned(), id2.clone())],
                );
            }
        }
    }
    Ok(())
}

struct JoinKeyPair<'a> {
    ls: &'a str,
    lf: &'a str,
    rs: &'a str,
    rf: &'a str,
}

fn unify_by_key_pair(
    ir: &UnifiedIr,
    snapshot_ids: &[String],
    pair: &JoinKeyPair<'_>,
    index_of: &BTreeMap<(String, String), usize>,
    uf: &mut UnionFind,
    control: Option<&Control>,
) -> EvalResult<()> {
    for s1 in snapshot_ids {
        for s2 in snapshot_ids {
            if s1 == s2 {
                continue;
            }
            let snap1 = &ir.object_model.snapshots[s1];
            let snap2 = &ir.object_model.snapshots[s2];
            for (id1, subj1) in &snap1.subjects {
                if !type_qname_matches(&subj1.type_qname, pair.ls) {
                    continue;
                }
                let Some(FieldState::Known { value: v1, .. }) = subj1.fields.get(pair.lf) else {
                    continue;
                };
                for (id2, subj2) in &snap2.subjects {
                    if let Some(ctl) = control {
                        ctl.checkpoint(Checkpoint::FiniteIteration)
                            .map_err(|s| EvalError::interrupted(s, "join unify cancelled"))?;
                    }
                    if !type_qname_matches(&subj2.type_qname, pair.rs) {
                        continue;
                    }
                    let Some(FieldState::Known { value: v2, .. }) = subj2.fields.get(pair.rf)
                    else {
                        continue;
                    };
                    if values_equal(v1, v2) {
                        uf.union(
                            index_of[&(s1.clone(), id1.clone())],
                            index_of[&(s2.clone(), id2.clone())],
                        );
                    }
                }
            }
        }
    }
    Ok(())
}

struct UnionFind {
    parent: Vec<usize>,
}

impl UnionFind {
    fn new(n: usize) -> Self {
        Self {
            parent: (0..n).collect(),
        }
    }

    fn find(&mut self, mut x: usize) -> usize {
        while self.parent[x] != x {
            self.parent[x] = self.parent[self.parent[x]];
            x = self.parent[x];
        }
        x
    }

    fn union(&mut self, a: usize, b: usize) {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra != rb {
            self.parent[rb] = ra;
        }
    }
}
