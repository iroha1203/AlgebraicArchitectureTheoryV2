//! AAT 付録 E §E.4: 最適対象間の全比較射・groupoid 閉性・費用比較不変性回復（定理 E.6）。

use crate::algebra::scalar::Rat;
use crate::ir::migration_plan::{TreeGroupoidAlgoSpec, TreeGroupoidSpec};
use crate::ir::result::SilenceReason;
use crate::ir::result::migration::{
    GroupoidCompositionEntry, GroupoidMorphismEntry, OptimalGroupoidResult,
};
use crate::solver::migration_tree_groupoid::{advance_tuple, verify_global_assignment};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

struct GroupoidAxiomTables<'a> {
    state_id_map: HashMap<&'a str, &'a str>,
    state_comp_map: HashMap<(&'a str, &'a str), &'a str>,
    state_inv_map: HashMap<&'a str, &'a str>,
    step_mor_map: HashMap<&'a str, (&'a str, &'a str, &'a str, &'a str)>,
    step_id_map: HashMap<&'a str, &'a str>,
    step_comp_map: HashMap<(&'a str, &'a str), &'a str>,
    step_inv_map: HashMap<&'a str, &'a str>,
}

pub(super) fn recover_and_verify_groupoid(
    spec: &TreeGroupoidSpec,
    g: &TreeGroupoidAlgoSpec,
    var_idx: &HashMap<&str, usize>,
    val_idx: &[HashMap<&str, usize>],
    objects: &[BTreeMap<String, String>],
    min_cost: &Rat,
    max_completions: usize,
) -> Result<OptimalGroupoidResult, SilenceReason> {
    let tables = verify_groupoid_axioms(spec, g, objects)?;
    let morphisms = enumerate_groupoid_morphisms(spec, g, objects, &tables, max_completions)?;
    let (compositions, class_cnt, automorphism_counts, groupoid_verified) =
        verify_groupoid_compositions(spec.steps, objects.len(), &morphisms, &tables);
    let cost_invariance_verified = verify_small_space_cost_invariance(
        spec,
        g,
        var_idx,
        val_idx,
        objects,
        min_cost,
        &tables.state_comp_map,
    )?;

    let morphism_count = morphisms.len();
    Ok(OptimalGroupoidResult {
        object_count: objects.len(),
        morphism_count,
        isomorphism_class_count: class_cnt,
        automorphism_counts,
        morphisms,
        compositions,
        cost_invariance_verified,
        groupoid_verified,
    })
}

fn verify_groupoid_axioms<'a>(
    spec: &TreeGroupoidSpec,
    g: &'a TreeGroupoidAlgoSpec,
    objects: &[BTreeMap<String, String>],
) -> Result<GroupoidAxiomTables<'a>, SilenceReason> {
    // 1. 状態圏・一段変更圏の groupoid 公理（恒等・結合律・合成型・逆射・関手性）検証
    let state_iso_map: HashMap<&str, (&str, &str)> = g
        .state_isos
        .iter()
        .map(|s| (s.id.as_str(), (s.from.as_str(), s.to.as_str())))
        .collect();
    let state_id_map: HashMap<&str, &str> = g
        .state_identities
        .iter()
        .map(|(o, id)| (o.as_str(), id.as_str()))
        .collect();
    let state_comp_map: HashMap<(&str, &str), &str> = g
        .state_compositions
        .iter()
        .map(|(l, r, out)| ((l.as_str(), r.as_str()), out.as_str()))
        .collect();

    for (obj, id_iso) in &g.state_identities {
        let obj = obj.as_str();
        let id_iso = id_iso.as_str();
        if state_iso_map.get(id_iso) != Some(&(obj, obj)) {
            return Err(SilenceReason::ApplicabilityConditionNotMet {
                condition: "finite_groupoid_axioms".to_owned(),
                detail: format!("state_identity `{id_iso}` for `{obj}` has wrong endpoints"),
            });
        }
    }
    for (l, r, out) in &g.state_compositions {
        let &(lf, lt) = &state_iso_map[l.as_str()];
        let &(rf, rt) = &state_iso_map[r.as_str()];
        let &(of, ot) = &state_iso_map[out.as_str()];
        if rt != lf || of != rf || ot != lt {
            return Err(SilenceReason::ApplicabilityConditionNotMet {
                condition: "finite_groupoid_axioms".to_owned(),
                detail: format!("ill-typed state_compose `{l} * {r} = {out}`"),
            });
        }
    }
    let mut state_objs = BTreeSet::new();
    for iso in &g.state_isos {
        state_objs.insert(iso.from.as_str());
        state_objs.insert(iso.to.as_str());
    }
    if spec.steps == 0
        && let Some(sv) = g.state_var.as_deref()
    {
        for obj in objects {
            state_objs.insert(obj[sv].as_str());
        }
    }
    for &obj in &state_objs {
        let Some(&id_iso) = state_id_map.get(obj) else {
            return Err(SilenceReason::ApplicabilityConditionNotMet {
                condition: "finite_groupoid_axioms".to_owned(),
                detail: format!("missing state_identity for `{obj}`"),
            });
        };
        if state_iso_map.get(id_iso) != Some(&(obj, obj)) {
            return Err(SilenceReason::ApplicabilityConditionNotMet {
                condition: "finite_groupoid_axioms".to_owned(),
                detail: format!("state_identity `{id_iso}` for `{obj}` has wrong endpoints"),
            });
        }
    }
    let mut state_inv_map: HashMap<&str, &str> = HashMap::new();
    for iso in &g.state_isos {
        let id_src = state_id_map[iso.from.as_str()];
        let id_dst = state_id_map[iso.to.as_str()];
        if state_comp_map.get(&(iso.id.as_str(), id_src)) != Some(&iso.id.as_str())
            || state_comp_map.get(&(id_dst, iso.id.as_str())) != Some(&iso.id.as_str())
        {
            return Err(SilenceReason::ApplicabilityConditionNotMet {
                condition: "finite_groupoid_axioms".to_owned(),
                detail: format!("identity composition law failed for state_iso `{}`", iso.id),
            });
        }
        let inv = g.state_isos.iter().find(|cand| {
            cand.from == iso.to
                && cand.to == iso.from
                && state_comp_map.get(&(cand.id.as_str(), iso.id.as_str())) == Some(&id_src)
                && state_comp_map.get(&(iso.id.as_str(), cand.id.as_str())) == Some(&id_dst)
        });
        let Some(inv) = inv else {
            return Err(SilenceReason::ApplicabilityConditionNotMet {
                condition: "finite_groupoid_axioms".to_owned(),
                detail: format!("state_iso `{}` lacks two-sided inverse", iso.id),
            });
        };
        state_inv_map.insert(iso.id.as_str(), inv.id.as_str());
    }
    for a in &g.state_isos {
        for b in &g.state_isos {
            if b.to == a.from {
                let Some(&ab) = state_comp_map.get(&(a.id.as_str(), b.id.as_str())) else {
                    return Err(SilenceReason::ApplicabilityConditionNotMet {
                        condition: "finite_groupoid_axioms".to_owned(),
                        detail: format!("missing state_compose `{}` * `{}`", a.id, b.id),
                    });
                };
                if state_iso_map[ab] != (b.from.as_str(), a.to.as_str()) {
                    return Err(SilenceReason::ApplicabilityConditionNotMet {
                        condition: "finite_groupoid_axioms".to_owned(),
                        detail: format!(
                            "wrong endpoints for state_compose `{}` * `{}`",
                            a.id, b.id
                        ),
                    });
                }
            }
        }
    }
    // 状態射の結合律 (c * b) * a == c * (b * a)
    for a in &g.state_isos {
        for b in &g.state_isos {
            if a.to != b.from {
                continue;
            }
            for c in &g.state_isos {
                if b.to != c.from {
                    continue;
                }
                let ba = state_comp_map[&(b.id.as_str(), a.id.as_str())];
                let cb = state_comp_map[&(c.id.as_str(), b.id.as_str())];
                if state_comp_map.get(&(c.id.as_str(), ba))
                    != state_comp_map.get(&(cb, a.id.as_str()))
                {
                    return Err(SilenceReason::ApplicabilityConditionNotMet {
                        condition: "finite_groupoid_axioms".to_owned(),
                        detail: format!(
                            "state_compose associativity failed on `{} * {} * {}`",
                            c.id, b.id, a.id
                        ),
                    });
                }
            }
        }
    }

    let step_mor_map: HashMap<&str, (&str, &str, &str, &str)> = g
        .step_mors
        .iter()
        .map(|m| {
            (
                m.id.as_str(),
                (
                    m.from.as_str(),
                    m.to.as_str(),
                    m.src_iso.as_str(),
                    m.dst_iso.as_str(),
                ),
            )
        })
        .collect();
    let step_id_map: HashMap<&str, &str> = g
        .step_identities
        .iter()
        .map(|(e, id)| (e.as_str(), id.as_str()))
        .collect();
    let step_comp_map: HashMap<(&str, &str), &str> = g
        .step_compositions
        .iter()
        .map(|(l, r, out)| ((l.as_str(), r.as_str()), out.as_str()))
        .collect();
    let mut step_inv_map: HashMap<&str, &str> = HashMap::new();

    if spec.steps > 0 {
        verify_step_groupoid_axioms(
            g,
            objects,
            &StateAxiomMaps {
                iso: &state_iso_map,
                id: &state_id_map,
                comp: &state_comp_map,
            },
            &StepAxiomMaps {
                mor: &step_mor_map,
                id: &step_id_map,
                comp: &step_comp_map,
            },
            &mut step_inv_map,
        )?;
    }

    Ok(GroupoidAxiomTables {
        state_id_map,
        state_comp_map,
        state_inv_map,
        step_mor_map,
        step_id_map,
        step_comp_map,
        step_inv_map,
    })
}

struct StateAxiomMaps<'a, 'b> {
    iso: &'b HashMap<&'a str, (&'a str, &'a str)>,
    id: &'b HashMap<&'a str, &'a str>,
    comp: &'b HashMap<(&'a str, &'a str), &'a str>,
}

struct StepAxiomMaps<'a, 'b> {
    mor: &'b HashMap<&'a str, (&'a str, &'a str, &'a str, &'a str)>,
    id: &'b HashMap<&'a str, &'a str>,
    comp: &'b HashMap<(&'a str, &'a str), &'a str>,
}

fn verify_step_groupoid_axioms<'a>(
    g: &'a TreeGroupoidAlgoSpec,
    objects: &[BTreeMap<String, String>],
    state: &StateAxiomMaps<'a, '_>,
    step: &StepAxiomMaps<'a, '_>,
    step_inv_map: &mut HashMap<&'a str, &'a str>,
) -> Result<(), SilenceReason> {
    let state_iso_map = state.iso;
    let state_id_map = state.id;
    let state_comp_map = state.comp;
    let step_mor_map = step.mor;
    let step_id_map = step.id;
    let step_comp_map = step.comp;
    for (obj, id_mor) in &g.step_identities {
        let obj = obj.as_str();
        let id_mor = id_mor.as_str();
        let (mf, mt, si, di) = step_mor_map[id_mor];
        let s_obj = state_iso_map[si].0;
        let d_obj = state_iso_map[di].0;
        if mf != obj
            || mt != obj
            || state_id_map.get(s_obj) != Some(&si)
            || state_id_map.get(d_obj) != Some(&di)
        {
            return Err(SilenceReason::ApplicabilityConditionNotMet {
                condition: "finite_groupoid_axioms".to_owned(),
                detail: format!("invalid step_identity `{id_mor}` for `{obj}`"),
            });
        }
    }
    for (l, r, out) in &g.step_compositions {
        let &(lf, lt, ls, ld) = &step_mor_map[l.as_str()];
        let &(rf, rt, rs, rd) = &step_mor_map[r.as_str()];
        let &(of, ot, os, od) = &step_mor_map[out.as_str()];
        if rt != lf
            || of != rf
            || ot != lt
            || state_comp_map.get(&(ls, rs)) != Some(&os)
            || state_comp_map.get(&(ld, rd)) != Some(&od)
        {
            return Err(SilenceReason::ApplicabilityConditionNotMet {
                condition: "finite_groupoid_axioms".to_owned(),
                detail: format!("ill-typed step_compose `{l} * {r} = {out}`"),
            });
        }
    }
    let mut step_objs = BTreeSet::new();
    for m in &g.step_mors {
        step_objs.insert(m.from.as_str());
        step_objs.insert(m.to.as_str());
    }
    for opt_obj in objects {
        for sv in &g.step_vars {
            step_objs.insert(opt_obj[sv].as_str());
        }
    }
    for &obj in &step_objs {
        let Some(&id_mor) = step_id_map.get(obj) else {
            return Err(SilenceReason::ApplicabilityConditionNotMet {
                condition: "finite_groupoid_axioms".to_owned(),
                detail: format!("missing step_identity for `{obj}`"),
            });
        };
        let (mf, mt, si, di) = step_mor_map[id_mor];
        let s_obj = state_iso_map[si].0;
        let d_obj = state_iso_map[di].0;
        if mf != obj
            || mt != obj
            || state_id_map.get(s_obj) != Some(&si)
            || state_id_map.get(d_obj) != Some(&di)
        {
            return Err(SilenceReason::ApplicabilityConditionNotMet {
                condition: "finite_groupoid_axioms".to_owned(),
                detail: format!("invalid step_identity `{id_mor}` for `{obj}`"),
            });
        }
    }
    for m in &g.step_mors {
        let id_src = step_id_map[m.from.as_str()];
        let id_dst = step_id_map[m.to.as_str()];
        if step_comp_map.get(&(m.id.as_str(), id_src)) != Some(&m.id.as_str())
            || step_comp_map.get(&(id_dst, m.id.as_str())) != Some(&m.id.as_str())
        {
            return Err(SilenceReason::ApplicabilityConditionNotMet {
                condition: "finite_groupoid_axioms".to_owned(),
                detail: format!("step_mor identity law failed for `{}`", m.id),
            });
        }
        let inv = g.step_mors.iter().find(|cand| {
            cand.from == m.to
                && cand.to == m.from
                && step_comp_map.get(&(cand.id.as_str(), m.id.as_str())) == Some(&id_src)
                && step_comp_map.get(&(m.id.as_str(), cand.id.as_str())) == Some(&id_dst)
        });
        let Some(inv) = inv else {
            return Err(SilenceReason::ApplicabilityConditionNotMet {
                condition: "finite_groupoid_axioms".to_owned(),
                detail: format!("step_mor `{}` lacks two-sided inverse", m.id),
            });
        };
        step_inv_map.insert(m.id.as_str(), inv.id.as_str());
    }
    for (ai, a) in g.step_mors.iter().enumerate() {
        if ai & 15 == 0 {
            crate::control::check_cancelled_silence("groupoid_axioms")?;
        }
        for b in &g.step_mors {
            if b.to == a.from {
                let Some(&ab) = step_comp_map.get(&(a.id.as_str(), b.id.as_str())) else {
                    return Err(SilenceReason::ApplicabilityConditionNotMet {
                        condition: "finite_groupoid_axioms".to_owned(),
                        detail: format!("missing step_compose `{}` * `{}`", a.id, b.id),
                    });
                };
                let (f_ab, t_ab, s_ab, dst_ab) = step_mor_map[ab];
                if f_ab != b.from.as_str() || t_ab != a.to.as_str() {
                    return Err(SilenceReason::ApplicabilityConditionNotMet {
                        condition: "finite_groupoid_axioms".to_owned(),
                        detail: format!("wrong endpoints for step_compose `{}` * `{}`", a.id, b.id),
                    });
                }
                if state_comp_map.get(&(a.src_iso.as_str(), b.src_iso.as_str())) != Some(&s_ab)
                    || state_comp_map.get(&(a.dst_iso.as_str(), b.dst_iso.as_str()))
                        != Some(&dst_ab)
                {
                    return Err(SilenceReason::ApplicabilityConditionNotMet {
                        condition: "finite_groupoid_axioms".to_owned(),
                        detail: format!(
                            "source/target functoriality failed for `{}` * `{}`",
                            a.id, b.id
                        ),
                    });
                }
            }
        }
    }
    for (ai, a) in g.step_mors.iter().enumerate() {
        if ai & 15 == 0 {
            crate::control::check_cancelled_silence("groupoid_axioms")?;
        }
        for b in &g.step_mors {
            if a.to != b.from {
                continue;
            }
            for c in &g.step_mors {
                if b.to != c.from {
                    continue;
                }
                let ba = step_comp_map[&(b.id.as_str(), a.id.as_str())];
                let cb = step_comp_map[&(c.id.as_str(), b.id.as_str())];
                if step_comp_map.get(&(c.id.as_str(), ba))
                    != step_comp_map.get(&(cb, a.id.as_str()))
                {
                    return Err(SilenceReason::ApplicabilityConditionNotMet {
                        condition: "finite_groupoid_axioms".to_owned(),
                        detail: format!(
                            "step_compose associativity failed on `{} * {} * {}`",
                            c.id, b.id, a.id
                        ),
                    });
                }
            }
        }
    }
    Ok(())
}

fn enumerate_groupoid_morphisms(
    spec: &TreeGroupoidSpec,
    g: &TreeGroupoidAlgoSpec,
    objects: &[BTreeMap<String, String>],
    tables: &GroupoidAxiomTables<'_>,
    max_completions: usize,
) -> Result<Vec<GroupoidMorphismEntry>, SilenceReason> {
    // 2. 全最適対象対間のすべての比較射を列挙（定理 E.6 式）
    let alpha_v = g.alpha_var.as_deref().unwrap();
    let beta_v = g.beta_var.as_deref().unwrap();
    let mut morphisms: Vec<GroupoidMorphismEntry> = Vec::new();

    for (i, obj_i) in objects.iter().enumerate() {
        crate::control::check_cancelled_silence("groupoid_morphisms")?;
        for (j, obj_j) in objects.iter().enumerate() {
            if j & 31 == 0 {
                crate::control::check_cancelled_silence("groupoid_morphisms")?;
            }
            if !g.fixed_vars.iter().all(|fv| obj_i[fv] == obj_j[fv]) {
                continue;
            }
            let (alpha_i, alpha_j) = (obj_i[alpha_v].as_str(), obj_j[alpha_v].as_str());
            let (beta_i, beta_j) = (obj_i[beta_v].as_str(), obj_j[beta_v].as_str());

            if spec.steps == 0 {
                let sv = g.state_var.as_deref().unwrap();
                let (x_i, x_j) = (obj_i[sv].as_str(), obj_j[sv].as_str());
                for iso in &g.state_isos {
                    if iso.from == x_i
                        && iso.to == x_j
                        && tables.state_comp_map.get(&(alpha_j, iso.id.as_str())) == Some(&alpha_i)
                        && tables.state_comp_map.get(&(beta_j, iso.id.as_str())) == Some(&beta_i)
                    {
                        if morphisms.len() >= max_completions {
                            return Err(SilenceReason::ResourceLimitExceeded {
                                limit_name: "max_completions".to_owned(),
                                limit: max_completions as u64,
                                observed: (morphisms.len() + 1) as u64,
                                detail: "tree_groupoid morphism count exceeded max_completions"
                                    .to_owned(),
                            });
                        }
                        let inv_id = tables.state_inv_map[iso.id.as_str()].to_owned();
                        let is_id =
                            i == j && tables.state_id_map.get(x_i) == Some(&iso.id.as_str());
                        morphisms.push(GroupoidMorphismEntry {
                            source_object_index: i,
                            target_object_index: j,
                            components: vec![iso.id.clone()],
                            inverse_components: vec![inv_id],
                            is_identity: is_id,
                        });
                    }
                }
            } else {
                let mut chains: Vec<Vec<String>> = vec![Vec::new()];
                for k in 0..spec.steps {
                    let sv = &g.step_vars[k];
                    let (e_from, e_to) = (obj_i[sv].as_str(), obj_j[sv].as_str());
                    let mut next_chains = Vec::new();
                    for (ci, ch) in chains.iter().enumerate() {
                        if ci & 63 == 0 {
                            crate::control::check_cancelled_silence("groupoid_morphism_chains")?;
                        }
                        for m in &g.step_mors {
                            if m.from != e_from || m.to != e_to {
                                continue;
                            }
                            if k == 0
                                && tables.state_comp_map.get(&(alpha_j, m.src_iso.as_str()))
                                    != Some(&alpha_i)
                            {
                                continue;
                            }
                            if k > 0 {
                                let prev_m = tables.step_mor_map[ch[k - 1].as_str()];
                                let lam_i = obj_i[&g.conn_vars[k - 1]].as_str();
                                let lam_j = obj_j[&g.conn_vars[k - 1]].as_str();
                                let (Some(lhs), Some(rhs)) = (
                                    tables.state_comp_map.get(&(lam_j, prev_m.3)),
                                    tables.state_comp_map.get(&(m.src_iso.as_str(), lam_i)),
                                ) else {
                                    continue;
                                };
                                if lhs != rhs {
                                    continue;
                                }
                            }
                            if k + 1 == spec.steps
                                && tables.state_comp_map.get(&(beta_j, m.dst_iso.as_str()))
                                    != Some(&beta_i)
                            {
                                continue;
                            }
                            if next_chains.len() >= max_completions {
                                return Err(SilenceReason::ResourceLimitExceeded {
                                    limit_name: "max_completions".to_owned(),
                                    limit: max_completions as u64,
                                    observed: (next_chains.len() + 1) as u64,
                                    detail: "tree_groupoid morphism chain exceeded max_completions"
                                        .to_owned(),
                                });
                            }
                            let mut nc = ch.clone();
                            nc.push(m.id.clone());
                            next_chains.push(nc);
                        }
                    }
                    chains = next_chains;
                }
                for comps in chains {
                    if morphisms.len() >= max_completions {
                        return Err(SilenceReason::ResourceLimitExceeded {
                            limit_name: "max_completions".to_owned(),
                            limit: max_completions as u64,
                            observed: (morphisms.len() + 1) as u64,
                            detail: "tree_groupoid morphism count exceeded max_completions"
                                .to_owned(),
                        });
                    }
                    let inv_comps: Vec<String> = comps
                        .iter()
                        .map(|cid| tables.step_inv_map[cid.as_str()].to_owned())
                        .collect();
                    let is_id = i == j
                        && comps.iter().enumerate().all(|(k, cid)| {
                            let ek = obj_i[&g.step_vars[k]].as_str();
                            tables.step_id_map.get(ek) == Some(&cid.as_str())
                        });
                    morphisms.push(GroupoidMorphismEntry {
                        source_object_index: i,
                        target_object_index: j,
                        components: comps,
                        inverse_components: inv_comps,
                        is_identity: is_id,
                    });
                }
            }
        }
    }
    Ok(morphisms)
}

fn verify_groupoid_compositions(
    steps: usize,
    object_count: usize,
    morphisms: &[GroupoidMorphismEntry],
    tables: &GroupoidAxiomTables<'_>,
) -> (Vec<GroupoidCompositionEntry>, usize, Vec<usize>, bool) {
    // 3. 合成表の明示構築と groupoid 閉性・恒等・逆射独立検証
    let mut mor_index: HashMap<(usize, usize, &[String]), usize> = HashMap::new();
    for (idx, m) in morphisms.iter().enumerate() {
        mor_index.insert(
            (
                m.source_object_index,
                m.target_object_index,
                m.components.as_slice(),
            ),
            idx,
        );
    }
    let mut compositions = Vec::new();
    let mut groupoid_verified = (0..object_count).all(|i| {
        morphisms
            .iter()
            .any(|m| m.source_object_index == i && m.target_object_index == i && m.is_identity)
    });
    for (mi, m) in morphisms.iter().enumerate() {
        if !mor_index.contains_key(&(
            m.target_object_index,
            m.source_object_index,
            m.inverse_components.as_slice(),
        )) {
            groupoid_verified = false;
        }
        for (ni, n) in morphisms.iter().enumerate() {
            if n.target_object_index != m.source_object_index {
                continue;
            }
            let comp_table = if steps == 0 {
                &tables.state_comp_map
            } else {
                &tables.step_comp_map
            };
            let mut composed = Vec::with_capacity(m.components.len());
            for (mc, nc) in m.components.iter().zip(&n.components) {
                let Some(&res) = comp_table.get(&(mc.as_str(), nc.as_str())) else {
                    groupoid_verified = false;
                    break;
                };
                composed.push(res.to_owned());
            }
            if composed.len() == m.components.len()
                && let Some(&ci) = mor_index.get(&(
                    n.source_object_index,
                    m.target_object_index,
                    composed.as_slice(),
                ))
            {
                compositions.push(GroupoidCompositionEntry {
                    left_index: mi,
                    right_index: ni,
                    composite_index: ci,
                });
            } else {
                groupoid_verified = false;
            }
        }
    }

    let mut iso_classes = vec![usize::MAX; object_count];
    let mut class_cnt = 0usize;
    for i in 0..object_count {
        if iso_classes[i] == usize::MAX {
            iso_classes[i] = class_cnt;
            for m in morphisms {
                if m.source_object_index == i {
                    iso_classes[m.target_object_index] = class_cnt;
                }
            }
            class_cnt += 1;
        }
    }
    let automorphism_counts: Vec<usize> = (0..object_count)
        .map(|i| {
            morphisms
                .iter()
                .filter(|m| m.source_object_index == i && m.target_object_index == i)
                .count()
        })
        .collect();

    (
        compositions,
        class_cnt,
        automorphism_counts,
        groupoid_verified,
    )
}

fn verify_small_space_cost_invariance(
    spec: &TreeGroupoidSpec,
    g: &TreeGroupoidAlgoSpec,
    var_idx: &HashMap<&str, usize>,
    val_idx: &[HashMap<&str, usize>],
    objects: &[BTreeMap<String, String>],
    min_cost: &Rat,
    state_comp_map: &HashMap<(&str, &str), &str>,
) -> Result<Option<bool>, SilenceReason> {
    // 4. 小空間での費用比較不変性検査（最適対象のみならず非最適同型対も全検査）
    let total_space = spec
        .vars
        .iter()
        .try_fold(1usize, |acc, v| acc.checked_mul(v.domain.len()));
    if let Some(tot) = total_space
        && tot <= 256
    {
        let mut class_reps: Vec<(BTreeMap<String, String>, Option<Rat>)> = objects
            .iter()
            .map(|o| (o.clone(), Some(min_cost.clone())))
            .collect();
        let all_vars: Vec<usize> = (0..spec.vars.len()).collect();
        let mut cand = vec![0usize; spec.vars.len()];
        let mut done = false;
        while !done {
            if verify_global_assignment(spec, var_idx, val_idx, &cand, None) {
                let cand_obj: BTreeMap<String, String> = cand
                    .iter()
                    .enumerate()
                    .map(|(vi, &val_i)| {
                        (
                            spec.vars[vi].id.clone(),
                            spec.vars[vi].domain[val_i].clone(),
                        )
                    })
                    .collect();
                let cand_cost = eval_assignment_cost(spec, var_idx, &cand);
                let mut matched_rep = false;
                for (rep_obj, rep_cost) in &class_reps {
                    if objects_are_isomorphic(spec.steps, g, rep_obj, &cand_obj, state_comp_map) {
                        matched_rep = true;
                        if cand_cost != *rep_cost {
                            return Err(SilenceReason::ApplicabilityConditionNotMet {
                                condition: "cost_comparison_invariant".to_owned(),
                                detail: "isomorphic path assignments have different costs, violating migration cost-invariance".to_owned(),
                            });
                        }
                        break;
                    }
                }
                if !matched_rep {
                    class_reps.push((cand_obj, cand_cost));
                }
            }
            done = !advance_tuple(&mut cand, &all_vars, &spec.vars);
        }
        Ok(Some(true))
    } else {
        Ok(None)
    }
}

fn eval_assignment_cost(
    spec: &TreeGroupoidSpec,
    var_idx: &HashMap<&str, usize>,
    asgn: &[usize],
) -> Option<Rat> {
    let val_of = |vn: &str| spec.vars[var_idx[vn]].domain[asgn[var_idx[vn]]].as_str();
    let mut sum = Rat::from_int(0);
    for cf in &spec.cost_fns {
        let tup: Vec<&str> = cf.vars.iter().map(|vn| val_of(vn)).collect();
        if let Some(ent) = cf
            .entries
            .iter()
            .find(|e| e.tuple.iter().map(String::as_str).eq(tup.iter().copied()))
        {
            sum = &sum + &ent.cost;
        } else if let Some(d) = &cf.default_cost {
            sum = &sum + d;
        } else {
            return None;
        }
    }
    Some(sum)
}

fn objects_are_isomorphic(
    steps: usize,
    g: &TreeGroupoidAlgoSpec,
    a: &BTreeMap<String, String>,
    b: &BTreeMap<String, String>,
    state_comp_map: &HashMap<(&str, &str), &str>,
) -> bool {
    if !g.fixed_vars.iter().all(|fv| a[fv] == b[fv]) {
        return false;
    }
    let av = g.alpha_var.as_deref().unwrap();
    let bv = g.beta_var.as_deref().unwrap();
    let (ai, aj) = (a[av].as_str(), b[av].as_str());
    let (bi, bj) = (a[bv].as_str(), b[bv].as_str());
    if steps == 0 {
        let sv = g.state_var.as_deref().unwrap();
        let (xi, xj) = (a[sv].as_str(), b[sv].as_str());
        return g.state_isos.iter().any(|iso| {
            iso.from == xi
                && iso.to == xj
                && state_comp_map.get(&(aj, iso.id.as_str())) == Some(&ai)
                && state_comp_map.get(&(bj, iso.id.as_str())) == Some(&bi)
        });
    }
    let mut frontier: HashSet<&str> = HashSet::new();
    for k in 0..steps {
        let sv = &g.step_vars[k];
        let (ef, et) = (a[sv].as_str(), b[sv].as_str());
        let mut next: HashSet<&str> = HashSet::new();
        for m in &g.step_mors {
            if m.from != ef || m.to != et {
                continue;
            }
            if k == 0 && state_comp_map.get(&(aj, m.src_iso.as_str())) != Some(&ai) {
                continue;
            }
            if k > 0 {
                let li = a[&g.conn_vars[k - 1]].as_str();
                let lj = b[&g.conn_vars[k - 1]].as_str();
                let compatible = frontier.iter().any(|&prev_dst| {
                    matches!(
                        (
                            state_comp_map.get(&(lj, prev_dst)),
                            state_comp_map.get(&(m.src_iso.as_str(), li)),
                        ),
                        (Some(lhs), Some(rhs)) if lhs == rhs
                    )
                });
                if !compatible {
                    continue;
                }
            }
            if k + 1 == steps && state_comp_map.get(&(bj, m.dst_iso.as_str())) != Some(&bi) {
                continue;
            }
            next.insert(m.dst_iso.as_str());
        }
        frontier = next;
        if frontier.is_empty() {
            return false;
        }
    }
    !frontier.is_empty()
}
