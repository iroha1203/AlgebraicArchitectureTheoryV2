//! `compose --merge` 3 パッチ以上 `nonabelian_overlap`（対称元からの有限群閉包・有効降下・ペア対応）。

use crate::compose::{
    ComposeRequest, ComposeUndetArgs, ShigureComposeArgs, finalize_compose_undet,
    handle_compose_shigure_outcome, resolve_correspondence_ir, resolve_expose,
};
use crate::poly_lower::entity_or_arrow_qname;
use crate::shigure_bridge::{
    CompileCtx, handle_eval_err_or_undet, run_shigure_guarded, run_shigure_validated,
};
use archsig_common::control::Checkpoint;
use archsig_ir::model::IrExpose;
use archsig_ir::store::CommandCacheKey;
use archsig_ir::{
    BackendKind, CandidateEntry, IrCorrClause, IrCorrespondence, IrResult, ProofScopeKind,
    ResponseEnvelope, UndeterminedCode, WireJson,
};
use archsig_shigure::ir::multi_lift::{
    MultiLiftOverlapSpec, MultiLiftTaskSpec, validate_multi_lift_task,
};
use archsig_shigure::ir::provenance::MathClause;
use archsig_shigure::ir::term::CoeffDomain;
use archsig_shigure::solve_multi_lift_task;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

pub fn run_merge_nonabelian_overlap(
    ctx: &CompileCtx<'_>,
    canon: &str,
    cache_key: Option<&CommandCacheKey>,
    req: &ComposeRequest,
) -> IrResult<(ResponseEnvelope, archsig_ir::EvidenceDoc)> {
    let ComposeRequest::Merge {
        exposes: req_exposes,
        correspondences,
        ..
    } = req
    else {
        return Err(archsig_ir::IrError::usage(
            "invalid_mode",
            "expected Merge compose mode",
        ));
    };
    let backends = vec![BackendKind::MultiLift];
    let inputs_doc = WireJson::obj([
        ("mode", WireJson::Str("merge_nonabelian_overlap".to_owned())),
        (
            "exposes",
            WireJson::Arr(req_exposes.iter().cloned().map(WireJson::Str).collect()),
        ),
        (
            "correspondences",
            WireJson::Arr(correspondences.iter().cloned().map(WireJson::Str).collect()),
        ),
    ]);
    if correspondences.is_empty() {
        return Err(archsig_ir::IrError::usage(
            "missing_flag",
            "`compose --merge` on 3+ `--expose` patches requires `--correspondence`",
        ));
    }

    let mut expose_decls = Vec::with_capacity(req_exposes.len());
    for en in req_exposes {
        expose_decls.push(resolve_expose(ctx.ir, en)?);
    }
    let patches: Vec<String> = expose_decls.iter().map(|e| e.qname.clone()).collect();
    let effective_descent = (0..expose_decls.len()).all(|i| {
        ((i + 1)..expose_decls.len()).all(|j| {
            !expose_decls[i]
                .reads_fields
                .is_disjoint(&expose_decls[j].reads_fields)
        })
    });
    let mut corrs = Vec::with_capacity(correspondences.len());
    for cn in correspondences {
        corrs.push(resolve_correspondence_ir(ctx.ir, cn)?);
    }

    let mut carrier_set = BTreeSet::new();
    let mut gen_maps: Vec<(String, BTreeMap<String, String>)> = Vec::new();
    let mut pair_transitions: BTreeMap<(usize, usize), (String, bool)> = BTreeMap::new();
    let mut pair_allowed: BTreeMap<(usize, usize), Vec<String>> = BTreeMap::new();

    for c in &corrs {
        let mut tr_opt: Option<String> = None;
        let mut allow_vec: Vec<String> = Vec::new();
        for cl in &c.clauses {
            match cl {
                IrCorrClause::Symmetry { name, rules, .. } => {
                    let mut map = BTreeMap::new();
                    for r in rules {
                        carrier_set.insert(r.lhs.clone());
                        carrier_set.insert(r.rhs.clone());
                        map.insert(r.lhs.clone(), r.rhs.clone());
                    }
                    gen_maps.push((name.clone(), map));
                }
                IrCorrClause::Transition { name, .. } => tr_opt = Some(name.clone()),
                IrCorrClause::AllowSymmetry { names, .. } => {
                    allow_vec.extend(names.iter().cloned());
                }
                _ => {}
            }
        }
        let Some((pi, pj)) = match_corr_to_patch_pair(c, &expose_decls) else {
            return finalize_compose_undet(
                ctx,
                ComposeUndetArgs {
                    canon,
                    cache_key,
                    backends,
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    detail: format!(
                        "cannot deterministically match correspondence `{}` to a pair of `--expose` patches",
                        c.qname
                    ),
                    locations: Vec::new(),
                    next_actions: Vec::new(),
                    inputs_doc,
                },
            );
        };
        let (key, inverted) = if pi < pj {
            ((pi, pj), false)
        } else {
            ((pj, pi), true)
        };
        if let Some(tr) = tr_opt
            && pair_transitions.insert(key, (tr, inverted)).is_some()
        {
            return finalize_compose_undet(
                ctx,
                ComposeUndetArgs {
                    canon,
                    cache_key,
                    backends,
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    detail: format!(
                        "duplicate transition correspondence for patch pair `({}, {})`",
                        patches[key.0], patches[key.1]
                    ),
                    locations: Vec::new(),
                    next_actions: Vec::new(),
                    inputs_doc,
                },
            );
        }
        if !allow_vec.is_empty() {
            pair_allowed.entry(key).or_default().extend(allow_vec);
        }
    }

    if gen_maps.is_empty() || carrier_set.is_empty() {
        return finalize_compose_undet(
            ctx,
            ComposeUndetArgs {
                canon,
                cache_key,
                backends,
                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                code: UndeterminedCode::ApplicabilityConditionNotMet,
                detail: "3+-patch nonabelian overlap merge requires `symmetry` generators on correspondence(s)".to_owned(),
                locations: Vec::new(),
                next_actions: Vec::new(),
                inputs_doc,
            },
        );
    }

    let carrier: Vec<String> = carrier_set.into_iter().collect();
    let m = carrier.len();
    let c_idx: BTreeMap<&str, usize> = carrier
        .iter()
        .enumerate()
        .map(|(i, s)| (s.as_str(), i))
        .collect();

    let mut generators: Vec<(String, Vec<usize>)> = Vec::with_capacity(gen_maps.len());
    for (gname, map) in &gen_maps {
        let mut perm: Vec<usize> = (0..m).collect();
        for (src, dst) in map {
            perm[c_idx[src.as_str()]] = c_idx[dst.as_str()];
        }
        let unique: BTreeSet<usize> = perm.iter().copied().collect();
        if unique.len() != m {
            return finalize_compose_undet(
                ctx,
                ComposeUndetArgs {
                    canon,
                    cache_key,
                    backends,
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    detail: format!("symmetry generator `{gname}` is not a bijection"),
                    locations: Vec::new(),
                    next_actions: Vec::new(),
                    inputs_doc,
                },
            );
        }
        generators.push((gname.clone(), perm));
    }

    let id_perm: Vec<usize> = (0..m).collect();
    let max_group = ctx.ir.limits.max_nonabelian_group_search.max(1);
    let mut perms: Vec<Vec<usize>> = vec![id_perm.clone()];
    let mut perm_names: Vec<String> = vec!["id".to_owned()];
    let mut perm_to_idx: BTreeMap<Vec<usize>, usize> = BTreeMap::from([(id_perm, 0usize)]);
    let mut queue = VecDeque::from([0usize]);

    while let Some(u_idx) = queue.pop_front() {
        if let Err(sig) = ctx.control.checkpoint(Checkpoint::FiniteIteration) {
            return crate::shigure_bridge::finalize_interrupted(
                ctx,
                "compose",
                canon,
                sig,
                "group closure cancelled".to_owned(),
                backends,
                inputs_doc,
            );
        }
        let cur = perms[u_idx].clone();
        for (gname, gen_perm) in &generators {
            for (prod, prod_name) in [
                (
                    compose_perm(&cur, gen_perm),
                    format!("{}_{}", perm_names[u_idx], gname),
                ),
                (
                    compose_perm(gen_perm, &cur),
                    format!("{gname}_{}", perm_names[u_idx]),
                ),
            ] {
                if !perm_to_idx.contains_key(&prod) {
                    if perms.len() >= max_group {
                        return crate::compose::finalize_compose_undet_with_limit(
                            ctx,
                            ComposeUndetArgs {
                                canon,
                                cache_key,
                                backends,
                                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                                code: UndeterminedCode::ResourceLimitExceeded,
                                detail: format!(
                                    "generated symmetry group exceeds max_nonabelian_group_search={max_group}"
                                ),
                                locations: Vec::new(),
                                next_actions: Vec::new(),
                                inputs_doc,
                            },
                            Some(archsig_ir::ResourceLimitInfo::new(
                                "max_nonabelian_group_search",
                                max_group as u64,
                                perms.len() as u64,
                            )),
                        );
                    }
                    let new_idx = perms.len();
                    let label = if let Some((idx, _)) = generators
                        .iter()
                        .enumerate()
                        .find(|(_, (_, gp))| *gp == prod)
                    {
                        generators[idx].0.clone()
                    } else {
                        prod_name
                    };
                    perm_to_idx.insert(prod.clone(), new_idx);
                    perms.push(prod);
                    perm_names.push(label);
                    queue.push_back(new_idx);
                }
            }
        }
    }
    for (gname, gp) in &generators {
        if let Some(&idx) = perm_to_idx.get(gp) {
            perm_names[idx] = gname.clone();
        }
    }

    let g_size = perms.len();
    let mut mul_table = vec![vec![0usize; g_size]; g_size];
    let mut inv_idx = vec![0usize; g_size];
    for i in 0..g_size {
        for j in 0..g_size {
            let prod = compose_perm(&perms[i], &perms[j]);
            let p_idx = perm_to_idx[&prod];
            mul_table[i][j] = p_idx;
            if p_idx == 0 {
                inv_idx[i] = j;
            }
        }
    }

    let lookup_elem = |name: &str| -> Result<usize, String> {
        if let Some(i) = perm_names.iter().position(|n| n == name) {
            return Ok(i);
        }
        if let Some((_, gp)) = generators.iter().find(|(n, _)| n == name) {
            return Ok(perm_to_idx[gp]);
        }
        if name == "id" {
            return Ok(0);
        }
        Err(format!(
            "unknown symmetry/transition `{name}` in group closure"
        ))
    };

    let mut pairs = Vec::new();
    for i in 0..patches.len() {
        for j in (i + 1)..patches.len() {
            pairs.push((i, j, patches[i].clone(), patches[j].clone()));
        }
    }
    let mut transitions = Vec::with_capacity(pairs.len());
    let mut allowed = Vec::with_capacity(pairs.len());
    for (i, j, p1, p2) in &pairs {
        let Some((tr_name, inverted)) = pair_transitions.get(&(*i, *j)) else {
            return finalize_compose_undet(
                ctx,
                ComposeUndetArgs {
                    canon,
                    cache_key,
                    backends,
                    scope_kind: ProofScopeKind::ExactAlgebraicModel,
                    code: UndeterminedCode::ApplicabilityConditionNotMet,
                    detail: format!("missing correspondence transition for pair `({p1}, {p2})`"),
                    locations: Vec::new(),
                    next_actions: Vec::new(),
                    inputs_doc,
                },
            );
        };
        let raw_g = match lookup_elem(tr_name) {
            Ok(idx) => idx,
            Err(detail) => {
                return finalize_compose_undet(
                    ctx,
                    ComposeUndetArgs {
                        canon,
                        cache_key,
                        backends,
                        scope_kind: ProofScopeKind::ExactAlgebraicModel,
                        code: UndeterminedCode::ApplicabilityConditionNotMet,
                        detail,
                        locations: Vec::new(),
                        next_actions: Vec::new(),
                        inputs_doc,
                    },
                );
            }
        };
        let g = if *inverted { inv_idx[raw_g] } else { raw_g };
        transitions.push((p1.clone(), p2.clone(), g));

        let allowed_elems: Vec<usize> = if let Some(raw_al) = pair_allowed.get(&(*i, *j)) {
            let mut xs = Vec::with_capacity(raw_al.len());
            for an in raw_al {
                match lookup_elem(an) {
                    Ok(idx) => xs.push(if *inverted { inv_idx[idx] } else { idx }),
                    Err(detail) => {
                        return finalize_compose_undet(
                            ctx,
                            ComposeUndetArgs {
                                canon,
                                cache_key,
                                backends,
                                scope_kind: ProofScopeKind::ExactAlgebraicModel,
                                code: UndeterminedCode::ApplicabilityConditionNotMet,
                                detail,
                                locations: Vec::new(),
                                next_actions: Vec::new(),
                                inputs_doc,
                            },
                        );
                    }
                }
            }
            xs.sort_unstable();
            xs.dedup();
            xs
        } else {
            (0..g_size).collect()
        };
        allowed.push((p1.clone(), p2.clone(), allowed_elems));
    }

    let mut psis = Vec::with_capacity(transitions.len());
    let mut tr_map = BTreeMap::new();
    for (p1, p2, g) in &transitions {
        tr_map.insert((p1.clone(), p2.clone()), *g);
        let conj_row: Vec<usize> = (0..g_size)
            .map(|a| mul_table[mul_table[*g][a]][inv_idx[*g]])
            .collect();
        psis.push((p1.clone(), p2.clone(), conj_row));
    }

    let mut cocycles = Vec::new();
    for i in 0..patches.len() {
        for j in (i + 1)..patches.len() {
            for k in (j + 1)..patches.len() {
                let g_ij = tr_map[&(patches[i].clone(), patches[j].clone())];
                let g_jk = tr_map[&(patches[j].clone(), patches[k].clone())];
                let g_ik = tr_map[&(patches[i].clone(), patches[k].clone())];
                let c_ijk = mul_table[mul_table[g_ij][g_jk]][inv_idx[g_ik]];
                cocycles.push((
                    patches[i].clone(),
                    patches[j].clone(),
                    patches[k].clone(),
                    c_ijk,
                ));
            }
        }
    }

    let prov = crate::shigure_bridge::build_shigure_provenance_or_fallback(
        ctx.ir,
        None,
        vec![MathClause::AatCh12Prop12Dot18],
    );
    let spec = MultiLiftTaskSpec {
        name: "compose_nonabelian_overlap".to_owned(),
        coeff_domain: CoeffDomain::Q,
        provenance: prov,
        triple_lift: None,
        nonabelian_overlap: Some(MultiLiftOverlapSpec {
            elements: perm_names,
            identity: 0,
            mul_table,
            patches,
            effective_descent,
            transitions,
            allowed,
            psis,
            cocycles,
        }),
        future_req: None,
        unobserved_slots: Vec::new(),
    };
    let checked =
        match run_shigure_validated(ctx.ir, ctx.control, "nonabelian_overlap_validation", || {
            validate_multi_lift_task(spec)
        }) {
            Ok(c) => c,
            Err(archsig_eval::EvalError::Invalid(detail)) => {
                return finalize_compose_undet(
                    ctx,
                    ComposeUndetArgs {
                        canon,
                        cache_key,
                        backends,
                        scope_kind: ProofScopeKind::ExactAlgebraicModel,
                        code: UndeterminedCode::ApplicabilityConditionNotMet,
                        detail: format!("nonabelian_overlap task validation failed: {detail}"),
                        locations: Vec::new(),
                        next_actions: Vec::new(),
                        inputs_doc,
                    },
                );
            }
            Err(e) => {
                return handle_eval_err_or_undet(ctx, "compose", canon, backends, inputs_doc, e);
            }
        };
    let sh_out = match run_shigure_guarded(ctx.ir, ctx.control, || solve_multi_lift_task(&checked))
    {
        Ok(o) => o,
        Err(e) => {
            return crate::compose::eval_err_to_compose_interrupted_or_ir(
                ctx, canon, backends, inputs_doc, e,
            );
        }
    };
    let cand_payload = sh_out.to_json();
    let summary = format!(
        "nonabelian overlap descent across {} patch(es) (|G|={g_size}): {}",
        req_exposes.len(),
        sh_out.verdict.wire()
    );
    let cands = if matches!(
        sh_out.verdict,
        archsig_shigure::ir::result::Verdict::Established
    ) {
        vec![CandidateEntry {
            index: 0,
            kind: "nonabelian_gauge_correction".to_owned(),
            label: summary.clone(),
            cost: None,
            payload: cand_payload,
        }]
    } else {
        Vec::new()
    };
    handle_compose_shigure_outcome(
        ctx,
        ShigureComposeArgs {
            canon,
            cache_key,
            backends,
            scope_kind: ProofScopeKind::ExactAlgebraicModel,
            summary,
            candidates: cands,
            findings: Vec::new(),
            next_actions: Vec::new(),
            extra_certs: BTreeMap::new(),
            inputs_doc,
            snap_id: None,
            bounded: true,
            reevaluation_verified: matches!(
                sh_out.verdict,
                archsig_shigure::ir::result::Verdict::Established
            ),
        },
        &sh_out,
    )
}

fn match_corr_to_patch_pair(
    corr: &IrCorrespondence,
    exposes: &[&IrExpose],
) -> Option<(usize, usize)> {
    // 1. distinct エンティティ型による一意照合
    let l_tq = corr
        .params
        .first()
        .and_then(|(_, t)| entity_or_arrow_qname(t));
    let r_tq = corr
        .params
        .get(1)
        .and_then(|(_, t)| entity_or_arrow_qname(t));
    if let (Some(lt), Some(rt)) = (l_tq, r_tq)
        && lt != rt
    {
        let lefts: Vec<usize> = exposes
            .iter()
            .enumerate()
            .filter(|(_, e)| {
                e.params.first().and_then(|(_, t)| entity_or_arrow_qname(t)) == Some(lt)
            })
            .map(|(i, _)| i)
            .collect();
        let rights: Vec<usize> = exposes
            .iter()
            .enumerate()
            .filter(|(_, e)| {
                e.params.first().and_then(|(_, t)| entity_or_arrow_qname(t)) == Some(rt)
            })
            .map(|(i, _)| i)
            .collect();
        if lefts.len() == 1 && rights.len() == 1 && lefts[0] != rights[0] {
            return Some((lefts[0], rights[0]));
        }
    }

    // 2. パッチ名（`link12`, `corr_p1_p2` 等）の明示的部分一致
    let cname = corr.name.to_ascii_lowercase();
    let mut name_hits = Vec::new();
    for (i, ex) in exposes.iter().enumerate() {
        let en = ex.name.to_ascii_lowercase();
        if !en.is_empty()
            && let Some(pos) = cname.find(&en)
        {
            name_hits.push((pos, i));
        }
    }
    name_hits.sort_by_key(|(pos, _)| *pos);
    name_hits.dedup_by_key(|(_, idx)| *idx);
    if name_hits.len() == 2 && name_hits[0].1 != name_hits[1].1 {
        return Some((name_hits[0].1, name_hits[1].1));
    }

    // 3. 1-origin 数字サフィックス照合（例: `link12`, `link23`, `link13` for 3 patches）
    if exposes.len() <= 9 {
        let digits: Vec<usize> = cname
            .chars()
            .filter_map(|c| c.to_digit(10).map(|d| d as usize))
            .filter(|&d| (1..=exposes.len()).contains(&d))
            .collect();
        if digits.len() == 2 && digits[0] != digits[1] {
            return Some((digits[0] - 1, digits[1] - 1));
        }
    }

    None
}

fn compose_perm(a: &[usize], b: &[usize]) -> Vec<usize> {
    (0..a.len()).map(|i| a[b[i]]).collect()
}
