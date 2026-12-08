//! AAT 第9章・第15章・第20章（定理 9.8・9.21・15.4・15.8・15.12・系 20.16）:
//! 保存切断 $s$ / 冪等射 $N$、端点観測核 $K_Y$（情報損失 witness）、および冪等自然性の判定。

use super::quotient_norm::{
    InfoLossWitness, NaturalityWitness, NormalizationSectionReport, PartialOpSystem,
    SectionObstruction, validate_system,
};
use crate::algebra::poly::AlgebraError;
use crate::control::check_cancelled;
use crate::ir::provenance::MathClause;
use crate::limits::ShigureLimits;

/// 定理 9.8・9.21・15.4・15.12 に従い保存切断 $s$ / 冪等射 $N$、端点観測核 $K_Y$、および自然性を判定する。
pub fn analyze_normalization_section(
    sys: &PartialOpSystem,
    classes: &[Vec<usize>],
    morphism_h: Option<&[usize]>,
    limits: &ShigureLimits,
) -> Result<NormalizationSectionReport, AlgebraError> {
    validate_system(sys)?;
    let n = sys.states.len();
    let k = classes.len();
    let mut cls_id = vec![usize::MAX; n];
    for (ci, g) in classes.iter().enumerate() {
        if g.is_empty() {
            return Err(AlgebraError::OutOfScope {
                detail: "quotient class cannot be empty".to_owned(),
            });
        }
        for &s in g {
            if s >= n || cls_id[s] != usize::MAX {
                return Err(AlgebraError::OutOfScope {
                    detail: "classes must partition states cleanly".to_owned(),
                });
            }
            cls_id[s] = ci;
        }
    }
    if cls_id.contains(&usize::MAX) {
        return Err(AlgebraError::OutOfScope {
            detail: "classes do not cover all states".to_owned(),
        });
    }
    // Upfront check: classes must be observation-constant and a congruence under all ops.
    for g in classes {
        let rep0 = g[0];
        for &s in &g[1..] {
            if sys.obs[s] != sys.obs[rep0] {
                return Err(AlgebraError::OutOfScope {
                    detail: "classes are not observation-constant".to_owned(),
                });
            }
            for op in &sys.ops {
                if op.transitions[s].map(|d| cls_id[d])
                    != op.transitions[rep0].map(|d| cls_id[d])
                {
                    return Err(AlgebraError::OutOfScope {
                        detail: format!(
                            "classes are not a congruence under operation `{}`",
                            op.name
                        ),
                    });
                }
            }
        }
    }

    let q_classes_str: Vec<Vec<String>> = classes
        .iter()
        .map(|g| g.iter().map(|&s| sys.states[s].clone()).collect())
        .collect();

    let op_cls_targets: Vec<Vec<Option<usize>>> = sys
        .ops
        .iter()
        .map(|op| {
            classes
                .iter()
                .map(|g| op.transitions[g[0]].map(|dst| cls_id[dst]))
                .collect()
        })
        .collect();

    // Unary domain constraint: any self-loop class under op requires T_e(rep) == rep
    let mut allowed: Vec<Vec<usize>> = classes.to_vec();
    for ci in 0..k {
        allowed[ci].retain(|&s| {
            sys.ops.iter().enumerate().all(|(oi, op)| {
                match (op_cls_targets[oi][ci], op.transitions[s]) {
                    (Some(tc), Some(dst)) if tc == ci => dst == s,
                    (Some(_), Some(_)) => true,
                    (None, None) => true,
                    _ => false,
                }
            })
        });
    }

    let mut chosen = vec![usize::MAX; k];
    let mut search_steps = 0usize;
    let found = search_preserving_section(
        sys,
        classes,
        &cls_id,
        &op_cls_targets,
        &allowed,
        0,
        &mut chosen,
        &mut search_steps,
        limits,
    )?;

    let mut clauses = vec![MathClause::AatCh9Thm9Dot8, MathClause::AatCh15Thm15Dot4];
    if sys
        .ops
        .iter()
        .any(|op| op.transitions.iter().any(Option::is_none))
    {
        clauses.push(MathClause::AatCh9Thm9Dot21);
    }

    if !found {
        let obs_witness = diagnose_section_obstruction(sys, classes, &op_cls_targets);
        return Ok(NormalizationSectionReport {
            quotient_classes: q_classes_str,
            section_exists: false,
            representatives: Vec::new(),
            idempotent_map: Vec::new(),
            section_obstruction: Some(obs_witness),
            endpoint_obs_kernel_size: 0,
            info_loss_witness: None,
            naturality_holds: None,
            naturality_witness: None,
            verified: true,
            math_clauses: clauses,
        });
    }

    let mut idem = vec![0usize; n];
    for x in 0..n {
        idem[x] = chosen[cls_id[x]];
    }
    let idemp_ok = verify_preserving_idempotent(sys, &cls_id, &idem);

    // 定理 15.12 / 第20章 系20.16: 端点自己同型核 K_Y（im(N) と観測を固定し全 T_e と可換な置換群）
    clauses.push(MathClause::AatCh15Thm15Dot8);
    clauses.push(MathClause::AatCh15Thm15Dot12);
    clauses.push(MathClause::AatCh20Cor20Dot16);

    let (ky_size, info_witness) = compute_endpoint_obs_kernel(sys, classes, &chosen, limits)?;

    // 例 15.13: 指定射 h の冪等自然性 h(N(a)) == N(h(a)) 検査
    let (nat_holds, nat_witness) = if let Some(h) = morphism_h {
        check_idempotent_naturality(sys, &idem, h)?
    } else {
        (None, None)
    };

    Ok(NormalizationSectionReport {
        quotient_classes: q_classes_str,
        section_exists: true,
        representatives: chosen.iter().map(|&s| sys.states[s].clone()).collect(),
        idempotent_map: idem,
        section_obstruction: None,
        endpoint_obs_kernel_size: ky_size,
        info_loss_witness: info_witness,
        naturality_holds: nat_holds,
        naturality_witness: nat_witness,
        verified: idemp_ok,
        math_clauses: clauses,
    })
}

#[allow(clippy::too_many_arguments)]
fn search_preserving_section(
    sys: &PartialOpSystem,
    classes: &[Vec<usize>],
    cls_id: &[usize],
    op_targets: &[Vec<Option<usize>>],
    allowed: &[Vec<usize>],
    idx: usize,
    chosen: &mut [usize],
    steps: &mut usize,
    limits: &ShigureLimits,
) -> Result<bool, AlgebraError> {
    if idx == classes.len() {
        return Ok(verify_section_reps(sys, classes, cls_id, chosen));
    }
    for &cand in &allowed[idx] {
        *steps += 1;
        if (*steps).is_multiple_of(128) {
            check_cancelled("normalization_section_search")?;
        }
        if *steps > limits.max_enum_points.saturating_mul(64) {
            return Err(AlgebraError::ResourceLimitExceeded {
                limit_name: "max_enum_points".to_owned(),
                limit: limits.max_enum_points as u64,
                observed: *steps as u64,
                detail: "preserving section search exceeded limit".to_owned(),
            });
        }
        let mut consistent = true;
        for (oi, op) in sys.ops.iter().enumerate() {
            if let Some(tc) = op_targets[oi][idx]
                && tc < idx
                && op.transitions[cand] != Some(chosen[tc])
            {
                consistent = false;
                break;
            }
        }
        if !consistent {
            continue;
        }
        chosen[idx] = cand;
        if search_preserving_section(
            sys,
            classes,
            cls_id,
            op_targets,
            allowed,
            idx + 1,
            chosen,
            steps,
            limits,
        )? {
            return Ok(true);
        }
    }
    Ok(false)
}

fn verify_section_reps(
    sys: &PartialOpSystem,
    classes: &[Vec<usize>],
    cls_id: &[usize],
    chosen: &[usize],
) -> bool {
    for (ci, g) in classes.iter().enumerate() {
        let rep = chosen[ci];
        if !g.contains(&rep) {
            return false;
        }
        for op in &sys.ops {
            match (op.transitions[g[0]], op.transitions[rep]) {
                (None, None) => {}
                (Some(_), Some(dst)) => {
                    if dst != chosen[cls_id[dst]] {
                        return false;
                    }
                }
                _ => return false,
            }
        }
    }
    true
}

fn verify_preserving_idempotent(sys: &PartialOpSystem, cls_id: &[usize], idem: &[usize]) -> bool {
    let n = sys.states.len();
    for x in 0..n {
        if idem[idem[x]] != idem[x] || cls_id[idem[x]] != cls_id[x] || sys.obs[idem[x]] != sys.obs[x]
        {
            return false;
        }
        for op in &sys.ops {
            match (op.transitions[x], op.transitions[idem[x]]) {
                (None, None) => {}
                (Some(dx), Some(dnx)) => {
                    if idem[dx] != dnx {
                        return false;
                    }
                }
                _ => return false,
            }
        }
    }
    true
}

fn diagnose_section_obstruction(
    sys: &PartialOpSystem,
    classes: &[Vec<usize>],
    op_targets: &[Vec<Option<usize>>],
) -> SectionObstruction {
    for (ci, g) in classes.iter().enumerate() {
        for (oi, op) in sys.ops.iter().enumerate() {
            if op_targets[oi][ci] == Some(ci)
                && g.iter().all(|&s| op.transitions[s] != Some(s))
            {
                return SectionObstruction {
                    class_index: ci,
                    candidate_states: g.iter().map(|&s| sys.states[s].clone()).collect(),
                    op_name: op.name.clone(),
                    detail: format!(
                        "equivalence class `{}` has no fixed point under `{}` (no commuting representative)",
                        g.iter()
                            .map(|&s| sys.states[s].as_str())
                            .collect::<Vec<_>>()
                            .join(", "),
                        op.name
                    ),
                };
            }
        }
    }
    let ci = classes
        .iter()
        .position(|g| g.len() > 1)
        .unwrap_or(0);
    let op_name = sys
        .ops
        .iter()
        .enumerate()
        .find(|(oi, _)| op_targets[*oi][ci].is_some())
        .map_or_else(|| "op".to_owned(), |(_, o)| o.name.clone());
    SectionObstruction {
        class_index: ci,
        candidate_states: classes[ci].iter().map(|&s| sys.states[s].clone()).collect(),
        op_name: op_name.clone(),
        detail: format!(
            "no section over quotient classes commutes globally with operations (blocked at `{op_name}`)"
        ),
    }
}

fn compute_endpoint_obs_kernel(
    sys: &PartialOpSystem,
    classes: &[Vec<usize>],
    chosen: &[usize],
    limits: &ShigureLimits,
) -> Result<(usize, Option<InfoLossWitness>), AlgebraError> {
    let n = sys.states.len();
    let mut perm = vec![usize::MAX; n];
    let mut used = vec![false; n];
    for (ci, &rep) in chosen.iter().enumerate() {
        perm[rep] = rep;
        used[rep] = true;
        if sys.obs[rep] != sys.obs[classes[ci][0]] {
            return Err(AlgebraError::OutOfScope {
                detail: "representative observation mismatch".to_owned(),
            });
        }
    }
    let non_reps: Vec<(usize, usize)> = classes
        .iter()
        .enumerate()
        .flat_map(|(ci, g)| {
            g.iter()
                .copied()
                .filter(move |&s| s != chosen[ci])
                .map(move |s| (ci, s))
        })
        .collect();

    let mut count = 0usize;
    let mut steps = 0usize;
    let mut first_non_id: Option<Vec<usize>> = None;
    search_ky_automorphisms(
        sys,
        classes,
        &non_reps,
        0,
        &mut perm,
        &mut used,
        &mut count,
        &mut steps,
        &mut first_non_id,
        limits,
    )?;

    let witness = first_non_id.and_then(|p| {
        non_reps.iter().find_map(|&(ci, s)| {
            (p[s] != s).then(|| InfoLossWitness {
                fiber_class_index: ci,
                fixed_rep: sys.states[chosen[ci]].clone(),
                swapped_pair: (sys.states[s].clone(), sys.states[p[s]].clone()),
                detail: format!(
                    "hidden automorphism exchanges `{}` and `{}` while preserving representative `{}` and all observations",
                    sys.states[s], sys.states[p[s]], sys.states[chosen[ci]]
                ),
            })
        })
    });
    Ok((count, witness))
}

#[allow(clippy::too_many_arguments)]
fn search_ky_automorphisms(
    sys: &PartialOpSystem,
    classes: &[Vec<usize>],
    non_reps: &[(usize, usize)],
    pos: usize,
    perm: &mut [usize],
    used: &mut [bool],
    count: &mut usize,
    steps: &mut usize,
    first_non_id: &mut Option<Vec<usize>>,
    limits: &ShigureLimits,
) -> Result<(), AlgebraError> {
    if pos == non_reps.len() {
        if verify_automorphism(sys, perm) {
            *count += 1;
            if *count > limits.max_enum_points {
                return Err(AlgebraError::ResourceLimitExceeded {
                    limit_name: "max_enum_points".to_owned(),
                    limit: limits.max_enum_points as u64,
                    observed: *count as u64,
                    detail: "endpoint observation kernel K_Y exceeded max_enum_points".to_owned(),
                });
            }
            if first_non_id.is_none() && perm.iter().enumerate().any(|(i, &p)| p != i) {
                *first_non_id = Some(perm.to_vec());
            }
        }
        return Ok(());
    }
    let step_budget = limits.max_enum_points.saturating_mul(64);
    let (ci, s) = non_reps[pos];
    for &cand in &classes[ci] {
        *steps += 1;
        if *steps > step_budget {
            return Err(AlgebraError::ResourceLimitExceeded {
                limit_name: "max_enum_points".to_owned(),
                limit: limits.max_enum_points as u64,
                observed: *steps as u64,
                detail: "endpoint observation kernel K_Y search exceeded step budget".to_owned(),
            });
        }
        if used[cand] || sys.obs[cand] != sys.obs[s] {
            continue;
        }
        if !op_dom_matches(sys, s, cand) {
            continue;
        }
        if (*steps).is_multiple_of(64) {
            check_cancelled("endpoint_obs_kernel_search")?;
        }
        perm[s] = cand;
        if !perm_consistent_partial(sys, perm) {
            perm[s] = usize::MAX;
            continue;
        }
        used[cand] = true;
        search_ky_automorphisms(
            sys,
            classes,
            non_reps,
            pos + 1,
            perm,
            used,
            count,
            steps,
            first_non_id,
            limits,
        )?;
        used[cand] = false;
        perm[s] = usize::MAX;
    }
    Ok(())
}

fn perm_consistent_partial(sys: &PartialOpSystem, perm: &[usize]) -> bool {
    for (x, &px) in perm.iter().enumerate() {
        if px == usize::MAX {
            continue;
        }
        for op in &sys.ops {
            if let (Some(dx), Some(dpx)) = (op.transitions[x], op.transitions[px])
                && perm[dx] != usize::MAX
                && perm[dx] != dpx
            {
                return false;
            }
        }
    }
    true
}

fn op_dom_matches(sys: &PartialOpSystem, a: usize, b: usize) -> bool {
    sys.ops
        .iter()
        .all(|op| op.transitions[a].is_some() == op.transitions[b].is_some())
}

fn verify_automorphism(sys: &PartialOpSystem, perm: &[usize]) -> bool {
    for (x, &px) in perm.iter().enumerate() {
        if sys.obs[px] != sys.obs[x] {
            return false;
        }
        for op in &sys.ops {
            match (op.transitions[x], op.transitions[px]) {
                (None, None) => {}
                (Some(dx), Some(dpx)) => {
                    if perm[dx] != dpx {
                        return false;
                    }
                }
                _ => return false,
            }
        }
    }
    true
}

fn check_idempotent_naturality(
    sys: &PartialOpSystem,
    idem: &[usize],
    h: &[usize],
) -> Result<(Option<bool>, Option<NaturalityWitness>), AlgebraError> {
    let n = sys.states.len();
    if h.len() != n {
        return Err(AlgebraError::ArityMismatch {
            expected: n,
            actual: h.len(),
        });
    }
    let mut seen = vec![false; n];
    for &v in h {
        if v >= n || seen[v] {
            return Err(AlgebraError::OutOfScope {
                detail: "morphism h is not a bijection".to_owned(),
            });
        }
        seen[v] = true;
    }
    if !verify_automorphism(sys, h) {
        return Err(AlgebraError::OutOfScope {
            detail: "morphism h does not preserve operations and observations".to_owned(),
        });
    }
    for x in 0..n {
        let hn = h[idem[x]];
        let nh = idem[h[x]];
        if hn != nh {
            return Ok((
                Some(false),
                Some(NaturalityWitness {
                    witness_state: sys.states[x].clone(),
                    h_of_n: sys.states[hn].clone(),
                    n_of_h: sys.states[nh].clone(),
                }),
            ));
        }
    }
    Ok((Some(true), None))
}
