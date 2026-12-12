//! `Q` 上の厳密有理線形等式＋閉半空間（`<=`, `>=`）ソルバ（Fourier–Motzkin + Farkas + IIS）。

use crate::algebra::poly::AlgebraError;
use crate::algebra::scalar::Rat;
use crate::{ShigureLimits, ShigureLimitsExt};
use archsig_common::control::{Checkpoint, Control, Signal};
use num_bigint::BigInt;
use num_traits::Signed;
use std::collections::BTreeMap;

fn rat_is_pos(r: &Rat) -> bool {
    r.num().is_positive()
}

fn rat_div(a: &Rat, b: &Rat) -> Option<Rat> {
    b.inv().map(|ib| a.clone() * ib)
}

fn rat_dot(a: &[Rat], b: &[Rat]) -> Rat {
    let mut acc = Rat::zero();
    for (x, y) in a.iter().zip(b) {
        acc = acc + x.clone() * y.clone();
    }
    acc
}

#[derive(Clone, Debug)]
pub struct HalfspaceConstraint {
    pub label: String,
    pub coeffs: Vec<Rat>,
    pub rhs: Rat,
}

#[derive(Clone, Debug)]
pub struct FarkasCertificate {
    pub eq_multipliers: Vec<(String, Rat)>,
    pub ineq_multipliers: Vec<(String, Rat)>,
    pub rhs_sum: Rat,
    pub iis_labels: Vec<String>,
    pub verified: bool,
}

#[derive(Debug)]
pub enum HalfspaceOutcome {
    Feasible {
        points: Vec<Vec<Rat>>,
        has_freedom: bool,
        verified: bool,
    },
    Infeasible {
        certificate: FarkasCertificate,
    },
}

#[derive(Clone)]
struct FmRow {
    coeffs: Vec<Rat>,
    rhs: Rat,
    eq_comb: Vec<Rat>,
    ineq_comb: Vec<Rat>,
}

/// `Q` 上の線形等式系＋不等式系（`<=`）を Fourier–Motzkin 消去で解き、
/// 可行解（反復サンプル含む）または Farkas/IIS 反証証跡を返す。
pub fn solve_rational_halfspace(
    num_vars: usize,
    eq_rows: &[HalfspaceConstraint],
    ineq_rows: &[HalfspaceConstraint],
    max_candidates: usize,
    limits: &ShigureLimits,
    control: &Control,
) -> Result<HalfspaceOutcome, AlgebraError> {
    if let Err(sig) = control.checkpoint(Checkpoint::Work) {
        return Err(AlgebraError::Cancelled {
            signal: sig,
            detail: "halfspace solver cancelled".to_owned(),
        });
    }

    let n_eq = eq_rows.len();
    let n_ineq = ineq_rows.len();
    let mut rows = Vec::with_capacity(n_eq * 2 + n_ineq);

    for (i, c) in eq_rows.iter().enumerate() {
        if c.coeffs.len() != num_vars {
            return Err(AlgebraError::ArityMismatch {
                expected: num_vars,
                actual: c.coeffs.len(),
            });
        }
        let mut eq_pos = vec![Rat::zero(); n_eq];
        eq_pos[i] = Rat::from_int(BigInt::from(1));
        rows.push(FmRow {
            coeffs: c.coeffs.clone(),
            rhs: c.rhs.clone(),
            eq_comb: eq_pos,
            ineq_comb: vec![Rat::zero(); n_ineq],
        });

        let mut eq_neg = vec![Rat::zero(); n_eq];
        eq_neg[i] = Rat::from_int(BigInt::from(-1));
        rows.push(FmRow {
            coeffs: c.coeffs.iter().map(|v| -v.clone()).collect(),
            rhs: -c.rhs.clone(),
            eq_comb: eq_neg,
            ineq_comb: vec![Rat::zero(); n_ineq],
        });
    }

    for (j, c) in ineq_rows.iter().enumerate() {
        if c.coeffs.len() != num_vars {
            return Err(AlgebraError::ArityMismatch {
                expected: num_vars,
                actual: c.coeffs.len(),
            });
        }
        let mut ineq_pos = vec![Rat::zero(); n_ineq];
        ineq_pos[j] = Rat::from_int(BigInt::from(1));
        rows.push(FmRow {
            coeffs: c.coeffs.clone(),
            rhs: c.rhs.clone(),
            eq_comb: vec![Rat::zero(); n_eq],
            ineq_comb: ineq_pos,
        });
    }

    let mut stage_rows: Vec<Vec<FmRow>> = vec![Vec::new(); num_vars];
    let max_fm_rows = limits.max_enum_points;

    for var_idx in (0..num_vars).rev() {
        if let Err(sig) = control.checkpoint(Checkpoint::Work) {
            return Err(AlgebraError::Cancelled {
                signal: sig,
                detail: "halfspace Fourier-Motzkin step cancelled".to_owned(),
            });
        }
        rows = deduplicate_rows(rows);
        if let Some(infeas) = check_zero_rows(&rows, eq_rows, ineq_rows, control, limits)? {
            return Ok(infeas);
        }

        let mut next_rows = Vec::new();
        let mut uppers = Vec::new();
        let mut lowers = Vec::new();

        for row in rows {
            let coeff = &row.coeffs[var_idx];
            if coeff.is_zero() {
                next_rows.push(row);
            } else {
                stage_rows[var_idx].push(row.clone());
                if rat_is_pos(coeff) {
                    uppers.push(normalize_row_by(&row, coeff));
                } else {
                    let abs_c = -coeff.clone();
                    lowers.push(normalize_row_by(&row, &abs_c));
                }
            }
        }

        for u in &uppers {
            for l in &lowers {
                if let Err(sig) = control.checkpoint(Checkpoint::Work) {
                    return Err(AlgebraError::Cancelled {
                        signal: sig,
                        detail: "halfspace pair elimination cancelled".to_owned(),
                    });
                }
                let combined = combine_rows(u, l, limits)?;
                if combined.coeffs.iter().all(|c| c.is_zero()) && combined.rhs.is_negative() {
                    return build_infeasible_outcome(
                        &combined, eq_rows, ineq_rows, control, limits,
                    );
                }
                if !combined.coeffs.iter().all(|c| c.is_zero()) {
                    next_rows.push(combined);
                    if next_rows.len() > max_fm_rows {
                        return Err(AlgebraError::ResourceLimitExceeded {
                            limit_name: "max_enum_points".to_owned(),
                            limit: max_fm_rows as u64,
                            observed: next_rows.len() as u64,
                            detail: format!(
                                "Fourier-Motzkin intermediate row count {} exceeds max_enum_points={max_fm_rows}",
                                next_rows.len()
                            ),
                        });
                    }
                }
            }
        }
        rows = next_rows;
    }

    if let Some(infeas) = check_zero_rows(&rows, eq_rows, ineq_rows, control, limits)? {
        return Ok(infeas);
    }

    let mut points = Vec::new();
    let (first, has_freedom) = back_substitute(&stage_rows, num_vars, ChoiceStrategy::Mid)
        .map_err(|detail| AlgebraError::OutOfScope { detail })?;
    points.push(first);

    if has_freedom && max_candidates > 1 {
        let strategies = [
            ChoiceStrategy::LowerBias(1),
            ChoiceStrategy::UpperBias(1),
            ChoiceStrategy::LowerBias(2),
            ChoiceStrategy::UpperBias(2),
        ];
        for strat in strategies {
            if points.len() >= max_candidates {
                break;
            }
            if let Ok((cand, _)) = back_substitute(&stage_rows, num_vars, strat)
                && !points.iter().any(|p| p == &cand)
                && verify_point_satisfies(&cand, eq_rows, ineq_rows)
            {
                points.push(cand);
            }
        }
        for k in 0..num_vars {
            if points.len() >= max_candidates {
                break;
            }
            if let Ok((cand, _)) =
                back_substitute(&stage_rows, num_vars, ChoiceStrategy::ShiftCoord(k, 1))
                && !points.iter().any(|p| p == &cand)
                && verify_point_satisfies(&cand, eq_rows, ineq_rows)
            {
                points.push(cand);
            }
            if points.len() >= max_candidates {
                break;
            }
            if let Ok((cand, _)) =
                back_substitute(&stage_rows, num_vars, ChoiceStrategy::ShiftCoord(k, -1))
                && !points.iter().any(|p| p == &cand)
                && verify_point_satisfies(&cand, eq_rows, ineq_rows)
            {
                points.push(cand);
            }
        }
    }

    let verified = points
        .iter()
        .all(|p| verify_point_satisfies(p, eq_rows, ineq_rows));

    Ok(HalfspaceOutcome::Feasible {
        points,
        has_freedom,
        verified,
    })
}

fn check_zero_rows(
    rows: &[FmRow],
    eq_rows: &[HalfspaceConstraint],
    ineq_rows: &[HalfspaceConstraint],
    control: &Control,
    limits: &ShigureLimits,
) -> Result<Option<HalfspaceOutcome>, AlgebraError> {
    for r in rows {
        if r.coeffs.iter().all(|c| c.is_zero()) && r.rhs.is_negative() {
            return build_infeasible_outcome(r, eq_rows, ineq_rows, control, limits).map(Some);
        }
    }
    Ok(None)
}

fn deduplicate_rows(rows: Vec<FmRow>) -> Vec<FmRow> {
    let mut best: BTreeMap<Vec<Rat>, FmRow> = BTreeMap::new();
    for r in rows {
        match best.get(&r.coeffs) {
            Some(prev) if prev.rhs <= r.rhs => {}
            _ => {
                best.insert(r.coeffs.clone(), r);
            }
        }
    }
    best.into_values().collect()
}

fn normalize_row_by(row: &FmRow, divisor: &Rat) -> FmRow {
    let inv = divisor.inv().unwrap_or_else(Rat::one);
    FmRow {
        coeffs: row.coeffs.iter().map(|c| c * &inv).collect(),
        rhs: &row.rhs * &inv,
        eq_comb: row.eq_comb.iter().map(|c| c * &inv).collect(),
        ineq_comb: row.ineq_comb.iter().map(|c| c * &inv).collect(),
    }
}

fn combine_rows(u: &FmRow, l: &FmRow, limits: &ShigureLimits) -> Result<FmRow, AlgebraError> {
    let mut coeffs = Vec::with_capacity(u.coeffs.len());
    for (a, b) in u.coeffs.iter().zip(&l.coeffs) {
        let sum = a + b;
        limits.check_coeff(&sum, "rational_halfspace")?;
        coeffs.push(sum);
    }
    let rhs = &u.rhs + &l.rhs;
    limits.check_coeff(&rhs, "rational_halfspace")?;
    let eq_comb: Vec<Rat> = u
        .eq_comb
        .iter()
        .zip(&l.eq_comb)
        .map(|(a, b)| a + b)
        .collect();
    let ineq_comb: Vec<Rat> = u
        .ineq_comb
        .iter()
        .zip(&l.ineq_comb)
        .map(|(a, b)| a + b)
        .collect();
    Ok(FmRow {
        coeffs,
        rhs,
        eq_comb,
        ineq_comb,
    })
}

#[derive(Clone, Copy)]
enum ChoiceStrategy {
    Mid,
    LowerBias(i64),
    UpperBias(i64),
    ShiftCoord(usize, i64),
}

fn back_substitute(
    stage_rows: &[Vec<FmRow>],
    num_vars: usize,
    strat: ChoiceStrategy,
) -> Result<(Vec<Rat>, bool), String> {
    let mut x = vec![Rat::zero(); num_vars];
    let mut has_freedom = false;

    for k in 0..num_vars {
        let mut lb: Option<Rat> = None;
        let mut ub: Option<Rat> = None;
        for row in &stage_rows[k] {
            let ck = &row.coeffs[k];
            let mut rest = Rat::zero();
            for (c, xj) in row.coeffs.iter().zip(&x).take(k) {
                rest = rest + (c * xj);
            }
            let bound = rat_div(&(&row.rhs - &rest), ck).ok_or_else(|| "zero pivot".to_owned())?;
            if rat_is_pos(ck) {
                ub = Some(match ub {
                    Some(cur) if cur <= bound => cur,
                    _ => bound,
                });
            } else {
                lb = Some(match lb {
                    Some(cur) if cur >= bound => cur,
                    _ => bound,
                });
            }
        }
        x[k] = pick_in_interval(lb, ub, k, strat, &mut has_freedom)?;
    }

    Ok((x, has_freedom))
}

fn pick_in_interval(
    lb: Option<Rat>,
    ub: Option<Rat>,
    k: usize,
    strat: ChoiceStrategy,
    has_freedom: &mut bool,
) -> Result<Rat, String> {
    let half =
        Rat::new(BigInt::from(1), BigInt::from(2)).ok_or_else(|| "rat 1/2 invalid".to_owned())?;
    match (lb, ub) {
        (Some(l), Some(u)) => {
            if l > u {
                return Err(format!("empty interval [{l}, {u}] at coordinate {k}"));
            }
            if l == u {
                return Ok(l);
            }
            *has_freedom = true;
            Ok(match strat {
                ChoiceStrategy::Mid => (&l + &u) * half,
                ChoiceStrategy::LowerBias(_) => l,
                ChoiceStrategy::UpperBias(_) => u,
                ChoiceStrategy::ShiftCoord(idx, dir) => {
                    if idx == k {
                        if dir >= 0 { u } else { l }
                    } else {
                        (&l + &u) * half
                    }
                }
            })
        }
        (Some(l), None) => {
            *has_freedom = true;
            let shift = match strat {
                ChoiceStrategy::Mid | ChoiceStrategy::LowerBias(_) => 0,
                ChoiceStrategy::UpperBias(d) => d,
                ChoiceStrategy::ShiftCoord(idx, dir) => {
                    if idx == k && dir > 0 {
                        dir
                    } else {
                        0
                    }
                }
            };
            Ok(l + Rat::from_int(BigInt::from(shift)))
        }
        (None, Some(u)) => {
            *has_freedom = true;
            let shift = match strat {
                ChoiceStrategy::Mid | ChoiceStrategy::UpperBias(_) => 0,
                ChoiceStrategy::LowerBias(d) => d,
                ChoiceStrategy::ShiftCoord(idx, dir) => {
                    if idx == k && dir < 0 {
                        -dir
                    } else {
                        0
                    }
                }
            };
            Ok(u - Rat::from_int(BigInt::from(shift)))
        }
        (None, None) => {
            *has_freedom = true;
            let val = match strat {
                ChoiceStrategy::Mid => 0,
                ChoiceStrategy::LowerBias(d) => -d,
                ChoiceStrategy::UpperBias(d) => d,
                ChoiceStrategy::ShiftCoord(idx, dir) => {
                    if idx == k {
                        dir
                    } else {
                        0
                    }
                }
            };
            Ok(Rat::from_int(BigInt::from(val)))
        }
    }
}

fn verify_point_satisfies(
    x: &[Rat],
    eq_rows: &[HalfspaceConstraint],
    ineq_rows: &[HalfspaceConstraint],
) -> bool {
    for c in eq_rows {
        let val = rat_dot(&c.coeffs, x);
        if val != c.rhs {
            return false;
        }
    }
    for c in ineq_rows {
        let val = rat_dot(&c.coeffs, x);
        if val > c.rhs {
            return false;
        }
    }
    true
}

fn build_infeasible_outcome(
    row: &FmRow,
    eq_rows: &[HalfspaceConstraint],
    ineq_rows: &[HalfspaceConstraint],
    control: &Control,
    limits: &ShigureLimits,
) -> Result<HalfspaceOutcome, AlgebraError> {
    let mut cert = finalize_farkas_only(row, eq_rows, ineq_rows);
    if eq_rows.len() + ineq_rows.len() <= 32 {
        cert.iis_labels =
            compute_simple_iis(eq_rows, ineq_rows, limits, control).map_err(|sig| {
                AlgebraError::Cancelled {
                    signal: sig,
                    detail: "halfspace IIS extraction cancelled".to_owned(),
                }
            })?;
    }
    Ok(HalfspaceOutcome::Infeasible { certificate: cert })
}

fn finalize_farkas_only(
    row: &FmRow,
    eq_rows: &[HalfspaceConstraint],
    ineq_rows: &[HalfspaceConstraint],
) -> FarkasCertificate {
    let mut eq_multipliers = Vec::new();
    for (i, mult) in row.eq_comb.iter().enumerate() {
        if !mult.is_zero() {
            eq_multipliers.push((eq_rows[i].label.clone(), mult.clone()));
        }
    }
    let mut ineq_multipliers = Vec::new();
    let mut all_nonneg = true;
    for (j, mult) in row.ineq_comb.iter().enumerate() {
        if mult.is_negative() {
            all_nonneg = false;
        }
        if !mult.is_zero() {
            ineq_multipliers.push((ineq_rows[j].label.clone(), mult.clone()));
        }
    }

    let num_vars = eq_rows
        .first()
        .or_else(|| ineq_rows.first())
        .map_or(0, |c| c.coeffs.len());
    let mut lhs_sum = vec![Rat::zero(); num_vars];
    let mut rhs_sum = Rat::zero();
    for (i, mult) in row.eq_comb.iter().enumerate() {
        for (acc, a) in lhs_sum.iter_mut().zip(&eq_rows[i].coeffs) {
            *acc = acc.clone() + (mult * a);
        }
        rhs_sum = rhs_sum + (mult * &eq_rows[i].rhs);
    }
    for (j, mult) in row.ineq_comb.iter().enumerate() {
        for (acc, a) in lhs_sum.iter_mut().zip(&ineq_rows[j].coeffs) {
            *acc = acc.clone() + (mult * a);
        }
        rhs_sum = rhs_sum + (mult * &ineq_rows[j].rhs);
    }

    let verified = all_nonneg && lhs_sum.iter().all(|v| v.is_zero()) && rhs_sum.is_negative();
    let mut iis_labels: Vec<String> = eq_multipliers
        .iter()
        .map(|(l, _)| l.clone())
        .chain(ineq_multipliers.iter().map(|(l, _)| l.clone()))
        .collect();
    iis_labels.sort();
    iis_labels.dedup();

    FarkasCertificate {
        eq_multipliers,
        ineq_multipliers,
        rhs_sum,
        iis_labels,
        verified,
    }
}

fn compute_simple_iis(
    eq_rows: &[HalfspaceConstraint],
    ineq_rows: &[HalfspaceConstraint],
    limits: &ShigureLimits,
    control: &Control,
) -> Result<Vec<String>, Signal> {
    let mut eq_keep = vec![true; eq_rows.len()];
    let mut ineq_keep = vec![true; ineq_rows.len()];
    let num_vars = eq_rows
        .first()
        .or_else(|| ineq_rows.first())
        .map_or(0, |c| c.coeffs.len());

    for i in 0..eq_rows.len() {
        control.checkpoint(Checkpoint::Work)?;
        eq_keep[i] = false;
        let sub_eq: Vec<HalfspaceConstraint> = eq_rows
            .iter()
            .enumerate()
            .filter(|(idx, _)| eq_keep[*idx])
            .map(|(_, c)| c.clone())
            .collect();
        let sub_ineq: Vec<HalfspaceConstraint> = ineq_rows
            .iter()
            .enumerate()
            .filter(|(idx, _)| ineq_keep[*idx])
            .map(|(_, c)| c.clone())
            .collect();
        if !matches!(
            quick_infeasible(num_vars, &sub_eq, &sub_ineq, limits, control)?,
            Some(true)
        ) {
            eq_keep[i] = true;
        }
    }
    for j in 0..ineq_rows.len() {
        control.checkpoint(Checkpoint::Work)?;
        ineq_keep[j] = false;
        let sub_eq: Vec<HalfspaceConstraint> = eq_rows
            .iter()
            .enumerate()
            .filter(|(idx, _)| eq_keep[*idx])
            .map(|(_, c)| c.clone())
            .collect();
        let sub_ineq: Vec<HalfspaceConstraint> = ineq_rows
            .iter()
            .enumerate()
            .filter(|(idx, _)| ineq_keep[*idx])
            .map(|(_, c)| c.clone())
            .collect();
        if !matches!(
            quick_infeasible(num_vars, &sub_eq, &sub_ineq, limits, control)?,
            Some(true)
        ) {
            ineq_keep[j] = true;
        }
    }

    let mut out = Vec::new();
    for (i, keep) in eq_keep.iter().enumerate() {
        if *keep {
            out.push(eq_rows[i].label.clone());
        }
    }
    for (j, keep) in ineq_keep.iter().enumerate() {
        if *keep {
            out.push(ineq_rows[j].label.clone());
        }
    }
    out.sort();
    out.dedup();
    Ok(out)
}

fn quick_infeasible(
    num_vars: usize,
    eq_rows: &[HalfspaceConstraint],
    ineq_rows: &[HalfspaceConstraint],
    limits: &ShigureLimits,
    control: &Control,
) -> Result<Option<bool>, Signal> {
    if eq_rows.is_empty() && ineq_rows.is_empty() {
        return Ok(Some(false));
    }
    let mut rows = Vec::new();
    for c in eq_rows {
        rows.push(FmRow {
            coeffs: c.coeffs.clone(),
            rhs: c.rhs.clone(),
            eq_comb: vec![],
            ineq_comb: vec![],
        });
        rows.push(FmRow {
            coeffs: c.coeffs.iter().map(|v| -v.clone()).collect(),
            rhs: -c.rhs.clone(),
            eq_comb: vec![],
            ineq_comb: vec![],
        });
    }
    for c in ineq_rows {
        rows.push(FmRow {
            coeffs: c.coeffs.clone(),
            rhs: c.rhs.clone(),
            eq_comb: vec![],
            ineq_comb: vec![],
        });
    }
    for var_idx in (0..num_vars).rev() {
        control.checkpoint(Checkpoint::Work)?;
        rows = deduplicate_rows(rows);
        for r in &rows {
            if r.coeffs.iter().all(|c| c.is_zero()) && r.rhs.is_negative() {
                return Ok(Some(true));
            }
        }
        let mut next = Vec::new();
        let mut up = Vec::new();
        let mut lo = Vec::new();
        for row in rows {
            let ck = &row.coeffs[var_idx];
            if ck.is_zero() {
                next.push(row);
            } else if rat_is_pos(ck) {
                up.push(normalize_row_by(&row, ck));
            } else {
                let ac = -ck.clone();
                lo.push(normalize_row_by(&row, &ac));
            }
        }
        for u in &up {
            for l in &lo {
                control.checkpoint(Checkpoint::Work)?;
                let Ok(comb) = combine_rows(u, l, limits) else {
                    return Ok(None);
                };
                if comb.coeffs.iter().all(|c| c.is_zero()) && comb.rhs.is_negative() {
                    return Ok(Some(true));
                }
                if !comb.coeffs.iter().all(|c| c.is_zero()) {
                    next.push(comb);
                    if next.len() > 2048 {
                        return Ok(None);
                    }
                }
            }
        }
        rows = next;
    }
    for r in &rows {
        if r.coeffs.iter().all(|c| c.is_zero()) && r.rhs.is_negative() {
            return Ok(Some(true));
        }
    }
    Ok(Some(false))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rat_vec(nums: &[i64]) -> Vec<Rat> {
        nums.iter()
            .map(|&n| Rat::from_int(BigInt::from(n)))
            .collect()
    }

    #[test]
    fn halfspace_feasible_and_infeasible_farkas_iis() {
        let eq_rows = vec![HalfspaceConstraint {
            label: "sum_eq".to_owned(),
            coeffs: rat_vec(&[1, 1]),
            rhs: Rat::from_int(BigInt::from(4)),
        }];
        let ineq_feas = vec![
            HalfspaceConstraint {
                label: "lb_x".to_owned(),
                coeffs: rat_vec(&[-1, 0]),
                rhs: Rat::from_int(BigInt::from(-1)),
            },
            HalfspaceConstraint {
                label: "lb_y".to_owned(),
                coeffs: rat_vec(&[0, -1]),
                rhs: Rat::from_int(BigInt::from(-1)),
            },
        ];
        match solve_rational_halfspace(
            2,
            &eq_rows,
            &ineq_feas,
            4,
            &ShigureLimits::default(),
            &Control::unlimited(),
        )
        .unwrap()
        {
            HalfspaceOutcome::Feasible {
                points, verified, ..
            } => {
                assert!(verified);
                assert!(!points.is_empty());
            }
            other => panic!("expected feasible, got {other:?}"),
        }

        let ineq_infeas = vec![
            HalfspaceConstraint {
                label: "lb_x".to_owned(),
                coeffs: rat_vec(&[-1, 0]),
                rhs: Rat::from_int(BigInt::from(-3)),
            },
            HalfspaceConstraint {
                label: "ub_x".to_owned(),
                coeffs: rat_vec(&[1, 0]),
                rhs: Rat::from_int(BigInt::from(1)),
            },
        ];
        match solve_rational_halfspace(
            2,
            &[],
            &ineq_infeas,
            4,
            &ShigureLimits::default(),
            &Control::unlimited(),
        )
        .unwrap()
        {
            HalfspaceOutcome::Infeasible { certificate } => {
                assert!(certificate.verified);
                assert!(certificate.rhs_sum.is_negative());
                assert!(!certificate.iis_labels.is_empty());
            }
            other => panic!("expected infeasible, got {other:?}"),
        }
    }
}
