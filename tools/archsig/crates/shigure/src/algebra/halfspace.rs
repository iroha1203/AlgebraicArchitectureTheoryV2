//! `Q` 上の厳密有理線形等式＋半空間（`<=`, `>=`, `<`, `>`）ソルバ
//! （RREF 等式前消去 + min-product Fourier–Motzkin + 正スカラー正規化重複排除 + Farkas + IIS）。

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

fn rat_abs(r: &Rat) -> Rat {
    if r.is_negative() {
        -r.clone()
    } else {
        r.clone()
    }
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
    pub strict: bool,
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
    strict: bool,
    eq_comb: Vec<Rat>,
    ineq_comb: Vec<Rat>,
}

struct RrefEqRow {
    pivot_col: usize,
    coeffs: Vec<Rat>,
    rhs: Rat,
    eq_comb: Vec<Rat>,
}

enum EqPreElimResult {
    Consistent {
        pivot_rows: Vec<RrefEqRow>,
        free_vars: Vec<usize>,
    },
    Inconsistent(FmRow),
}

fn pre_eliminate_equalities_rref(
    num_vars: usize,
    eq_rows: &[HalfspaceConstraint],
    n_ineq: usize,
    limits: &ShigureLimits,
    control: &Control,
) -> Result<EqPreElimResult, AlgebraError> {
    let n_eq = eq_rows.len();
    let mut mat: Vec<(Vec<Rat>, Rat, Vec<Rat>)> = Vec::with_capacity(n_eq);
    for (i, c) in eq_rows.iter().enumerate() {
        if c.coeffs.len() != num_vars {
            return Err(AlgebraError::ArityMismatch {
                expected: num_vars,
                actual: c.coeffs.len(),
            });
        }
        let mut comb = vec![Rat::zero(); n_eq];
        comb[i] = Rat::one();
        mat.push((c.coeffs.clone(), c.rhs.clone(), comb));
    }

    let mut pivot_row_idx = 0usize;
    let mut pivot_cols: Vec<(usize, usize)> = Vec::new();
    let mut is_pivot_col = vec![false; num_vars];

    for col in 0..num_vars {
        if pivot_row_idx >= mat.len() {
            break;
        }
        if let Err(sig) = control.checkpoint(Checkpoint::Work) {
            return Err(AlgebraError::Cancelled {
                signal: sig,
                detail: "halfspace equality RREF cancelled".to_owned(),
            });
        }
        let Some(found) = (pivot_row_idx..mat.len()).find(|&r| !mat[r].0[col].is_zero()) else {
            continue;
        };
        mat.swap(pivot_row_idx, found);
        let pivot_val = mat[pivot_row_idx].0[col].clone();
        let inv_piv = pivot_val.inv().ok_or_else(|| AlgebraError::OutOfScope {
            detail: "zero pivot in equality RREF".to_owned(),
        })?;
        for v in &mut mat[pivot_row_idx].0 {
            *v = v.clone() * inv_piv.clone();
            limits.check_coeff(v, "rational_halfspace_rref")?;
        }
        mat[pivot_row_idx].1 = mat[pivot_row_idx].1.clone() * inv_piv.clone();
        limits.check_coeff(&mat[pivot_row_idx].1, "rational_halfspace_rref")?;
        for v in &mut mat[pivot_row_idx].2 {
            *v = v.clone() * inv_piv.clone();
            limits.check_coeff(v, "rational_halfspace_rref")?;
        }

        let (piv_coeffs, piv_rhs, piv_comb) = mat[pivot_row_idx].clone();
        for (r, row) in mat.iter_mut().enumerate() {
            if r == pivot_row_idx {
                continue;
            }
            let factor = row.0[col].clone();
            if factor.is_zero() {
                continue;
            }
            for (dst, src) in row.0.iter_mut().zip(&piv_coeffs) {
                if !src.is_zero() {
                    *dst = dst.clone() - &factor * src;
                    limits.check_coeff(dst, "rational_halfspace_rref")?;
                }
            }
            if !piv_rhs.is_zero() {
                row.1 = row.1.clone() - &factor * &piv_rhs;
                limits.check_coeff(&row.1, "rational_halfspace_rref")?;
            }
            for (dst, src) in row.2.iter_mut().zip(&piv_comb) {
                if !src.is_zero() {
                    *dst = dst.clone() - &factor * src;
                    limits.check_coeff(dst, "rational_halfspace_rref")?;
                }
            }
        }
        pivot_cols.push((pivot_row_idx, col));
        is_pivot_col[col] = true;
        pivot_row_idx += 1;
    }

    // 矛盾する 0 == b (b != 0) 行の検出（eq_comb の符号を調整して 0 <= -|b| < 0 の Farkas 証跡にする）
    for (coeffs, rhs, comb) in &mat {
        if coeffs.iter().all(|c| c.is_zero()) && !rhs.is_zero() {
            let (adj_rhs, adj_comb) = if rat_is_pos(rhs) {
                (-rhs.clone(), comb.iter().map(|v| -v.clone()).collect())
            } else {
                (rhs.clone(), comb.clone())
            };
            return Ok(EqPreElimResult::Inconsistent(FmRow {
                coeffs: vec![Rat::zero(); num_vars],
                rhs: adj_rhs,
                strict: false,
                eq_comb: adj_comb,
                ineq_comb: vec![Rat::zero(); n_ineq],
            }));
        }
    }

    let pivot_rows: Vec<RrefEqRow> = pivot_cols
        .into_iter()
        .map(|(r, col)| {
            let (coeffs, rhs, eq_comb) = mat[r].clone();
            RrefEqRow {
                pivot_col: col,
                coeffs,
                rhs,
                eq_comb,
            }
        })
        .collect();
    let free_vars: Vec<usize> = (0..num_vars).filter(|&c| !is_pivot_col[c]).collect();

    Ok(EqPreElimResult::Consistent {
        pivot_rows,
        free_vars,
    })
}

fn is_row_infeasible_zero(r: &FmRow) -> bool {
    r.coeffs.iter().all(|c| c.is_zero()) && (r.rhs.is_negative() || (r.strict && r.rhs.is_zero()))
}

/// `Q` 上の線形等式系＋不等式系（`<=` / `<`）を RREF 前消去＋min-product Fourier–Motzkin で解き、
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

    // 1. 等式制約を RREF で前消去（Farkas / IIS 用の乗数 eq_comb を厳密保持）
    let (pivot_rows, free_vars) =
        match pre_eliminate_equalities_rref(num_vars, eq_rows, n_ineq, limits, control)? {
            EqPreElimResult::Inconsistent(infeas_row) => {
                return build_infeasible_outcome(&infeas_row, eq_rows, ineq_rows, control, limits);
            }
            EqPreElimResult::Consistent {
                pivot_rows,
                free_vars,
            } => (pivot_rows, free_vars),
        };

    // 2. 不等式からピボット変数を消去し、自由変数のみへ射影する
    let mut rows: Vec<FmRow> = Vec::with_capacity(n_ineq);
    for (j, c) in ineq_rows.iter().enumerate() {
        if c.coeffs.len() != num_vars {
            return Err(AlgebraError::ArityMismatch {
                expected: num_vars,
                actual: c.coeffs.len(),
            });
        }
        let mut coeffs = c.coeffs.clone();
        let mut rhs = c.rhs.clone();
        let mut eq_comb = vec![Rat::zero(); n_eq];
        let mut ineq_comb = vec![Rat::zero(); n_ineq];
        ineq_comb[j] = Rat::one();

        for pr in &pivot_rows {
            let factor = coeffs[pr.pivot_col].clone();
            if factor.is_zero() {
                continue;
            }
            for (dst, src) in coeffs.iter_mut().zip(&pr.coeffs) {
                if !src.is_zero() {
                    *dst = dst.clone() - &factor * src;
                    limits.check_coeff(dst, "rational_halfspace_subst")?;
                }
            }
            if !pr.rhs.is_zero() {
                rhs = rhs - &factor * &pr.rhs;
                limits.check_coeff(&rhs, "rational_halfspace_subst")?;
            }
            for (dst, src) in eq_comb.iter_mut().zip(&pr.eq_comb) {
                if !src.is_zero() {
                    *dst = dst.clone() - &factor * src;
                    limits.check_coeff(dst, "rational_halfspace_subst")?;
                }
            }
        }
        let row = FmRow {
            coeffs,
            rhs,
            strict: c.strict,
            eq_comb,
            ineq_comb,
        };
        if is_row_infeasible_zero(&row) {
            return build_infeasible_outcome(&row, eq_rows, ineq_rows, control, limits);
        }
        if !row.coeffs.iter().all(|v| v.is_zero()) {
            rows.push(row);
        }
    }

    // 3. 自由変数に対して min-product 消去順＋正スカラー正規化重複排除で Fourier–Motzkin 消去
    let mut remaining_free = free_vars;
    let mut elim_order: Vec<usize> = Vec::with_capacity(remaining_free.len());
    let mut stage_rows: Vec<Vec<FmRow>> = Vec::with_capacity(remaining_free.len());
    let max_fm_rows = limits.max_enum_points;

    while !remaining_free.is_empty() {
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
        if rows.len() > max_fm_rows {
            return Err(AlgebraError::ResourceLimitExceeded {
                limit_name: "max_enum_points".to_owned(),
                limit: max_fm_rows as u64,
                observed: rows.len() as u64,
                detail: format!(
                    "Fourier-Motzkin intermediate row count {} exceeds max_enum_points={max_fm_rows}",
                    rows.len()
                ),
            });
        }

        // min-product (uppers * lowers) 最小となる自由変数を選択（同率は小さい var_idx）
        let mut best_pos = 0usize;
        let mut best_prod = usize::MAX;
        let mut best_total = usize::MAX;
        for (pos, &v_idx) in remaining_free.iter().enumerate() {
            let mut n_up = 0usize;
            let mut n_lo = 0usize;
            for r in &rows {
                let ck = &r.coeffs[v_idx];
                if rat_is_pos(ck) {
                    n_up += 1;
                } else if ck.is_negative() {
                    n_lo += 1;
                }
            }
            let prod = n_up.saturating_mul(n_lo);
            let tot = n_up + n_lo;
            if prod < best_prod || (prod == best_prod && tot < best_total) {
                best_prod = prod;
                best_total = tot;
                best_pos = pos;
            }
        }
        let var_idx = remaining_free.remove(best_pos);
        elim_order.push(var_idx);

        let mut next_rows = Vec::new();
        let mut uppers = Vec::new();
        let mut lowers = Vec::new();
        let mut active_stage = Vec::new();

        for row in rows {
            let coeff = &row.coeffs[var_idx];
            if coeff.is_zero() {
                next_rows.push(row);
            } else {
                active_stage.push(row.clone());
                if rat_is_pos(coeff) {
                    uppers.push(normalize_row_by(&row, coeff));
                } else {
                    let abs_c = -coeff.clone();
                    lowers.push(normalize_row_by(&row, &abs_c));
                }
            }
        }
        stage_rows.push(active_stage);

        for u in &uppers {
            for l in &lowers {
                if let Err(sig) = control.checkpoint(Checkpoint::Work) {
                    return Err(AlgebraError::Cancelled {
                        signal: sig,
                        detail: "halfspace pair elimination cancelled".to_owned(),
                    });
                }
                let combined = combine_rows(u, l, limits)?;
                if is_row_infeasible_zero(&combined) {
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
    let (first, has_freedom) = back_substitute_ordered(
        &elim_order,
        &stage_rows,
        &pivot_rows,
        num_vars,
        ChoiceStrategy::Mid,
    )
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
            if let Ok((cand, _)) =
                back_substitute_ordered(&elim_order, &stage_rows, &pivot_rows, num_vars, strat)
                && !points.iter().any(|p| p == &cand)
                && verify_point_satisfies(&cand, eq_rows, ineq_rows)
            {
                points.push(cand);
            }
        }
        for &k in &elim_order {
            if points.len() >= max_candidates {
                break;
            }
            if let Ok((cand, _)) = back_substitute_ordered(
                &elim_order,
                &stage_rows,
                &pivot_rows,
                num_vars,
                ChoiceStrategy::ShiftCoord(k, 1),
            ) && !points.iter().any(|p| p == &cand)
                && verify_point_satisfies(&cand, eq_rows, ineq_rows)
            {
                points.push(cand);
            }
            if points.len() >= max_candidates {
                break;
            }
            if let Ok((cand, _)) = back_substitute_ordered(
                &elim_order,
                &stage_rows,
                &pivot_rows,
                num_vars,
                ChoiceStrategy::ShiftCoord(k, -1),
            ) && !points.iter().any(|p| p == &cand)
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
        if is_row_infeasible_zero(r) {
            return build_infeasible_outcome(r, eq_rows, ineq_rows, control, limits).map(Some);
        }
    }
    Ok(None)
}

/// 正スカラー正規化（先頭非零係数の絶対値で除算）による重複排除。
/// 同一方向ベクトルではより厳しい（小さい `rhs`、同値なら `strict = true` 優先）行を残す。
fn deduplicate_rows(rows: Vec<FmRow>) -> Vec<FmRow> {
    let mut best: BTreeMap<Vec<Rat>, FmRow> = BTreeMap::new();
    for r in rows {
        let norm_r = match r.coeffs.iter().find(|c| !c.is_zero()) {
            Some(first_nz) => {
                let scale = rat_abs(first_nz);
                normalize_row_by(&r, &scale)
            }
            None => r,
        };
        let keep_new = match best.get(&norm_r.coeffs) {
            None => true,
            Some(prev) => {
                norm_r.rhs < prev.rhs || (norm_r.rhs == prev.rhs && norm_r.strict && !prev.strict)
            }
        };
        if keep_new {
            best.insert(norm_r.coeffs.clone(), norm_r);
        }
    }
    best.into_values().collect()
}

fn normalize_row_by(row: &FmRow, divisor: &Rat) -> FmRow {
    let inv = divisor.inv().unwrap_or_else(Rat::one);
    FmRow {
        coeffs: row.coeffs.iter().map(|c| c * &inv).collect(),
        rhs: &row.rhs * &inv,
        strict: row.strict,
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
    let mut eq_comb = Vec::with_capacity(u.eq_comb.len());
    for (a, b) in u.eq_comb.iter().zip(&l.eq_comb) {
        let sum = a + b;
        limits.check_coeff(&sum, "rational_halfspace")?;
        eq_comb.push(sum);
    }
    let mut ineq_comb = Vec::with_capacity(u.ineq_comb.len());
    for (a, b) in u.ineq_comb.iter().zip(&l.ineq_comb) {
        let sum = a + b;
        limits.check_coeff(&sum, "rational_halfspace")?;
        ineq_comb.push(sum);
    }
    Ok(FmRow {
        coeffs,
        rhs,
        strict: u.strict || l.strict,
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

fn back_substitute_ordered(
    elim_order: &[usize],
    stage_rows: &[Vec<FmRow>],
    pivot_rows: &[RrefEqRow],
    num_vars: usize,
    strat: ChoiceStrategy,
) -> Result<(Vec<Rat>, bool), String> {
    let mut x = vec![Rat::zero(); num_vars];
    let mut assigned = vec![false; num_vars];
    let mut has_freedom = false;

    // 消去の逆順に自由変数を復元する
    for step in (0..elim_order.len()).rev() {
        let k = elim_order[step];
        let mut lb: Option<(Rat, bool)> = None;
        let mut ub: Option<(Rat, bool)> = None;
        for row in &stage_rows[step] {
            let ck = &row.coeffs[k];
            let mut rest = Rat::zero();
            for j in 0..num_vars {
                if j != k && assigned[j] && !row.coeffs[j].is_zero() {
                    rest = rest + (&row.coeffs[j] * &x[j]);
                }
            }
            let bound = rat_div(&(&row.rhs - &rest), ck).ok_or_else(|| "zero pivot".to_owned())?;
            if rat_is_pos(ck) {
                ub = Some(match ub {
                    Some((cur, cur_s))
                        if cur < bound || (cur == bound && (cur_s || !row.strict)) =>
                    {
                        (cur, cur_s)
                    }
                    _ => (bound, row.strict),
                });
            } else {
                lb = Some(match lb {
                    Some((cur, cur_s))
                        if cur > bound || (cur == bound && (cur_s || !row.strict)) =>
                    {
                        (cur, cur_s)
                    }
                    _ => (bound, row.strict),
                });
            }
        }
        x[k] = pick_in_interval(lb, ub, k, strat, &mut has_freedom)?;
        assigned[k] = true;
    }

    // RREF ピボット変数を自由変数の値から一意復元する
    for pr in pivot_rows {
        let mut val = pr.rhs.clone();
        for j in 0..num_vars {
            if j != pr.pivot_col && !pr.coeffs[j].is_zero() {
                val = val - (&pr.coeffs[j] * &x[j]);
            }
        }
        x[pr.pivot_col] = val;
        assigned[pr.pivot_col] = true;
    }

    Ok((x, has_freedom))
}

fn pick_in_interval(
    lb: Option<(Rat, bool)>,
    ub: Option<(Rat, bool)>,
    k: usize,
    strat: ChoiceStrategy,
    has_freedom: &mut bool,
) -> Result<Rat, String> {
    let half =
        Rat::new(BigInt::from(1), BigInt::from(2)).ok_or_else(|| "rat 1/2 invalid".to_owned())?;
    let quarter =
        Rat::new(BigInt::from(1), BigInt::from(4)).ok_or_else(|| "rat 1/4 invalid".to_owned())?;
    let three_quarters =
        Rat::new(BigInt::from(3), BigInt::from(4)).ok_or_else(|| "rat 3/4 invalid".to_owned())?;
    match (lb, ub) {
        (Some((l, ls)), Some((u, us))) => {
            if l > u || (l == u && (ls || us)) {
                return Err(format!("empty interval [{l}, {u}] at coordinate {k}"));
            }
            if l == u {
                return Ok(l);
            }
            *has_freedom = true;
            let low_pick = if ls {
                &l * &three_quarters + &u * &quarter
            } else {
                l.clone()
            };
            let high_pick = if us {
                &l * &quarter + &u * &three_quarters
            } else {
                u.clone()
            };
            let mid = (&l + &u) * half;
            Ok(match strat {
                ChoiceStrategy::Mid => mid,
                ChoiceStrategy::LowerBias(_) => low_pick,
                ChoiceStrategy::UpperBias(_) => high_pick,
                ChoiceStrategy::ShiftCoord(idx, dir) => {
                    if idx == k {
                        if dir >= 0 { high_pick } else { low_pick }
                    } else {
                        mid
                    }
                }
            })
        }
        (Some((l, ls)), None) => {
            *has_freedom = true;
            let min_shift = if ls { 1 } else { 0 };
            let shift = match strat {
                ChoiceStrategy::Mid | ChoiceStrategy::LowerBias(_) => min_shift,
                ChoiceStrategy::UpperBias(d) => d.max(min_shift),
                ChoiceStrategy::ShiftCoord(idx, dir) => {
                    if idx == k && dir > min_shift {
                        dir
                    } else {
                        min_shift
                    }
                }
            };
            Ok(l + Rat::from_int(BigInt::from(shift)))
        }
        (None, Some((u, us))) => {
            *has_freedom = true;
            let min_shift = if us { 1 } else { 0 };
            let shift = match strat {
                ChoiceStrategy::Mid | ChoiceStrategy::UpperBias(_) => min_shift,
                ChoiceStrategy::LowerBias(d) => d.max(min_shift),
                ChoiceStrategy::ShiftCoord(idx, dir) => {
                    if idx == k && -dir > min_shift {
                        -dir
                    } else {
                        min_shift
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
        if c.strict {
            if val >= c.rhs {
                return false;
            }
        } else if val > c.rhs {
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
    let mut any_strict_pos = false;
    for (j, mult) in row.ineq_comb.iter().enumerate() {
        if mult.is_negative() {
            all_nonneg = false;
        }
        if !mult.is_zero() {
            if ineq_rows[j].strict && rat_is_pos(mult) {
                any_strict_pos = true;
            }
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

    let rhs_contradicts = rhs_sum.is_negative() || (any_strict_pos && rhs_sum.is_zero());
    let verified = all_nonneg && lhs_sum.iter().all(|v| v.is_zero()) && rhs_contradicts;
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
    let (pivot_rows, mut remaining_free) =
        match pre_eliminate_equalities_rref(num_vars, eq_rows, ineq_rows.len(), limits, control) {
            Ok(EqPreElimResult::Inconsistent(_)) => return Ok(Some(true)),
            Ok(EqPreElimResult::Consistent {
                pivot_rows,
                free_vars,
            }) => (pivot_rows, free_vars),
            Err(AlgebraError::Cancelled { signal, .. }) => return Err(signal),
            Err(_) => return Ok(None),
        };

    let mut rows = Vec::new();
    for c in ineq_rows {
        let mut coeffs = c.coeffs.clone();
        let mut rhs = c.rhs.clone();
        for pr in &pivot_rows {
            let factor = coeffs[pr.pivot_col].clone();
            if factor.is_zero() {
                continue;
            }
            for (dst, src) in coeffs.iter_mut().zip(&pr.coeffs) {
                if !src.is_zero() {
                    *dst = dst.clone() - &factor * src;
                }
            }
            if !pr.rhs.is_zero() {
                rhs = rhs - &factor * &pr.rhs;
            }
        }
        let row = FmRow {
            coeffs,
            rhs,
            strict: c.strict,
            eq_comb: vec![],
            ineq_comb: vec![],
        };
        if is_row_infeasible_zero(&row) {
            return Ok(Some(true));
        }
        if !row.coeffs.iter().all(|v| v.is_zero()) {
            rows.push(row);
        }
    }

    while !remaining_free.is_empty() {
        control.checkpoint(Checkpoint::Work)?;
        rows = deduplicate_rows(rows);
        for r in &rows {
            if is_row_infeasible_zero(r) {
                return Ok(Some(true));
            }
        }
        let mut best_pos = 0usize;
        let mut best_prod = usize::MAX;
        for (pos, &v_idx) in remaining_free.iter().enumerate() {
            let mut n_up = 0usize;
            let mut n_lo = 0usize;
            for r in &rows {
                let ck = &r.coeffs[v_idx];
                if rat_is_pos(ck) {
                    n_up += 1;
                } else if ck.is_negative() {
                    n_lo += 1;
                }
            }
            let prod = n_up.saturating_mul(n_lo);
            if prod < best_prod {
                best_prod = prod;
                best_pos = pos;
            }
        }
        let var_idx = remaining_free.remove(best_pos);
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
                if is_row_infeasible_zero(&comb) {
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
        if is_row_infeasible_zero(r) {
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
            strict: false,
        }];
        let ineq_feas = vec![
            HalfspaceConstraint {
                label: "lb_x".to_owned(),
                coeffs: rat_vec(&[-1, 0]),
                rhs: Rat::from_int(BigInt::from(-1)),
                strict: false,
            },
            HalfspaceConstraint {
                label: "lb_y".to_owned(),
                coeffs: rat_vec(&[0, -1]),
                rhs: Rat::from_int(BigInt::from(-1)),
                strict: false,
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
                strict: false,
            },
            HalfspaceConstraint {
                label: "ub_x".to_owned(),
                coeffs: rat_vec(&[1, 0]),
                rhs: Rat::from_int(BigInt::from(1)),
                strict: false,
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

    #[test]
    fn halfspace_strict_inequality_feasible_and_boundary_infeasible() {
        // 1 < x < 2 and x + y == 5 => feasible with strict verification
        let eq_rows = vec![HalfspaceConstraint {
            label: "sum".to_owned(),
            coeffs: rat_vec(&[1, 1]),
            rhs: Rat::from_int(BigInt::from(5)),
            strict: false,
        }];
        let ineq_open = vec![
            HalfspaceConstraint {
                label: "gt1".to_owned(),
                coeffs: rat_vec(&[-1, 0]),
                rhs: Rat::from_int(BigInt::from(-1)),
                strict: true,
            },
            HalfspaceConstraint {
                label: "lt2".to_owned(),
                coeffs: rat_vec(&[1, 0]),
                rhs: Rat::from_int(BigInt::from(2)),
                strict: true,
            },
        ];
        match solve_rational_halfspace(
            2,
            &eq_rows,
            &ineq_open,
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
                for p in &points {
                    assert!(p[0] > Rat::from_int(BigInt::from(1)));
                    assert!(p[0] < Rat::from_int(BigInt::from(2)));
                    assert_eq!(&p[0] + &p[1], Rat::from_int(BigInt::from(5)));
                }
            }
            other => panic!("expected feasible strict open interval, got {other:?}"),
        }

        // x <= 1 and x > 1 (i.e. -x < -1) => infeasible with verified strict Farkas certificate (rhs_sum == 0)
        let ineq_tight_infeas = vec![
            HalfspaceConstraint {
                label: "le1".to_owned(),
                coeffs: rat_vec(&[1, 0]),
                rhs: Rat::from_int(BigInt::from(1)),
                strict: false,
            },
            HalfspaceConstraint {
                label: "gt1".to_owned(),
                coeffs: rat_vec(&[-1, 0]),
                rhs: Rat::from_int(BigInt::from(-1)),
                strict: true,
            },
        ];
        match solve_rational_halfspace(
            2,
            &[],
            &ineq_tight_infeas,
            4,
            &ShigureLimits::default(),
            &Control::unlimited(),
        )
        .unwrap()
        {
            HalfspaceOutcome::Infeasible { certificate } => {
                assert!(certificate.verified, "cert={certificate:?}");
                assert_eq!(certificate.rhs_sum, Rat::zero());
                assert_eq!(
                    certificate.iis_labels,
                    vec!["gt1".to_owned(), "le1".to_owned()]
                );
            }
            other => panic!("expected infeasible for x<=1 && x>1, got {other:?}"),
        }
    }

    #[test]
    fn halfspace_rref_pre_elim_handles_many_equalities_fast_with_farkas() {
        // 8 equality equations + 2 inequalities: RREF reduces 10 vars -> 2 free vars cleanly
        let mut eq_rows = Vec::new();
        for i in 0..8 {
            let mut coeffs = vec![Rat::zero(); 10];
            coeffs[i] = Rat::one();
            coeffs[i + 1] = -Rat::one();
            eq_rows.push(HalfspaceConstraint {
                label: format!("chain_{i}"),
                coeffs,
                rhs: Rat::from_int(BigInt::from(1)),
                strict: false,
            });
        }
        // x0 - x8 == 8; add x0 <= 5 and x8 >= 0 => x8 = x0 - 8 <= -3, contradicts x8 >= 0
        let mut c_ub = vec![Rat::zero(); 10];
        c_ub[0] = Rat::one();
        let mut c_lb = vec![Rat::zero(); 10];
        c_lb[8] = -Rat::one();
        let ineq_rows = vec![
            HalfspaceConstraint {
                label: "ub_x0".to_owned(),
                coeffs: c_ub,
                rhs: Rat::from_int(BigInt::from(5)),
                strict: false,
            },
            HalfspaceConstraint {
                label: "lb_x8".to_owned(),
                coeffs: c_lb,
                rhs: Rat::zero(),
                strict: false,
            },
        ];
        match solve_rational_halfspace(
            10,
            &eq_rows,
            &ineq_rows,
            4,
            &ShigureLimits::default(),
            &Control::unlimited(),
        )
        .unwrap()
        {
            HalfspaceOutcome::Infeasible { certificate } => {
                assert!(certificate.verified, "cert={certificate:?}");
                assert!(certificate.rhs_sum.is_negative());
                assert_eq!(certificate.eq_multipliers.len(), 8);
            }
            other => panic!("expected infeasible chain, got {other:?}"),
        }
    }
}
