//! 2 つの多項式族 / アフィン解空間の同値判定（体上 Gröbner 相互所属・RREF/SNF 比較・Z 構文同型）。

use crate::ShigureLimits;
use crate::algebra::MonomialOrder;
use crate::algebra::artin::{AffineSolutionField, rref_field, solve_affine_field};
use crate::algebra::groebner_field::GroebnerBasisField;
use crate::algebra::linear::{AffineSolutionZ, solve_affine_z};
use crate::algebra::poly::{AlgebraError, Poly, VarOrder};
use crate::algebra::scalar::RingCoeff;
use crate::algebra::syzygy::FieldCoeff;
use num_bigint::BigInt;
use num_traits::Zero;
use std::collections::BTreeSet;
use std::fmt::{Display, Write as _};

/// 2 つの線形・アフィン連立系のペア（粗視点 vs 精視点の比較入力）。
pub struct AffineSpacePair<'a, C> {
    pub coarse_matrix: &'a [Vec<C>],
    pub coarse_rhs: &'a [C],
    pub fine_matrix: &'a [Vec<C>],
    pub fine_rhs: &'a [C],
    pub num_vars: usize,
}

/// 2 つの解空間の不一致種別。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SpaceDiffKind {
    CoarseAndFineSpacesDiffer,
    CoarseUnsatFineSat,
    CoarseSatFineUnsat,
}

/// アフィン解空間比較の純粋結果。
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SpaceEquivOutcome<C> {
    Equivalent,
    Differ {
        kind: SpaceDiffKind,
        witness: Option<Vec<C>>,
    },
}

/// 体（`Q` / `Fp`）上の非線形多項式族が相互のイデアル所属により同一イデアルを生成するか判定する。
pub fn compare_nonlinear_field_ideals<C: FieldCoeff>(
    cp: &[Poly<C>],
    fp: &[Poly<C>],
    var_order: &VarOrder,
    zero_coeff: &C,
    limits: &ShigureLimits,
) -> Result<bool, AlgebraError> {
    let gb_c = GroebnerBasisField::compute_with_limits(
        cp,
        var_order.clone(),
        MonomialOrder::Grevlex,
        zero_coeff.clone(),
        limits,
    )?;
    let gb_f = GroebnerBasisField::compute_with_limits(
        fp,
        var_order.clone(),
        MonomialOrder::Grevlex,
        zero_coeff.clone(),
        limits,
    )?;
    for g in fp {
        let m = gb_c.membership_with_limits(g, limits)?;
        if !(m.is_member && m.verified) {
            return Ok(false);
        }
    }
    for g in cp {
        let m = gb_f.membership_with_limits(g, limits)?;
        if !(m.is_member && m.verified) {
            return Ok(false);
        }
    }
    Ok(true)
}

/// 主係数符号正規化した `Poly<BigInt>` の正規構文キーを返す。
pub fn canonical_poly_key_z(poly: &Poly<BigInt>) -> String {
    let Some((_, lead)) = poly.terms().iter().next_back() else {
        return String::new();
    };
    let flip = *lead < BigInt::zero();
    let mut s = String::new();
    for (m, c) in poly.terms() {
        let norm = if flip { -c } else { c.clone() };
        let _ = write!(&mut s, "{:?}:{norm};", m.exps());
    }
    s
}

/// `Z` 上の非線形多項式集合が正規化構文同型で一致するか判定する。
pub fn compare_nonlinear_z_sets_equivalent(cz: &[Poly<BigInt>], fz: &[Poly<BigInt>]) -> bool {
    let c_set: BTreeSet<String> = cz.iter().map(canonical_poly_key_z).collect();
    let f_set: BTreeSet<String> = fz.iter().map(canonical_poly_key_z).collect();
    c_set == f_set
}

fn find_diff_pt_ring<C: RingCoeff>(
    part: &[C],
    ker: &[Vec<C>],
    other_aug: &[Vec<C>],
    n: usize,
    zero: &C,
) -> Option<Vec<C>> {
    let satisfies = |pt: &[C]| -> bool {
        other_aug.iter().all(|row| {
            let lhs = row[..n]
                .iter()
                .zip(pt)
                .fold(zero.zero_like(), |acc, (a, x)| acc.add_ref(&a.mul_ref(x)));
            lhs == row[n]
        })
    };
    if !satisfies(part) {
        return Some(part.to_vec());
    }
    for v in ker {
        let cand: Vec<C> = part.iter().zip(v).map(|(a, b)| a.add_ref(b)).collect();
        if !satisfies(&cand) {
            return Some(cand);
        }
    }
    None
}

fn augment_rows_z(m: &[Vec<BigInt>], r: &[BigInt]) -> Vec<Vec<BigInt>> {
    m.iter()
        .zip(r)
        .map(|(row, b)| {
            let mut x = row.clone();
            x.push(b.clone());
            x
        })
        .collect()
}

/// 体上の 2 つのアフィン線形連立系の解空間一致を判定し、不一致時は反例 witness 点を返す。
pub fn compare_affine_field_spaces<C: FieldCoeff + Display>(
    pair: &AffineSpacePair<'_, C>,
    zero: &C,
) -> Result<SpaceEquivOutcome<C>, AlgebraError> {
    let n = pair.num_vars;
    let aug_rref = |m: &[Vec<C>], r: &[C]| -> Result<Vec<Vec<C>>, AlgebraError> {
        let aug: Vec<Vec<C>> = m
            .iter()
            .zip(r)
            .map(|(row, b)| {
                let mut x = row.clone();
                x.push(b.clone());
                x
            })
            .collect();
        let res = rref_field(&aug, n + 1, zero)?;
        Ok(res
            .matrix
            .into_iter()
            .filter(|row| row.iter().any(|c| !c.coeff_is_zero()))
            .collect())
    };
    let crref = aug_rref(pair.coarse_matrix, pair.coarse_rhs)?;
    let frref = aug_rref(pair.fine_matrix, pair.fine_rhs)?;
    let c_sol = solve_affine_field(pair.coarse_matrix, pair.coarse_rhs, n, zero)?;
    let f_sol = solve_affine_field(pair.fine_matrix, pair.fine_rhs, n, zero)?;

    Ok(match (c_sol, f_sol) {
        (
            AffineSolutionField::Consistent {
                particular: cp,
                kernel_basis: ck,
                ..
            },
            AffineSolutionField::Consistent {
                particular: fp,
                kernel_basis: fk,
                ..
            },
        ) => {
            if crref != frref {
                let witness = find_diff_pt_ring(&cp, &ck, &frref, n, zero)
                    .or_else(|| find_diff_pt_ring(&fp, &fk, &crref, n, zero));
                SpaceEquivOutcome::Differ {
                    kind: SpaceDiffKind::CoarseAndFineSpacesDiffer,
                    witness,
                }
            } else {
                SpaceEquivOutcome::Equivalent
            }
        }
        (
            AffineSolutionField::Inconsistent { .. },
            AffineSolutionField::Consistent { particular, .. },
        ) => SpaceEquivOutcome::Differ {
            kind: SpaceDiffKind::CoarseUnsatFineSat,
            witness: Some(particular),
        },
        (
            AffineSolutionField::Consistent { particular, .. },
            AffineSolutionField::Inconsistent { .. },
        ) => SpaceEquivOutcome::Differ {
            kind: SpaceDiffKind::CoarseSatFineUnsat,
            witness: Some(particular),
        },
        _ => SpaceEquivOutcome::Equivalent,
    })
}

/// 整数環 `Z` 上の 2 つのアフィン線形連立系の解集合一致を判定し、不一致時は反例 witness 点を返す。
pub fn compare_affine_z_spaces(
    pair: &AffineSpacePair<'_, BigInt>,
) -> Result<SpaceEquivOutcome<BigInt>, AlgebraError> {
    let n = pair.num_vars;
    let zero_z = BigInt::zero();
    let c_sol = solve_affine_z(pair.coarse_matrix, pair.coarse_rhs, n)?;
    let f_sol = solve_affine_z(pair.fine_matrix, pair.fine_rhs, n)?;

    Ok(match (c_sol, f_sol) {
        (
            AffineSolutionZ::Consistent {
                particular: cp,
                kernel_basis: ck,
                ..
            },
            AffineSolutionZ::Consistent {
                particular: fp,
                kernel_basis: fk,
                ..
            },
        ) => {
            let f_aug = augment_rows_z(pair.fine_matrix, pair.fine_rhs);
            let c_aug = augment_rows_z(pair.coarse_matrix, pair.coarse_rhs);
            if let Some(pt) = find_diff_pt_ring(&cp, &ck, &f_aug, n, &zero_z)
                .or_else(|| find_diff_pt_ring(&fp, &fk, &c_aug, n, &zero_z))
            {
                SpaceEquivOutcome::Differ {
                    kind: SpaceDiffKind::CoarseAndFineSpacesDiffer,
                    witness: Some(pt),
                }
            } else {
                SpaceEquivOutcome::Equivalent
            }
        }
        (AffineSolutionZ::Inconsistent { .. }, AffineSolutionZ::Consistent { particular, .. }) => {
            SpaceEquivOutcome::Differ {
                kind: SpaceDiffKind::CoarseUnsatFineSat,
                witness: Some(particular),
            }
        }
        (AffineSolutionZ::Consistent { particular, .. }, AffineSolutionZ::Inconsistent { .. }) => {
            SpaceEquivOutcome::Differ {
                kind: SpaceDiffKind::CoarseSatFineUnsat,
                witness: Some(particular),
            }
        }
        _ => SpaceEquivOutcome::Equivalent,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::algebra::scalar::Rat;

    #[test]
    fn affine_and_nonlinear_space_comparison() {
        let one = Rat::from_int(BigInt::from(1));
        let two = Rat::from_int(BigInt::from(2));
        let three = Rat::from_int(BigInt::from(3));
        let zero = Rat::zero();

        // 等価系: x + y = 3 と 2x + 2y = 6
        let cm = vec![vec![one.clone(), one.clone()]];
        let cr = vec![three.clone()];
        let fm = vec![vec![two.clone(), two]];
        let fr = vec![Rat::from_int(BigInt::from(6))];
        assert_eq!(
            compare_affine_field_spaces(
                &AffineSpacePair {
                    coarse_matrix: &cm,
                    coarse_rhs: &cr,
                    fine_matrix: &fm,
                    fine_rhs: &fr,
                    num_vars: 2,
                },
                &zero,
            )
            .unwrap(),
            SpaceEquivOutcome::Equivalent
        );

        // 不一致系: x = 1 vs x + y = 3
        let fm2 = vec![vec![one.clone(), zero.clone()]];
        let fr2 = vec![one];
        match compare_affine_field_spaces(
            &AffineSpacePair {
                coarse_matrix: &cm,
                coarse_rhs: &cr,
                fine_matrix: &fm2,
                fine_rhs: &fr2,
                num_vars: 2,
            },
            &zero,
        )
        .unwrap()
        {
            SpaceEquivOutcome::Differ { kind, witness } => {
                assert_eq!(kind, SpaceDiffKind::CoarseAndFineSpacesDiffer);
                assert!(witness.is_some());
            }
            other => panic!("expected Differ, got {other:?}"),
        }

        // Z 格子差: 2x = 4 vs x = 2 + 0*y は一致、x = 1 vs 2x = 2 も一致、x + y = 2 vs x = 1 は不一致
        let cz = vec![vec![BigInt::from(1), BigInt::from(1)]];
        let crz = vec![BigInt::from(2)];
        let fz = vec![vec![BigInt::from(1), BigInt::from(0)]];
        let frz = vec![BigInt::from(1)];
        assert!(matches!(
            compare_affine_z_spaces(&AffineSpacePair {
                coarse_matrix: &cz,
                coarse_rhs: &crz,
                fine_matrix: &fz,
                fine_rhs: &frz,
                num_vars: 2,
            })
            .unwrap(),
            SpaceEquivOutcome::Differ {
                kind: SpaceDiffKind::CoarseAndFineSpacesDiffer,
                ..
            }
        ));

        // 非線形イデアル相互所属: <x^2 - 1, y - x> == <(y - 1)(y + 1), x - y> over Q
        let vo = VarOrder::new(vec!["x".to_owned(), "y".to_owned()]).unwrap();
        let px = Poly::var(2, 0, Rat::zero());
        let py = Poly::var(2, 1, Rat::zero());
        let p1 = Poly::constant(2, Rat::from_int(BigInt::from(1)));
        let c_polys = vec![px.mul(&px).sub(&p1), py.sub(&px)];
        let f_polys = vec![py.mul(&py).sub(&p1), px.sub(&py)];
        assert!(
            compare_nonlinear_field_ideals(
                &c_polys,
                &f_polys,
                &vo,
                &zero,
                &ShigureLimits::default()
            )
            .unwrap()
        );
    }
}
