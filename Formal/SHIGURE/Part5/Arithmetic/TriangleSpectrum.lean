import Formal.SHIGURE.Part5.Arithmetic.Triangle

/-!
# 例C.8　無面向き付き三角形の非零特異値の二乗

## Implementation notes

補題C.4 の整数行列 P = AAᵀ で特性多項式を計算し、積の順序を交換して
実対称行列 AᵀA の固有値列に移す。固有値 3 の重複度を保つため、多重集合で
零固有値を除き、その積を補題C.4 の `modulus_eq_detPrime` に渡す。
-/

open Matrix Polynomial
namespace SHIGURE.IntegerRegulator.Two

/-- 例C.8 のスペクトル計算用補題。本文の頂点差行列から補題C.4 の P を求める。 -/
theorem gram_triangle :
    gram triangle = !![2, -1, -1; -1, 2, -1; -1, -1, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gram, triangle, Matrix.mul_apply, Fin.sum_univ_succ]

/-- 例C.8 の特性多項式。整数成分は `gram_triangle` により決まる。 -/
theorem charpoly_gram_triangle : (gram triangle).charpoly = X * (X - 3) ^ 2 := by
  have h : Matrix.charmatrix (gram triangle) =
      !![X - 2, 1, 1; 1, X - 2, 1; 1, 1, X - 2] := by
    rw [gram_triangle]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.charmatrix_apply, Matrix.diagonal_apply, C_ofNat]
  rw [Matrix.charpoly, h, Matrix.det_fin_three]
  let d : ℤ[X] := X - 2
  change d * d * d - d * 1 * 1 - 1 * 1 * d + 1 * 1 * 1 + 1 * 1 * 1 - 1 * d * 1 = _
  dsimp [d]
  ring

/-- 例C.8 の非零特異値の二乗。標準内積での半正定値性は
補題C.4 の `transpose_mul_self_posSemidef` から得る。 -/
theorem nonzero_eigenvalues_triangle :
    let ev := (transpose_mul_self_posSemidef triangle).1.eigenvalues
    (Finset.univ.val.map ev).filter (· ≠ 0) = {3, 3} := by
  have h := (transpose_mul_self_posSemidef triangle).1.roots_charpoly_eq_eigenvalues
  rw [RCLike.ofReal_real_eq_id, Function.id_comp, Matrix.charpoly_map,
    Matrix.charpoly_mul_comm, ← gram_eq, charpoly_gram_triangle] at h
  dsimp only
  rw [← h]
  rw [Polynomial.map_mul, map_X, Polynomial.map_pow, Polynomial.map_sub, map_X,
    show Polynomial.map (Int.castRingHom ℝ) 3 = C 3 by norm_num [C_ofNat],
    roots_mul (mul_ne_zero X_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _))),
    roots_X, roots_pow, roots_X_sub_C, two_smul]
  norm_num [Multiset.filter_singleton]

/-- 例C.8 の g₁。補題C.4 の非零固有値の積に本文の三角形の計算を適用する。 -/
theorem modulus_triangle : modulus triangle = 9 := by
  have h := nonzero_eigenvalues_triangle
  dsimp only at h
  rw [Multiset.filter_map] at h
  apply Nat.cast_injective (R := ℝ)
  rw [modulus_eq_detPrime, detPrime_eq, ← Finset.prod_map_val, Finset.filter_val]
  exact (congrArg Multiset.prod h).trans (by norm_num)

/-- 例C.8 の η₀。本文の指定基底に対する標準内積の比較は `energyProduct_zero` による。 -/
theorem energyProduct_triangle : (metric triangle).energyProduct 0 = 9 := by
  rw [energyProduct_zero, modulus_triangle]
  norm_num

end SHIGURE.IntegerRegulator.Two
