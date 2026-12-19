import Formal.SHIGURE.Part5.Arithmetic.Triangle
import Formal.SHIGURE.Part5.Arithmetic.RepairMinimum

/-!
# 例C.8　向き付き三角形の最小ノルム解と既約分母

## Implementation notes

補題C.4 の `rationalRepair_minimum` で最小性が分かっている有理修復を計算する。
一般の分母の上界からは約分の程度が分からないので、転置の像で頂点側の
ラプラシアンが 3 倍になることを使う。整数のまま転置を掛けてから有理数に移し、
分子の整性を保つ。
-/

open Matrix
namespace SHIGURE.IntegerRegulator.Two

/-- 例C.8 の修復公式を支える `triangle` の恒等式。任意の実辺ベクトルに
転置を作用させた像上では、頂点側のラプラシアンが 3 倍として作用する。 -/
private theorem triangle_laplacian_transpose (w : Fin 3 → ℝ) :
    let A := triangle.map (Int.castRingHom ℝ)
    Aᵀ *ᵥ (A *ᵥ (Aᵀ *ᵥ w)) = (3 : ℝ) • (Aᵀ *ᵥ w) := by
  intro A
  funext i
  fin_cases i <;> simp [A, triangle, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

/-- 例C.8 の最小ノルム解の公式。補題C.4 の実像に属する整数右辺について、
同補題の有理修復を整数転置像の 1/3 倍として求める。 -/
theorem triangle_rationalRepair (z : Fin 3 → ℤ)
    (hz : ∃ x : Fin 3 → ℝ, triangle.map (Int.castRingHom ℝ) *ᵥ x = fun j => (z j : ℝ)) :
    rationalRepair triangle z = (1 / 3 : ℚ) • (Int.castRingHom ℚ ∘ (triangleᵀ *ᵥ z)) := by
  obtain ⟨w, hw⟩ := rationalRepair_mem_range_transpose triangle z
  have h := triangle_laplacian_transpose w
  dsimp only at h
  rw [hw, rationalRepair_cast_of_range triangle z hz, ← Matrix.transpose_map] at h
  funext i
  have hi := ((Int.castRingHom ℝ).map_mulVec triangleᵀ z i).trans (congrFun h i)
  rw [Pi.smul_apply, smul_eq_mul] at hi
  apply Rat.cast_injective (α := ℝ)
  rw [Pi.smul_apply, smul_eq_mul, one_div, inv_mul_eq_div, Function.comp_apply,
    Int.coe_castRingHom, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat,
    eq_div_iff (by norm_num), mul_comm]
  exact hi.symm

/-- 例C.8 の既約分母の整除性。補題C.4 の実可解な整数右辺に対する
最小ノルム解の任意の頂点座標で成り立つ。 -/
theorem triangle_rationalRepair_den_dvd (z : Fin 3 → ℤ)
    (hz : ∃ x : Fin 3 → ℝ, triangle.map (Int.castRingHom ℝ) *ᵥ x = fun j => (z j : ℝ))
    (i : Fin 3) : (rationalRepair triangle z i).den ∣ 3 := by
  rw [triangle_rationalRepair z hz, Pi.smul_apply, smul_eq_mul, one_div, inv_mul_eq_div,
    Function.comp_apply, Int.coe_castRingHom, ← Int.cast_ofNat, Rat.intCast_div_eq_divInt]
  exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)

/-- 例C.8 の分母 3 の達成。整数辺ベクトル (1,0,−1) の実可解性も
具体的な頂点関数で示し、最小ノルム解の第 2 座標で既約分母を計算する。 -/
theorem triangle_rationalRepair_den_three :
    (∃ x : Fin 3 → ℝ, triangle.map (Int.castRingHom ℝ) *ᵥ x =
      fun j => ((![1, 0, -1] j : ℤ) : ℝ)) ∧
    (rationalRepair triangle ![1, 0, -1] 1).den = 3 := by
  have hz : ∃ x : Fin 3 → ℝ, triangle.map (Int.castRingHom ℝ) *ᵥ x =
      fun j => ((![1, 0, -1] j : ℤ) : ℝ) := by
    obtain ⟨x, hx⟩ := triangle_test.1
    rw [Matrix.mulVecLin_apply] at hx
    refine ⟨Int.castRingHom ℝ ∘ x, ?_⟩
    funext i
    rw [← RingHom.map_mulVec, hx]
    rfl
  refine ⟨hz, ?_⟩
  have hu : (triangleᵀ *ᵥ ![1, 0, -1]) 1 = 1 := by
    simp [triangle, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  rw [triangle_rationalRepair _ hz, Pi.smul_apply, smul_eq_mul, Function.comp_apply, hu,
    map_one, mul_one, one_div, ← Nat.cast_ofNat]
  exact Rat.inv_natCast_den_of_pos (by decide)

end SHIGURE.IntegerRegulator.Two
