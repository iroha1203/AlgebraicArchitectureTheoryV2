import Formal.SHIGURE.Part5.Arithmetic.Triangle

/-!
# 例C.8　無面向き付き三角形の整数一次コホモロジー

## Implementation notes

周期が零の辺の値を頂点 0 から順に足し、整数の原像を構成する。実係数での階数だけでは
整数像の飽和性を判定できないため、この周期判定を補題C.4 の整数倍の消滅判定に適用し、
定義16.1 のコホモロジーのねじれ部分群を計算する。
-/

namespace SHIGURE.IntegerRegulator.Two
open SHIGURE.Diagnostic

/-- 例C.8 の `triangle` の像判定。任意の整数辺ベクトルを閉路上の周期で判定する。 -/
theorem mem_range_triangle_iff (z : Fin 3 → ℤ) :
    z ∈ LinearMap.range triangle.mulVecLin ↔ z 0 + z 1 + z 2 = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    exact triangle_period x
  · intro hz
    refine ⟨![0, z 0, z 0 + z 1], ?_⟩
    rw [Matrix.mulVecLin_apply, triangle_apply]
    funext i
    fin_cases i <;> simp
    omega

/-- 例C.8 の `triangle` の像の飽和性。定理C.7 の飽和の判定に従い、
任意の非零整数倍が微分像に入る場合を調べる。 -/
theorem triangle_range_saturated {m : ℤ} (hm : m ≠ 0) {z : Fin 3 → ℤ}
    (hz : m • z ∈ LinearMap.range triangle.mulVecLin) :
    z ∈ LinearMap.range triangle.mulVecLin := by
  rw [mem_range_triangle_iff] at hz ⊢
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_add] at hz
  exact (mul_eq_zero.mp hz).resolve_left hm

/-- 例C.8 の無面向き付き三角形では整数 H¹ が無ねじれである。
微分像の飽和性は `triangle_range_saturated` から得る。 -/
theorem isTorsionFree_triangle : Module.IsTorsionFree ℤ ((complex triangle).homology 1) := by
  rw [Submodule.isTorsionFree_iff_torsion_eq_bot]
  apply eq_bot_iff.mpr
  intro t ht
  obtain ⟨z, rfl⟩ := classOf_surjective (complex triangle) 1 t
  obtain ⟨m, hm⟩ := ht
  have hz := (int_smul_eq_zsmul ((complex triangle).homology 1).isModule m.val
    (classOf (complex triangle) 1 z)).symm.trans hm
  rw [smul_class_zero_iff_matrix _ _ (basis triangle 0) (basis triangle 1), differential_eq] at hz
  rw [Submodule.mem_bot, class_zero_iff_matrix _ _ (basis triangle 0) (basis triangle 1),
    differential_eq]
  exact triangle_range_saturated (nonZeroDivisors.coe_ne_zero m) hz

/-- 例C.8 で定理C.7 の積に現れる t₁。`isTorsionFree_triangle` により追加仮定はない。 -/
theorem torsionOrder_triangle : torsionOrder (complex triangle) 1 = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  exact ⟨Submodule.subsingleton_iff_eq_bot.mpr
    (Submodule.isTorsionFree_iff_torsion_eq_bot.mp isTorsionFree_triangle), ⟨0⟩⟩

end SHIGURE.IntegerRegulator.Two
