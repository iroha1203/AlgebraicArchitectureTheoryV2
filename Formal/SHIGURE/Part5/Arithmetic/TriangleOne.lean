import Formal.SHIGURE.Part5.Arithmetic.TriangleProjection
import Formal.SHIGURE.Part5.Arithmetic.TriangleSpectrum

/-!
# 例C.8　無面向き付き三角形の一次調和レギュレータと積公式

## Implementation notes

実調和空間の次元だけでは整数格子の刻みが決まらない。周期 1 の辺を射影し、
対角元の三分の一が整数格子を生成することを確かめる。一次の体積はその生成元の
内積から計算し、定理C.7 の積公式には別途、非零固有値の積とねじれの位数を代入する。
-/

open scoped InnerProductSpace
namespace SHIGURE.IntegerRegulator.Two

/-- 例C.8 の整数 H¹ の射影格子。本文の無面条件から `outside` により
全ての辺が閉元になり、`projection_triangle` がその射影を与える。 -/
theorem projected_one_triangle :
    (metric triangle).projected 1 = Submodule.span ℤ {third} := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨⟨z, rfl⟩, _⟩, rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨_, (projection_triangle z).symm⟩
  · apply Submodule.span_le.mpr
    rintro _ (rfl : _ = third)
    let z : Fin 3 → ℤ := ![1, 0, 0]
    refine ⟨edgeEmbed z, ⟨⟨z, rfl⟩, ?_⟩, ?_⟩
    · haveI := outside triangle (1+1) (by decide)
      haveI := (metric triangle).space_subsingleton (1+1)
      exact LinearMap.mem_ker.mpr (Subsingleton.elim _ _)
    · change edgeHarmonic.orthogonalProjection (edgeEmbed z) = third
      rw [projection_triangle]
      simp [z]

/-- 例C.8 の生成元 `third` の長さの二乗。標準内積の値は `inner_diagonal` から得る。 -/
theorem inner_third : ⟪third, third⟫_ℝ = 1 / 3 := by
  change ⟪third.val, third.val⟫_ℝ = _
  rw [third_val, real_inner_smul_left, real_inner_smul_right, inner_diagonal]
  norm_num

/-- 例C.8 の R₁。`projected_one_triangle` で得た格子の離散性は
定理C.7 の `Metric.discreteProjected` による。 -/
theorem regulator_one_triangle : (metric triangle).regulator 1 = 1 / Real.sqrt 3 := by
  have hn : third ≠ 0 := by
    intro h
    have he := inner_third
    rw [h, inner_zero_left] at he
    norm_num at he
  rw [Metric.regulator, volume_of_span_singleton _ _ projected_one_triangle hn,
    inner_third, Real.sqrt_div zero_le_one, Real.sqrt_one]

/-- 例C.8 の三角形での積公式。二項複体の `product` に `modulus_triangle` の
非零固有値積と `torsionOrder_triangle` の無ねじれ性を適用する。 -/
theorem product_triangle :
    9 = (metric triangle).regulator 0 ^ 2 / (metric triangle).regulator 1 ^ 2 := by
  have h := product triangle
  rw [modulus_triangle, torsionOrder_triangle, Nat.cast_one, one_pow, mul_one] at h
  norm_num only [Nat.cast_ofNat] at h
  exact h

end SHIGURE.IntegerRegulator.Two
