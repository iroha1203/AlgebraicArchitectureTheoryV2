import Formal.SHIGURE.Part5.Arithmetic.IntegralMap

/-!
# 定理C.7　整数コサイクルと二つの微分像

## Implementation notes

飽和した微分像との比較には、補題C.4 のねじれ判定を実係数変更と座標同型で
移す。整数微分像との比較では、整数格子への埋め込みの単射性で元の整数複体に戻る。
いずれの計算にも次の次数の内積や調和射影を選ぶ必要はない。
-/

universe u
namespace SHIGURE.IntegerRegulator
open SHIGURE.Diagnostic

variable {U V : Type*} [NormedAddCommGroup U] [NormedAddCommGroup V]
    [InnerProductSpace ℝ U] [InnerProductSpace ℝ V]
    {I J : Type*} (C : CochainComplex (ModuleCat.{u} ℤ) ℤ) (n : ℤ)
    (i : (changeRing C ℝ).X (n-1) ≃ₗ[ℝ] U) (j : (changeRing C ℝ).X n ≃ₗ[ℝ] V)
    (a : Module.Basis I ℤ (C.X (n-1))) (b : Module.Basis J ℤ (C.X n))
    (z : LinearMap.ker (C.d n (n+1)).hom)

include a b in
/-- 定理C.7 で飽和した微分像に入る整数コサイクルの判定。
本文の任意の正定値内積の座標で実微分像を調べ、隣接二項の有限整数基底を
使って補題C.4 のねじれ判定に帰着する。 -/
theorem embed_mem_range_iff_torsion [Fintype I] [Fintype J] :
    embed C n j z.val ∈ LinearMap.range (realD C (n-1) n i j) ↔
      classOf C n z ∈ Submodule.torsion ℤ _ := by
  classical
  rw [classOf_mem_torsion_iff_real_range C n a b, ← extendCycle_zero_iff C n a b ℝ,
    classOf_eq_zero_iff]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := i.surjective x
    rw [realD, Hodge.differential_apply] at hx
    exact ⟨y, j.injective hx⟩
  · rintro ⟨y, hy⟩
    refine ⟨i y, ?_⟩
    rw [realD, Hodge.differential_apply]
    exact congrArg j hy

include b in
/-- 定理C.7 の整数微分像はコホモロジー類が零の整数コサイクルに対応する。
本文の次数 n の整数基底により、座標に移した後でも整数元の等式を反映できる。 -/
theorem embed_mem_image_iff_class_zero :
    embed C n j z.val ∈ (integralLattice C (n-1) i).map
      ((realD C (n-1) n i j).restrictScalars ℤ) ↔ classOf C n z = 0 := by
  rw [map_integralLattice, classOf_eq_zero_iff, ← Submodule.mem_comap,
    Submodule.comap_map_eq_of_injective (embed_injective C n j b)]

end SHIGURE.IntegerRegulator
