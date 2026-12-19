import Formal.SHIGURE.Part5.Arithmetic.BasedChange
import Formal.SHIGURE.Part5.Arithmetic.BasedTorsion
import Formal.SHIGURE.Part5.Diagnostics.HodgeResidual

/-!
# 補題C.4　調和射影とねじれの同定

## Implementation notes

第16章の任意の正定値内積での Hodge 分解を、整数複体を実係数に拡張した複体に適用する。内積の座標 i,j,k と計算用の整数基底 a,b を分け、標準内積に限らない零判定を得る。
-/

open Matrix CategoryTheory
universe u
noncomputable section
namespace SHIGURE.IntegerRegulator
open SHIGURE.Diagnostic

variable {U V W : Type*}
    [NormedAddCommGroup U] [NormedAddCommGroup V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ U] [InnerProductSpace ℝ V] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (C : CochainComplex (ModuleCat.{u} ℤ) ℤ) (n : ℤ)
    (i : (changeRing C ℝ).X (n-1) ≃ₗ[ℝ] U)
    (j : (changeRing C ℝ).X n ≃ₗ[ℝ] V)
    (k : (changeRing C ℝ).X (n+1) ≃ₗ[ℝ] W)
    (a : Module.Basis I ℤ (C.X (n-1))) (b : Module.Basis J ℤ (C.X n))
    (z : LinearMap.ker (C.d n (n+1)).hom)

/-- 補題C.4 の hₙ。実係数変更した整数閉元に選択した内積の調和射影を適用する。 -/
abbrev harmonicPart :=
  Hodge.projection (changeRing C ℝ) n i j k (extendCycle C n ℝ z)

/-- 付録 C.5 の調和射影の零性は内積に依存せず、実係数の類の零性と同値。 -/
theorem harmonicPart_zero_iff :
    harmonicPart C n i j k z = 0 ↔
      classOf (changeRing C ℝ) n (extendCycle C n ℝ z) = 0 :=
  Hodge.projection_eq_zero_iff _ _ _ _ _ _

/-- 付録 C.5 の調和射影の零性を実係数での微分の像で判定する。 -/
theorem harmonicPart_zero_iff_range :
    harmonicPart C n i j k z = 0 ↔
      (extendCycle C n ℝ z).val ∈ LinearMap.range ((changeRing C ℝ).d (n-1) n).hom :=
  (harmonicPart_zero_iff C n i j k z).trans (classOf_eq_zero_iff _ _ _)

include a b in
/-- 補題C.4 の調和射影と整数ねじれの同値。前後二項の有限整数基底による計算を使う。 -/
theorem harmonicPart_zero_iff_torsion :
    harmonicPart C n i j k z = 0 ↔ classOf C n z ∈ Submodule.torsion ℤ _ := by
  rw [harmonicPart_zero_iff, extendCycle_zero_iff C n a b ℝ,
    classOf_mem_torsion_iff_real_range C n a b]

end SHIGURE.IntegerRegulator
