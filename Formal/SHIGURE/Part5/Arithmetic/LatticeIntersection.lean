import Formal.SHIGURE.Part5.Arithmetic.LatticeFull

/-!
# 定理C.7　実部分空間との共通部分

## Implementation notes

実部分空間に入る条件は非零整数倍を取り除いても保たれる。微分の核と飽和した微分像の両方でこの事実を使い、商に関する追加仮定を避ける。
-/

open Module Submodule
noncomputable section
namespace SHIGURE.IntegerRegulator
open Lattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
/-- 定理C.7 の部分格子の離散性。整数格子への包含を使う。 -/
theorem discrete_of_le {L M : Submodule ℤ E} [DiscreteTopology L] (h : M ≤ L) :
    DiscreteTopology M :=
  DiscreteTopology.of_continuous_injective
    (f := inclusion h) (continuous_subtype_val.subtype_mk _) (inclusion_injective h)

/-- 定理C.7。全体の整数格子 L の中で実部分空間 W との共通部分は、
その共通部分を含む任意の部分格子 Z の中で飽和している。 -/
theorem saturated_inter {L Z : Submodule ℤ E} (h : Z ≤ L) (W : Submodule ℝ E) :
    Saturated ((L ⊓ W.restrictScalars ℤ).comap Z.subtype) := by
  intro m hm x hx
  refine ⟨h x.property, ?_⟩
  have hs : (m : ℝ) • (x : E) ∈ W := by
    rw [Int.cast_smul_eq_zsmul]
    exact hx.2
  exact (W.smul_mem_iff (Int.cast_ne_zero.mpr hm)).mp hs

variable [FiniteDimensional ℝ E]

/-- 定理C.7 における等しい格子は体積が等しい。離散性の証明の選び方には依存しない。 -/
theorem volume_congr {M L : Submodule ℤ E} [DiscreteTopology M] [DiscreteTopology L]
    (h : M = L) : volume M = volume L := by subst M; rfl

end SHIGURE.IntegerRegulator
