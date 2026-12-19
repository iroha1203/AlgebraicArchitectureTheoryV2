import Mathlib.GroupTheory.Subgroup.Saturated
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-!
# 補題C.6　飽和部分群と商の無ねじれ性

## Implementation notes

商が自由なことを入力にせず、非零整数倍の条件から導く。実内積を使わないこの部分は整数係数の核にも適用できる。
Smith 標準形の係数に直接適用するため、部分加群のまま非零整数を先に指定できる形を選ぶ。
自然数倍と選言を用いる AddSubgroup.Saturated とは整数倍の特徴付けで結ぶ。
-/

open Module Submodule
noncomputable section
namespace SHIGURE.IntegerRegulator.Lattice

variable {M : Type*} [AddCommGroup M] (N : Submodule ℤ M)

/-- 付録 C.6 で整数部分群が飽和している条件。 -/
def Saturated : Prop := ∀ (m : ℤ), m ≠ 0 → ∀ x : M, m • x ∈ N → x ∈ N

/-- 補題C.6 の整数部分加群の飽和性と mathlib の加法部分群の飽和性の同値。 -/
theorem saturated_iff_toAddSubgroup : Saturated N ↔ N.toAddSubgroup.Saturated := by
  rw [AddSubgroup.saturated_iff_zsmul]
  constructor
  · intro h m x hx
    by_cases hm : m = 0
    · exact Or.inl hm
    exact Or.inr (h m hm x hx)
  · exact fun h m hm x hx => (h m x hx).resolve_left hm

/-- 補題C.6 の飽和条件から非零整数倍を取り除く。 -/
theorem Saturated.mem {N : Submodule ℤ M} (h : Saturated N) {m : ℤ} (hm : m ≠ 0)
    {x : M} (hx : m • x ∈ N) : x ∈ N := h m hm x hx

/-- 付録 C.6 の飽和性は商にねじれがないことと同値。 -/
theorem saturated_iff :
    Saturated N ↔ Module.IsTorsionFree ℤ (M ⧸ N) := by
  rw [Module.isTorsionFree_iff_smul_eq_zero]
  constructor
  · intro h m y e
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective N y
    by_cases hm : m = 0
    · exact Or.inl hm
    right
    apply (Submodule.Quotient.mk_eq_zero N).mpr
    exact h m hm x ((Submodule.Quotient.mk_eq_zero N).mp (by
      rw [Submodule.Quotient.mk_smul]
      exact e))
  · intro h m hm x hx
    have e := (Submodule.Quotient.mk_eq_zero N).mpr hx
    rw [Submodule.Quotient.mk_smul] at e
    exact (Submodule.Quotient.mk_eq_zero N).mp ((h _ _ e).resolve_left hm)

end SHIGURE.IntegerRegulator.Lattice
