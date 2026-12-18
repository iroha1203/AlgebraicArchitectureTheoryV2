import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorDifference

/-! # An actual tower with zero differentials in (13.3) -/

noncomputable section
namespace SHIGURE.Milnor
universe u v w t r z
open CategoryTheory HomologicalComplex CountableTower CountableTower.Tower
namespace Test

/-- Put a copy of the integers in every degree. -/
def integers : CochainComplex (ModuleCat ℤ) ℤ :=
  CochainComplex.of (fun _ => ModuleCat.of ℤ ℤ) (fun _ => 0)
    (fun _ => Limits.zero_comp)

/-- The identity tower uses the same complex at every stage. -/
def levels (_ : ℕ) := integers

/-- Each transition is the identity. -/
def stay (n : ℕ) : levels (n+1) ⟶ levels n := 𝟙 integers

/-- The horizontal differential vanishes on all the coordinates. -/
theorem differential (i : ℤ) (x : Terms levels stay i) :
    productD levels stay i (i+1) x = 0 := by
  funext n
  rw [productD_apply]
  have e : (levels n).d i (i+1) = 0 := CochainComplex.of_d _ _ (fun _ => Limits.zero_comp) _
  rw [e]
  rfl

/-- A constant first coordinate is allowed, but changing it by one
at every step violates the second cocycle equation. -/
theorem contrast (i : ℤ) :
    ((fun _ => (1 : ℤ)), (0 : Terms levels stay (i-1))) ∈ Closed (totalComplex levels stay) i ∧
    ((fun n : ℕ => (n : ℤ)), (0 : Terms levels stay (i-1))) ∉ Closed (totalComplex levels stay) i := by
  rw [closed_iff,closed_iff]
  refine ⟨⟨differential i _,?_⟩,?_⟩
  · rw [map_zero]
    funext n
    exact sub_self (1 : ℤ)
  · rintro ⟨_,h⟩
    rw [map_zero] at h
    have e : (0 : ℤ) - 1 = 0 := congrFun h 0
    exact (by decide : (0 : ℤ) - 1 ≠ 0) e

end Test

end SHIGURE.Milnor
