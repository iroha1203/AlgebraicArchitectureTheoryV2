import Formal.SHIGURE.Part4.Ariadne.CycleClassData

/-! # The trivial transport of Example 11.16 -/

noncomputable section
namespace SHIGURE.Ariadne.RoundTrip
open AffineTower Quiver

/-- All initial translations fix the return displacement. -/
theorem straight_change : changeMap straight = 0 := sub_self (LinearMap.id : A →ₗ[F] A)

/-- Every vector is fixed. -/
theorem straight_kernel : Fixed straight = ⊤ := by rw [Fixed, straight_change, LinearMap.ker_zero]

/-- The identity produces only the zero displacement. -/
theorem straight_range : LinearMap.range (changeMap straight) = ⊥ := by
  rw [straight_change, LinearMap.range_zero]

/-- Retain both coordinates of the fixed vector. -/
def straightFixed : Fixed straight ≃ₗ[F] A where
  toFun := Subtype.val
  invFun a := ⟨a, by rw [straight_kernel]; trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Both displacement coordinates survive in the quotient. -/
def straightClasses : Classes straight ≃ₗ[F] A :=
  (Submodule.quotEquivOfEq _ _ (straight_range.trans LinearMap.ker_id.symm)).trans
    ((LinearMap.id : A →ₗ[F] A).quotKerEquivOfSurjective Function.surjective_id)

/-- The quotient reads the complete displacement. -/
theorem straight_project (a : A) : straightClasses (project straight a) = a := rfl

end SHIGURE.Ariadne.RoundTrip
