import Formal.SHIGURE.Part4.Ariadne.CycleInputData

/-! # Two linear parts on the return edge in Example 11.16 -/

noncomputable section
namespace SHIGURE.Ariadne.RoundTrip
open AffineTower Quiver

/-- Shearing the first coordinate has inverse subtraction of the second. -/
def shear : A ≃ₗ[F] A where
  toFun a := (a.1 + a.2,a.2)
  invFun a := (a.1 - a.2,a.2)
  left_inv a := Prod.ext (add_sub_cancel_right _ _) rfl
  right_inv a := Prod.ext (sub_add_cancel _ _) rfl
  map_add' a b := by
    refine Prod.ext ?_ rfl
    change a.1 + b.1 + (a.2 + b.2) = a.1 + a.2 + (b.1 + b.2)
    abel
  map_smul' r a := Prod.ext (smul_add r a.1 a.2).symm rfl

/-- The other input has trivial transport around the cycle. -/
def straight : A ≃ₗ[F] A := LinearEquiv.refl F A

/-- The two return shifts differ even though the solution spaces coincide. -/
theorem shear_ne_straight : shear ≠ straight := by
  intro h
  have e := congrArg (fun g : A ≃ₗ[F] A => (g (0,1)).1) h
  change (0 : F) + 1 = 0 at e
  simp at e

end SHIGURE.Ariadne.RoundTrip
