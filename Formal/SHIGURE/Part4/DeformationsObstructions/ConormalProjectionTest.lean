import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalQuotientTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalZero

/-! # A nonzero element of the square-zero kernel -/

noncomputable section
namespace SHIGURE.Conormal
open CategoryTheory CategoryTheory.Limits
universe u v w t


namespace Test

/-- The first thickening retains the image of the nonzero infinitesimal. -/
def infinitesimal := (((two.generated ⊥).square ⊥).project ⊥).app point (2 : ZMod 4)

/-- In (12.6) the image is in the kernel of the map between actual quotient sheaves. -/
theorem in_kernel :
    ((two.generated ⊥).projection ⊥ (local_bot _)).app point infinitesimal = 0 := by
  rw [infinitesimal,Ideals.triangle_apply]
  exact projected

/-- The kernel is nontrivial but the product vanishes. -/
theorem nilpotent : infinitesimal ≠ 0 ∧ infinitesimal * infinitesimal = 0 :=
  ⟨retained,(two.generated ⊥).square_zero ⊥ (local_bot _) in_kernel in_kernel⟩

end Test

end SHIGURE.Conormal
