import Formal.SHIGURE.Part4.DeformationsObstructions.ThickAut
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickScopeTest

/-! # Actual automorphisms over the fully fixed presentation (Section 12.4) -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Ariadne Quiver

namespace Test
open SquareZero CategoryTheory

/-- The groupoid identity acts as the identity on the extended vertex. -/
theorem fixed_id (x : ZMod 4 ⊗[ℤ] ℤ) :
    ((𝟙 originalLift : originalLift ⟶ originalLift).val ()).val x = x := rfl

/-- No nonidentity automorphism survives fixing the entire presentation. -/
theorem only_id (b : Aut originalLift) : b = 1 := by
  apply Aut.ext
  apply unchanged.arrow_ext frozen ∅
  exact fun i x => b.hom.property.1 i trivial x

/-- In particular the nonzero infinitesimal cannot be the vertex action. -/
theorem excluded (b : Aut originalLift) :
    (b.hom.val ()).val 0 ≠ insert modTwo ℤ ((1 : ℤ) ⊗ₜ[ℤ] two) := by
  have h := b.hom.property.1 () trivial 0
  exact fun e => invisible.2 (e.symm.trans h)

end Test

end SHIGURE.AffineReduction
