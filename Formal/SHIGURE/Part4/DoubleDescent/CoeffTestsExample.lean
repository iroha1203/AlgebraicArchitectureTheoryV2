import Formal.SHIGURE.Part4.DoubleDescent.CoeffTestsEquations
import Formal.SHIGURE.Part4.DoubleDescent.CoeffNerveExample
import Formal.SHIGURE.Part4.DoubleDescent.EdgeTestsIdentity

/-! # Detecting the forbidden swap on the diagonal of Example 10.5 -/

noncomputable section
namespace SHIGURE.CoeffPairs.Nerve.Example
open AlgebraicGeometry CategoryTheory Copying MixedSquare.Example Transition
variable (S : Scheme.{0})

/-- Test the two labels after inserting the unit exchange on the original chart. -/
theorem test_contrast (x : S) :
    let L := equations (labels S) (cover S)
    L.valid ((Change.identity _ _).move (sample S (Iso.refl _))) ∧
      ¬ L.valid ((Change.identity _ _).move (sample S (swap S))) := by
  let L := equations (labels S) (cover S)
  exact ⟨(L.identity.detect _).mp ((equations_iff _ _ _).mpr (contrast S x).1),
    fun h => (contrast S x).2 ((equations_iff _ _ _).mp ((L.identity.detect _).mpr h))⟩

end SHIGURE.CoeffPairs.Nerve.Example
