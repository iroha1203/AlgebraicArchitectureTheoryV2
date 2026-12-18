import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalRelative

/-! # Vanishing in degree minus two and survival of the parameter differentials -/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open CategoryTheory CategoryTheory.Limits DerivedCategory Transitivity KaehlerDifferential

namespace Test

/-- The first degree discarded by the low comparison vanishes. -/
theorem minus_two : IsZero ((Cotangent.cochain (CommAlgCat.of S A)).homology (-2)) :=
  relative_zero _ le_rfl

/-- The parameter differentials do not disappear after extension to A. -/
theorem survives (n : ℕ) :
    TensorProduct.tmul S (1 : A) (D ℤ S (y n)) ≠ 0 := by
  haveI : Nontrivial A := ⟨polynomial 0,polynomial 1,polynomial.injective.ne zero_ne_one⟩
  simpa only [Module.Basis.baseChange_apply,mvPolynomialBasis_apply,y] using
    ((mvPolynomialBasis ℤ ℕ).baseChange A).ne_zero n

end Test

end SHIGURE.Universal
