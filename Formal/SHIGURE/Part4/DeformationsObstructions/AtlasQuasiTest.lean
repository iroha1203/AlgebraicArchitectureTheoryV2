import Formal.SHIGURE.Part4.DeformationsObstructions.AtlasTest
import Formal.SHIGURE.Part4.DeformationsObstructions.AtlasQuasi

/-! # The comparison on the repeated one-cell cover -/

noncomputable section
namespace SHIGURE.Cech
open CategoryTheory Opposite Totalization
universe v w t z
variable {I : Type} [LinearOrder I] {X : Type v} {U : I → Set X}
  {K : CochainComplex Ab.{w} ℕ}


namespace Test

/-- The Čech complex of the duplicate pieces recovers the integer complex
in every degree. -/
theorem duplicate_quasi : QuasiIso duplicate.compare :=
  duplicate.quasi productRow

/-- One cannot keep both distinct local choices as a global integer. -/
theorem no_global : ¬ ∃ x, duplicate.augmentation.restrict 1 x = choices := by
  rintro ⟨x,h⟩
  exact mismatch (h ▸ duplicate.augmentation.closed 1 x)

end Test

end SHIGURE.Cech
