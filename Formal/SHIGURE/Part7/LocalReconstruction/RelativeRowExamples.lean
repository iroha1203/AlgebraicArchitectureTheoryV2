import Formal.SHIGURE.Part7.LocalReconstruction.RelativeFamilyExamples
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeRuleFamilies

/-! # Distinct record names on a row (§22.3)

## Implementation notes

Exchange on the discrete two-point category is a valid reading. The
fullness test on the row excludes a constant replacement.
-/

noncomputable section

namespace SHIGURE.Reconstruction.Relative.FamilyExamples

open CategoryTheory

/-- A valid row in Setting 22.4 can exchange the records, but cannot identify them. -/
theorem row_check :
    (∃ t : Row.{0,0,0,0} (Discrete Bool), t.reading.functor.obj ⟨false⟩ ≠
      t.reading.functor.obj ⟨true⟩) ∧
      ¬ ∃ t : Row.{0,0,0,0} (Discrete Bool), t.reading.functor.obj ⟨false⟩ =
        t.reading.functor.obj ⟨true⟩ := by
  let e := Discrete.equivalence
    (⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩ : Bool ≃ Bool)
  exact ⟨⟨Row.ofEquivalence e, distinct_of_equivalence e⟩, fun ⟨t,h⟩ => distinct_of_equivalence t.reading h⟩

end SHIGURE.Reconstruction.Relative.FamilyExamples
