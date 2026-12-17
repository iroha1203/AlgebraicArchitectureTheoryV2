import Formal.SHIGURE.Part4.Ariadne.CompareAllObjects
import Formal.SHIGURE.Part4.Ariadne.CompareAllNecessary

/-! # Equivalence on all repairs and reidentifications in Theorem 11.22 -/

noncomputable section
namespace SHIGURE.Ariadne.Recovery
open CategoryTheory
universe u
variable {C D E : CochainComplex Ab.{u} ℕ} {δ : C.X 2}

open HomologicalComplex

/-- Theorem 11.22. The degree-two requirement is detected by ranging over
all closed defects, while the two lower degrees are already detected at zero. -/
theorem criterion (F : C ⟶ D) :
    (∀ δ : C.X 2, C.d 2 3 δ = 0 → (compare F δ).IsEquivalence) ↔
      IsIso (homologyMap F 0) ∧ IsIso (homologyMap F 1) ∧ Mono (homologyMap F 2) :=
  ⟨necessary F, fun h => sufficient F h.1 h.2.1 h.2.2⟩

end SHIGURE.Ariadne.Recovery
