import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonFamily

/-! # Extracting the selected arrow from an indexed execution

## Implementation notes

The comparison is the entire natural isomorphism evaluated at
the two ends. The path itself need not be invertible.
-/

universe b h i hi j hj v u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open CategoryTheory SemanticChanges

variable (I : Type i) [Category.{hi} I] {J : Type j} [Category.{hj} J]
    {p q : J} (r : p ⟶ q)

/-- Construction 8.8. Take the chosen change from the entire
indexed diagram in Definition 8.5. Its comparisons are squares. -/
def executionChange (C : Type u) [Category.{v} C] :
    I × Core (J ⥤ C) ⥤ ChangeGroupoid C where
  obj D := change _ (D.2.of.map r)
  map m := ⟨Arrow.isoMk (m.2.iso.app p) (m.2.iso.app q)
    (m.2.iso.hom.naturality r).symm⟩
  map_id _ := by apply Core.hom_ext; apply Arrow.hom_ext <;> rfl
  map_comp _ _ := by apply Core.hom_ext; apply Arrow.hom_ext <;> rfl

/-- Corollary 8.9. Taking the change after postcomposition
evaluates all comparison squares at the same two vertices. -/
def executionChangeSquare {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) :
    (𝟭 I).prod (diagramMeaningTransport J F) ⋙ executionChange I r D ≅
      executionChange I r C ⋙ mapChanges F :=
  Iso.refl _

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
