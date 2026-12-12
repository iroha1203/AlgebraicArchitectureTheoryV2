import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalExecutionChange

/-! # The pseudonatural reading of an indexed diagram edge

## Implementation notes

The identity and composition comparisons of the indexed family
come from the given semantic family, at each end of the arrow.
The index is forgotten only here, when reading the edge.
-/

universe b h i hi j hj v u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open CategoryTheory SemanticChanges

variable {B : Type b} [Category.{h} B] (M : Pseudofunctor (LocallyDiscrete B) Cat.{v,u})
    (I : Type i) [Category.{hi} I] {J : Type j} [Category.{hj} J]
    {p q : J} (r : p ⟶ q)

/-- Construction 8.8 and Corollary 8.9. The change functor on
complete executions commutes with the coefficient action, with
the semantic unit and compositor at its two endpoints. -/
def executionChangeFamily :
    FamilyComparison (withConstantIndex I (diagramGroupoidFamily M J)) (changeFamily M) where
  app a := executionChange I r (M.obj ⟨a⟩)
  naturality f := executionChangeSquare I r (M.map f.toLoc).toFunctor
  unit a x := by
    change 𝟙 _ ≫ _ = _
    rw [Category.id_comp]
    apply Core.hom_ext
    apply Arrow.hom_ext <;> rfl
  composition f g x := by
    change 𝟙 _ ≫ _ = _ ≫ 𝟙 _ ≫ (mapChanges (M.map g.toLoc).toFunctor).map (𝟙 _)
    rw [Category.id_comp, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    apply Core.hom_ext
    apply Arrow.hom_ext <;> rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
