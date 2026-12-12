import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalGatedIndependentProbe
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedCandidate

/-! # Lifting and detecting translations on an admitted full subcategory

## Implementation notes

Coefficient pullback and context restriction both transport a
specified object. Keep its comparison paired with the equation on
the original index to avoid unfolding either evaluation.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} {U : Over (Spec (.of k))}

/-- In Theorem 8.6 a comparison with the prescribed translation lifts
to the admitted locus by fullness, preserving that translation. -/
def liftMarkedIndex (J : OriginalDiagramIndex P S same)
    (d : ∀ i, OriginalExtraCoordinates (P i) U) :
    letI := independentLawfulGroupoid J U
    ∀ D B : (markedAtlasLocus J d).FullSubcategory, ∀ φ : D.obj.1 ⟶ B.obj.1,
    {e : D.obj ≅ B.obj // e.hom.val.index = φ} →
    {e : D ≅ B // e.hom.hom.val.index = φ} := by
  letI := independentLawfulGroupoid J U
  intro D B φ e
  exact ⟨(markedAtlasLocus J d).isoMk e.val, e.property⟩

/-- Projecting the evaluation square in Theorem 8.6 leaves two
identity translations from the counits, which cancel in the index groupoid. -/
theorem markedIndex_of_square {a b : I} {i j : a ⟶ b} {u : a ⟶ a} {v : b ⟶ b}
    (square : i ≫ v = u ≫ j) (left : u = 𝟙 a) (right : v = 𝟙 b) : i = j := by
  simpa only [left, right, Category.id_comp, Category.comp_id] using square

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
