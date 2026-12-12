import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalArrayEvaluation
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateExplicitMarkedConditions

/-! # The recovered locus of the original candidate

## Implementation notes

Use the counit of the very same evaluation to compare tests on the
original diagram and on the diagram produced by its arrays.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open PolynomialCandidatePointPairwise
open SemanticChanges SemanticChanges.CompletionCandidates

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T)
    (law : A.OriginalRelations) (U : Scheme.AffineOpenCover.{u,u} T.left)
    (tests : ∀ r, A.OriginalAffineTest (U.f r))

/-- For the inverse law of Theorem 8.6 this construction uses the counit frames on the original
cover.
The original candidate carries canonical tests on its evaluation. -/
def evaluatedArrayTest (r : U.I₀) :
    (A.evaluateOriginalArrays law U tests).OriginalAffineTest (U.f r) :=
  (A.originalExplicitAtlas law U tests).evaluationTest (T := T) (U := U)
    (A.originalExplicitAtlas_overlap law U tests) (A.originalFixedArrays law U tests)
    (A.originalFixedArrays_compatible law U tests) (A.originalArrays_sharedCompatible law U tests)
    (A.originalColumns_compatible law U tests) r

/-- This reflection lemma for Theorem 8.6 compares the two tests at the same prescribed
coordinates of Definition 8.5.
Neither the prescribed coordinates nor the unit and equation tests
can be changed by evaluation of these arrays. -/
theorem evaluatedArrayTest_valid_iff (decl : OriginalExtraCoordinates P T) (r : U.I₀) :
    (A.evaluateOriginalArrays law U tests).HasOriginalExtrasOn decl
      (A.evaluatedArrayTest law U tests r) ↔ A.HasOriginalExtrasOn decl (tests r) := by
  refine ((A.originalExplicitAtlas law U tests).evaluationTest_valid_iff (T := T) (U := U)
    (A.originalExplicitAtlas_overlap law U tests) (A.originalFixedArrays law U tests)
    (A.originalFixedArrays_compatible law U tests) (A.originalArrays_sharedCompatible law U tests)
    (A.originalColumns_compatible law U tests) decl r).trans ?_
  rw [A.originalExplicitAtlas_chart_iff law U tests decl r]
  exact ⟨fun ⟨w⟩ => ⟨w.property, ⟨w.val⟩⟩, fun ⟨h, ⟨w⟩⟩ => ⟨⟨w, h⟩⟩⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
