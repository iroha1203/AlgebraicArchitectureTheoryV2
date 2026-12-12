import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalArrayEvaluation
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateExplicitMarkedConditions

/-! # The execution and permitted locus of the evaluated original arrays

## Implementation notes

The extra conditions are checked in the very frames in which the
original diagram was supplied. The execution comparison uses the
descent of the same rectangular matrices.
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

/-- This step in Theorem 8.6 uses the original path relations through the extracted charts.
All the named relations hold on this matrix evaluation. -/
theorem evaluateOriginalArrays_relations :
    (A.evaluateOriginalArrays law U tests).OriginalRelations :=
  (A.originalExplicitAtlas law U tests).evaluateMarked_relations (T := T) (U := U)
    (A.originalExplicitAtlas_overlap law U tests) (A.originalFixedArrays law U tests)
    (A.originalFixedArrays_compatible law U tests) (A.originalArrays_sharedCompatible law U tests)
    (A.originalColumns_compatible law U tests)

/-- The comparison in Theorem 8.6 uses the vertex counits of Proposition 7.9 on every path.
The array evaluation acts as the original diagram on the full quotient. -/
def evaluateOriginalArrays_executionIso :
    (A.evaluateOriginalArrays law U tests).originalExecution
      (A.evaluateOriginalArrays_relations law U tests) ≅ A.originalExecution law :=
  eqToIso ((A.originalExplicitAtlas law U tests).evaluateMarked_execution (T := T) (U := U)
    (A.originalExplicitAtlas_overlap law U tests) (A.originalFixedArrays law U tests)
    (A.originalFixedArrays_compatible law U tests) (A.originalArrays_sharedCompatible law U tests)
    (A.originalColumns_compatible law U tests)) ≪≫
    A.originalExplicitAtlas_executionIso law U tests

/-- This extraction step for Theorem 8.6 uses Definition 8.5 on each of the given tests.
A valid original family gives the prescribed inverse records on
the same arrays, with no choice of a second presentation. -/
def originalPrescribedRecords (decl : OriginalExtraCoordinates P T)
    (valid : ∀ r, A.HasOriginalExtrasOn decl (tests r)) (r : U.I₀) :
    (A.originalExplicitAtlas law U tests).prescribedRecord decl r := by
  have h := (A.originalExplicitAtlas_chart_iff law U tests decl r).mp (valid r)
  exact ⟨Classical.choice h.2, h.1⟩

/-- For Theorem 8.6 this existence lemma needs validity only on the original affine cover.
The evaluated original candidate lies in the same allowed locus. -/
theorem evaluateOriginalArrays_hasAtlas (decl : OriginalExtraCoordinates P T)
    (valid : ∀ r, A.HasOriginalExtrasOn decl (tests r)) :
    ∃ t : ∀ r, (A.evaluateOriginalArrays law U tests).OriginalAffineTest (U.f r),
      ∀ r, (A.evaluateOriginalArrays law U tests).HasOriginalExtrasOn decl (t r) :=
  (A.originalExplicitAtlas law U tests).evaluateMarked_hasAtlas (T := T) (U := U)
    (A.originalExplicitAtlas_overlap law U tests) (A.originalFixedArrays law U tests)
    (A.originalFixedArrays_compatible law U tests) (A.originalArrays_sharedCompatible law U tests)
    (A.originalColumns_compatible law U tests) decl
    (A.originalPrescribedRecords law U tests decl valid)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
