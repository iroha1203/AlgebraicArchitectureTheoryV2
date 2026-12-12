import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalIndexedPullbackFunctor
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateAdmittedAtlasPullback
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedCandidate

/-! # Arbitrary coefficient change on the independent admitted diagrams

## Implementation notes

Pull back the entire execution and read it in the new base before
restricting to the full subcategory. Admission is proved separately
on the original diagrams, with no reference to a chosen inverse.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} {T U : Over (Spec (.of k))}
    (J : OriginalDiagramIndex P S same)
    (f : U ⟶ T) (decl : ∀ i, OriginalExtraCoordinates (P i) T)

local notation "G" => independentLawfulGroupoid J T
local notation "H" => independentLawfulGroupoid J U
local notation "pulled" => (fun i => OriginalExtraCoordinates.pullback f (decl i))

/-- The extra locus of Definition 8.5 is preserved by the actual
marked coefficient functor of Theorem 8.6. -/
theorem coefficientMarked_admits :
    letI := G
    letI := H
    ∀ X, markedAtlasLocus J decl X →
      markedAtlasLocus J pulled ((originalIndependentPullback J f).obj X) := by
  intro X h
  exact X.2.val.admitsMarkedAtlas_pullback f (decl X.1) h

/-- Coefficient change of Theorem 8.6 on the independent full
subcategory of marked diagrams, including every translation. -/
def coefficientLocus :
    letI := G
    letI := H
    (markedAtlasLocus J decl).FullSubcategory ⥤ (markedAtlasLocus J pulled).FullSubcategory := by
  letI := G
  letI := H
  exact (markedAtlasLocus J pulled).lift ((markedAtlasLocus J decl).ι ⋙ originalIndependentPullback J f)
    (fun X => coefficientMarked_admits J f decl X.obj X.property)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
