import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedSyntaxAction

/-! # The coefficient comparison for the actual syntax equivalence

## Implementation notes

Use the same quotation square as for context restriction on
the prescribed matrix action of the coefficient family.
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

/-- The syntax action of Theorem 8.6 on the two groupoids of
Corollary 8.9, before taking the endpoint fiber. -/
def framedReindex : FramedSyntax J decl ⥤ FramedSyntax J pulled :=
  ((framedSyntaxFamily J).map (coefficientBaseArrow f decl).toLoc).toFunctor

/-- Corollary 8.9. Compose the quotation and recorded evaluation
squares of Theorem 8.6 on the two original groupoids. -/
def framedLocusSquare :
    letI := G
    letI := H
    framedReindex J f decl ⋙
      (framedSyntaxEquivalence J pulled).functor ≅
        (framedSyntaxEquivalence J decl).functor ⋙ coefficientLocus J f decl := by
  letI := G
  letI := H
  letI := recordedMatrixGroupoid J decl
  letI := recordedMatrixGroupoid J pulled
  rw [framedReindex, framedSyntaxFamily_map J f decl]
  let R := framedNormalForm J decl
  exact quotedChangeSquare (R ⋙ coefficientRecorded J f decl) (framedRestoration J pulled)
    (framedNormalForm J pulled) (framedRestorationIso J pulled)
    (recordedMatrixLocusEquivalence J pulled).functor
    (R ⋙ (recordedMatrixLocusEquivalence J decl).functor ⋙ coefficientLocus J f decl)
    (Functor.isoWhiskerLeft R (coefficientRecordedSquare J f decl))

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
