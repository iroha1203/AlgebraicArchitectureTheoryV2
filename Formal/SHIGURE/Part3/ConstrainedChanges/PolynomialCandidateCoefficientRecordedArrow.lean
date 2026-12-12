import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCoefficientRecordedSquare
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedMatrixEvaluation

/-! # The recovered arrow on the specified refinement

## Implementation notes

Keep the object map explicit in the recovered comparison so that
its domain and codomain have the original translation indices.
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
local notation "M" => recordedMatrixGroupoid J decl
local notation "N" => recordedMatrixGroupoid J pulled
local notation "E" => recordedMatrixLocusEquivalence J decl
local notation "F" => recordedMatrixLocusEquivalence J pulled

/-- The matrix arrow of Theorem 8.6 has the two re-extracted
objects in their specified original index fibers. -/
def coefficientRecordedArrow (X Y : Σ i, RecordedCandidate decl i)
    (a : RecordedMatrixHom J decl X Y) :
    RecordedMatrixHom J pulled (coefficientRecordedFamily f decl X) (coefficientRecordedFamily f decl Y) :=
  letI := M
  letI := N
  (coefficientRecorded J f decl).map (show X ⟶ Y from a)

/-- The recovered arrow of Theorem 8.6 has the same square as the
pullback of the entire independent marked comparison. -/
theorem coefficientRecordedArrow_square (X Y : Σ i, RecordedCandidate decl i)
    (a : RecordedMatrixHom J decl X Y) :
    letI := G
    letI := H
    letI := M
    letI := N
    let b : coefficientRecordedFamily f decl X ⟶ coefficientRecordedFamily f decl Y :=
      coefficientRecordedArrow J f decl X Y a
    (F).functor.map b ≫ (coefficientRecordedAtIndex J f decl Y).val.hom =
      (coefficientRecordedAtIndex J f decl X).val.hom ≫
        (coefficientLocus J f decl).map ((E).functor.map (show X ⟶ Y from a)) := by
  letI := G
  letI := H
  letI := M
  letI := N
  exact (coefficientRecordedSquare J f decl).hom.naturality (show X ⟶ Y from a)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
