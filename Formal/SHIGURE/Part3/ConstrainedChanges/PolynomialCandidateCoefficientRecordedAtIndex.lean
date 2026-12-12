import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCoefficientRecordedObject
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedMatrixLocus

/-! # The coefficient comparison in the admitted full subcategory

## Implementation notes

The diagram over the changed base has a specified new atlas.
Its original evaluation counit recovers the same marked comparison
over the identity of the given translation index.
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

/-- Theorem 8.6 transports the original candidate on the given
refinement and leaves its translation index unchanged. -/
def coefficientRecordedFamily (X : Σ i, RecordedCandidate decl i) :
    Σ i, RecordedCandidate pulled i :=
  ⟨X.1, coefficientRecordedObject f decl X.1 X.2⟩

/-- In Theorem 8.6 a comparison with the prescribed translation lifts
to the admitted locus by fullness, preserving that translation. -/
private def fullAtIndex (J : OriginalDiagramIndex P S same)
    (d : ∀ i, OriginalExtraCoordinates (P i) U) :
    letI := independentLawfulGroupoid J U
    ∀ D B : (markedAtlasLocus J d).FullSubcategory, ∀ φ : D.obj.1 ⟶ B.obj.1,
    {e : D.obj ≅ B.obj // e.hom.val.index = φ} →
    {e : D ≅ B // e.hom.hom.val.index = φ} := by
  letI := independentLawfulGroupoid J U
  intro D B φ e
  exact ⟨(markedAtlasLocus J d).isoMk e.val, e.property⟩

/-- The component of the coefficient square in Theorem 8.6 uses the
same recovered whole comparison over the identity translation. -/
def coefficientRecordedAtIndex (X : Σ i, RecordedCandidate decl i) :
    letI := G
    letI := H
    letI := M
    letI := N
    {e : (F).functor.obj (coefficientRecordedFamily f decl X) ≅
        (coefficientLocus J f decl).obj ((E).functor.obj X) //
      e.hom.hom.val.index = 𝟙 X.1} := by
  letI := G
  letI := H
  letI := M
  letI := N
  let C := X.2.1
  let A := C.evaluate.val
  let V := actualAffineTestCover C.U f.left
  let t := A.changedTests f C.U C.recordedTests
  let e := evaluatedMarkedIso J X.1 (A.pullback f) (A.pullbackOriginalRelations f C.evaluate.property) V t
  exact fullAtIndex J pulled ((F).functor.obj (coefficientRecordedFamily f decl X))
    ((coefficientLocus J f decl).obj ((E).functor.obj X)) (𝟙 X.1) e

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
