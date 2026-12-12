import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRestrictedRecordedSquare

/-! # The square on restricted comparison matrices

## Implementation notes

Record the naturality square with the two specified components
before projecting to the original index.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

open AlgebraicGeometry PolynomialCandidateIndependent IndependentMarkedDiagram

open PolynomialCandidateIndexedExecution PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k] {I : Type u} {P : I → PolynomialDiagramSpec k}
  {T : Over (Spec (.of k))}
  (U : (i : I) → (v : (P i).shape.Vertex) → DeclarationContext (diagramPresentation (P i) v))
  (trees : (i : I) → DiagramPathTrees (P i))
  (closed : ∀ i, (diagramPathChoices (P i) (trees i)).Closed
    (fun v => U i (show (P i).shape.Vertex from v)))
  (fixedSorts : ∀ i f s, Declaration.sort (((P i).fixedNames f).val.onSort s) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (fixedTotals : ∀ i f t, Declaration.total (((P i).fixedNames f).val.onTotal t) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (fixedQuantities : ∀ i f q, Declaration.quantity (((P i).fixedNames f).val.onQuantity q) ∈
    (U i ((P i).fixedVertex f)).declarations)
  (extraSupport : ∀ i j, (↑((P i).extraEquation j).vars : Set (P i).Coordinate) ⊆
    retainedDiagramCoordinates (P i) (U i))
  (unitSupport : ∀ i j, (↑((P i).unitValue j).vars : Set (P i).Coordinate) ⊆
    retainedDiagramCoordinates (P i) (U i))

variable [Groupoid.{u} I] {S : FiniteDiagramPresentation.{u}} {same : ∀ i, (P i).shape = S}
    (J : OriginalDiagramIndex P S same) (A : IndexedContextInput P S same J U)
local notation "K" => indexedContextOriginalDiagramIndex P S same J U trees closed
    fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A

open RealizationFamilies PolynomialCandidateNativePins

variable (decl : ∀ i, OriginalExtraCoordinates (P i) T)
local notation "G" => independentLawfulGroupoid J T
local notation "H" => independentLawfulGroupoid K T
local notation "smallDecl" => restrictedDeclarations U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport decl

local notation "M" => recordedMatrixGroupoid J decl
local notation "N" => recordedMatrixGroupoid K smallDecl
local notation "E" => recordedMatrixLocusEquivalence J decl
local notation "F" => recordedMatrixLocusEquivalence K smallDecl
local notation "smLocus" => restrictedLocus U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport J A decl

local notation "smFamily" => restrictedRecordedFamily U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport decl
local notation "smComponent" => restrictedRecordedAtIndex U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport J A decl

/-- Theorem 8.6. Recover the matrix arrow between the two specified
re-extracted objects of Definition 8.5. -/
def restrictedRecordedArrow (X Y : Σ i, RecordedCandidate decl i)
    (a : RecordedMatrixHom J decl X Y) :
    RecordedMatrixHom K smallDecl (smFamily X) (smFamily Y) :=
  letI := M
  letI := N
  (restrictedRecorded U trees closed fixedSorts fixedTotals
    fixedQuantities extraSupport unitSupport J A decl).map (show X ⟶ Y from a)

/-- Theorem 8.6. The decoded arrow on the two specified covers
gives the original square of independent marked diagrams. -/
theorem restrictedRecordedArrow_square (X Y : Σ i, RecordedCandidate decl i)
    (a : RecordedMatrixHom J decl X Y) :
    letI := G
    letI := H
    letI := M
    letI := N
    let b : smFamily X ⟶ smFamily Y := restrictedRecordedArrow U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport J A decl X Y a
    (F).functor.map b ≫ (smComponent Y).val.hom =
      (smComponent X).val.hom ≫ (smLocus).map ((E).functor.map (show X ⟶ Y from a)) := by
  letI := G
  letI := H
  letI := M
  letI := N
  exact (restrictedRecordedSquare U trees closed fixedSorts fixedTotals
    fixedQuantities extraSupport unitSupport J A decl).hom.naturality (show X ⟶ Y from a)

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
