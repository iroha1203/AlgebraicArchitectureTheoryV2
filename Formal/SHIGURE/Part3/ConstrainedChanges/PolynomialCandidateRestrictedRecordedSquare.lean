import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRestrictedRecordedAtIndex
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateLiftRecordedObjects

/-! # The evaluation square for a supported restriction

## Implementation notes

The same fully faithful lift as for arbitrary coefficient change
acts on the specified re-extractions. Its arrow map is determined
by the original marked comparison on the independent sheaves.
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

/-- Theorem 8.6. Restrict the actual recorded matrices of Definition
8.5 and recover comparison matrices on the two chosen covers. -/
def restrictedRecorded :
    letI := M
    letI := N
    (Σ i, RecordedCandidate decl i) ⥤ (Σ i, RecordedCandidate smallDecl i) := by
  letI := G
  letI := H
  letI := M
  letI := N
  exact liftRecordedObjects F ((E).functor ⋙ smLocus) smFamily (fun X => (smComponent X).val)

/-- Theorem 8.6, step 5. Restricting the given candidate and
evaluating it agrees naturally with restricting its independent
diagram, for every comparison in the matrix groupoid. -/
def restrictedRecordedSquare :
    letI := G
    letI := H
    letI := M
    letI := N
    restrictedRecorded U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport J A decl ⋙ (F).functor ≅ (E).functor ⋙ smLocus := by
  letI := G
  letI := H
  letI := M
  letI := N
  exact liftRecordedObjectsIso F ((E).functor ⋙ smLocus) smFamily (fun X => (smComponent X).val)

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
