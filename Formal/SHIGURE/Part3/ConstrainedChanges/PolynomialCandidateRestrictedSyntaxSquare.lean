import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRestrictedSyntax

/-! # Local expression evaluation commutes with support restriction

## Implementation notes

The first square reads the same arrays after target quotation.
The second uses the natural comparison with the independent
diagram restricted on all paths and marks.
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

local notation "res" => restrictedRecorded U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport J A decl
local notation "norm" => framedNormalForm J decl
local notation "quoteS" => framedRestoration K smallDecl

/-- Theorem 8.6. Restricting on the given supported declarations
commutes with evaluation on all words. The comparison is an
isomorphism in the actual restricted independent locus. -/
def restrictedSyntaxSquare :
    letI := G
    letI := H
    restrictedSyntax U trees closed fixedSorts fixedTotals fixedQuantities extraSupport
      unitSupport J A decl ⋙ (framedSyntaxEquivalence K smallDecl).functor ≅
        (framedSyntaxEquivalence J decl).functor ⋙ smLocus := by
  letI := G
  letI := H
  letI := M
  letI := N
  exact quotedChangeSquare (norm ⋙ res) quoteS (framedNormalForm K smallDecl)
    (framedRestorationIso K smallDecl) (F).functor (norm ⋙ (E).functor ⋙ smLocus)
    (Functor.isoWhiskerLeft norm (restrictedRecordedSquare U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport J A decl))

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
