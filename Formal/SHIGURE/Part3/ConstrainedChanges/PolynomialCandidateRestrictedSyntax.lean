import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateQuotedChange
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRestrictedRecordedSquare

/-! # Context restriction on the original syntax

## Implementation notes

Normalize and retain the actual declarations and their support
on the recorded chart. Use the same quotation as for arbitrary
changes of coefficients.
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
local notation "smallDecl" => restrictedDeclarations U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport decl

local notation "M" => recordedMatrixGroupoid J decl
local notation "N" => recordedMatrixGroupoid K smallDecl
local notation "res" => restrictedRecorded U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport J A decl
local notation "norm" => framedNormalForm J decl
local notation "quoteS" => framedRestoration K smallDecl

/-- Theorem 8.6. Restrict each marked expression family and
every comparison word, then quote on the retained charts. -/
def restrictedSyntax : FramedSyntax J decl ⥤ FramedSyntax K smallDecl :=
  letI := M
  letI := N
  quotedChange (norm ⋙ res) quoteS

/-- Theorem 8.6. The entire normal form is the specified
restriction on the original cover, including its inverse records. -/
theorem restrictedSyntax_obj (x : FramedSyntax J decl) :
    letI := M
    letI := N
    (framedNormalForm K smallDecl).obj
      ((restrictedSyntax U trees closed fixedSorts fixedTotals fixedQuantities extraSupport
        unitSupport J A decl).obj x) = (res).obj ((norm).obj x) :=
  letI := M
  letI := N
  framedRestoration_obj K smallDecl ((res).obj ((norm).obj x))

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
