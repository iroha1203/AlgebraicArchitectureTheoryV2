import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRestrictedLawfulFunctor
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSelectedAffineAdmission

/-! # Restricting the independent admitted locus

## Implementation notes

Admission is checked on the actual affine tests of the input.
The arrow map is inherited by fullness, with no presentation chosen.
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
local notation "restrictSheaf" => restrictedLawfulFunctor U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport J A

/-- Definition 8.5. Restricting the original marked comparisons
preserves the supported locus of Theorem 8.6. -/
theorem restrictedLawful_admits :
    letI := G
    letI := H
    ∀ X, markedAtlasLocus J decl X →
      markedAtlasLocus K smallDecl ((restrictSheaf).obj X) := by
  intro X h
  exact selectedSheafDiagram_admits (P X.1) (U X.1) (trees X.1) (closed X.1)
    (fixedSorts X.1) (fixedTotals X.1) (fixedQuantities X.1)
    (extraSupport X.1) (unitSupport X.1) X.2.val (decl X.1) h

/-- Theorem 8.6. Supported restriction on all diagrams admitting
the affine tests of Definition 8.5, including every comparison. -/
def restrictedLocus :
    letI := G
    letI := H
    (markedAtlasLocus J decl).FullSubcategory ⥤ (markedAtlasLocus K smallDecl).FullSubcategory := by
  letI := G
  letI := H
  exact (markedAtlasLocus K smallDecl).lift ((markedAtlasLocus J decl).ι ⋙ restrictSheaf)
    (fun X => restrictedLawful_admits U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport J A decl X.obj X.property)

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
