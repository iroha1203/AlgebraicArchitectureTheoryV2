import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialExternalEndpointContextCoefficientComparison

/-! # The forward component of the original indexed coefficient/context isomorphism -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory DeclarationContext PolynomialRealizations SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates PolynomialTotalTerminals
  PolynomialIndexedOriginalDiagrams PolynomialIndexedCoefficients PolynomialIndexedNativeComparisons



variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {I : Type u} [Groupoid.{u} I]
  (P : I → PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
  (same : ∀ i, (P i).shape = Q) (T : OriginalDiagramIndex P Q same)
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

local notation "Cctx" => indexedDiagramContextSpecs P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport
local notation "ctx" => indexedContextObject P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport
variable (A : IndexedContextInput P Q same T U)

variable {S : Type u} [CommRing S] [Algebra k S] (b : R →ₐ[k] S)

local notation "TCctx" => indexedContextOriginalDiagramIndex P Q same T U trees closed
  fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
local notation "contextCoeff" => indexedSemanticContextCoefficientIso P Q same T U trees closed
  fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A b

/-- The owning natural transformation reads its original object equality
at each independent diagram. Only the forward component is projected. -/
theorem indexedSemanticContextCoefficientIso_hom_app
    (B : IndexedSemanticDiagram P (R := R)) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := S) P Q same T
    letI := indexedSemanticGroupoid (R := R) Cctx Q same (TCctx)
    letI := indexedSemanticGroupoid (R := S) Cctx Q same (TCctx)
    (contextCoeff).hom.app B =
      eqToHom (indexedContextCoefficient_object P U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport b B) := by
  dsimp only [indexedSemanticContextCoefficientIso, NatIso.ofComponents_hom_app, eqToIso.hom]

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
