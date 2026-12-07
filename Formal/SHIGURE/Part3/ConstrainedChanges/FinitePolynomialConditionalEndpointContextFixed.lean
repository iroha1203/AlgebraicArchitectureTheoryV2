import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalAffineEndpointCoefficient
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramProperTerminals

/-! # Fixed realizations of supported original polynomial diagram endpoints

A fixed realization that occurs at an original independent diagram vertex
has the two actual test-algebra presentations needed for context transport.
The restricted fixed realization is taken over the original coefficient
ring before any test algebra is selected.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory DeclarationContext PolynomialRealizations SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates PolynomialTotalTerminals
  PolynomialIndexedOriginalDiagrams FinitePolynomialConditionalAffine

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
  {I : Type u} (P : I → PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
  (same : ∀ i, (P i).shape = Q)
  (E : IndexedSemanticDiagram P (R := R)) (v : Q.Vertex)

local notation "b" => IsScalarTower.toAlgHom k R S

/-- The fixed realization at the original vertex is the same whole
vertex of the coefficient-extended fixed diagram. -/
theorem diagramEndpoint_fixedAtTest :
    (fixedAtTest (S := S) ⟨totalAtShape (P E.1) Q (same E.1) E.2 v⟩).of =
      totalAtShape (P E.1) Q (same E.1) (PolynomialIndexedCoefficients.object P b E).2 v :=
  (PolynomialIndexedCoefficients.vertexEquality P Q same b E v).symm

variable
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

/-- Extending the restricted fixed realization gives the actual fixed vertex
of the context of the original coefficient-extended independent diagram. -/
theorem contextDiagramEndpoint_fixedAtTest :
    (fixedAtTest (S := S) ⟨totalAtShape (Cctx E.1) Q (same E.1) (ctx E).2 v⟩).of =
      totalAtShape (Cctx E.1) Q (same E.1)
        (ctx (PolynomialIndexedCoefficients.object P b E)).2 v :=
  (diagramEndpoint_fixedAtTest Cctx Q same (ctx E) v).trans
    (congrArg (fun F : SemanticDiagram (Cctx E.1) S =>
      totalAtShape (Cctx E.1) Q (same E.1) F v)
      (indexedContextCoefficient_fiber P U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport b E).symm)

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
