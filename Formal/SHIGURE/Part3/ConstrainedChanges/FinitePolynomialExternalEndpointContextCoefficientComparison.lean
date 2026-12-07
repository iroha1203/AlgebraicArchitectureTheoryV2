import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialExternalEndpointCoefficient
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramProperTerminals

/-! # The original coefficient/context comparison at external endpoints -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory DeclarationContext PolynomialRealizations SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates PolynomialTotalTerminals
  PolynomialIndexedOriginalDiagrams PolynomialIndexedCoefficients

section Fiber

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {I : Type u} (P : I → PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
  (same : ∀ i, (P i).shape = Q) {i : I} {D E : SemanticDiagram (P i) R} (h : D = E)
  (v : Q.Vertex)

/-- The native vertex comparison of an equality at the same original
diagram index. -/
def indexedVertexFiberEqIso :
    totalAtShape (P i) Q (same i) D v ≅ totalAtShape (P i) Q (same i) E v :=
  eqToIso (congrArg (fun B => totalAtShape (P i) Q (same i) B v) h)

/-- The same-index vertex equality has the original identity theory map. -/
theorem indexedVertexFiberEqIso_base :
    (indexedVertexFiberEqIso P Q same h v).hom.base = 𝟙 _ := by
  cases h
  rfl

/-- The same-index vertex equality changes no original prescribed-rank coordinate. -/
theorem indexedVertexFiberEqIso_chart
    (K : Type u) [CommRing K] [Algebra R K] :
    externalEndpointPointReadout P Q same (D := ⟨i,D⟩) (E := ⟨i,E⟩) v
      (indexedVertexFiberEqIso P Q same h v) K = id := by
  cases h
  funext p
  change (originalPointEquiv (P i) Q (same i) K D v).symm
    (PolynomialIndexedPoints.map K (𝟙 _) (originalPointEquiv (P i) Q (same i) K D v p)) = p
  rw [PolynomialIndexedPoints.map_id]
  exact (originalPointEquiv (P i) Q (same i) K D v).symm_apply_apply p

end Fiber

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {I : Type u}
  (P : I → PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
  (same : ∀ i, (P i).shape = Q)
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
variable {S : Type u} [CommRing S] [Algebra k S] (b : R →ₐ[k] S)

/-- At the actual original diagram the two coefficient/context orders
have the native same-index comparison induced by their original fiber equality. -/
def externalEndpointContextCoefficientVertexIso (B : IndexedSemanticDiagram P (R := R))
    (v : Q.Vertex) :
    totalAtShape (Cctx B.1) Q (same B.1) (ctx (object P b B)).2 v ≅
      totalAtShape (Cctx B.1) Q (same B.1) (object Cctx b (ctx B)).2 v :=
  eqToIso (congrArg (fun D : IndexedSemanticDiagram Cctx (R := S) =>
    totalAtShape (Cctx D.1) Q (same D.1) D.2 v)
    (indexedContextCoefficient_object P U trees closed fixedSorts fixedTotals fixedQuantities
      extraSupport unitSupport b B))

/-- The actual context/coefficient comparison has identity theory base at
each original indexed vertex. -/
theorem externalEndpointContextCoefficientVertexIso_base
    (B : IndexedSemanticDiagram P (R := R)) (v : Q.Vertex) :
    (externalEndpointContextCoefficientVertexIso P Q same U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport b B v).hom.base = 𝟙 _ :=
  indexedVertexFiberEqIso_base Cctx Q same
    (indexedContextCoefficient_fiber P U trees closed fixedSorts fixedTotals fixedQuantities
      extraSupport unitSupport b B) v

/-- The actual context/coefficient comparison changes no prescribed-rank
coordinate on any algebra. -/
theorem externalEndpointContextCoefficientVertexIso_chart
    (B : IndexedSemanticDiagram P (R := R)) (v : Q.Vertex)
    (K : Type u) [CommRing K] [Algebra S K] :
    externalEndpointPointReadout Cctx Q same (D := ctx (object P b B)) (E := object Cctx b (ctx B))
      v (externalEndpointContextCoefficientVertexIso P Q same U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport b B v) K = id :=
  indexedVertexFiberEqIso_chart Cctx Q same
    (indexedContextCoefficient_fiber P U trees closed fixedSorts fixedTotals fixedQuantities
      extraSupport unitSupport b B) v K

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
