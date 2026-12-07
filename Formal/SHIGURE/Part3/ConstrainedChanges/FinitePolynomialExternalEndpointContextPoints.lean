import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalEndpointContext
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialExternalEndpointCoefficient
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramProperTerminals

/-! # External endpoint points under supported context restriction

The actual restricted external vertex acts on the original prescribed-rank
charts by the same original state function on each retained labelled vector.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory DeclarationContext PolynomialRealizations SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates PolynomialTotalTerminals
  PolynomialIndexedOriginalDiagrams PolynomialIndexedCoefficients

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
local notation "ctxIso" => indexedContextExternalEndpointIso P Q same T U trees closed fixedSorts
  fixedTotals fixedQuantities extraSupport unitSupport

variable (A : IndexedContextInput P Q same T U)
  {D E : IndexedSemanticDiagram P (R := R)} (φ : D.1 ⟶ E.1) (v : Q.Vertex)
  (α : totalAtShape (P D.1) Q (same D.1) D.2 v ≅ totalAtShape (P E.1) Q (same E.1) E.2 v)
  (base : α.hom.base = (T.theory.toTheoryIndex.theory v).map φ)

/-- Forgetting retained names in the original rank charts commutes with the
actual external identification on each test algebra. -/
theorem indexedContextExternalEndpointIso_chart
    (K : Type u) [CommRing K] [Algebra R K]
    (p : Σ s, Fin (rankAtShape (Cctx D.1) Q (same D.1) v s) → K) :
    contextRankPointsForget (P E.1) (U E.1) (trees E.1) (closed E.1) (fixedSorts E.1)
      (fixedTotals E.1) (fixedQuantities E.1) (extraSupport E.1) (unitSupport E.1) Q (same E.1) K v
      (externalEndpointPointReadout Cctx Q same (D := ctx D) (E := ctx E) v
        (ctxIso A φ v D.2 E.2 α base) K p) =
      externalEndpointPointReadout P Q same v α K (contextRankPointsForget
        (P D.1) (U D.1) (trees D.1) (closed D.1) (fixedSorts D.1) (fixedTotals D.1)
        (fixedQuantities D.1) (extraSupport D.1) (unitSupport D.1) Q (same D.1) K v p) := by
  let originalTarget := originalPointEquiv (P E.1) Q (same E.1) K E.2 v
  let contextTarget := originalPointEquiv (Cctx E.1) Q (same E.1) K (ctx E).2 v
  let forgetTarget := indexedContextPointsForget P Q same U trees closed fixedSorts fixedTotals
    fixedQuantities extraSupport unitSupport E K v
  let transported := PolynomialIndexedPoints.map K (ctxIso A φ v D.2 E.2 α base).hom
    (originalPointEquiv (Cctx D.1) Q (same D.1) K (ctx D).2 v p)
  apply originalTarget.injective
  have source := diagramContextPointsForget_chart (P D.1) (U D.1) (trees D.1) (closed D.1)
    (fixedSorts D.1) (fixedTotals D.1) (fixedQuantities D.1) (extraSupport D.1)
    (unitSupport D.1) Q (same D.1) D.2 K v p
  have target := diagramContextPointsForget_chart (P E.1) (U E.1) (trees E.1) (closed E.1)
    (fixedSorts E.1) (fixedTotals E.1) (fixedQuantities E.1) (extraSupport E.1)
    (unitSupport E.1) Q (same E.1) E.2 K v (contextTarget.symm transported)
  have targetPoints := congrArg forgetTarget (contextTarget.apply_symm_apply transported)
  have points := indexedContextExternalEndpointIso_points P Q same T U trees closed fixedSorts
    fixedTotals fixedQuantities extraSupport unitSupport A φ v D.2 E.2 α base K
      (originalPointEquiv (Cctx D.1) Q (same D.1) K (ctx D).2 v p)
  change _ = originalTarget (originalTarget.symm _)
  rw [originalTarget.apply_symm_apply]
  exact target.symm.trans (targetPoints.trans
    (points.trans (congrArg (PolynomialIndexedPoints.map K α.hom) source)))

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
