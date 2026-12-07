import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialExternalEndpointContextPoints

/-! # Coefficient and context transports of the same external endpoint

The two actual transports of the original external identification have equal
full state maps in the original prescribed-rank charts on all target algebras.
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

variable {S : Type u} [CommRing S] [Algebra k S] (b : R →ₐ[k] S)

/-- Apply the unchanged original supported theory representative after
changing coefficients on both original whole diagrams and their identification. -/
def externalEndpointCoefficientThenContext :
    totalAtShape (Cctx D.1) Q (same D.1) (ctx (object P b D)).2 v ≅
      totalAtShape (Cctx E.1) Q (same E.1) (ctx (object P b E)).2 v :=
  ctxIso A φ v (object P b D).2 (object P b E).2 (externalEndpointCoefficientIso P Q same b v α)
    ((externalEndpointCoefficientIso_base P Q same b v α).trans base)

/-- Change coefficients on the original restricted whole model vertices
and the actual restricted external identification. -/
def externalEndpointContextThenCoefficient :
    totalAtShape (Cctx D.1) Q (same D.1) (object Cctx b (ctx D)).2 v ≅
      totalAtShape (Cctx E.1) Q (same E.1) (object Cctx b (ctx E)).2 v :=
  externalEndpointCoefficientIso Cctx Q same b (D := ctx D) (E := ctx E) v
    (ctxIso A φ v D.2 E.2 α base)

/-- The same original external identification gives the same complete labelled
state function in both orders, on every target algebra. -/
theorem indexedContextExternalEndpointCoefficient_chart
    (K : Type u) [CommRing K] [Algebra S K] :
    externalEndpointPointReadout Cctx Q same (D := ctx (object P b D)) (E := ctx (object P b E)) v
        (externalEndpointCoefficientThenContext P Q same T U trees closed fixedSorts fixedTotals
          fixedQuantities extraSupport unitSupport A φ v α base b) K =
      externalEndpointPointReadout Cctx Q same (D := object Cctx b (ctx D))
        (E := object Cctx b (ctx E)) v
        (externalEndpointContextThenCoefficient P Q same T U trees closed fixedSorts fixedTotals
          fixedQuantities extraSupport unitSupport A φ v α base b) K := by
  letI : Algebra R K := Algebra.compHom K b.toRingHom
  funext p
  apply contextRankPointsForget_injective (P E.1) (U E.1) (trees E.1) (closed E.1)
    (fixedSorts E.1) (fixedTotals E.1) (fixedQuantities E.1) (extraSupport E.1)
    (unitSupport E.1) Q (same E.1) (object P b E).2 K v
  have original := externalEndpointCoefficientIso_chart P Q same b v α K
  have selected := externalEndpointCoefficientIso_chart Cctx Q same b (D := ctx D) (E := ctx E) v
    (ctxIso A φ v D.2 E.2 α base) K
  have before := indexedContextExternalEndpointIso_chart P Q same T U trees closed fixedSorts
    fixedTotals fixedQuantities extraSupport unitSupport A (D := object P b D) (E := object P b E)
    φ v (externalEndpointCoefficientIso P Q same b v α)
    ((externalEndpointCoefficientIso_base P Q same b v α).trans base) K p
  have after := indexedContextExternalEndpointIso_chart P Q same T U trees closed fixedSorts
    fixedTotals fixedQuantities extraSupport unitSupport A φ v α base K p
  let forgetTarget := contextRankPointsForget (P E.1) (U E.1) (trees E.1) (closed E.1)
    (fixedSorts E.1) (fixedTotals E.1) (fixedQuantities E.1) (extraSupport E.1)
    (unitSupport E.1) Q (same E.1) K v
  exact before.trans ((congrFun original _).trans
    (after.symm.trans (congrArg forgetTarget (congrFun selected p).symm)))

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
