import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialExternalEndpointContextCoefficientComparison
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialExternalEndpointContextCoefficientPoints

/-! # The whole coefficient/context square on an external endpoint

The actual indexed coefficient/context comparison at each original whole
diagram intertwines the two transports of the original external identification.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients

open CategoryTheory PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates PolynomialTotalTerminals PolynomialIndexedOriginalDiagrams

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {I : Type u} (P : I → PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
  (same : ∀ i, (P i).shape = Q) {D E F : IndexedSemanticDiagram P (R := R)}
  (v : Q.Vertex)

/-- The prescribed-rank chart reads the actual composition of external
identifications as composition of their labelled point functions. -/
theorem externalEndpointPointReadout_trans
    (α : totalAtShape (P D.1) Q (same D.1) D.2 v ≅ totalAtShape (P E.1) Q (same E.1) E.2 v)
    (β : totalAtShape (P E.1) Q (same E.1) E.2 v ≅ totalAtShape (P F.1) Q (same F.1) F.2 v)
    (K : Type u) [CommRing K] [Algebra R K] :
    externalEndpointPointReadout P Q same v (α ≪≫ β) K =
      externalEndpointPointReadout P Q same v β K ∘
        externalEndpointPointReadout P Q same v α K := by
  funext p
  simp only [externalEndpointPointReadout, Function.comp_apply, Iso.trans_hom,
    PolynomialIndexedPoints.map_comp, Equiv.apply_symm_apply]

/-- A fixed quotient base and every labelled state chart determine the
whole external identification, including its inverse. -/
theorem externalEndpointPointReadout_iso_ext
    {α β : totalAtShape (P D.1) Q (same D.1) D.2 v ≅ totalAtShape (P E.1) Q (same E.1) E.2 v}
    (base : α.hom.base = β.hom.base)
    (points : ∀ (K : Type u) [CommRing K] [Algebra R K],
      externalEndpointPointReadout P Q same v α K = externalEndpointPointReadout P Q same v β K) :
    α = β := by
  apply Iso.ext
  apply PolynomialIndexedPoints.hom_ext base
  intro K _ _
  funext p
  apply (originalPointEquiv (P E.1) Q (same E.1) K E.2 v).symm.injective
  have h := congrFun (points K) ((originalPointEquiv (P D.1) Q (same D.1) K D.2 v).symm p)
  simpa only [externalEndpointPointReadout, Function.comp_apply, Equiv.apply_symm_apply] using h

/-- Compare the two native composites before inserting specific diagram
objects. The fixed quotient equation and the complete point charts supply
the two fields of native Hom equality. -/
theorem externalEndpointSquare_of_chart
    {D₀ D₁ E₀ E₁ : IndexedSemanticDiagram P (R := R)}
    (left : totalAtShape (P D₀.1) Q (same D₀.1) D₀.2 v ≅
      totalAtShape (P E₀.1) Q (same E₀.1) E₀.2 v)
    (right : totalAtShape (P D₁.1) Q (same D₁.1) D₁.2 v ≅
      totalAtShape (P E₁.1) Q (same E₁.1) E₁.2 v)
    (source : totalAtShape (P D₀.1) Q (same D₀.1) D₀.2 v ≅
      totalAtShape (P D₁.1) Q (same D₁.1) D₁.2 v)
    (target : totalAtShape (P E₀.1) Q (same E₀.1) E₀.2 v ≅
      totalAtShape (P E₁.1) Q (same E₁.1) E₁.2 v)
    (base : left.hom.base ≫ target.hom.base = source.hom.base ≫ right.hom.base)
    (points : ∀ (K : Type u) [CommRing K] [Algebra R K],
      externalEndpointPointReadout P Q same v target K ∘
          externalEndpointPointReadout P Q same v left K =
        externalEndpointPointReadout P Q same v right K ∘
          externalEndpointPointReadout P Q same v source K) :
    left ≪≫ target = source ≪≫ right := by
  apply externalEndpointPointReadout_iso_ext P Q same v base
  intro K _ _
  rw [externalEndpointPointReadout_trans P Q same v left target,
    externalEndpointPointReadout_trans P Q same v source right]
  exact points K

end SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients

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
local notation "ctxIso" => indexedContextExternalEndpointIso P Q same T U trees closed fixedSorts
  fixedTotals fixedQuantities extraSupport unitSupport
variable (A : IndexedContextInput P Q same T U)
  {D E : IndexedSemanticDiagram P (R := R)} (φ : D.1 ⟶ E.1) (v : Q.Vertex)
  (α : totalAtShape (P D.1) Q (same D.1) D.2 v ≅ totalAtShape (P E.1) Q (same E.1) E.2 v)
  (base : α.hom.base = (T.theory.toTheoryIndex.theory v).map φ)

variable {S : Type u} [CommRing S] [Algebra k S] (b : R →ₐ[k] S)

local notation "ctxTheory" => indexedContextOriginalTheoryIndex P Q same T U trees closed
  fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A

local notation "κ" => externalEndpointContextCoefficientVertexIso P Q same U trees closed
  fixedSorts fixedTotals fixedQuantities extraSupport unitSupport b

local notation "αc" => externalEndpointCoefficientThenContext P Q same T U trees closed
  fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A φ v α base b
local notation "cα" => externalEndpointContextThenCoefficient P Q same T U trees closed
  fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A φ v α base b

/-- The two orders preserve the same original supported quotient theory
arrow of the external identification. -/
private theorem indexedContextExternalEndpointCoefficient_base :
    (αc).hom.base ≫ (κ E v).hom.base =
      (κ D v).hom.base ≫ (cα).hom.base := by
  have leftBase : (αc).hom.base = (ctxTheory).map φ v :=
    indexedContextExternalEndpointIso_base P Q same T U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport A φ v (object P b D).2 (object P b E).2
      (externalEndpointCoefficientIso P Q same b v α)
      ((externalEndpointCoefficientIso_base P Q same b v α).trans base)
  have rightBase : (cα).hom.base = (ctxTheory).map φ v :=
    (externalEndpointCoefficientIso_base Cctx Q same b (D := ctx D) (E := ctx E) v
      (ctxIso A φ v D.2 E.2 α base)).trans
      (indexedContextExternalEndpointIso_base P Q same T U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport A φ v D.2 E.2 α base)
  have sourceBase := externalEndpointContextCoefficientVertexIso_base P Q same U trees closed
    fixedSorts fixedTotals fixedQuantities extraSupport unitSupport b D v
  have targetBase := externalEndpointContextCoefficientVertexIso_base P Q same U trees closed
    fixedSorts fixedTotals fixedQuantities extraSupport unitSupport b E v
  rw [leftBase, rightBase, sourceBase, targetBase, Category.comp_id, Category.id_comp]

/-- The two actual whole external identifications are intertwined by the
owning coefficient/context comparisons of both whole diagrams. -/
theorem indexedContextExternalEndpointCoefficient :
    αc ≪≫ κ E v = κ D v ≪≫ cα :=
  externalEndpointSquare_of_chart Cctx Q same v
    (D₀ := ctx (object P b D)) (D₁ := object Cctx b (ctx D))
    (E₀ := ctx (object P b E)) (E₁ := object Cctx b (ctx E))
    αc cα (κ D v) (κ E v)
    (indexedContextExternalEndpointCoefficient_base P Q same T U trees closed fixedSorts
      fixedTotals fixedQuantities extraSupport unitSupport A φ v α base b)
    (fun K _ _ => by
      have source := externalEndpointContextCoefficientVertexIso_chart P Q same U trees closed
        fixedSorts fixedTotals fixedQuantities extraSupport unitSupport b D v K
      have target := externalEndpointContextCoefficientVertexIso_chart P Q same U trees closed
        fixedSorts fixedTotals fixedQuantities extraSupport unitSupport b E v K
      rw [source, target, Function.comp_id, Function.id_comp]
      exact indexedContextExternalEndpointCoefficient_chart P Q same T U trees closed fixedSorts
        fixedTotals fixedQuantities extraSupport unitSupport A φ v α base b K)

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
