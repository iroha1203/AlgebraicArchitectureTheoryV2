import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSelectedEndpointArrow

/-! # Cancellation at one supported vertex

## Implementation notes

Use the quotient comparison on the theory and test the state
map on retained columns. This only uses the one-sided inverse
equation on each of the two original components.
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

local notation "Qctx" => indexedDiagramContextSpecs P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport

variable [Groupoid.{u} I] {S : FiniteDiagramPresentation.{u}} {same : ∀ i, (P i).shape = S}
    (J : OriginalDiagramIndex P S same) (A : IndexedContextInput P S same J U)
local notation "K" => indexedContextOriginalDiagramIndex P S same J U trees closed
    fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
local notation "smLaw" => restrictedLawfulObject U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport

open RealizationFamilies PolynomialCandidateNativePins
variable {i j : I} (D : IndependentLawfulObjects (P := P) T i)
    (E : IndependentLawfulObjects (P := P) T j) (φ : i ⟶ j) (v : S.Vertex)
local notation "w" => CategoryTheory.Functor.obj (Quotient.functor S.NamedRelation) v

local notation "D0" => independentDiagramAtShape (same i) D.val D.property
local notation "E0" => independentDiagramAtShape (same j) E.val E.property
local notation "vD" => independentDiagramAtShape_vertexTheory (same i) D.val D.property v
local notation "vE" => independentDiagramAtShape_vertexTheory (same j) E.val E.property v
local notation "dD" => independentDiagramAtShape_vertexTheory (P := Qctx i) (same i)
    (Subtype.val (smLaw i D)) (Subtype.property (smLaw i D)) v
local notation "inclD" => indexedSheafColumns (same := same) U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport D v

local notation "sliceAt" => selectedEndpointArrow U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport J A

/-- Corollary 8.9. Restricting at the selected vertex preserves
the inverse equations for the external endpoint identification. -/
theorem selectedEndpoint_cancel (ψ : j ⟶ i) (f : (D0).obj w ⟶ (E0).obj w)
    (g : (E0).obj w ⟶ (D0).obj w)
    (hf : f.base ≫ eqToHom vE = eqToHom vD ≫ J.theory.map φ v)
    (hg : g.base ≫ eqToHom vD = eqToHom vE ≫ J.theory.map ψ v)
    (hi : φ ≫ ψ = 𝟙 i) (h : f ≫ g = 𝟙 _) :
    (sliceAt D E φ v f hf).val ≫ (sliceAt E D ψ v g hg).val = 𝟙 _ := by
  let m := sliceAt D E φ v f hf
  let n := sliceAt E D ψ v g hg
  apply nativeColumns_ext
  · have hK : (K).theory.map φ v ≫ (K).theory.map ψ v = 𝟙 _ := by
      rw [← (K).theory.map_comp, hi, (K).theory.map_id]
    apply (cancel_mono (eqToHom dD)).1
    change (m.val.base ≫ n.val.base) ≫ eqToHom dD = 𝟙 _ ≫ eqToHom dD
    rw [Category.assoc, n.property.1, ← Category.assoc, m.property.1, Category.assoc, hK,
      Category.id_comp, Category.comp_id]
  intro M
  funext x
  apply indexedSheafColumns_injective (same := same) U trees closed fixedSorts fixedTotals
    fixedQuantities extraSupport unitSupport D v M
  rw [PolynomialCandidateNativePins.map_comp, Function.comp_apply, n.property.2, m.property.2]
  have atX := congrFun (PolynomialCandidateNativePins.map_comp M f g) (inclD M x)
  rw [h, PolynomialCandidateNativePins.map_id] at atX
  rw [PolynomialCandidateNativePins.map_id]
  exact atX.symm

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
