import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSelectedEndpointIso
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalRetainedEndpointTheory
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSelectedComparison

/-! # Restricting a fixed-endpoint triangle of independent records

## Implementation notes

The supported quotient equation determines the new theory
component. Evaluate on retained columns to compare the state
components over that same quotient, without index faithfulness.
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
variable {i j l : I} (D : IndependentLawfulObjects (P := P) T i)
    (E : IndependentLawfulObjects (P := P) T j) (Z : IndependentLawfulObjects (P := P) T l)
    (φ : i ⟶ l) (ψ : j ⟶ l) (v : S.Vertex)
local notation "w" => CategoryTheory.Functor.obj (Quotient.functor S.NamedRelation) v

local notation "D0" => independentDiagramAtShape (same i) D.val D.property
local notation "E0" => independentDiagramAtShape (same j) E.val E.property
local notation "vD" => independentDiagramAtShape_vertexTheory (same i) D.val D.property v
local notation "vE" => independentDiagramAtShape_vertexTheory (same j) E.val E.property v
local notation "dD" => independentDiagramAtShape_vertexTheory (P := Qctx i) (same i)
    (Subtype.val (smLaw i D)) (Subtype.property (smLaw i D)) v
local notation "dE" => independentDiagramAtShape_vertexTheory (P := Qctx j) (same j)
    (Subtype.val (smLaw j E)) (Subtype.property (smLaw j E)) v
local notation "Z0" => independentDiagramAtShape (same l) Z.val Z.property
local notation "vZ" => independentDiagramAtShape_vertexTheory (same l) Z.val Z.property v
local notation "dZ" => independentDiagramAtShape_vertexTheory (P := Qctx l) (same l)
    (Subtype.val (smLaw l Z)) (Subtype.property (smLaw l Z)) v
local notation "cols" => indexedSheafColumns (same := same) U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport
local notation "Rows" => ofIndependentDiagrams (alignment := same)
    (readIndependentLawfulObjects (P := P) T)
local notation "cut" => selectedComparison U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport J A
local notation "sliceAt" => selectedEndpointArrow U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport J A
local notation "sliceIso" => selectedEndpointIso U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport J A

/-- Corollary 8.9. Restricting a whole comparison is compatible
with the external identifications at the chosen vertex. -/
theorem selectedEndpoint_triangle
    (support : IndexedEndpointQuotientSupport P S same J U A l v)
    (f : Comparison Rows J.theory ⟨i, D⟩ ⟨j, E⟩)
    (α : (D0).obj w ≅ (Z0).obj w) (β : (E0).obj w ≅ (Z0).obj w)
    (ha : α.hom.base ≫ eqToHom vZ = eqToHom vD ≫ J.theory.map φ v)
    (hb : β.hom.base ≫ eqToHom vZ = eqToHom vE ≫ J.theory.map ψ v)
    (h : f.whole.hom.app w ≫ β.hom = α.hom) :
    (cut D E f).whole.hom.app w ≫ (sliceIso E Z ψ v β hb).hom = (sliceIso D Z φ v α ha).hom := by
  let m := sliceAt D Z φ v α.hom ha
  let n := sliceAt E Z ψ v β.hom hb
  change (cut D E f).whole.hom.app w ≫ n.val = m.val
  apply nativeColumns_ext
  · have old := congrArg (fun t : (D0).obj w ⟶ (Z0).obj w => t.base) h
    change (f.whole.hom.app w).base ≫ β.hom.base = α.hom.base at old
    have hf : (f.whole.hom.app w).base ≫ eqToHom vE =
        eqToHom vD ≫ J.theory.map f.index v := f.vertex_base v
    have eq : J.theory.map f.index v ≫ J.theory.map ψ v = J.theory.map φ v := by
      apply (cancel_epi (eqToHom vD)).1
      rw [← Category.assoc, ← hf, Category.assoc, ← hb,
        ← Category.assoc, old, ha]
    have hk : ((cut D E f).whole.hom.app w).base ≫ eqToHom dE =
        eqToHom dD ≫ (K).theory.map f.index v := (cut D E f).vertex_base v
    apply (cancel_mono (eqToHom dZ)).1
    change (((cut D E f).whole.hom.app w).base ≫ n.val.base) ≫ eqToHom dZ = m.val.base ≫ eqToHom dZ
    rw [Category.assoc, n.property.1, ← Category.assoc, hk, m.property.1, Category.assoc]
    exact congrArg (fun t => eqToHom dD ≫ t) (retainedEndpointTheory U trees closed fixedSorts
      fixedTotals fixedQuantities extraSupport unitSupport J A f.index ψ φ v support eq)
  intro M
  funext x
  apply indexedSheafColumns_injective (same := same) U trees closed fixedSorts fixedTotals
    fixedQuantities extraSupport unitSupport Z v M
  rw [PolynomialCandidateNativePins.map_comp, Function.comp_apply, n.property.2, m.property.2,
    selectedComparison_columns]
  have atX := congrFun (PolynomialCandidateNativePins.map_comp M (f.whole.hom.app w) β.hom)
    (cols D v M x)
  rw [h] at atX
  exact atX.symm

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
