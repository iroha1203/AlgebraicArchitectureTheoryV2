import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSelectedComparisonVertex

/-! # Inverses of restricted native vertex maps

## Implementation notes

Restriction of the inverse comparison is tested first on its theory
arrow and then on every module column of the sheaf vertex.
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
    (E : IndependentLawfulObjects (P := P) T j) (v : S.Vertex)
local notation "w" => CategoryTheory.Functor.obj (Quotient.functor S.NamedRelation) v

local notation "D1" => independentDiagramAtShape (P := Qctx i) (same i)
    (Subtype.val (smLaw i D)) (Subtype.property (smLaw i D))
local notation "E1" => independentDiagramAtShape (P := Qctx j) (same j)
    (Subtype.val (smLaw j E)) (Subtype.property (smLaw j E))
local notation "dD" => independentDiagramAtShape_vertexTheory (P := Qctx i) (same i)
    (Subtype.val (smLaw i D)) (Subtype.property (smLaw i D)) v

local notation "inclD" => indexedSheafColumns (same := same) U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport D v

local notation "Rows" => ofIndependentDiagrams (alignment := same)
    (readIndependentLawfulObjects (P := P) T)

local notation "liftAt" => selectedComparisonVertex U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport J A

/-- Theorem 8.6, step 5. On each vertex the restriction of the inverse
comparison of Definition 8.5 undoes the restriction of the given map.
This tests the actual quotient label even for translations indistinguishable
on the names alone. -/
theorem selectedComparisonVertex_inverse (f : Comparison Rows J.theory ⟨i, D⟩ ⟨j, E⟩) :
    (liftAt D E v f).val ≫ (liftAt E D v f.symm).val = 𝟙 _ := by
  let m := liftAt D E v f
  let n := liftAt E D v f.symm
  apply nativeColumns_ext
  · have hi : (K).theory.map f.index v ≫ (K).theory.map f.symm.index v = 𝟙 _ := by
      change (K).theory.map f.index v ≫ (K).theory.map (Groupoid.inv f.index) v = 𝟙 _
      rw [← (K).theory.map_comp, Groupoid.comp_inv, (K).theory.map_id]
    apply (cancel_mono (eqToHom dD)).1
    change (m.val.base ≫ n.val.base) ≫ eqToHom dD = 𝟙 _ ≫ eqToHom dD
    rw [Category.assoc, n.property.1, ← Category.assoc, m.property.1, Category.assoc, hi,
      Category.id_comp, Category.comp_id]
  intro M
  funext x
  apply indexedSheafColumns_injective (same := same) U trees closed fixedSorts fixedTotals
    fixedQuantities extraSupport unitSupport D v M
  rw [PolynomialCandidateNativePins.map_comp, Function.comp_apply, n.property.2, m.property.2]
  have cancel : f.whole.hom.app w ≫ f.symm.whole.hom.app w = 𝟙 _ := f.whole.hom_inv_id_app w
  have atX := congrFun (PolynomialCandidateNativePins.map_comp M
    (f.whole.hom.app w) (f.symm.whole.hom.app w)) (inclD M x)
  rw [cancel, PolynomialCandidateNativePins.map_id] at atX
  rw [PolynomialCandidateNativePins.map_id]
  exact atX.symm

/-- Theorem 8.6. The restricted comparison at each vertex is a whole
native isomorphism with inverse determined by the original inverse. -/
def selectedComparisonVertexIso (f : Comparison Rows J.theory ⟨i, D⟩ ⟨j, E⟩) :
    (D1).obj w ≅ (E1).obj w where
  hom := (liftAt D E v f).val
  inv := (liftAt E D v f.symm).val
  hom_inv_id := selectedComparisonVertex_inverse U trees closed fixedSorts fixedTotals
    fixedQuantities extraSupport unitSupport J A D E v f
  inv_hom_id := by
    have h := selectedComparisonVertex_inverse U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport J A E D v f.symm
    have twice : f.symm.symm = f := by
      refine Comparison.ext ?_ rfl
      change Groupoid.inv (Groupoid.inv f.index) = f.index
      simp only [Groupoid.inv_eq_inv, IsIso.inv_inv]
    rw [twice] at h
    exact h

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
