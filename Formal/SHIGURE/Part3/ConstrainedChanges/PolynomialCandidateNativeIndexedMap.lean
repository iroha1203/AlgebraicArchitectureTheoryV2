import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeIndexedBase

/-! # Lifting a comparison on a common diagram vertex

## Implementation notes

Restrict at the actual chosen representative before restoring the
common shape. The original name action determines the new base.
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
local notation "D1" => independentDiagramAtShape (P := Qctx i) (same i)
    (Subtype.val (smLaw i D)) (Subtype.property (smLaw i D))
local notation "E1" => independentDiagramAtShape (P := Qctx j) (same j)
    (Subtype.val (smLaw j E)) (Subtype.property (smLaw j E))
local notation "vD" => independentDiagramAtShape_vertexTheory (same i) D.val D.property v
local notation "vE" => independentDiagramAtShape_vertexTheory (same j) E.val E.property v
local notation "dD" => independentDiagramAtShape_vertexTheory (P := Qctx i) (same i)
    (Subtype.val (smLaw i D)) (Subtype.property (smLaw i D)) v
local notation "dE" => independentDiagramAtShape_vertexTheory (P := Qctx j) (same j)
    (Subtype.val (smLaw j E)) (Subtype.property (smLaw j E)) v
local notation "pD" => nativeVertex_atShape (P i) D.val D.property S (same i) v
local notation "pE" => nativeVertex_atShape (P j) E.val E.property S (same j) v

local notation "d" => selectedNativeVertex_atShape (P i) (U i) (trees i) (closed i)
    (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) D.val D.property S (same i) v
local notation "e" => selectedNativeVertex_atShape (P j) (U j) (trees j) (closed j)
    (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j) E.val E.property S (same j) v
local notation "inclD" => indexedSheafColumns (same := same) U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport D v
local notation "inclE" => indexedSheafColumns (same := same) U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport E v

/-- Theorem 8.6, step 5. For the index comparison of Definition 8.5
the supports of Construction 7.5 yield an arrow at the selected vertex
with the prescribed theory square and action on every column. -/
theorem nativeIndexedMap_exists (f : (D0).obj w ⟶ (E0).obj w)
    (base : f.base ≫ eqToHom vE = eqToHom vD ≫ J.theory.map φ v) :
    ∃ g : (D1).obj w ⟶ (E1).obj w,
      g.base ≫ eqToHom dE = eqToHom dD ≫ (K).theory.map φ v ∧
      ∀ (M : T.left.Modules) (x : Points M ((D1).obj w)),
        inclE M (PolynomialCandidateNativePins.map M g x) =
          PolynomialCandidateNativePins.map M f (inclD M x) := by
  let rep := indexedOriginalRepresentative P S same J U A φ v
  have support := A.supported.representative
    (⟨φ, 𝟙 (show Paths S.Vertex from v)⟩ : (⟨i,v⟩ : I × Paths S.Vertex) ⟶ ⟨j,v⟩)
  obtain ⟨g, hg, col⟩ := selectedNativeMap_exists (U i) (U j) D.val E.val rep support
    (presentNativeArrow pD pE f) (nativeIndexedBase U J A D E φ v f base)
  refine ⟨presentNativeArrow (d).symm (e).symm g, ?_, ?_⟩
  · apply presentNativeArrow_square d e dD dE
      (supportedTheoryAtShape (P i) (U i) (trees i) (closed i)
    (fixedSorts i) (fixedTotals i) (fixedQuantities i) (extraSupport i) (unitSupport i) S (same i) v)
      (supportedTheoryAtShape (P j) (U j) (trees j) (closed j)
    (fixedSorts j) (fixedTotals j) (fixedQuantities j) (extraSupport j) (unitSupport j) S (same j) v)
    exact hg.trans (indexedContextTheoryIso_hom P S same J U trees closed fixedSorts fixedTotals
      fixedQuantities extraSupport unitSupport A φ v).symm
  · intro M x
    exact presentNativeColumns_map pD pE d e M
      (selectedNativeColumn (U i) D.val _ M) (selectedNativeColumn (U j) E.val _ M)
      f g (col M) x

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
