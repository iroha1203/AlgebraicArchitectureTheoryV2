import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialIndexedContextCoefficientComponent

/-! # Readout of the original indexed coefficient/context isomorphism -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory DeclarationContext PolynomialRealizations SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates PolynomialTotalTerminals
  PolynomialIndexedOriginalDiagrams PolynomialIndexedCoefficients PolynomialIndexedNativeComparisons



section Readout

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {I : Type u} [Groupoid.{u} I] (P : I → PolynomialDiagramSpec k)
  (Q : FiniteDiagramPresentation.{u}) (same : ∀ i, (P i).shape = Q)
  (T : OriginalDiagramIndex P Q same)

/-- At an original vertex the native groupoid reads its actual model and
whole vertex identification. -/
private def indexedVertexCoreReadout (v : Q.Vertex) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    IndexedSemanticDiagram P (R := R) ⥤ Core (TotalCategory (polynomialTotalSemantics R)) := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  exact {
    obj := fun D => ⟨totalAtShape (P D.1) Q (same D.1) D.2 v⟩
    map := fun γ => ⟨γ.vertexIso v⟩
    map_id := fun _ => by apply Core.hom_ext; rfl
    map_comp := fun _ _ => by apply Core.hom_ext; rfl }

end Readout

/-- The image of a component specified by an object equality is the actual
image of its forward arrow. -/
private def readCoreComponent {C M : Type*} [Category C] [Category M]
    (F : C ⥤ Core M) {X Y : C} {f : X ⟶ Y} {p : X = Y} (_ : f = eqToHom p) :
    (F.obj X).of ≅ (F.obj Y).of :=
  (F.map f).iso

/-- The native image of an equality component is the equality of its image
objects. The proof is at the level of the generic vertex readout functor. -/
private theorem readCoreComponent_eq {C M : Type*} [Category C] [Category M]
    (F : C ⥤ Core M) {X Y : C} {f : X ⟶ Y} {p : X = Y} (h : f = eqToHom p) :
    readCoreComponent F h = eqToIso (congrArg (fun X => (F.obj X).of) p) := by
  subst f
  cases p
  simp only [readCoreComponent, eqToHom_refl, F.map_id, eqToIso_refl] <;> rfl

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
local notation "κComponent" =>
  indexedSemanticContextCoefficientIso_hom_app P Q same T U trees closed fixedSorts fixedTotals
    fixedQuantities extraSupport unitSupport A b

/-- The actual forward component of the native coefficient/context
isomorphism at the selected original diagram vertex. -/
def externalEndpointContextCoefficientActualVertexIso
    (B : IndexedSemanticDiagram P (R := R)) (v : Q.Vertex) :
    totalAtShape (Cctx B.1) Q (same B.1) (ctx (object P b B)).2 v ≅
      totalAtShape (Cctx B.1) Q (same B.1) (object Cctx b (ctx B)).2 v := by
  letI := indexedSemanticGroupoid (R := S) Cctx Q same (TCctx)
  exact readCoreComponent (indexedVertexCoreReadout (R := S) Cctx Q same (TCctx) v) (κComponent B)

/-- The actual forward vertex component is the original same-model
comparison in the proved external endpoint square. -/
theorem externalEndpointContextCoefficientVertexIso_app
    (B : IndexedSemanticDiagram P (R := R)) (v : Q.Vertex) :
    externalEndpointContextCoefficientActualVertexIso P Q same T U trees closed fixedSorts
      fixedTotals fixedQuantities extraSupport unitSupport A b B v =
      externalEndpointContextCoefficientVertexIso P Q same U trees closed fixedSorts fixedTotals
        fixedQuantities extraSupport unitSupport b B v := by
  letI := indexedSemanticGroupoid (R := S) Cctx Q same (TCctx)
  exact readCoreComponent_eq (indexedVertexCoreReadout (R := S) Cctx Q same (TCctx) v) (κComponent B)

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
