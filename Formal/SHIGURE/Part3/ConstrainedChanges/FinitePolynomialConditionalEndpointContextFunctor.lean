import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalEndpointShape
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalEndpointSupportedComparisons

/-! # Supported external endpoint context functor

The original endpoint groupoid supplies every comparison of its marked
presentation. A mark identifies the original external quotient base with a
supported indexed representative. The supported comparison of those raw
representatives proves the transported endpoint triangle.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine

open CategoryTheory CategoryTheory.Limits DeclarationContext PolynomialRealizations SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
  PolynomialTotalTerminals PolynomialSupportedTerminals

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {I : Type u} [Groupoid.{u} I] (P : I → PolynomialDiagramSpec k)
  (Q : FiniteDiagramPresentation.{u}) (same : ∀ i, (P i).shape = Q)
  (T : OriginalDiagramIndex P Q same) (edge : Q.Edge) (side : EndpointChoice)

local notation "endpoint" => FinitePolynomialConditional.endpoint (R := R) P Q same T edge side
local notation "vertex" => selectedVertex Q edge side

/-- The comparison arrows of the original endpoint fiber are all retained.
Each object also presents its original external quotient base by the same
original index used for supported context restriction.

The induced category keeps the arrow set of the endpoint fiber in Construction
8.8. An object mark supplies the representative needed to restrict its external
identification by Construction 7.5. Keeping the mark on objects gives a
well-defined object assignment while retaining every original comparison
between the chosen objects. -/
abbrev MarkedIndexedEndpoint (E : IndexedSemanticDiagram P (R := R)) :=
  letI := indexedSemanticGroupoid (R := R) P Q same T
  InducedCategory (EndpointFiber endpoint ((endpoint).obj E))
    (fun x : (Σ x : EndpointFiber endpoint ((endpoint).obj E),
      {φ : x.fst.1 ⟶ E.1 //
        (fixedEndpointAlphaAtShape P Q same T edge side E x).hom.base =
          (T.theory.toTheoryIndex.theory vertex).map φ}) => x.1)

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

variable (A : IndexedContextInput P Q same T U) (E : IndexedSemanticDiagram P (R := R))

local notation "TCctx" => indexedContextOriginalDiagramIndex P Q same T U trees closed
  fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
local notation "ctxEndpoint" => FinitePolynomialConditional.endpoint (R := R) Cctx Q same TCctx edge side
local notation "ctxFunctor" => indexedSemanticContextFunctor (R := R) P Q same T U trees closed
  fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
local notation "oldAlpha" => fixedEndpointAlphaAtShape P Q same T edge side E

/-- The whole marked external identification at the actual supported
context vertices of the same original source and fixed diagram. -/
def supportedEndpointContextAlpha
    (x : MarkedIndexedEndpoint P Q same T edge side E) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    totalAtShape (Cctx x.1.fst.1) Q (same x.1.fst.1) (ctx x.1.fst).2 vertex ≅
      totalAtShape (Cctx E.1) Q (same E.1) (ctx E).2 vertex := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  exact indexedContextExternalEndpointIso P Q same T U trees closed fixedSorts fixedTotals
    fixedQuantities extraSupport unitSupport A x.2.val vertex x.1.fst.2 E.2
    (oldAlpha x.1) x.2.property

local notation "newAlpha" => supportedEndpointContextAlpha P Q same T edge side U trees closed
  fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A E

/-- Construct the actual fixed-endpoint object of the supported whole
diagram and its supported external identification. -/
def supportedEndpointContextObject (x : MarkedIndexedEndpoint P Q same T edge side E) :
    letI := indexedSemanticGroupoid (R := R) Cctx Q same TCctx
    EndpointFiber ctxEndpoint ((ctxEndpoint).obj (ctx E)) := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := R) Cctx Q same TCctx
  exact endpointFiberObj ctxEndpoint ((ctxEndpoint).obj (ctx E)) (ctx x.1.fst)
    (endpointIsoOfShape Cctx Q same TCctx edge side (ctx x.1.fst) (ctx E) (newAlpha x))

local notation "newObject" => supportedEndpointContextObject P Q same T edge side U trees closed
  fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A E

/-- Every original marked comparison transports its actual whole native
identification triangle at the selected vertex. -/
theorem supportedEndpointContextAlpha_comparison
    (support : IndexedEndpointQuotientSupport (I := I) P Q same T U A (Sigma.fst E)
      (show Q.Vertex from selectedVertex Q edge side))
    {x y : MarkedIndexedEndpoint P Q same T edge side E} (γ : x ⟶ y) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := R) Cctx Q same TCctx
    (((ctxFunctor).map γ.hom.fst).vertexIso vertex).hom ≫ (newAlpha y).hom =
      (newAlpha x).hom := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := R) Cctx Q same TCctx
  let originalArrow : x.1 ⟶ y.1 := γ.hom
  let diagramArrow : x.1.fst ⟶ y.1.fst := originalArrow.fst
  have original := fixedEndpointAlphaAtShape_comparison P Q same T edge side E originalArrow
  exact indexedContextExternalEndpointIso_comparison_of_quotientSupport
    P Q same T U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
    A diagramArrow x.2.val y.2.val vertex support (oldAlpha x.1) (oldAlpha y.1)
    x.2.property y.2.property original

/-- The actual restricted native triangle gives the comparison equation
of the same supported fixed-endpoint objects. -/
theorem supportedEndpointContextObject_comparison
    (support : IndexedEndpointQuotientSupport (I := I) P Q same T U A (Sigma.fst E)
      (show Q.Vertex from selectedVertex Q edge side))
    {x y : MarkedIndexedEndpoint P Q same T edge side E} (γ : x ⟶ y) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := R) Cctx Q same TCctx
    (ctxEndpoint).map ((ctxFunctor).map γ.hom.fst) ≫ (newObject y).iso.hom =
      (newObject x).iso.hom := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := R) Cctx Q same TCctx
  have selected := supportedEndpointContextAlpha_comparison P Q same T edge side U trees closed
    fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A E support γ
  exact endpointIsoOfShape_comparison Cctx Q same TCctx edge side (ctx E)
    ((ctxFunctor).map γ.hom.fst) (newAlpha x) (newAlpha y) selected

/-- The supported context functor transports every original endpoint
comparison in the marked presentation. -/
def supportedEndpointContextFunctor
    (support : IndexedEndpointQuotientSupport (I := I) P Q same T U A (Sigma.fst E)
      (show Q.Vertex from selectedVertex Q edge side)) :
    letI := indexedSemanticGroupoid (R := R) Cctx Q same TCctx
    MarkedIndexedEndpoint P Q same T edge side E ⥤ EndpointFiber ctxEndpoint ((ctxEndpoint).obj (ctx E)) := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := R) Cctx Q same TCctx
  exact {
    obj := newObject
    map := fun {x y} γ =>
      endpointFiberHom ctxEndpoint ((ctxEndpoint).obj (ctx E)) (x := newObject x) (y := newObject y)
        ((ctxFunctor).map γ.hom.fst) (supportedEndpointContextObject_comparison P Q same T edge side U trees closed fixedSorts
          fixedTotals fixedQuantities extraSupport unitSupport A E support γ)
    map_id := fun x => by
      apply CategoricalPullback.hom_ext
      · exact (ctxFunctor).map_id x.1.fst
      · apply Subsingleton.elim
    map_comp := fun γ δ => by
      apply CategoricalPullback.hom_ext
      · exact (ctxFunctor).map_comp γ.hom.fst δ.hom.fst
      · apply Subsingleton.elim }

/-- The supported functor acts on the marked source and its original external identification. -/
theorem supportedEndpointContextFunctor_obj
    (support : IndexedEndpointQuotientSupport (I := I) P Q same T U A (Sigma.fst E)
      (show Q.Vertex from selectedVertex Q edge side))
    (x : MarkedIndexedEndpoint P Q same T edge side E) :
    (supportedEndpointContextFunctor P Q same T edge side U trees closed fixedSorts
      fixedTotals fixedQuantities extraSupport unitSupport A E support).obj x = newObject x :=
  rfl

/-- The first component of the transported comparison is the original
diagram comparison acted on by the supported native context functor. -/
theorem supportedEndpointContextFunctor_map_fst
    (support : IndexedEndpointQuotientSupport (I := I) P Q same T U A (Sigma.fst E)
      (show Q.Vertex from selectedVertex Q edge side))
    {x y : MarkedIndexedEndpoint P Q same T edge side E} (γ : x ⟶ y) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := R) Cctx Q same TCctx
    ((supportedEndpointContextFunctor P Q same T edge side U trees closed fixedSorts
      fixedTotals fixedQuantities extraSupport unitSupport A E support).map γ).fst =
      (ctxFunctor).map γ.hom.fst :=
  rfl

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
