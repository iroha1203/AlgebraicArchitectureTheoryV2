import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialIndexedContextCoefficientComponent
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalEndpointContextFamilyNativeSquare
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalEndpointShapeComponentIso

/-!
# The owning comparison between the actual mixed endpoint transports

## Implementation notes

Use the same object equalities which define the whole coefficient and context comparison.
Their canonical isomorphisms supply both components of the fiber comparison. The owning
naturality theorem identifies those components without expanding the concrete diagram
groupoid. A new chartwise natural transformation would require identifying its whole arrows
separately.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine

open CategoryTheory CategoryTheory.Limits DeclarationContext PolynomialRealizations SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
  PolynomialIndexedCoefficients PolynomialTotalTerminals PolynomialSupportedTerminals

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {I : Type u} [Groupoid.{u} I] (P : I → PolynomialDiagramSpec k)
  (Q : FiniteDiagramPresentation.{u}) (same : ∀ i, (P i).shape = Q)
  (T : OriginalDiagramIndex P Q same) (edge : Q.Edge) (side : EndpointChoice)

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
  {S : Type u} [CommRing S] [Algebra k S] (b : R →ₐ[k] S)

local notation "TCctx" => indexedContextOriginalDiagramIndex P Q same T U trees closed
  fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A
local notation "Ecoeff" => object P b E

variable (support : IndexedEndpointQuotientSupport (I := I) P Q same T U A (Sigma.fst E)
  (show Q.Vertex from selectedVertex Q edge side))

local notation "leftOrder" => endpointCoefficientThenContextFunctor P Q same T edge side U trees
  closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A E b support
local notation "rightOrder" => endpointContextThenCoefficientFunctor P Q same T edge side U trees
  closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A E b support
local notation "κ" => indexedSemanticContextCoefficientIso P Q same T U trees closed fixedSorts
  fixedTotals fixedQuantities extraSupport unitSupport A b
local notation "Eleft" => ctx Ecoeff
local notation "Eright" => object Cctx b (ctx E)
local notation "wholeEquality" => indexedContextCoefficient_object P U trees closed fixedSorts
  fixedTotals fixedQuantities extraSupport unitSupport b

/-- Rebase the coefficient-first target along the owning comparison at the
fixed record. The natural isomorphism then uses the same owning comparison
at each whole source record and on every original comparison. -/
def endpointCoefficientContextFamily_comparison :=
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedSemanticGroupoid (R := R) Cctx Q same TCctx
  letI := indexedSemanticGroupoid (R := S) Cctx Q same TCctx
  fixedEndpointAlphaAtShape_equalityComparison Cctx Q same TCctx edge side Eleft Eright
    leftOrder rightOrder (wholeEquality E) (fun x => wholeEquality x.1.fst)
    (fun {x y} f => by
      have natural := (κ).hom.naturality f.hom.fst
      have left := indexedSemanticContextCoefficientIso_hom_app P Q same T U trees closed
        fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A b x.1.fst
      have right := indexedSemanticContextCoefficientIso_hom_app P Q same T U trees closed
        fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A b y.1.fst
      rw [left, right] at natural
      exact natural)
    (endpointCoefficientContextFamily_nativeSquare P Q same T edge side U trees closed
      fixedSorts fixedTotals fixedQuantities extraSupport unitSupport A E b support)

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
