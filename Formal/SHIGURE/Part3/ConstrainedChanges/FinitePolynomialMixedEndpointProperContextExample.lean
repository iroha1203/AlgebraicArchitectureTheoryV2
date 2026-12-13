import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialMixedProperContextInput
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalEndpointContextFunctor
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalEndpointShapeComparison

/-! # The original cross-index mixed comparison in the marked endpoint fiber -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedMixedEndpointContextExample

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialTotalTerminals PolynomialIndexedOriginalDiagrams PolynomialSupportedTerminals
  PolynomialIndexedMixedFixture PolynomialIndexedMixedIndex PolynomialIndexedMixedNativeExample
  PolynomialIndexedMixedContextInputExample PolynomialIndexedMixedProperContextInput
  FinitePolynomialConditionalAffine

/-- Use the chosen invertible translation between the two indices to mark the source in Construction
8.8. -/
local instance : Groupoid.{0} Bool := twoIndexGroupoid
/-- Give the source theory functor the underlying category of the chosen two-index groupoid in
Definition 8.5. -/
local instance : Category.{0} Bool := twoIndexGroupoid.toCategory

local notation "same" => fun _ : Bool => (rfl : shape = shape)
local notation "alpha" => fixedEndpointAlphaAtShape spec shape same originalIndex edge EndpointChoice.source
local notation "atSource" => endpointIsoOfShape spec shape same originalIndex edge EndpointChoice.source
local notation "F" => FinitePolynomialConditional.endpoint (R := ℤ) spec shape same originalIndex edge EndpointChoice.source
local notation "Pc" => indexedDiagramContextSpecs spec mixedProperU fiberPathTrees mixedProperPathsClosed
  mixedProperFixedSorts mixedProperFixedTotals mixedProperFixedQuantities mixedProperExtraSupport mixedProperUnitSupport
local notation "ctx" => indexedContextObject spec mixedProperU fiberPathTrees mixedProperPathsClosed
  mixedProperFixedSorts mixedProperFixedTotals mixedProperFixedQuantities mixedProperExtraSupport mixedProperUnitSupport
local notation "forget" => indexedContextPointsForget spec shape same mixedProperU fiberPathTrees mixedProperPathsClosed
  mixedProperFixedSorts mixedProperFixedTotals mixedProperFixedQuantities mixedProperExtraSupport mixedProperUnitSupport

local notation "Tc" => indexedContextOriginalDiagramIndex spec shape same originalIndex mixedProperU
  fiberPathTrees mixedProperPathsClosed mixedProperFixedSorts mixedProperFixedTotals
  mixedProperFixedQuantities mixedProperExtraSupport mixedProperUnitSupport mixedProperContextInput

/-- Use the restricted index action on integral diagrams to receive the marked comparison after
supported restriction in Corollary 8.9. -/
local instance : Groupoid (IndexedSemanticDiagram (Pc) (R := ℤ)) :=
  indexedSemanticGroupoid (R := ℤ) (Pc) shape same (Tc)

/-- Source data for Construction 8.8. The diagram at false receives the mixed source identification
over the swap to the fixed endpoint at true. -/
private def D : IndexedSemanticDiagram spec (R := ℤ) := ⟨false, diagram false⟩
/-- Target data for Construction 8.8. The diagram at true supplies the fixed endpoint and hence the
identity mark for the mixed comparison. -/
private def E : IndexedSemanticDiagram spec (R := ℤ) := ⟨true, diagram true⟩

/-- Use the original index action over ℤ to form the source fiber containing the swap and sign
comparison of Construction 8.8. -/
local instance : Groupoid (IndexedSemanticDiagram spec (R := ℤ)) :=
  indexedSemanticGroupoid (R := ℤ) spec shape same originalIndex

/-- The original positive record is marked by the full swap/minus-one source
identification into the negative record. -/
def mixedMarkedSource : MarkedIndexedEndpoint spec shape same originalIndex edge EndpointChoice.source E := by
  refine ⟨endpointFiberObj F ((F).obj E) D (atSource D E (mixedNativeComparison.vertexIso false)),
    ⟨originalIndexArrow, ?_⟩⟩
  rw [fixedEndpointAlphaAtShape_of_shape]
  exact mixedNativeComparison.vertex_base false

/-- The original negative record is marked by its identity source identification. -/
def mixedMarkedTarget : MarkedIndexedEndpoint spec shape same originalIndex edge EndpointChoice.source E := by
  refine ⟨endpointFiberObj F ((F).obj E) E (atSource E E (Iso.refl _)), ⟨𝟙 true, ?_⟩⟩
  rw [fixedEndpointAlphaAtShape_of_shape]
  exact ((originalIndex.theory.toTheoryIndex.theory false).map_id true).symm

/-- The original mixed native comparison is an arrow between these actual
original fixed-endpoint objects. -/
def mixedMarkedComparison : mixedMarkedSource ⟶ mixedMarkedTarget :=
  InducedCategory.homMk (endpointFiberHom F ((F).obj E) (x := mixedMarkedSource.1) (y := mixedMarkedTarget.1)
    mixedNativeComparison (endpointIsoOfShape_comparison spec shape same originalIndex edge
      EndpointChoice.source E mixedNativeComparison (mixedNativeComparison.vertexIso false)
      (Iso.refl _) (Category.comp_id _)))

/-- The original thin index supplies the required quotient support on the chosen proper context. -/
private theorem mixedContextSupport :
    IndexedEndpointQuotientSupport spec shape same originalIndex mixedProperU mixedProperContextInput true false :=
  indexedEndpointQuotientSupport_of_injective spec shape same originalIndex mixedProperU mixedProperContextInput
    true false (fun _ _ _ _ => InducedCategory.hom_ext (Subsingleton.elim _ _))

/-- Apply the supported context functor to the original mixed endpoint fiber. -/
abbrev mixedContextFunctor :=
  supportedEndpointContextFunctor spec shape same originalIndex edge EndpointChoice.source
    mixedProperU fiberPathTrees mixedProperPathsClosed mixedProperFixedSorts mixedProperFixedTotals mixedProperFixedQuantities
    mixedProperExtraSupport mixedProperUnitSupport mixedProperContextInput E mixedContextSupport

/-- The actual mapped arrow still runs from the false index to the true
index along the original nonidentity translation. -/
theorem mixedContextComparison_index :
    (mixedContextFunctor.map mixedMarkedComparison).fst.index = originalIndexArrow :=
  rfl

/-- On retained labelled states of the proper context, this mapped endpoint
comparison applies the original source swap and minus-one native map. -/
theorem mixedContextComparison_retained
    (K : Type) [CommRing K] [Algebra ℤ K]
    (p : PolynomialIndexedPoints.Points K (totalAtShape (Pc false) shape rfl (ctx D).2 false)) :
    forget E K false
      (PolynomialIndexedPoints.map K
        ((mixedContextFunctor.map mixedMarkedComparison).fst.vertexIso false).hom p) =
      PolynomialIndexedPoints.map K sourceVertexIso.hom (forget D K false p) := by
  change forget E K false
    (PolynomialIndexedPoints.map K
      (indexedContextVertexIso spec shape same originalIndex mixedProperU fiberPathTrees mixedProperPathsClosed
        mixedProperFixedSorts mixedProperFixedTotals mixedProperFixedQuantities mixedProperExtraSupport mixedProperUnitSupport
        mixedProperContextInput mixedNativeComparison false).hom p) =
    PolynomialIndexedPoints.map K (mixedNativeComparison.vertexIso false).hom (forget D K false p)
  exact indexedContextVertexIso_points spec shape same originalIndex mixedProperU fiberPathTrees mixedProperPathsClosed
    mixedProperFixedSorts mixedProperFixedTotals mixedProperFixedQuantities mixedProperExtraSupport mixedProperUnitSupport
    mixedProperContextInput mixedNativeComparison false K p

end SHIGURE.ConstrainedChanges.PolynomialIndexedMixedEndpointContextExample
