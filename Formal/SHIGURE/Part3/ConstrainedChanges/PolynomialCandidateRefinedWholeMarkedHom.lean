import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRefinedPinMatrix
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalMatchedPins
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRefinedWholeMatrixReadout

/-! # Simultaneous original pin constraints on the full common-refinement comparison -/

universe u w

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidateCommonRefinement PolynomialCandidateRefinedEndpointGL
open PolynomialCandidateComparisonFrames

variable {k : Type u} [CommRing k] {P Q : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {C E : FppfCover.{u,u} T.left}
    (D : RawPairwiseGL P T C) (F : RawPairwiseGL Q T E)
    (shape : P.shape = Q.shape)

/-- Use shape equality to locate the target of each Definition 8.5 mark in the refined whole
comparison. -/
private abbrev comparisonQuiver := PolynomialCandidateCommonShape.quiverOfEq shape

variable
    (a : ∀ z : P.shape.Vertex, Interpretation (P.theory z) (Q.theory ((comparisonQuiver shape).obj z)))
    (α : ∀ z : P.shape.Vertex, P.theory z ≅ Q.theory ((comparisonQuiver shape).obj z))
    (ha : ∀ z, Theory.ofInterpretation (a z) = (α z).hom)
    (q : ∀ e : P.shape.Edge, Theory.ofInterpretation (P.interpretation e) ≫ (α e.2.1).hom =
      (α e.1).hom ≫ Theory.ofInterpretation
        (Q.interpretation (PolynomialCandidateGlobalHom.targetEdge (comparisonQuiver shape) e)))
    (ranks : ∀ z s, Q.rank ((comparisonQuiver shape).obj z) ((a z).onSort s) = P.rank z s)

local notation "R" => PolynomialCandidateCommonRefinement.cover C E
local notation "lawD" => D.originalPointLocalLaws
local notation "lawF" => F.originalPointLocalLaws
local notation "targetRelations" =>
  polynomialCandidateTargetRelations_of_commonShape shape F.localDiagram lawF

variable (pin : RefinedPinPair D F shape a)

/-- Test the matched Definition 8.5 pin in the projected frames using the whole family's matrix at
its sort. -/
private abbrev chartPinEquation (G : RefinedWholeMatrixGL D F shape a α ha q ranks) (r : (R).I₀) : Prop :=
  PinMatrixSquare R
    (fun i => refinedSourceFrame (E := E) D pin.vertex i pin.sort)
    (fun i => refinedTargetFrame (C := C) F shape a ranks pin.vertex i pin.sort)
    pin.source pin.target r ((((G.val pin.vertex).val r).matrices) pin.sort)

/-- The same original pin has its literal matrix test on this common chart. -/
abbrev refinedWholePinMatrixSquare (G : RefinedWholeMatrixGL D F shape a α ha q ranks) (r : (R).I₀) : Prop :=
  chartPinEquation D F shape a α ha q ranks pin G r

/-- The evaluated whole comparison preserves the same actual global pin
exactly when the same original GL satisfies its rectangular pin equation
on every selected common chart. -/
theorem refinedWholePinEquation_iff_matrix
    (G : RefinedWholeMatrixGL D F shape a α ha q ranks) :
    originalPinEquation D F shape a α ha pin ((refinedWholeMatrixHomEquiv D F shape a α ha q ranks) G) ↔
      ∀ r, chartPinEquation D F shape a α ha q ranks pin G r := by
  let W := (refinedWholeMatrixHomEquiv D F shape a α ha q ranks) G
  let c := nativeEndpoint D F shape a α ha W pin.vertex
  let h := (c.onSort pin.sort).hom
  have readout (r : (R).I₀) :
      (Scheme.Modules.pullback ((R).f r)).map h =
      (frameGL (refinedSourceFrame (E := E) D pin.vertex r pin.sort)
        (refinedTargetFrame (C := C) F shape a ranks pin.vertex r pin.sort)
        (((G.val pin.vertex).val r).matrices pin.sort)).hom := by
    have recovery := refinedWholeMatrixHomEquiv_vertex_restrict D F shape a α ha q ranks G pin.vertex r
    exact (congrArg (fun e => (e.onSort pin.sort).hom) recovery).trans
      (congrArg Iso.hom (((G.val pin.vertex).val r).evaluate_onSort pin.sort))
  exact pin_iff_matrix R _ _ pin.source pin.target
    ((F.globalModel ((comparisonQuiver shape).obj pin.vertex)).carrierRank
      ((a pin.vertex).onSort pin.sort)).1.quasiCoherent h _ readout

/-- Keep all named conditions on the same comparison. The native Hom
checks the original global maps, and the matrix Hom checks the corresponding
full matrix equations on all selected members of the literal common cover. -/
def refinedWholeMarkedHomEquiv {Names : Type w} (pins : Names → RefinedPinPair D F shape a) :
    {G : RefinedWholeMatrixGL D F shape a α ha q ranks //
      ∀ p r, chartPinEquation D F shape a α ha q ranks (pins p) G r} ≃
    {W : NativeWhole D F shape α // ∀ p, originalPinEquation D F shape a α ha (pins p) W} :=
  Equiv.subtypeEquiv (refinedWholeMatrixHomEquiv D F shape a α ha q ranks) (fun G =>
    forall_congr' (fun p => (refinedWholePinEquation_iff_matrix D F shape a α ha q ranks (pins p) G).symm))

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
