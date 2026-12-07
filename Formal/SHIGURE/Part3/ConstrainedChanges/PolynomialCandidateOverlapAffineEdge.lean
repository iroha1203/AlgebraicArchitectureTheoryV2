import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOverlapAffineEdgeBase

/-! # Rectangular original generator families on the overlap spectrum -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointOverlap
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidatePointLocal

variable {k R U : Type u} [CommRing k] [CommRing R] [CommRing U]
  [Algebra k R] [Algebra k U] (P : PolynomialDiagramSpec k) (x : P.chart.Point (R := R))
  (f : R →ₐ[k] U)

/-- The existing original affine model pulled to the overlap coefficient ring. -/
def affinePulledModel (v : P.shape.Vertex) :
    SheafPolynomialModel (Spec (.of U)) (P.theory v) (P.rank v) (P.degree v).toSheaf :=
  (Realization.model (native P x) v).pullback (Spec.map (CommRingCat.ofHom f.toRingHom))

/-- The pullback of the original frame, used by the overlap endpoint map. -/
def affinePulledFrame (v : P.shape.Vertex) (s : (P.signature v).SortType) :
    RealizationFamilies.Marked.freeModuleSheaf (Spec (.of U)) (P.rank v s) ≅
      (affinePulledModel P x f v).str.carrier s :=
  canonicalPulledFrame (P.rank v) (Realization.model (native P x) v).str.carrier
    (Realization.frame (native P x) v) (Spec.map (CommRingCat.ofHom f.toRingHom)) s

/-- Every original rectangular mixed H is pulled with its full interpretation
and both original affine endpoints. -/
def affinePulledEdge (e : P.shape.Edge) :
    SheafPolynomialChange (P.interpretation e) (affinePulledModel P x f e.1)
      (affinePulledModel P x f e.2.1) :=
  (Realization.edge (native P x) e).pullback (Spec.map (CommRingCat.ofHom f.toRingHom))

/-- Definition 8.5's entire rectangular generator family on the overlap is
the readout of the actual pullback of the original mixed H. -/
theorem affinePulledEdge_readout (e : P.shape.Edge) :
    specFreeChartCarrierNaturalsEquiv (P.rank e.1) (P.rank e.2.1)
      (affinePulledModel P x f e.1).str.carrier (affinePulledModel P x f e.2.1).str.carrier
      (affinePulledFrame P x f e.1) (affinePulledFrame P x f e.2.1)
      (P.interpretation e).onSort (affinePulledEdge P x f e).onSort =
        (((P.chartPointCandidateEquiv x).mapCoefficients f).change e).val := by
  have mapped := affineRectangularFamily_pullback
    (R := R) (U := U) (A₀ := P.theory e.1) (B₀ := P.theory e.2.1)
    (m := P.rank e.1) (n := P.rank e.2.1) (P.degree e.1) (P.degree e.2.1)
    (Realization.model (native P x) e.1) (Realization.model (native P x) e.2.1)
    (Realization.frame (native P x) e.1) (Realization.frame (native P x) e.2.1)
    (P.interpretation e) (Realization.edge (native P x) e) f.toRingHom
  have original := Realization.edge_family (P := P) (R := R) (native P x) e
  have changed := CandidateDiagram.mapCoefficients_edge (P.chartPointCandidateEquiv x) f e
  have transported := congrArg
    (fun N : NaturalLinearStateFamily R (P.interpretation e).onSort (P.rank e.1) (P.rank e.2.1) =>
      N.semanticBaseChange f.toRingHom) original
  exact mapped.trans (transported.trans changed.symm)

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointOverlap
