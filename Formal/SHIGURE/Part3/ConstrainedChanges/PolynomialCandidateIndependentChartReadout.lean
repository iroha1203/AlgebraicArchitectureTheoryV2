import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentMarkedCharts
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalChartObject

/-! # Exact reverse chart readout of independent original marked data -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T) (r : A.affineCover.I₀)

/-- The independent actual chart supplies the original bounded natural
polynomial vertex in its own coefficient ring and specified frame. -/
noncomputable def affineNaturalModel (z : P.shape.Vertex) :
    NaturalModel (A.affineCover.X r) (P.theory z) (P.rank z) :=
  PolynomialCandidateFullObject.model P (A.affinePulledModel (A.affineChart r)) (A.affineFrame r) z

/-- Reconstruction uses the specified frames on the actual pulled carriers
and returns the original whole pulled model. -/
theorem affineModel_recovers (z : P.shape.Vertex) :
    polynomialFramedModelReconstruction (P.equation z) (P.rank z) (P.degree z)
      (A.affinePulledModel (A.affineChart r) z) (A.affineFrame r z) = A.affinePulledModel (A.affineChart r) z :=
  polynomialFramedModelReconstruction_eq (P.equation z) (P.rank z) (P.degree z)
    (A.affinePulledModel (A.affineChart r) z) (A.affineFrame r z)

/-- The actual original chart endpoints classify every independent lawful
mixed sheaf change by its full natural linear change on the affine chart. -/
noncomputable def affineEdgeEquiv (e : P.shape.Edge) :
    SheafPolynomialChange (P.interpretation e) (A.affinePulledModel (A.affineChart r) e.1)
      (A.affinePulledModel (A.affineChart r) e.2.1) ≃
      NaturalLinearPrimitiveChange (P.interpretation e) (A.affineNaturalModel r e.1)
        (A.affineNaturalModel r e.2.1) :=
  let c := A.affineChart r
  specFreeChartChangeEquiv (R := c.ring) (S := P.theory e.1) (T := P.theory e.2.1)
    (m := P.rank e.1) (n := P.rank e.2.1) (P.degree e.1) (P.degree e.2.1)
    (A.affinePulledModel c e.1) (A.affinePulledModel c e.2.1)
    (c.frame e.1) (c.frame e.2.1) (P.interpretation e)

/-- Read the original mixed H in the same chart as both original vertices. -/
noncomputable def affineNaturalEdge (e : P.shape.Edge) :=
  A.affineEdgeEquiv r e (A.affinePulledEdge (A.affineChart r) e)

/-- The inverse returns the entire original H on this actual member of the
simultaneous affine cover, including noninvertible changes. -/
theorem affineEdge_recovers (e : P.shape.Edge) :
    (A.affineEdgeEquiv r e).symm (A.affineNaturalEdge r e) = A.affinePulledEdge (A.affineChart r) e :=
  (A.affineEdgeEquiv r e).symm_apply_apply (A.affinePulledEdge (A.affineChart r) e)

/-- Every original coefficient, generator matrix and retained parameter
entry is extracted from the actual models and maps before applying extra
equations or unit conditions. -/
noncomputable def affineRawData : P.RawData (A.affineCover.X r) :=
  PolynomialCandidateFullObject.rawData P (A.affinePulledModel (A.affineChart r)) (A.affinePulledEdge (A.affineChart r))
    (A.affineFrame r) (A.affineParameter (A.affineChart r))

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
