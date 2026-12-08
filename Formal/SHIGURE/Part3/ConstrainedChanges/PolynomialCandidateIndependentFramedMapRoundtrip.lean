import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentFramedCoreRoundtrip
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateExplicitChartFramedReadback

/-! # The affine reconstruction returns the independent mixed maps and parameters -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T)
    (law : A.OriginalRelations) (r : A.affineCover.I₀)

/-- The reconstructed edge has the original carrier maps on the given
locally free carriers, including for noninvertible generators. -/
theorem affineChartCore_edge_onSort (e : P.shape.Edge) :
    ((A.affineChartCore law r).edgeOn (A.affineChartCarriers r) (A.affineFrame r) e).onSort =
      (A.affinePulledEdge (A.affineChart r) e).onSort := by
  let c := A.affineChart r
  exact (A.affineChartCore law r).edgeOn_recovers_carriers (A.affineChartCarriers r) (A.affineFrame r)
    (A.affineNaturalData r) (A.affineChartCore_naturalData law r) e (A.affinePulledEdge c e).onSort
    (specFreeChartChangeEquiv_carriers (R := c.ring) (S := P.theory e.1) (T := P.theory e.2.1)
      (m := P.rank e.1) (n := P.rank e.2.1) (P.degree e.1) (P.degree e.2.1)
      (A.affinePulledModel c e.1) (A.affinePulledModel c e.2.1)
      (c.frame e.1) (c.frame e.2.1) (P.interpretation e) (A.affinePulledEdge c e))

/-- The local parameter reconstruction returns the original rank-one
section on the same actual carrier. -/
theorem affineChartCore_parameter (p : P.Parameter) :
    (A.affineChartCore law r).parameterOn (A.affineChartCarriers r) (A.affineFrame r) p =
      A.affineParameter (A.affineChart r) p :=
  (A.affineChartCore law r).parameterOn_recovers_section (A.affineChartCarriers r) (A.affineFrame r)
    p (A.affineParameter (A.affineChart r) p) (fun _ => rfl)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
