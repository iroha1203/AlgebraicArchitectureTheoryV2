import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateDescendedAffineCoefficients

/-! # The whole original chart model and generator before restricting coefficients -/

universe u v
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidatePointLocal

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
  {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
  (D : RawPairwiseGL P T cover)
  {Y : Scheme.{u}} (r : cover.I₀) (f : Y ⟶ cover.X r)

local notation "memberTest" => PolynomialEvaluationChart.coverTest T cover r
local notation "chart" => Scheme.toSpecΓ (cover.X r)
local notation "sourceData" => D.chartNativeData r

/-- The original affine model recovers the native model of the same
original candidate on the cover member. -/
theorem affineChartModel_read (v : P.shape.Vertex) :
    letI : Algebra k Γ(cover.X r, ⊤) := SHIGURE.globalSectionsAlgebra memberTest
    (Realization.model sourceData v).toSpecNaturalModel (P.degree v)
      (Realization.frame sourceData v) = (P.chartPointCandidateEquiv (D.point r)).model v :=
  Realization.model_recovers (k := k) (R := Γ(cover.X r, ⊤)) (P := P) sourceData v

/-- The original affine arrow recovers the full native state family of
the candidate generator, before any coefficient restriction. -/
theorem affineChartGenerator_read (h : P.shape.Edge) :
    letI : Algebra k Γ(cover.X r, ⊤) := SHIGURE.globalSectionsAlgebra memberTest
    (specFreeChartChangeEquiv (R := Γ(cover.X r, ⊤)) (S := P.theory h.1) (T := P.theory h.2.1)
      (m := P.rank h.1) (n := P.rank h.2.1) (P.degree h.1) (P.degree h.2.1)
      (Realization.model sourceData h.1) (Realization.model sourceData h.2.1)
      (Realization.frame sourceData h.1) (Realization.frame sourceData h.2.1)
      (P.interpretation h) (Realization.edge sourceData h)).val =
        ((P.chartPointCandidateEquiv (D.point r)).change h).val :=
  (specFreeChartChangeEquiv_carriers (R := Γ(cover.X r, ⊤)) (S := P.theory h.1) (T := P.theory h.2.1)
    (m := P.rank h.1) (n := P.rank h.2.1) (P.degree h.1) (P.degree h.2.1)
    (Realization.model sourceData h.1) (Realization.model sourceData h.2.1)
    (Realization.frame sourceData h.1) (Realization.frame sourceData h.2.1)
    (P.interpretation h) (Realization.edge sourceData h)).trans
    (Realization.edge_family sourceData h)

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
