import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSpecPullbackData

/-! # The native vertex recovered from an original chart realization -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidatePointLocal

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
    (D : RawPairwiseGL P T cover)

/-- The actual affine model and frame on this cover member read the native
model from the same original chart data. -/
theorem chartNativeModel_recovers (r : cover.I₀) (v : P.shape.Vertex) :
    SheafPolynomialModel.toSpecNaturalModel (R := Γ(cover.X r, ⊤))
      (T := P.theory v) (rank := P.rank v) (P.degree v)
      (Realization.model (D.chartNativeData r) v) (Realization.frame (D.chartNativeData r) v) =
      (D.chartNativeData r).models v :=
  Realization.model_recovers (k := k) (R := Γ(cover.X r, ⊤)) (P := P) (D.chartNativeData r) v

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
