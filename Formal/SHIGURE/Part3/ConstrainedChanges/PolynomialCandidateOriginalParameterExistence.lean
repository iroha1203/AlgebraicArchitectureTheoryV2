import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalParameterDatumGlue
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalParameterActualCounit

/-! # Apply module-map descent to the original retained parameter -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates RealizationFamilies

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
    (D : RawPairwiseGL P T cover) (p : P.Parameter)

local notation "M" => Marked.freeModuleSheaf T.left 1
local notation "N" => descendedParameterCarrier D p

/-- The existing module-map descent recovers the original local
parameter through the same generated carrier counit. -/
theorem exists_originalDescendedParameter :
    ∃ H : M ⟶ N, ∀ r : cover.I₀,
      (Scheme.Modules.pullback (cover.f r)).map H ≫ (D.parameterVertexCounit p r).hom =
        (freeModuleSheafPullbackIso (cover.f r) 1).hom ≫ D.parameter p r := by
  have compatible : ParameterDatumCompatible cover (D.originalParameterCarrierDatum p) (D.parameter p) :=
    fun {_} q {_ _} a b ha hb => D.parameterTestSquare p q a b ha hb
  obtain ⟨H, recovers⟩ := exists_freeParameter_of_fppf cover
    (D.originalParameterTargetQC p).property (D.originalParameterTargetCounit p) (D.parameter p) compatible
  refine ⟨H, fun r => ?_⟩
  let F := Scheme.Modules.pullback (cover.f r)
  exact (congrArg (fun h => F.map H ≫ h) (D.originalParameterTargetCounit_on_member p r).symm).trans
    (recovers r)

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
