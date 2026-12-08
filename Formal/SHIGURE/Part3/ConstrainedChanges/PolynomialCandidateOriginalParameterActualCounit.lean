import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalParameterCarrierCounit
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalParameterDatum
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalParameterNormalizationData

/-! # The existing generated vertex counit at the original parameter -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
    (D : RawPairwiseGL P T cover) (p : P.Parameter)

local notation "w" => P.parameterVertex p
local notation "s" => P.parameterSort p

/-- This is precisely the generated original vertex carrier at the
retained parameter's specified sort. -/
noncomputable abbrev originalParameterTargetQC :
    quasiCoherentModulesPseudofunctor.obj (.mk (op T.left)) :=
  polynomialParameterCarrierQC (P.equation w) (P.rank w) (P.degree w).toSheaf cover
    (D.vertexData w) s

/-- Apply the actual whole C2 counit to the original parameter's named carrier. -/
noncomputable def originalParameterTargetCounit :
    (fppfModuleComparison cover).obj (D.originalParameterTargetQC p) ≅
      D.originalParameterCarrierDatum p :=
  polynomialParameterCarrierCounit (P.equation w) (P.rank w) (P.degree w).toSheaf cover
    (D.vertexData w) s

/-- The whole counit's component is the original local model counit
on the same carrier used in the parameter normalization. -/
theorem originalParameterTargetCounit_on_member (r : cover.I₀) :
    ((D.originalParameterTargetCounit p).hom.hom r).hom = (D.parameterVertexCounit p r).hom :=
  polynomialParameterCarrierCounit_on_member (P.equation w) (P.rank w) (P.degree w).toSheaf
    cover (D.vertexData w) s r

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
