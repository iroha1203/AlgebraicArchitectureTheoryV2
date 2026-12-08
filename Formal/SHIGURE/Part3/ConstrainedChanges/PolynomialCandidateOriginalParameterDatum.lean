import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalParameterSource

/-! # The original carrier datum at the retained parameter -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates RealizationFamilies

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
    (D : RawPairwiseGL P T cover) (p : P.Parameter)

local notation "w" => P.parameterVertex p
local notation "s" => P.parameterSort p

/-- The original carrier descent datum at the named parameter's sort. -/
noncomputable abbrev originalParameterCarrierDatum : FppfModuleDescentData cover :=
  polynomialCarrierDescentData (P.theory w) (P.rank w) (P.degree w).toSheaf
    cover (D.vertexData w) s

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
