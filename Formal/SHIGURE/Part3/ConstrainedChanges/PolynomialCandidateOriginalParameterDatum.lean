import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalParameterDatumMapReadout
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalParameterSource

/-! # Actual rank-one parameter datum on the unchanged generated vertex -/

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

/-- The original GL parameter equations give a morphism from the
canonical free-line comparison to the same actual target datum. -/
noncomputable def originalParameterDatumMap :
    (fppfModuleComparison cover).obj (parameterFreeQC T.left) ⟶
      D.originalParameterCarrierDatum p :=
  freeParameterDatumMap cover (D.originalParameterCarrierDatum p) (D.parameter p)
    (fun {_} q {_ _} a b ha hb => D.parameterTestSquare p q a b ha hb)

/-- The morphism of descent data retains the exact original parameter map. -/
theorem originalParameterDatumMap_on_member (r : cover.I₀) :
    ((D.originalParameterDatumMap p).hom r).hom =
      (freeModuleSheafPullbackIso (cover.f r) 1).hom ≫ D.parameter p r :=
  freeParameterDatumMap_on_member cover (D.originalParameterCarrierDatum p) (D.parameter p)
    (fun {_} q {_ _} a b ha hb => D.parameterTestSquare p q a b ha hb) r

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
