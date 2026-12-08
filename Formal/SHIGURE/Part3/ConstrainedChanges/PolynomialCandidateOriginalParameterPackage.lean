import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalParameterExistence

/-! # Effective descent of the original retained parameter -/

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

/-- Descend the retained parameter of Definition 8.5 as a map from the
standard free line to the same generated vertex carrier. This uses the
fppf linear-map descent of Proposition 7.9 and supplies the retained
parameter in the local-object recovery of Theorem 8.6. -/
noncomputable def originalDescendedParameter : M ⟶ N :=
  Classical.choose (D.exists_originalDescendedParameter p)

/-- The descended parameter commutes with the original local carrier
counit after the standard source comparison. -/
theorem originalDescendedParameter_counit (r : cover.I₀) :
    (Scheme.Modules.pullback (cover.f r)).map (D.originalDescendedParameter p) ≫
      (D.parameterVertexCounit p r).hom =
    (freeModuleSheafPullbackIso (cover.f r) 1).hom ≫ D.parameter p r :=
  Classical.choose_spec (D.exists_originalDescendedParameter p) r

/-- Restriction to each cover member gives its original normalized map. -/
theorem originalDescendedParameter_pullback (r : cover.I₀) :
    (Scheme.Modules.pullback (cover.f r)).map (D.originalDescendedParameter p) =
      D.normalizedParameter p r := by
  let e := D.parameterVertexCounit p r
  apply (cancel_mono e.hom).1
  change (Scheme.Modules.pullback (cover.f r)).map (D.originalDescendedParameter p) ≫ e.hom =
    ((freeModuleSheafPullbackIso (cover.f r) 1).hom ≫ D.parameter p r ≫ e.inv) ≫ e.hom
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
    D.originalDescendedParameter_counit p r

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
