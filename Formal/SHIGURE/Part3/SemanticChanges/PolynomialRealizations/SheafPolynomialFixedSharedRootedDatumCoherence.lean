import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPullbackCoherence

/-! # Coherence of the prescribed rooted shared datum -/

universe u

noncomputable section
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {X : Scheme.{u}} (data : SharedModels X K)

/-- The rooted identity comparison is the original identity pullback on the whole datum. -/
theorem rootedDataMap_id (S : Over X) :
    rootedDataMap data (𝟙 S) = (SharedModels.pullbackId S.left).app (rootedData data S) := by
  apply Iso.ext
  exact sharedPullback_atId data S.hom

/-- Pasting the two over-arrows compares the whole original shared datum by the native tower. -/
theorem rootedDataMap_comp {S T V : Over X} (f : T ⟶ S) (g : V ⟶ T) :
    (SharedModels.pullback g.left).map (rootedDataMap data f).hom ≫
        (rootedDataMap data g).hom =
      (SharedModels.pullbackComp f.left g.left).hom.app (rootedData data S) ≫
        (rootedDataMap data (g ≫ f)).hom := by
  exact sharedTrianglePasting data S.hom f.left g.left T.hom V.hom
    (Over.w f) (Over.w g) (Over.w (g ≫ f))

end SHIGURE.PolynomialRealizations.FixedShared
