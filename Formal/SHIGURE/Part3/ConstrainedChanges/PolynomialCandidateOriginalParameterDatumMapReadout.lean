import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalParameterDatumMap

/-! # Read the prescribed components of the selected parameter datum -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise

open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies

/-- The whole datum morphism restricts to the same normalized source map
of the original parameter on each cover member. -/
theorem freeParameterDatumMap_on_member {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (C : FppfModuleDescentData cover)
    (p : ∀ r, Marked.freeModuleSheaf (cover.X r) 1 ⟶ (C.obj r).obj)
    (compatible : ParameterDatumCompatible cover C p) (r : cover.I₀) :
    ((freeParameterDatumMap cover C p compatible).hom r).hom =
      (freeModuleSheafPullbackIso (cover.f r) 1).hom ≫ p r :=
  Classical.choose_spec (@freeParameterDatumMap_exists X cover C p compatible) r

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise
