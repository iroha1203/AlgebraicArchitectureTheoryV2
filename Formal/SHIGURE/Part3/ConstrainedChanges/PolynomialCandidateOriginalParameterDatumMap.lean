import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalParameterDatumMapExistence

/-! # The actual parameter morphism selected from the canonical comparison -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise

open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies

/-- This is a whole morphism between the same original descent data,
with the module components of the original parameter. -/
noncomputable abbrev freeParameterDatumMap {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (C : FppfModuleDescentData cover)
    (p : ∀ r, Marked.freeModuleSheaf (cover.X r) 1 ⟶ (C.obj r).obj)
    (compatible : ParameterDatumCompatible cover C p) :=
  Classical.choose (@freeParameterDatumMap_exists X cover C p compatible)

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise
