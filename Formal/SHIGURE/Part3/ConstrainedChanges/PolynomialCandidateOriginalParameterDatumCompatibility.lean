import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalParameterDatumFrame
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalParameterDatumCanonical

/-! # The family of canonical-source squares for the original parameter -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise

open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies

/-- The already proved pointwise source normalization gives the required
native squares on all prescribed tests. -/
theorem freeParameterDatumMap_compatible {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (C : FppfModuleDescentData cover)
    (p : ∀ r, Marked.freeModuleSheaf (cover.X r) 1 ⟶ (C.obj r).obj)
    (compatible : ParameterDatumCompatible cover C p) :
    CanonicalModuleDatumCompatible cover (freeModuleSheaf_quasiCoherent X 1) C
      (normalizedFreeParameterComponent cover C p) :=
  fun {Y} => @normalizedFreeParameterComponent_comm X Y cover C p compatible

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise
