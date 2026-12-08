import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalParameterDatumCompatibility
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalParameterDatumExistence

/-! # The actual parameter morphism selected from the canonical comparison -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise

open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies

/-- The original rank-one source maps into the actual target descent
datum with the prescribed normalized module components. -/
theorem freeParameterDatumMap_exists {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (C : FppfModuleDescentData cover)
    (p : ∀ r, Marked.freeModuleSheaf (cover.X r) 1 ⟶ (C.obj r).obj)
    (compatible : ParameterDatumCompatible cover C p) :
    ∃ h : (fppfModuleComparison cover).obj
      ⟨Marked.freeModuleSheaf X 1, freeModuleSheaf_quasiCoherent X 1⟩ ⟶ C,
      ∀ r : cover.I₀, (h.hom r).hom = normalizedFreeParameterComponent cover C p r :=
  @canonicalModuleDatum_existsHom X cover (Marked.freeModuleSheaf X 1)
    (freeModuleSheaf_quasiCoherent X 1) C (normalizedFreeParameterComponent cover C p)
    (@freeParameterDatumMap_compatible X cover C p compatible)

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise
