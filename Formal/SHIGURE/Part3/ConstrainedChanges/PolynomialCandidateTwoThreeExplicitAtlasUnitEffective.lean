import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoThreeExplicitAtlasUnitCocycle
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateExplicitAtlasUnitEffectivity

/-! # The actual D(2) and D(3) inverse records recover the original global inverse -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open AlgebraicGeometry
open AtlasExample (charts)

/-- The inverse of the declared shared identity coordinate descends to
its original global section and recovers both stored chart inverses. -/
theorem authoredUnitAtlas_inverse_descends :
    ∃! inverse : Γ(integral.left, ⊤), inverse * 1 = 1 ∧ ∀ r : charts.I₀,
      (Scheme.ΓSpecIso (charts.X r)).commRingCatIsoToRingEquiv ((charts.f r).appTop.hom inverse) =
        authoredUnitAtlas.chartInverse (T := integral) (authoredUnitAtlas_witness r) () :=
  authoredUnitAtlas.chartExtraWitness_inverse_descends (T := integral) () 1
    authoredUnitAtlas_witness authoredUnitAtlas_baseValue

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
