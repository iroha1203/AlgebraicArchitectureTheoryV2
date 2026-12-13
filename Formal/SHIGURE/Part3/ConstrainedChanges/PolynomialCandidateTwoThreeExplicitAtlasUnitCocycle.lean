import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoThreeExplicitAtlasUnit
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateExplicitAtlasUnitOverlap

/-! # An actual nonempty inverse cocycle on D(2), D(3) and their triple overlap -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open AlgebraicGeometry
open AtlasExample (charts)

/-- Use D(2) as both outer members of the Theorem 8.6 triple overlap test for the stored inverse. -/
private abbrev two : charts.I₀ := (0 : Fin 2)
/-- Place D(3) between the two D(2) charts to test the Theorem 8.6 inverse cocycle across
localizations. -/
private abbrev three : charts.I₀ := (1 : Fin 2)

/-- The unit value stored by the actual chart is the pullback of the
original identity coefficient on Spec ℤ. -/
theorem authoredUnitAtlas_baseValue (r : charts.I₀) :
    authoredUnitAtlas.chartUnitValue (T := integral) r () =
      (Scheme.ΓSpecIso (charts.X r)).commRingCatIsoToRingEquiv ((charts.f r).appTop.hom 1) := by
  simpa only [map_one] using authoredUnitAtlas_value r

/-- The actual D(2), D(3), D(2) triple has the compatible stored inverses
of that same nonempty unit coordinate on all three original legs. -/
theorem authoredUnitAtlas_inverse_cocycle :
    type_of% (authoredUnitAtlas.chartExtraWitness_inverse_on_triple (T := integral) ()
      (1 : Γ(integral.left, ⊤)) authoredUnitAtlas_witness authoredUnitAtlas_baseValue two three two) :=
  authoredUnitAtlas.chartExtraWitness_inverse_on_triple (T := integral) ()
    (1 : Γ(integral.left, ⊤)) authoredUnitAtlas_witness authoredUnitAtlas_baseValue two three two

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
