import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.CyclePullArrows
import Formal.SHIGURE.Part4.Ariadne.CyclePullAut
import Formal.SHIGURE.Part4.Ariadne.CyclePullClasses
import Formal.SHIGURE.Part4.Ariadne.CyclePullData
import Formal.SHIGURE.Part4.Ariadne.CyclePullDifference
import Formal.SHIGURE.Part4.Ariadne.CyclePullFailure

/-! # Kernel audit for the ordinary homotopy pullback in Example 11.16 -/

namespace SHIGURE.AxiomAudit.Part4CyclePull

/-- The Section 11.9 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.RoundTrip.Compatible,
  SHIGURE.Ariadne.RoundTrip.square_iff,
  SHIGURE.Ariadne.RoundTrip.comparisons,
  SHIGURE.Ariadne.RoundTrip.pullAut,
  SHIGURE.Ariadne.RoundTrip.pullAut_apply,
  SHIGURE.Ariadne.RoundTrip.pullAut_symm_apply,
  SHIGURE.Ariadne.RoundTrip.PullClasses,
  SHIGURE.Ariadne.RoundTrip.seamClass,
  SHIGURE.Ariadne.RoundTrip.realize_seam,
  SHIGURE.Ariadne.RoundTrip.pullClasses,
  SHIGURE.Ariadne.RoundTrip.Ordinary,
  SHIGURE.Ariadne.RoundTrip.seam,
  SHIGURE.Ariadne.RoundTrip.crossing,
  SHIGURE.Ariadne.RoundTrip.seam_crossing,
  SHIGURE.Ariadne.RoundTrip.seam_injective,
  SHIGURE.Ariadne.RoundTrip.seamEquiv,
  SHIGURE.Ariadne.RoundTrip.invertible,
  SHIGURE.Ariadne.RoundTrip.displacement,
  SHIGURE.Ariadne.RoundTrip.displacement_move,
  SHIGURE.Ariadne.RoundTrip.displacement_lift,
  SHIGURE.Ariadne.RoundTrip.seam_iso,
  SHIGURE.Ariadne.RoundTrip.pullShearAut,
  SHIGURE.Ariadne.RoundTrip.pullStraightAut,
  SHIGURE.Ariadne.RoundTrip.discrepancy,
  SHIGURE.Ariadne.RoundTrip.no_equivalence
]

end SHIGURE.AxiomAudit.Part4CyclePull

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4CyclePull
