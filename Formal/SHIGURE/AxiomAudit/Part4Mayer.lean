import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.MayerComponents
import Formal.SHIGURE.Part4.Ariadne.MayerCoordinates
import Formal.SHIGURE.Part4.Ariadne.MayerCriterion
import Formal.SHIGURE.Part4.Ariadne.MayerData
import Formal.SHIGURE.Part4.Ariadne.MayerDegrees
import Formal.SHIGURE.Part4.Ariadne.MayerExact
import Formal.SHIGURE.Part4.Ariadne.MayerExample
import Formal.SHIGURE.Part4.Ariadne.MayerTest

/-! # Kernel audit for the short exact sequence of Theorem 11.6 -/

namespace SHIGURE.AxiomAudit.Part4Mayer

/-- The Section 11.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Mayer.pair_apply,
  SHIGURE.Ariadne.Mayer.difference_apply,
  SHIGURE.Ariadne.Mayer.atDegree,
  SHIGURE.Ariadne.Mayer.coordinates,
  SHIGURE.Ariadne.Mayer.coordinates_fst,
  SHIGURE.Ariadne.Mayer.coordinates_snd,
  SHIGURE.Ariadne.Mayer.short_of_equiv,
  SHIGURE.Ariadne.Mayer.short_trivial,
  SHIGURE.Ariadne.Mayer.pieces,
  SHIGURE.Ariadne.Mayer.pair,
  SHIGURE.Ariadne.Mayer.left,
  SHIGURE.Ariadne.Mayer.right,
  SHIGURE.Ariadne.Mayer.difference,
  SHIGURE.Ariadne.Mayer.pair_difference,
  SHIGURE.Ariadne.Mayer.sequence,
  SHIGURE.Ariadne.Mayer.short0,
  SHIGURE.Ariadne.Mayer.short1,
  SHIGURE.Ariadne.Mayer.short2,
  SHIGURE.Ariadne.Mayer.short3,
  SHIGURE.Ariadne.Mayer.short_tail,
  SHIGURE.Ariadne.Mayer.short_exact,
  SHIGURE.Ariadne.ReferenceExample.two_cover,
  SHIGURE.Ariadne.ReferenceExample.two_miss,
  SHIGURE.Ariadne.ReferenceExample.corrected,
  SHIGURE.Ariadne.ReferenceExample.detected_on_face,
  SHIGURE.Ariadne.ReferenceExample.lost_on_first,
  SHIGURE.Ariadne.ReferenceExample.exact_cover,
  SHIGURE.Ariadne.ReferenceExample.inexact_repeat
]

end SHIGURE.AxiomAudit.Part4Mayer

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Mayer
