import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.CopyReadExample
import Formal.SHIGURE.Part4.DoubleDescent.CopyReadFunctor
import Formal.SHIGURE.Part4.DoubleDescent.CopyReadNatural
import Formal.SHIGURE.Part4.DoubleDescent.CopyReadOverlap
import Formal.SHIGURE.Part4.DoubleDescent.CopyReadPoint
import Formal.SHIGURE.Part4.DoubleDescent.CopyReadRestriction
import Formal.SHIGURE.Part4.DoubleDescent.CopyReadTransition

/-! # Kernel audit for native copying and restriction in Section 10.1 -/

namespace SHIGURE.AxiomAudit.Part4CopyRead

/-- The Section 10.1 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.CopyRead.Example.contrast,
  SHIGURE.CopyRead.ordinary,
  SHIGURE.CopyRead.underlying,
  SHIGURE.CopyRead.copied,
  SHIGURE.CopyRead.lift,
  SHIGURE.CopyRead.lift_onSort,
  SHIGURE.CopyRead.atPoint,
  SHIGURE.CopyRead.atPoint_onSort,
  SHIGURE.CopyRead.atPoint_lift,
  SHIGURE.CopyRead.functorToSheaves,
  SHIGURE.CopyRead.natural,
  SHIGURE.CopyRead.between,
  SHIGURE.CopyRead.between_component,
  SHIGURE.CopyRead.onOverlap,
  SHIGURE.CopyRead.onOverlap_onSort,
  SHIGURE.CopyRead.atPoint_id,
  SHIGURE.CopyRead.atPoint_comp,
  SHIGURE.CopyRead.pointIso,
  SHIGURE.CopyRead.pointIso_hom,
  SHIGURE.CopyRead.pointIso_inv,
  SHIGURE.CopyRead.lift_id,
  SHIGURE.CopyRead.lift_comp,
  SHIGURE.CopyRead.liftIso,
  SHIGURE.CopyRead.liftIso_hom,
  SHIGURE.CopyRead.liftIso_inv,
  SHIGURE.CopyRead.pointIso_liftIso,
  SHIGURE.CopyRead.restriction,
  SHIGURE.CopyRead.restriction_hom,
  SHIGURE.CopyRead.restriction_inv,
  SHIGURE.CopyRead.transition,
  SHIGURE.CopyRead.transition_hom,
  SHIGURE.CopyRead.transition_inv,
  SHIGURE.CopyRead.recover
]

end SHIGURE.AxiomAudit.Part4CopyRead

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4CopyRead
