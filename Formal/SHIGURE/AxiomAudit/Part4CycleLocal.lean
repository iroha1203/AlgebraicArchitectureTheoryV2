import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.CycleLocalArrows
import Formal.SHIGURE.Part4.Ariadne.CycleLocalCollapse
import Formal.SHIGURE.Part4.Ariadne.CycleLocalCompose
import Formal.SHIGURE.Part4.Ariadne.CycleLocalData
import Formal.SHIGURE.Part4.Ariadne.CycleLocalDelooping
import Formal.SHIGURE.Part4.Ariadne.CycleLocalGroup
import Formal.SHIGURE.Part4.Ariadne.CycleLocalOverlap
import Formal.SHIGURE.Part4.Ariadne.CycleLocalRead
import Formal.SHIGURE.Part4.Ariadne.CycleLocalRestrict
import Formal.SHIGURE.Part4.Ariadne.CycleLocalShift
import Formal.SHIGURE.Part4.Ariadne.CycleLocalTest

/-! # Kernel audit for local restriction in Example 11.16 -/

namespace SHIGURE.AxiomAudit.Part4CycleLocal

/-- The Section 11.9 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.RoundTrip.read_endpoints,
  SHIGURE.Ariadne.RoundTrip.sideTranslation,
  SHIGURE.Ariadne.RoundTrip.sideHom,
  SHIGURE.Ariadne.RoundTrip.side_read,
  SHIGURE.Ariadne.RoundTrip.legClass,
  SHIGURE.Ariadne.RoundTrip.Early,
  SHIGURE.Ariadne.RoundTrip.side_subsingleton,
  SHIGURE.Ariadne.RoundTrip.earlyUnique,
  SHIGURE.Ariadne.RoundTrip.early_failure,
  SHIGURE.Ariadne.RoundTrip.side_comp,
  SHIGURE.Ariadne.RoundTrip.side_id,
  SHIGURE.Ariadne.RoundTrip.reference,
  SHIGURE.Ariadne.RoundTrip.permitted,
  SHIGURE.Ariadne.RoundTrip.Side,
  SHIGURE.Ariadne.RoundTrip.sideGroupoid,
  SHIGURE.Ariadne.RoundTrip.origin,
  SHIGURE.Ariadne.RoundTrip.empty_side,
  SHIGURE.Ariadne.RoundTrip.sideDelooping,
  SHIGURE.Ariadne.RoundTrip.sideDelooping_map,
  SHIGURE.Ariadne.RoundTrip.seamDelooping,
  SHIGURE.Ariadne.RoundTrip.seamDelooping_map,
  SHIGURE.Ariadne.RoundTrip.seam_comp,
  SHIGURE.Ariadne.RoundTrip.seamAut,
  SHIGURE.Ariadne.RoundTrip.seam_id,
  SHIGURE.Ariadne.RoundTrip.overlap,
  SHIGURE.Ariadne.RoundTrip.Shared,
  SHIGURE.Ariadne.RoundTrip.overlap_zero,
  SHIGURE.Ariadne.RoundTrip.sharedUnique,
  SHIGURE.Ariadne.RoundTrip.freeArrow,
  SHIGURE.Ariadne.RoundTrip.seamHom,
  SHIGURE.Ariadne.RoundTrip.retained,
  SHIGURE.Ariadne.RoundTrip.retained_only,
  SHIGURE.Ariadne.RoundTrip.offsetAt,
  SHIGURE.Ariadne.RoundTrip.readAt,
  SHIGURE.Ariadne.RoundTrip.shift_at,
  SHIGURE.Ariadne.RoundTrip.inclusion,
  SHIGURE.Ariadne.RoundTrip.leg,
  SHIGURE.Ariadne.RoundTrip.leg_read,
  SHIGURE.Ariadne.RoundTrip.leg_action,
  SHIGURE.Ariadne.RoundTrip.empty_leg,
  SHIGURE.Ariadne.RoundTrip.sourceShift,
  SHIGURE.Ariadne.RoundTrip.target_iff,
  SHIGURE.Ariadne.RoundTrip.endpoints,
  SHIGURE.Ariadne.RoundTrip.permission_test
]

end SHIGURE.AxiomAudit.Part4CycleLocal

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4CycleLocal
