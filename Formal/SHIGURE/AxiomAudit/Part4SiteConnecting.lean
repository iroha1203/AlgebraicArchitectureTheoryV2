import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.SiteAction
import Formal.SHIGURE.Part4.DeformationsObstructions.SiteActionTest
import Formal.SHIGURE.Part4.DeformationsObstructions.SiteAdd
import Formal.SHIGURE.Part4.DeformationsObstructions.SiteChange
import Formal.SHIGURE.Part4.DeformationsObstructions.SiteCorrect
import Formal.SHIGURE.Part4.DeformationsObstructions.SiteFiber
import Formal.SHIGURE.Part4.DeformationsObstructions.SiteKernel
import Formal.SHIGURE.Part4.DeformationsObstructions.SiteLocal
import Formal.SHIGURE.Part4.DeformationsObstructions.SiteLocalTest
import Formal.SHIGURE.Part4.DeformationsObstructions.SiteMap
import Formal.SHIGURE.Part4.DeformationsObstructions.SiteSpecified
import Formal.SHIGURE.Part4.DeformationsObstructions.SiteSubgroup
import Formal.SHIGURE.Part4.DeformationsObstructions.SiteVanish

/-! # Kernel audit for the connecting class of a locally liftable section -/

namespace SHIGURE.AxiomAudit.Part4SiteConnecting

/-- The Theorem 12.13 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.SiteCech.Kernel.action,
  SHIGURE.SiteCech.Kernel.torsor,
  SHIGURE.SiteCech.Kernel.translate,
  SHIGURE.SiteCech.Kernel.cechTorsor,
  SHIGURE.SiteCech.Kernel.cech_translate,
  SHIGURE.SiteCech.Test.base,
  SHIGURE.SiteCech.Test.one_not_liftable,
  SHIGURE.SiteCech.Test.connecting_zero,
  SHIGURE.SiteCech.Test.can_correct,
  SHIGURE.SiteCech.Test.moved,
  SHIGURE.SiteCech.Kernel.addChoices,
  SHIGURE.SiteCech.Kernel.gap_add,
  SHIGURE.SiteCech.Kernel.specified_add,
  SHIGURE.SiteCech.Kernel.connecting,
  SHIGURE.SiteCech.Kernel.connecting_apply,
  SHIGURE.SiteCech.Kernel.connecting_eq,
  SHIGURE.SiteCech.Kernel.adjustment,
  SHIGURE.SiteCech.Kernel.change,
  SHIGURE.SiteCech.Kernel.independent,
  SHIGURE.SiteCech.Kernel.push_localize,
  SHIGURE.SiteCech.Kernel.correct,
  SHIGURE.SiteCech.Kernel.necessary,
  SHIGURE.SiteCech.Kernel.Fiber,
  SHIGURE.SiteCech.Kernel.shift,
  SHIGURE.SiteCech.Kernel.in_image,
  SHIGURE.SiteCech.Kernel.distance,
  SHIGURE.SiteCech.Kernel.distance_apply,
  SHIGURE.SiteCech.Kernel.shift_distance,
  SHIGURE.SiteCech.Kernel.distance_shift,
  SHIGURE.SiteCech.Kernel,
  SHIGURE.SiteCech.Kernel.injective,
  SHIGURE.SiteCech.Kernel.recover,
  SHIGURE.SiteCech.Kernel.entries,
  SHIGURE.SiteCech.Kernel.Choices,
  SHIGURE.SiteCech.Kernel.killed,
  SHIGURE.SiteCech.Kernel.gap,
  SHIGURE.SiteCech.Kernel.image,
  SHIGURE.SiteCech.Kernel.pair_value,
  SHIGURE.SiteCech.Kernel.closed,
  SHIGURE.SiteCech.Kernel.cocycle,
  SHIGURE.SiteCech.Test.full,
  SHIGURE.SiteCech.Test.not_kernel_id_id,
  SHIGURE.SiteCech.Test.localMark,
  SHIGURE.SiteCech.Test.gap_ne,
  SHIGURE.SiteCech.Test.gap_zero,
  SHIGURE.SiteCech.act,
  SHIGURE.SiteCech.component_act,
  SHIGURE.SiteCech.delta_act,
  SHIGURE.SiteCech.push,
  SHIGURE.SiteCech.encode_push,
  SHIGURE.SiteCech.Kernel.specified,
  SHIGURE.SiteCech.Kernel.specified_eq,
  SHIGURE.SiteCech.Kernel.liftable,
  SHIGURE.SiteCech.Kernel.mem_liftable,
  SHIGURE.SiteCech.Kernel.vanishing
]

end SHIGURE.AxiomAudit.Part4SiteConnecting

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4SiteConnecting
