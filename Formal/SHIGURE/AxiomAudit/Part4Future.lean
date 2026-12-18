import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.FutureCoker
import Formal.SHIGURE.Part4.DeformationsObstructions.FutureDemand
import Formal.SHIGURE.Part4.DeformationsObstructions.FutureFiber
import Formal.SHIGURE.Part4.DeformationsObstructions.FutureFourth
import Formal.SHIGURE.Part4.DeformationsObstructions.FutureJacobian
import Formal.SHIGURE.Part4.DeformationsObstructions.FutureOrder
import Formal.SHIGURE.Part4.DeformationsObstructions.FuturePoints
import Formal.SHIGURE.Part4.DeformationsObstructions.FuturePublic
import Formal.SHIGURE.Part4.DeformationsObstructions.FutureTest

/-! # Kernel audit for the future requirements in Example 12.22 -/

namespace SHIGURE.AxiomAudit.Part4Future

/-- The Example 12.22 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Future.onto,
  SHIGURE.Future.trivial,
  SHIGURE.Future.zero_range,
  SHIGURE.Future.scalar,
  SHIGURE.Future.scalar_obstruction,
  SHIGURE.Future.product,
  SHIGURE.Future.lifted,
  SHIGURE.Future.blocked,
  SHIGURE.Future.series,
  SHIGURE.Future.fiber,
  SHIGURE.Future.series_cube,
  SHIGURE.Future.lower,
  SHIGURE.Future.lower_eps,
  SHIGURE.Future.lower_zero,
  SHIGURE.Future.internal_apply,
  SHIGURE.Future.external_apply,
  SHIGURE.Future.second,
  SHIGURE.Future.third,
  SHIGURE.Future.impossible,
  SHIGURE.Future.law,
  SHIGURE.Future.pair,
  SHIGURE.Future.solves,
  SHIGURE.Future.repairs,
  SHIGURE.Future.publicRun,
  SHIGURE.Future.publicRun_eq,
  SHIGURE.Future.publicRun_repairs,
  SHIGURE.Future.Test.contrast,
  SHIGURE.Future.Test.orders
]

end SHIGURE.AxiomAudit.Part4Future

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Future
