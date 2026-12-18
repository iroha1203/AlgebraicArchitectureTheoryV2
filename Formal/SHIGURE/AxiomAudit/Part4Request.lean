import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.RequestBase
import Formal.SHIGURE.Part4.DeformationsObstructions.RequestCriterion
import Formal.SHIGURE.Part4.DeformationsObstructions.RequestData
import Formal.SHIGURE.Part4.DeformationsObstructions.RequestExt
import Formal.SHIGURE.Part4.DeformationsObstructions.RequestLift
import Formal.SHIGURE.Part4.DeformationsObstructions.RequestLiftTest
import Formal.SHIGURE.Part4.DeformationsObstructions.RequestProjection
import Formal.SHIGURE.Part4.DeformationsObstructions.RequestRead
import Formal.SHIGURE.Part4.DeformationsObstructions.RequestRelative
import Formal.SHIGURE.Part4.DeformationsObstructions.RequestRing
import Formal.SHIGURE.Part4.DeformationsObstructions.RequestTaylor
import Formal.SHIGURE.Part4.DeformationsObstructions.RequestTest
import Formal.SHIGURE.Part4.DeformationsObstructions.RequestTorsor

/-! # Kernel audit for prescribed first variations of Proposition 12.20 -/

namespace SHIGURE.AxiomAudit.Part4Request

/-- The Proposition 12.20 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Request.demand,
  SHIGURE.Request.demand_X,
  SHIGURE.Request.demand_origin,
  SHIGURE.Request.projection,
  SHIGURE.Request.projection_apply,
  SHIGURE.Request.zero_iff,
  SHIGURE.Request.exists_iff,
  SHIGURE.Request.values,
  SHIGURE.Request.Solves,
  SHIGURE.Request.Solutions,
  SHIGURE.Request.internal,
  SHIGURE.Request.external,
  SHIGURE.Request.Coker,
  SHIGURE.Request.obstruction,
  SHIGURE.Request.obstruction_zero_iff_mem,
  SHIGURE.Request.specified_zero,
  SHIGURE.Request.lift_iff,
  SHIGURE.Request.Test.vanishes,
  SHIGURE.Request.Test.contrast,
  SHIGURE.Request.Test.moves,
  SHIGURE.Request.onto,
  SHIGURE.Request.square,
  SHIGURE.Request.read,
  SHIGURE.Request.ext,
  SHIGURE.Request.read_zero,
  SHIGURE.Request.scalar_apply,
  SHIGURE.Request.relative,
  SHIGURE.Request.substitute,
  SHIGURE.Request.relative_eval,
  SHIGURE.Request.relative_zero,
  SHIGURE.Request.relations,
  SHIGURE.Request.Ring,
  SHIGURE.Request.presentation,
  SHIGURE.Request.coordinate,
  SHIGURE.Request.descend,
  SHIGURE.Request.descend_apply,
  SHIGURE.Request.scalar,
  SHIGURE.Request.split,
  SHIGURE.Request.expand,
  SHIGURE.Request.solves_iff,
  SHIGURE.Request.Test.fixed,
  SHIGURE.Request.Test.at_zero,
  SHIGURE.Request.Test.fails,
  SHIGURE.Request.Test.still,
  SHIGURE.Request.Test.blocked,
  SHIGURE.Request.torsor,
  SHIGURE.Request.torsor_vadd_apply,
  SHIGURE.Request.torsor_vsub_apply
]

end SHIGURE.AxiomAudit.Part4Request

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Request
