import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.FiberActualArrows
import Formal.SHIGURE.Part4.Ariadne.FiberActualData
import Formal.SHIGURE.Part4.Ariadne.FiberActualTest
import Formal.SHIGURE.Part4.Ariadne.FiberClassesAction
import Formal.SHIGURE.Part4.Ariadne.FiberClassesAut
import Formal.SHIGURE.Part4.Ariadne.FiberClassesDifference
import Formal.SHIGURE.Part4.Ariadne.FiberClassesQuotient
import Formal.SHIGURE.Part4.Ariadne.FiberClassesTorsor
import Formal.SHIGURE.Part4.Ariadne.FiberConeClass
import Formal.SHIGURE.Part4.Ariadne.FiberConeComplex
import Formal.SHIGURE.Part4.Ariadne.FiberConeData
import Formal.SHIGURE.Part4.Ariadne.FiberConeProjection
import Formal.SHIGURE.Part4.Ariadne.FiberInputData
import Formal.SHIGURE.Part4.Ariadne.FiberInputMap
import Formal.SHIGURE.Part4.Ariadne.FiberInputTest
import Formal.SHIGURE.Part4.Ariadne.FiberStandardCommutes
import Formal.SHIGURE.Part4.Ariadne.FiberStandardCoordinates
import Formal.SHIGURE.Part4.Ariadne.FiberStandardDifferential
import Formal.SHIGURE.Part4.Ariadne.FiberStandardExtension
import Formal.SHIGURE.Part4.Ariadne.FiberStandardIso
import Formal.SHIGURE.Part4.Ariadne.FiberStandardTerms

/-! # Kernel audit for the homotopy fiber of Theorem 11.21 -/

namespace SHIGURE.AxiomAudit.Part4FiberRecovery

/-- The Section 11.10 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Recovery.Labels,
  SHIGURE.Ariadne.Recovery.triangle,
  SHIGURE.Ariadne.Recovery.labels,
  SHIGURE.Ariadne.Recovery.labels_id,
  SHIGURE.Ariadne.Recovery.labels_comp,
  SHIGURE.Ariadne.Recovery.Fiber,
  SHIGURE.Ariadne.Recovery.Pairs,
  SHIGURE.Ariadne.Recovery.read,
  SHIGURE.Ariadne.Recovery.realize,
  SHIGURE.Ariadne.Recovery.pairs,
  SHIGURE.Ariadne.Recovery.nonempty_iff,
  SHIGURE.Ariadne.Recovery.Test.unitTarget,
  SHIGURE.Ariadne.Recovery.Test.fiber_zero_nonempty,
  SHIGURE.Ariadne.Recovery.Test.fiber_one_empty,
  SHIGURE.Ariadne.Recovery.Test.obstruction_zero_target,
  SHIGURE.Ariadne.Recovery.Test.obstruction_one_target,
  SHIGURE.Ariadne.Recovery.gap_zero,
  SHIGURE.Ariadne.Recovery.fromPoint,
  SHIGURE.Ariadne.Recovery.addCycle,
  SHIGURE.Ariadne.Recovery.difference_add,
  SHIGURE.Ariadne.Recovery.gap_onto,
  SHIGURE.Ariadne.Recovery.Cone.project_bottom_injective,
  SHIGURE.Ariadne.Recovery.loop_iff,
  SHIGURE.Ariadne.Recovery.autCocycles,
  SHIGURE.Ariadne.Recovery.autCocycles_mul,
  SHIGURE.Ariadne.Recovery.autEquiv,
  SHIGURE.Ariadne.Recovery.autEquiv_apply,
  SHIGURE.Ariadne.Recovery.point,
  SHIGURE.Ariadne.Recovery.point_d,
  SHIGURE.Ariadne.Recovery.difference,
  SHIGURE.Ariadne.Recovery.gap,
  SHIGURE.Ariadne.Recovery.gap_add,
  SHIGURE.Ariadne.Recovery.change_iff,
  SHIGURE.Ariadne.Recovery.Classes,
  SHIGURE.Ariadne.Recovery.component,
  SHIGURE.Ariadne.Recovery.classDiff,
  SHIGURE.Ariadne.Recovery.class_diff_add,
  SHIGURE.Ariadne.Recovery.class_diff_zero,
  SHIGURE.Ariadne.Recovery.class_diff_bijective,
  SHIGURE.Ariadne.Recovery.shift,
  SHIGURE.Ariadne.Recovery.diff_shift,
  SHIGURE.Ariadne.Recovery.shift_diff,
  SHIGURE.Ariadne.Recovery.shift_component,
  SHIGURE.Ariadne.Recovery.torsor,
  SHIGURE.Ariadne.Recovery.Cone.marked,
  SHIGURE.Ariadne.Recovery.Cone.obstruction,
  SHIGURE.Ariadne.Recovery.Cone.preimage,
  SHIGURE.Ariadne.Recovery.Cone.obstruction_zero,
  SHIGURE.Ariadne.Recovery.Cone.twice,
  SHIGURE.Ariadne.Recovery.Cone.positive_sq,
  SHIGURE.Ariadne.Recovery.Cone.bottom_sq,
  SHIGURE.Ariadne.Recovery.Cone.sq,
  SHIGURE.Ariadne.Recovery.Cone.complex,
  SHIGURE.Ariadne.Recovery.Cone.complex_d,
  SHIGURE.Ariadne.Recovery.Cone.term,
  SHIGURE.Ariadne.Recovery.Cone.positive,
  SHIGURE.Ariadne.Recovery.Cone.bottom,
  SHIGURE.Ariadne.Recovery.Cone.diff,
  SHIGURE.Ariadne.Recovery.Cocycles,
  SHIGURE.Ariadne.Recovery.cycle,
  SHIGURE.Ariadne.Recovery.cycle_val,
  SHIGURE.Ariadne.Recovery.project,
  SHIGURE.Ariadne.Recovery.project_onto,
  SHIGURE.Ariadne.Recovery.project_zero,
  SHIGURE.Ariadne.Recovery.Object,
  SHIGURE.Ariadne.Recovery.Move,
  SHIGURE.Ariadne.Recovery.Object.ext,
  SHIGURE.Ariadne.Recovery.Move.ext,
  SHIGURE.Ariadne.Recovery.Object.closed,
  SHIGURE.Ariadne.Recovery.Object.groupoid,
  SHIGURE.Ariadne.Recovery.square,
  SHIGURE.Ariadne.Recovery.closed,
  SHIGURE.Ariadne.Recovery.image,
  SHIGURE.Ariadne.Recovery.compare,
  SHIGURE.Ariadne.Recovery.compare_value,
  SHIGURE.Ariadne.Recovery.compare_label,
  SHIGURE.Ariadne.Recovery.compare_id,
  SHIGURE.Ariadne.Recovery.compare_comp,
  SHIGURE.Ariadne.Recovery.Test.complex,
  SHIGURE.Ariadne.Recovery.Test.diff,
  SHIGURE.Ariadne.Recovery.Test.closed,
  SHIGURE.Ariadne.Recovery.Test.origin,
  SHIGURE.Ariadne.Recovery.Test.impossible,
  SHIGURE.Ariadne.Recovery.Test.loop,
  SHIGURE.Ariadne.Recovery.Test.distinct,
  SHIGURE.Ariadne.Recovery.Cone.collapse_d,
  SHIGURE.Ariadne.Recovery.Cone.coords,
  SHIGURE.Ariadne.Recovery.Cone.coords_d,
  SHIGURE.Ariadne.Recovery.Cone.extended,
  SHIGURE.Ariadne.Recovery.Cone.readN,
  SHIGURE.Ariadne.Recovery.Cone.readN_d,
  SHIGURE.Ariadne.Recovery.Cone.readN_map,
  SHIGURE.Ariadne.Recovery.Cone.negative,
  SHIGURE.Ariadne.Recovery.Cone.standard,
  SHIGURE.Ariadne.Recovery.Cone.readCone,
  SHIGURE.Ariadne.Recovery.Cone.readCone_d,
  SHIGURE.Ariadne.Recovery.Cone.standardIso,
  SHIGURE.Ariadne.Recovery.Cone.atMinusOne,
  SHIGURE.Ariadne.Recovery.Cone.below,
  SHIGURE.Ariadne.Recovery.Cone.collapse
]

end SHIGURE.AxiomAudit.Part4FiberRecovery

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4FiberRecovery
