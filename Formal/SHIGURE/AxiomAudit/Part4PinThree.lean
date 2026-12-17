import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.PinThreeAuto
import Formal.SHIGURE.Part4.Ariadne.PinThreeEquation
import Formal.SHIGURE.Part4.Ariadne.PinThreeExtra
import Formal.SHIGURE.Part4.Ariadne.PinThreeFinite
import Formal.SHIGURE.Part4.Ariadne.PinThreeGraph
import Formal.SHIGURE.Part4.Ariadne.PinThreeImage
import Formal.SHIGURE.Part4.Ariadne.PinThreeInternal
import Formal.SHIGURE.Part4.Ariadne.PinThreeRegion
import Formal.SHIGURE.Part4.Ariadne.PinThreeScopes
import Formal.SHIGURE.Part4.Ariadne.PinThreeShared
import Formal.SHIGURE.Part4.Ariadne.PinThreeValues

/-! # Kernel audit for the three-element field example in Proposition 11.10 -/

namespace SHIGURE.AxiomAudit.Part4PinThree

/-- The Section 11.6 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Pin.Three.endo_eq_id,
  SHIGURE.Ariadne.Pin.Three.isolatedShift,
  SHIGURE.Ariadne.Pin.Three.isolatedShift_ne_id,
  SHIGURE.Ariadne.Pin.Three.no_equivalence_isolated,
  SHIGURE.Ariadne.Pin.Three.left_apply,
  SHIGURE.Ariadne.Pin.Three.right_apply,
  SHIGURE.Ariadne.Pin.Three.mem_read,
  SHIGURE.Ariadne.Pin.Three.eq_of_hom,
  SHIGURE.Ariadne.Pin.Three.shared_injective,
  SHIGURE.Ariadne.Pin.Three.unique_shared_iff,
  SHIGURE.Ariadne.Pin.Three.extra_not_iso,
  SHIGURE.Ariadne.Pin.Three.no_equivalence_extra,
  SHIGURE.Ariadne.Pin.Three.finite_name,
  SHIGURE.Ariadne.Pin.Three.finite_node,
  SHIGURE.Ariadne.Pin.Three.finite_cells,
  SHIGURE.Ariadne.Pin.Three.fixed,
  SHIGURE.Ariadne.Pin.Three.F,
  SHIGURE.Ariadne.Pin.Three.Name,
  SHIGURE.Ariadne.Pin.Three.Node,
  SHIGURE.Ariadne.Pin.Three.graph,
  SHIGURE.Ariadne.Pin.Three.loop,
  SHIGURE.Ariadne.Pin.Three.name,
  SHIGURE.Ariadne.Pin.Three.loop_name,
  SHIGURE.Ariadne.Pin.Three.rhs,
  SHIGURE.Ariadne.Pin.Three.cells,
  SHIGURE.Ariadne.Pin.Three.z,
  SHIGURE.Ariadne.Pin.Three.only_z,
  SHIGURE.Ariadne.Pin.Three.mem_image,
  SHIGURE.Ariadne.Pin.Three.denied,
  SHIGURE.Ariadne.Pin.Three.allowed,
  SHIGURE.Ariadne.Pin.Three.context,
  SHIGURE.Ariadne.Pin.Three.solve_y,
  SHIGURE.Ariadne.Pin.Three.different,
  SHIGURE.Ariadne.Pin.Three.layout,
  SHIGURE.Ariadne.Pin.Three.scope,
  SHIGURE.Ariadne.Pin.Three.unit,
  SHIGURE.Ariadne.Pin.Three.align,
  SHIGURE.Ariadne.Pin.Three.data,
  SHIGURE.Ariadne.Pin.Three.coherent,
  SHIGURE.Ariadne.Pin.Three.Obj,
  SHIGURE.Ariadne.Pin.Three.read,
  SHIGURE.Ariadne.Pin.Three.mul,
  SHIGURE.Ariadne.Pin.Three.twice,
  SHIGURE.Ariadne.Pin.Three.shared_finite,
  SHIGURE.Ariadne.Pin.Three.same_scope,
  SHIGURE.Ariadne.Pin.Three.scopes,
  SHIGURE.Ariadne.Pin.Three.W,
  SHIGURE.Ariadne.Pin.Three.sharedCells,
  SHIGURE.Ariadne.Pin.Three.common,
  SHIGURE.Ariadne.Pin.Three.ref,
  SHIGURE.Ariadne.Pin.Three.region,
  SHIGURE.Ariadne.Pin.Three.project,
  SHIGURE.Ariadne.Pin.Three.project_value,
  SHIGURE.Ariadne.Pin.Three.tuple,
  SHIGURE.Ariadne.Pin.Three.realizes,
  SHIGURE.Ariadne.Pin.Three.one_test,
  SHIGURE.Ariadne.Pin.Three.involution,
  SHIGURE.Ariadne.Pin.Three.shared_iff
]

end SHIGURE.AxiomAudit.Part4PinThree

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4PinThree
