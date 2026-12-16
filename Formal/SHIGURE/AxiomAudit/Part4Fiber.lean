import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.FiberActual
import Formal.SHIGURE.Part4.Ariadne.FiberCoordinate
import Formal.SHIGURE.Part4.Ariadne.FiberData
import Formal.SHIGURE.Part4.Ariadne.FiberExample
import Formal.SHIGURE.Part4.Ariadne.FiberFunctor
import Formal.SHIGURE.Part4.Ariadne.FiberGroupoid
import Formal.SHIGURE.Part4.Ariadne.FiberInverse
import Formal.SHIGURE.Part4.Ariadne.FiberLabels
import Formal.SHIGURE.Part4.Ariadne.FiberLoop
import Formal.SHIGURE.Part4.Ariadne.FiberMove
import Formal.SHIGURE.Part4.Ariadne.FiberRecover
import Formal.SHIGURE.Part4.Ariadne.FiberTest

/-! # Kernel audit for local coordinates and recovery in Theorem 11.7 -/

namespace SHIGURE.AxiomAudit.Part4Fiber

/-- The Section 11.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Fiber.unsplit,
  SHIGURE.Ariadne.Fiber.unsplit_apply,
  SHIGURE.Ariadne.Fiber.unsplit_symm,
  SHIGURE.Ariadne.Fiber.recov,
  SHIGURE.Ariadne.Fiber.solution_residual,
  SHIGURE.Ariadne.Fiber.coord,
  SHIGURE.Ariadne.Fiber.recov_public,
  SHIGURE.Ariadne.Fiber.coord_public,
  SHIGURE.Ariadne.Fiber.coord_recov,
  SHIGURE.Ariadne.Fiber.recov_coord,
  SHIGURE.Ariadne.Fiber.equivalence,
  SHIGURE.Ariadne.Fiber.relation,
  SHIGURE.Ariadne.Fiber.internal,
  SHIGURE.Ariadne.Fiber.Point,
  SHIGURE.Ariadne.Fiber.Solution,
  SHIGURE.Ariadne.Fiber.mem_iff,
  SHIGURE.Ariadne.Fiber.residual,
  SHIGURE.Ariadne.ReferenceExample.frozen,
  SHIGURE.Ariadne.ReferenceExample.frozenSystem,
  SHIGURE.Ariadne.ReferenceExample.frozen_zero,
  SHIGURE.Ariadne.ReferenceExample.frozen_target,
  SHIGURE.Ariadne.Fiber.Model,
  SHIGURE.Ariadne.Fiber.forward,
  SHIGURE.Ariadne.Fiber.vertex_ext,
  SHIGURE.Ariadne.Fiber.vertex_sum,
  SHIGURE.Ariadne.Fiber.decodeMap,
  SHIGURE.Ariadne.Fiber.backward,
  SHIGURE.Ariadne.Fiber.Object,
  SHIGURE.Ariadne.Fiber.Object.groupoid,
  SHIGURE.Ariadne.Fiber.label,
  SHIGURE.Ariadne.Fiber.target,
  SHIGURE.Ariadne.Fiber.hom_ext,
  SHIGURE.Ariadne.Fiber.label_id,
  SHIGURE.Ariadne.Fiber.label_comp,
  SHIGURE.Ariadne.Fiber.label_inv,
  SHIGURE.Ariadne.Fiber.label_category_inv,
  SHIGURE.Ariadne.Fiber.label_eqToHom,
  SHIGURE.Ariadne.Fiber.vertex_eqToHom,
  SHIGURE.Ariadne.Fiber.forward_backward,
  SHIGURE.Ariadne.Fiber.backward_forward,
  SHIGURE.Ariadne.Fiber.encode,
  SHIGURE.Ariadne.Fiber.pair_encode,
  SHIGURE.Ariadne.Fiber.encode_public,
  SHIGURE.Ariadne.Fiber.encode_move,
  SHIGURE.Ariadne.ReferenceExample.face_cover,
  SHIGURE.Ariadne.ReferenceExample.faceSection,
  SHIGURE.Ariadne.ReferenceExample.face_label,
  SHIGURE.Ariadne.Fiber.residual_add_public,
  SHIGURE.Ariadne.Fiber.add_public_mem,
  SHIGURE.Ariadne.Fiber.gamma,
  SHIGURE.Ariadne.Fiber.gamma_val,
  SHIGURE.Ariadne.Fiber.move,
  SHIGURE.Ariadne.Fiber.move_fst_val,
  SHIGURE.Ariadne.Fiber.move_snd,
  SHIGURE.Ariadne.Fiber.residual_move,
  SHIGURE.Ariadne.Fiber.move_zero,
  SHIGURE.Ariadne.Fiber.move_add,
  SHIGURE.Ariadne.Fiber.recov_move,
  SHIGURE.Ariadne.Fiber.move_iff,
  SHIGURE.Ariadne.ReferenceExample.frozen_iff,
  SHIGURE.Ariadne.ReferenceExample.frozen_empty
]

end SHIGURE.AxiomAudit.Part4Fiber

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Fiber
