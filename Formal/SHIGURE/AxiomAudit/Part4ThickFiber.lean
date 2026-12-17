import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickCorrection
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickData
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickFiber
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickFiberIso
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickKernel
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickNatural
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickOperation
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickOperationTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickReduces
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickVertex
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickVertexIso
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickVertexTest

/-! # Kernel audit for individual affine lifts in Section 12.4 -/

namespace SHIGURE.AxiomAudit.Part4ThickFiber

/-- The Section 12.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.AffineReduction.reduce_insert,
  SHIGURE.AffineReduction.kernelIso,
  SHIGURE.AffineReduction.kernelIso_apply,
  SHIGURE.AffineReduction.difference,
  SHIGURE.AffineReduction.insert_difference,
  SHIGURE.AffineReduction.same_iff,
  SHIGURE.AffineReduction.Kernel,
  SHIGURE.AffineReduction.mem_kernel,
  SHIGURE.AffineReduction.reduce,
  SHIGURE.AffineReduction.reduce_pure,
  SHIGURE.AffineReduction.insert,
  SHIGURE.AffineReduction.insert_pure,
  SHIGURE.AffineReduction.Fiber,
  SHIGURE.AffineReduction.move,
  SHIGURE.AffineReduction.move_apply,
  SHIGURE.AffineReduction.move_zero,
  SHIGURE.AffineReduction.fiber_ext,
  SHIGURE.AffineReduction.move_bijective,
  SHIGURE.AffineReduction.fiberIso,
  SHIGURE.AffineReduction.extract_apply,
  SHIGURE.AffineReduction.onto,
  SHIGURE.AffineReduction.swap_reduce,
  SHIGURE.AffineReduction.faithful,
  SHIGURE.AffineReduction.exact_iff,
  SHIGURE.AffineReduction.reduce_core,
  SHIGURE.AffineReduction.insert_core,
  SHIGURE.AffineReduction.Operation,
  SHIGURE.AffineReduction.realize,
  SHIGURE.AffineReduction.realize_apply,
  SHIGURE.AffineReduction.realize_zero,
  SHIGURE.AffineReduction.translation,
  SHIGURE.AffineReduction.apply_eq,
  SHIGURE.AffineReduction.Test.agrees,
  SHIGURE.AffineReduction.Test.fails,
  SHIGURE.AffineReduction.Reduces,
  SHIGURE.AffineReduction.reduces_iff,
  SHIGURE.AffineReduction.exists_operation,
  SHIGURE.AffineReduction.Test.square,
  SHIGURE.AffineReduction.Test.two,
  SHIGURE.AffineReduction.Test.invisible,
  SHIGURE.AffineReduction.Test.visible,
  SHIGURE.AffineReduction.Vertex,
  SHIGURE.AffineReduction.vertexKernel,
  SHIGURE.AffineReduction.vertexIso,
  SHIGURE.AffineReduction.vertex_symm_apply,
  SHIGURE.AffineReduction.vertex_apply,
  SHIGURE.AffineReduction.Test.changes_origin,
  SHIGURE.AffineReduction.Test.excludes_unit
]

end SHIGURE.AxiomAudit.Part4ThickFiber

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4ThickFiber
