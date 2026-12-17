import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.ParameterBlockCover
import Formal.SHIGURE.Part4.Ariadne.ParameterBlockCriterion
import Formal.SHIGURE.Part4.Ariadne.ParameterBlockData
import Formal.SHIGURE.Part4.Ariadne.ParameterBlockDiff
import Formal.SHIGURE.Part4.Ariadne.ParameterBlockExample
import Formal.SHIGURE.Part4.Ariadne.ParameterBlockInverse
import Formal.SHIGURE.Part4.Ariadne.ParameterBlockLabel
import Formal.SHIGURE.Part4.Ariadne.ParameterBlockMatrix
import Formal.SHIGURE.Part4.Ariadne.ParameterBlockOperations
import Formal.SHIGURE.Part4.Ariadne.ParameterBlockPath
import Formal.SHIGURE.Part4.Ariadne.ParameterBlockPlan
import Formal.SHIGURE.Part4.Ariadne.ParameterBlockRecover
import Formal.SHIGURE.Part4.Ariadne.ParameterBlockScope
import Formal.SHIGURE.Part4.Ariadne.ParameterBlockSplit
import Formal.SHIGURE.Part4.Ariadne.ParameterBlockSystem
import Formal.SHIGURE.Part4.Ariadne.ParameterBlockTarget

/-! # Kernel audit for the local equations and restoration of Theorem 11.11 -/

namespace SHIGURE.AxiomAudit.Part4ParameterBlock

/-- The Section 11.7 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.AffineFamily.initial,
  SHIGURE.Ariadne.AffineFamily.plans,
  SHIGURE.Ariadne.AffineFamily.plans_eq,
  SHIGURE.Ariadne.AffineFamily.local_eq,
  SHIGURE.Ariadne.AffineFamily.anchor,
  SHIGURE.Ariadne.AffineFamily.split_eq,
  SHIGURE.Ariadne.AffineFamily.transport_eq,
  SHIGURE.Ariadne.AffineFamily.empty_of_mismatch,
  SHIGURE.Ariadne.AffineFamily.d0_eq,
  SHIGURE.Ariadne.AffineFamily.d1_eq,
  SHIGURE.Ariadne.AffineFamily.Loops.fixedLayout,
  SHIGURE.Ariadne.AffineFamily.Loops.shifted_target,
  SHIGURE.Ariadne.AffineFamily.store_restore,
  SHIGURE.Ariadne.AffineFamily.restore_store,
  SHIGURE.Ariadne.Symbolic.restoredLabel,
  SHIGURE.Ariadne.Symbolic.storedLabel,
  SHIGURE.Ariadne.Symbolic.restoredLabel_eq,
  SHIGURE.Ariadne.AffineFamily.faceMap,
  SHIGURE.Ariadne.AffineFamily.chain,
  SHIGURE.Ariadne.AffineFamily.matrix,
  SHIGURE.Ariadne.AffineFamily.restore_apply,
  SHIGURE.Ariadne.AffineFamily.restore_vertex,
  SHIGURE.Ariadne.AffineFamily.T_eq,
  SHIGURE.Ariadne.AffineFamily.ambient_d0_eq,
  SHIGURE.Ariadne.AffineFamily.ambient_d1_eq,
  SHIGURE.Ariadne.AffineFamily.prepare,
  SHIGURE.Ariadne.AffineFamily.indexAt,
  SHIGURE.Ariadne.AffineFamily.system_eq,
  SHIGURE.Ariadne.AffineFamily.storeRepair,
  SHIGURE.Ariadne.AffineFamily.restoreRepair,
  SHIGURE.Ariadne.AffineFamily.exists_iff,
  SHIGURE.Ariadne.AffineFamily.restore_widen,
  SHIGURE.Ariadne.AffineFamily.store_widen,
  SHIGURE.Ariadne.AffineFamily.specialize_split,
  SHIGURE.Ariadne.AffineFamily.faceMap_eq,
  SHIGURE.Ariadne.AffineFamily.matrix_eq,
  SHIGURE.Ariadne.AffineFamily.relativeFaces,
  SHIGURE.Ariadne.AffineFamily.rhs,
  SHIGURE.Ariadne.AffineFamily.rhs_eq
]

end SHIGURE.AxiomAudit.Part4ParameterBlock

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4ParameterBlock
