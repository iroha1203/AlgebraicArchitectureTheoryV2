import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.ParallelRepairData
import Formal.SHIGURE.Part4.Ariadne.ParallelRepairGlobal
import Formal.SHIGURE.Part4.Ariadne.ParallelRepairLocal
import Formal.SHIGURE.Part4.Ariadne.ParallelRepairPlans
import Formal.SHIGURE.Part4.Ariadne.ParallelRepairTable

/-! # Kernel audit for the local and global repairs of Example 11.18 -/

namespace SHIGURE.AxiomAudit.Part4ParallelRepair

/-- The Section 11.9 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.ParallelEdges.common,
  SHIGURE.Ariadne.ParallelEdges.side_zero,
  SHIGURE.Ariadne.ParallelEdges.common_injective,
  SHIGURE.Ariadne.ParallelEdges.place,
  SHIGURE.Ariadne.ParallelEdges.common_place,
  SHIGURE.Ariadne.ParallelEdges.face_read,
  SHIGURE.Ariadne.ParallelEdges.defect_read,
  SHIGURE.Ariadne.ParallelEdges.Repairs,
  SHIGURE.Ariadne.ParallelEdges.repair_shift,
  SHIGURE.Ariadne.ParallelEdges.globalRepair,
  SHIGURE.Ariadne.ParallelEdges.solvable,
  SHIGURE.Ariadne.ParallelEdges.global_operation,
  SHIGURE.Ariadne.ParallelEdges.repairs_subsingleton,
  SHIGURE.Ariadne.ParallelEdges.readLocal,
  SHIGURE.Ariadne.ParallelEdges.read_cut,
  SHIGURE.Ariadne.ParallelEdges.read_injective,
  SHIGURE.Ariadne.ParallelEdges.local_d,
  SHIGURE.Ariadne.ParallelEdges.local_iff,
  SHIGURE.Ariadne.ParallelEdges.Local,
  SHIGURE.Ariadne.ParallelEdges.prescribed,
  SHIGURE.Ariadne.ParallelEdges.plan,
  SHIGURE.Ariadne.ParallelEdges.localUnique,
  SHIGURE.Ariadne.ParallelEdges.local_pair,
  SHIGURE.Ariadne.ParallelEdges.hom_subsingleton,
  SHIGURE.Ariadne.ParallelEdges.uniqueAut,
  SHIGURE.Ariadne.ParallelEdges.componentsEquiv,
  SHIGURE.Ariadne.ParallelEdges.repair_count,
  SHIGURE.Ariadne.ParallelEdges.entries,
  SHIGURE.Ariadne.ParallelEdges.count_table
]

end SHIGURE.AxiomAudit.Part4ParallelRepair

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4ParallelRepair
