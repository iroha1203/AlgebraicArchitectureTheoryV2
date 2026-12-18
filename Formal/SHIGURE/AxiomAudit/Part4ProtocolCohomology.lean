import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolDefect
import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolDefectValue
import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolFinite
import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolGlobal
import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolHiddenTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolKernelMap
import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolLeftMap
import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolMilnor
import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolOne
import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolPair
import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolPrimitives
import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolStageCohomology
import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolTerminal
import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolZero

/-! # Kernel audit for the finite and global row complexes of Proposition 13.7 -/

namespace SHIGURE.AxiomAudit.Part4ProtocolCohomology

/-- The Proposition 13.7 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Protocol.Prefix.totalMap,
  SHIGURE.Protocol.Prefix.original,
  SHIGURE.Protocol.Prefix.defect,
  SHIGURE.Protocol.Prefix.defect_class,
  SHIGURE.Protocol.Prefix.penultimate,
  SHIGURE.Protocol.Prefix.cut_last,
  SHIGURE.Protocol.Prefix.defect_last,
  SHIGURE.Protocol.Prefix.matrix,
  SHIGURE.Protocol.Prefix.extend,
  SHIGURE.Protocol.Prefix.solve,
  SHIGURE.Protocol.Prefix.solve_last,
  SHIGURE.Protocol.Prefix.solve_eq,
  SHIGURE.Protocol.Prefix.onto,
  SHIGURE.Protocol.Prefix.globalComplex,
  SHIGURE.Protocol.Prefix.classMap,
  SHIGURE.Protocol.Prefix.class_zero,
  SHIGURE.Protocol.Prefix.fromQuotient,
  SHIGURE.Protocol.Prefix.quotientIso,
  SHIGURE.Protocol.Prefix.quotient_apply,
  SHIGURE.Protocol.Prefix.alternating_hidden,
  SHIGURE.Protocol.Prefix.alternating_preimage,
  SHIGURE.Protocol.Prefix.homogeneous_zero,
  SHIGURE.Protocol.Pair.kernel_map,
  SHIGURE.Protocol.Prefix.stageClasses,
  SHIGURE.Protocol.Prefix.read_defect,
  SHIGURE.Protocol.Prefix.toL1,
  SHIGURE.Protocol.Prefix.left_apply,
  SHIGURE.Protocol.Prefix.exactRow,
  SHIGURE.Protocol.Prefix.exact_row,
  SHIGURE.Protocol.Prefix.hidden,
  SHIGURE.Protocol.Prefix.from_left,
  SHIGURE.Protocol.Pair.row,
  SHIGURE.Protocol.Pair.obstruction,
  SHIGURE.Protocol.Pair.onto,
  SHIGURE.Protocol.Pair.zero_iff,
  SHIGURE.Protocol.Pair.trivial_one,
  SHIGURE.Protocol.Pair.complex,
  SHIGURE.Protocol.Pair.source,
  SHIGURE.Protocol.Pair.target,
  SHIGURE.Protocol.Pair.differential,
  SHIGURE.Protocol.Pair.lower,
  SHIGURE.Protocol.Pair.upper,
  SHIGURE.Protocol.Prefix.cutMap,
  SHIGURE.Protocol.Prefix.initialRows,
  SHIGURE.Protocol.Prefix.rightHand,
  SHIGURE.Protocol.Prefix.cut_rows,
  SHIGURE.Protocol.Prefix.primitives,
  SHIGURE.Protocol.Prefix.primitives_d,
  SHIGURE.Protocol.Prefix.level,
  SHIGURE.Protocol.Prefix.restriction,
  SHIGURE.Protocol.Prefix.vanishes,
  SHIGURE.Protocol.Prefix.terminalIso,
  SHIGURE.Protocol.Prefix.doubles,
  SHIGURE.Protocol.Prefix.twice,
  SHIGURE.Protocol.Prefix.homogeneous,
  SHIGURE.Protocol.Prefix.last,
  SHIGURE.Protocol.Prefix.coordinate,
  SHIGURE.Protocol.Pair.kernelEquiv,
  SHIGURE.Protocol.Pair.injective,
  SHIGURE.Protocol.Pair.kernel,
  SHIGURE.Protocol.Pair.kernel_project
]

end SHIGURE.AxiomAudit.Part4ProtocolCohomology

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4ProtocolCohomology
