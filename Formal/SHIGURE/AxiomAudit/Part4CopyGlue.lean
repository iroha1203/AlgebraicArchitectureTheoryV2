import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.CopyGlueArrow
import Formal.SHIGURE.Part4.DoubleDescent.CopyGlueAssembly
import Formal.SHIGURE.Part4.DoubleDescent.CopyGlueChart
import Formal.SHIGURE.Part4.DoubleDescent.CopyGlueCompare
import Formal.SHIGURE.Part4.DoubleDescent.CopyGlueComponent
import Formal.SHIGURE.Part4.DoubleDescent.CopyGlueData
import Formal.SHIGURE.Part4.DoubleDescent.CopyGlueExample
import Formal.SHIGURE.Part4.DoubleDescent.CopyGlueRecover

/-! # Kernel audit for assembling the native model in Section 10.1 -/

namespace SHIGURE.AxiomAudit.Part4CopyGlue

/-- The Section 10.1 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.CopyGlue.arrow,
  SHIGURE.CopyGlue.component_arrow,
  SHIGURE.CopyGlue.transport_onSort,
  SHIGURE.CopyGlue.assembleIso,
  SHIGURE.CopyGlue.Frames,
  SHIGURE.CopyGlue.patch,
  SHIGURE.CopyGlue.patch_onSort,
  SHIGURE.CopyGlue.overlap,
  SHIGURE.CopyGlue.step,
  SHIGURE.CopyGlue.modelAt,
  SHIGURE.CopyGlue.namedChart,
  SHIGURE.CopyGlue.namedChart_onSort,
  SHIGURE.CopyGlue.comparePiece,
  SHIGURE.CopyGlue.comparePiece_onSort,
  SHIGURE.CopyGlue.patch_inv_onSort,
  SHIGURE.CopyGlue.step_component,
  SHIGURE.CopyGlue.step_restrict,
  SHIGURE.CopyGlue.step_unit,
  SHIGURE.CopyGlue.step_cocycle,
  SHIGURE.CopyGlue.datum,
  SHIGURE.CopyGlue.Example.twice,
  SHIGURE.CopyGlue.Example.frames,
  SHIGURE.CopyGlue.Example.contrast,
  SHIGURE.CopyGlue.table,
  SHIGURE.CopyGlue.recover
]

end SHIGURE.AxiomAudit.Part4CopyGlue

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4CopyGlue
