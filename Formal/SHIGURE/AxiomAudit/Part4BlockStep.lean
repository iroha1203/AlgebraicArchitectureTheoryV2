import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.BlockStepComparison
import Formal.SHIGURE.Part4.Ariadne.BlockStepData
import Formal.SHIGURE.Part4.Ariadne.BlockStepExample
import Formal.SHIGURE.Part4.Ariadne.BlockStepProjection
import Formal.SHIGURE.Part4.Ariadne.BlockStepRefinement
import Formal.SHIGURE.Part4.Ariadne.BlockStepTest

/-! # Kernel audit for assembly and refinement in Theorem 11.7 -/

namespace SHIGURE.AxiomAudit.Part4BlockStep

/-- The Section 11.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.BlockStep.change_separate,
  SHIGURE.Ariadne.BlockStep.change_assemble,
  SHIGURE.Ariadne.BlockStep.member,
  SHIGURE.Ariadne.BlockStep.select,
  SHIGURE.Ariadne.BlockStep.detect,
  SHIGURE.Ariadne.ReferenceExample.selecting_detects,
  SHIGURE.Ariadne.BlockStep.by_members,
  SHIGURE.Ariadne.BlockStep.project_separate,
  SHIGURE.Ariadne.BlockStep.subchart,
  SHIGURE.Ariadne.BlockStep.project_subchart,
  SHIGURE.Ariadne.BlockStep.refinement,
  SHIGURE.Ariadne.BlockStep.refinement_independent,
  SHIGURE.Ariadne.ReferenceExample.copies_union,
  SHIGURE.Ariadne.ReferenceExample.merge_copies,
  SHIGURE.Ariadne.ReferenceExample.refine_copies
]

end SHIGURE.AxiomAudit.Part4BlockStep

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4BlockStep
