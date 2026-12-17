import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.PathCountAction
import Formal.SHIGURE.Part4.Ariadne.PathCountClasses
import Formal.SHIGURE.Part4.Ariadne.PathCountObjects
import Formal.SHIGURE.Part4.Ariadne.PathCountStrict
import Formal.SHIGURE.Part4.Ariadne.PathCountTable

/-! # Kernel audit for the complete path tables of Example 11.15 -/

namespace SHIGURE.AxiomAudit.Part4PathCount

/-- The Section 11.9 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.TwoStep.hom_unique,
  SHIGURE.Ariadne.TwoStep.autUnique,
  SHIGURE.Ariadne.TwoStep.total,
  SHIGURE.Ariadne.TwoStep.same_total,
  SHIGURE.Ariadne.TwoStep.rigid,
  SHIGURE.Ariadne.TwoStep.rigidClasses,
  SHIGURE.Ariadne.TwoStep.normal,
  SHIGURE.Ariadne.TwoStep.normal_total,
  SHIGURE.Ariadne.TwoStep.fullClasses,
  SHIGURE.Ariadne.TwoStep.nonePairs,
  SHIGURE.Ariadne.TwoStep.leftPairs,
  SHIGURE.Ariadne.TwoStep.rightPairs,
  SHIGURE.Ariadne.TwoStep.allPairs,
  SHIGURE.Ariadne.TwoStep.object_counts,
  SHIGURE.Ariadne.TwoStep.fixed_faces,
  SHIGURE.Ariadne.TwoStep.charts,
  SHIGURE.Ariadne.TwoStep.Joined,
  SHIGURE.Ariadne.TwoStep.joinObjects,
  SHIGURE.Ariadne.TwoStep.joinHom,
  SHIGURE.Ariadne.TwoStep.JoinedClasses,
  SHIGURE.Ariadne.TwoStep.joinClasses,
  SHIGURE.Ariadne.TwoStep.joinAut,
  SHIGURE.Ariadne.TwoStep.columns,
  SHIGURE.Ariadne.TwoStep.path_table,
  SHIGURE.Ariadne.TwoStep.strict_table
]

end SHIGURE.AxiomAudit.Part4PathCount

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4PathCount
