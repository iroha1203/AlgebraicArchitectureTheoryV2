import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Diagnostics.Tuples
import Formal.SHIGURE.Part5.Diagnostics.TuplesRoot
import Formal.SHIGURE.Part5.Diagnostics.TuplesTest

/-! # 補題16.26 の Source 別複体の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Tuples

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Diagnostic.SourceTuples.tuples,
  SHIGURE.Diagnostic.SourceTuples.Vertices,
  SHIGURE.Diagnostic.SourceTuples.Edges,
  SHIGURE.Diagnostic.SourceTuples.Faces,
  SHIGURE.Diagnostic.SourceTuples.d₀,
  SHIGURE.Diagnostic.SourceTuples.d₁,
  SHIGURE.Diagnostic.SourceTuples.d₀_apply,
  SHIGURE.Diagnostic.SourceTuples.d₁_apply,
  SHIGURE.Diagnostic.SourceTuples.square,
  SHIGURE.Diagnostic.SourceTuples.short,
  SHIGURE.Diagnostic.SourceTuples.complex,
  SHIGURE.Diagnostic.SourceTuples.complex_d_zero,
  SHIGURE.Diagnostic.SourceTuples.complex_d_one,
  SHIGURE.Diagnostic.SourceTuples.root,
  SHIGURE.Diagnostic.SourceTuples.root_eq,
  SHIGURE.Diagnostic.SourceTuples.primitive,
  SHIGURE.Diagnostic.SourceTuples.primitive_apply,
  SHIGURE.Diagnostic.SourceTuples.d₀_primitive,
  SHIGURE.Diagnostic.SourceTuples.h_one_zero,
  SHIGURE.Diagnostic.SourceTuples.potential,
  SHIGURE.Diagnostic.SourceTuples.separated,
  SHIGURE.Diagnostic.SourceTuples.recover_potential,
  SHIGURE.Diagnostic.SourceTuples.repetition_fails,
  SHIGURE.Diagnostic.SourceTuples.empty_components,
  SHIGURE.Diagnostic.SourceTuples.not_label_coordinate
]

end SHIGURE.AxiomAudit.Part5Tuples

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Tuples
