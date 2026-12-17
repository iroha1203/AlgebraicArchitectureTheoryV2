import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnReadData
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnReadKernel
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnReadOnto
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnReadPerform
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnReadTest
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnSagaActions
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnSagaCompare
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnSagaLocal

/-! # Kernel audit for the realization of Theorem 12.6 by cyclic operations -/

namespace SHIGURE.AxiomAudit.Part4TurnSaga

/-- The Section 12.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Rotation.Graph.exponent,
  SHIGURE.Rotation.Graph.reading,
  SHIGURE.Rotation.Graph.chi_apply,
  SHIGURE.Rotation.Graph.exact_reading,
  SHIGURE.Rotation.Graph.complete,
  SHIGURE.Rotation.Graph.realizeResidue,
  SHIGURE.Rotation.Graph.chi_realize,
  SHIGURE.Rotation.Graph.onto,
  SHIGURE.Rotation.Graph.observe,
  SHIGURE.Rotation.Graph.extend_apply,
  SHIGURE.Rotation.Graph.Test.zero_image,
  SHIGURE.Rotation.Graph.Test.unit_image,
  SHIGURE.Rotation.Graph.Test.not_killed,
  SHIGURE.Rotation.Graph.beta_letter,
  SHIGURE.Rotation.Graph.actions,
  SHIGURE.Rotation.Graph.comparison,
  SHIGURE.Rotation.Graph.comparison_class,
  SHIGURE.Rotation.Graph.restrictGlobal,
  SHIGURE.Rotation.Graph.strict_matching,
  SHIGURE.Rotation.Graph.global_iff,
  SHIGURE.Rotation.Graph.localData,
  SHIGURE.Rotation.Graph.choice_comparison,
  SHIGURE.Rotation.Graph.beta_bijective
]

end SHIGURE.AxiomAudit.Part4TurnSaga

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4TurnSaga
