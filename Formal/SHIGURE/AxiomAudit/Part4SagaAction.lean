import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.SagaActionData
import Formal.SHIGURE.Part4.DeformationsObstructions.SagaActionExtend
import Formal.SHIGURE.Part4.DeformationsObstructions.SagaActionKernel
import Formal.SHIGURE.Part4.DeformationsObstructions.SagaActionLocal
import Formal.SHIGURE.Part4.DeformationsObstructions.SagaActionTest
import Formal.SHIGURE.Part4.DeformationsObstructions.SagaActionTestData
import Formal.SHIGURE.Part4.DeformationsObstructions.SagaActionTests
import Formal.SHIGURE.Part4.DeformationsObstructions.SagaDescentIso
import Formal.SHIGURE.Part4.DeformationsObstructions.SagaDescentMap
import Formal.SHIGURE.Part4.DeformationsObstructions.SagaExampleAction
import Formal.SHIGURE.Part4.DeformationsObstructions.SagaExampleClass
import Formal.SHIGURE.Part4.DeformationsObstructions.SagaExampleData
import Formal.SHIGURE.Part4.DeformationsObstructions.SagaExampleLocal
import Formal.SHIGURE.Part4.DeformationsObstructions.SagaLiftClass
import Formal.SHIGURE.Part4.DeformationsObstructions.SagaLiftCompare
import Formal.SHIGURE.Part4.DeformationsObstructions.SagaLiftIso
import Formal.SHIGURE.Part4.DeformationsObstructions.SagaLiftMarked
import Formal.SHIGURE.Part4.DeformationsObstructions.SagaLiftTorsor
import Formal.SHIGURE.Part4.DeformationsObstructions.SagaOrbitAction
import Formal.SHIGURE.Part4.DeformationsObstructions.SagaOrbitFree

/-! # Kernel audit for SAGA actions and the two marked classes of Theorem 12.6 -/

namespace SHIGURE.AxiomAudit.Part4SagaAction

/-- The Section 12.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Saga.Actions,
  SHIGURE.Saga.word_equivariant,
  SHIGURE.Saga.stabilizer_zero,
  SHIGURE.Saga.Actions.equivariant,
  SHIGURE.Saga.Actions.fixed_zero,
  SHIGURE.Saga.Actions.relation,
  SHIGURE.Saga.Actions.stabilizer,
  SHIGURE.Saga.LocalData,
  SHIGURE.Saga.LocalData.occupied,
  SHIGURE.Saga.LocalData.lifted,
  SHIGURE.Saga.Test.kills,
  SHIGURE.Saga.Test.impossible,
  SHIGURE.Saga.Test.missing,
  SHIGURE.Saga.Test.period,
  SHIGURE.Saga.Test.silent,
  SHIGURE.Saga.LocalData.killed,
  SHIGURE.Saga.LocalData.contained,
  SHIGURE.Saga.LocalData.kernel,
  SHIGURE.Saga.LocalData.onto,
  SHIGURE.Saga.LocalData.fixes,
  SHIGURE.Saga.Reading.coefficientIsoAt,
  SHIGURE.Saga.Reading.coefficientIsoAt_hom,
  SHIGURE.Saga.Reading.coefficientIso,
  SHIGURE.Saga.Reading.coefficientIso_hom,
  SHIGURE.Saga.Reading.coefficientIso_hom_project,
  SHIGURE.Saga.Reading.descendAt,
  SHIGURE.Saga.Reading.descendAt_project,
  SHIGURE.Saga.Reading.descendAt_cut,
  SHIGURE.Saga.Reading.descend,
  SHIGURE.Saga.Reading.descend_project,
  SHIGURE.Saga.Reading.projection_descend,
  SHIGURE.Saga.Reading.descend_unique,
  SHIGURE.Saga.IntegerTest.value,
  SHIGURE.Saga.IntegerTest.actions,
  SHIGURE.Saga.IntegerTest.restriction,
  SHIGURE.Saga.IntegerTest.strict_matching,
  SHIGURE.Saga.IntegerTest.zero_class,
  SHIGURE.Saga.IntegerTest.not_matching,
  SHIGURE.Saga.IntegerTest.Diagram,
  SHIGURE.Saga.IntegerTest.total,
  SHIGURE.Saga.IntegerTest.translations,
  SHIGURE.Saga.IntegerTest.observations,
  SHIGURE.Saga.IntegerTest.reading,
  SHIGURE.Saga.IntegerTest.ideal,
  SHIGURE.Saga.IntegerTest.read_total,
  SHIGURE.Saga.IntegerTest.value_zero,
  SHIGURE.Saga.IntegerTest.inhabited,
  SHIGURE.Saga.IntegerTest.data,
  SHIGURE.Saga.LocalData.specified,
  SHIGURE.Saga.LocalData.vanishing,
  SHIGURE.Saga.LocalData.existence,
  SHIGURE.Saga.LocalData.compare_end,
  SHIGURE.Saga.LocalData.compare_sub,
  SHIGURE.Saga.LocalData.compare_difference,
  SHIGURE.Saga.LocalData.formula,
  SHIGURE.Saga.LocalData.phi,
  SHIGURE.Saga.LocalData.phi_generator,
  SHIGURE.Saga.LocalData.image,
  SHIGURE.Saga.LocalData.equivariant,
  SHIGURE.Saga.LocalData.states,
  SHIGURE.Saga.LocalData.equations,
  SHIGURE.Saga.LocalData.applied,
  SHIGURE.Saga.LocalData.correction,
  SHIGURE.Saga.LocalData.correct,
  SHIGURE.Saga.LocalData.forced,
  SHIGURE.Saga.torsorOfOrbit,
  SHIGURE.Saga.LocalData.semanticLifts,
  SHIGURE.Saga.LocalData.equationLifts,
  SHIGURE.Saga.Actions.quotientAction,
  SHIGURE.Saga.Actions.project_vadd,
  SHIGURE.Saga.Actions.quotient_map,
  SHIGURE.Saga.Actions.quotient_fixed_zero,
  SHIGURE.Saga.Actions.quotient_orbit_surjective,
  SHIGURE.Saga.Actions.quotient_orbit
]

end SHIGURE.AxiomAudit.Part4SagaAction

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4SagaAction
