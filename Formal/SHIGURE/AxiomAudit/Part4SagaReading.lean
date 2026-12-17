import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.SagaEquationData
import Formal.SHIGURE.Part4.DeformationsObstructions.SagaEquationResidual
import Formal.SHIGURE.Part4.DeformationsObstructions.SagaEquationRestriction
import Formal.SHIGURE.Part4.DeformationsObstructions.SagaReadingData
import Formal.SHIGURE.Part4.DeformationsObstructions.SagaReadingTest
import Formal.SHIGURE.Part4.DeformationsObstructions.SagaReadingTestData
import Formal.SHIGURE.Part4.DeformationsObstructions.SagaReadingWords
import Formal.SHIGURE.Part4.DeformationsObstructions.SagaWordData
import Formal.SHIGURE.Part4.DeformationsObstructions.SagaWordQuotient

/-! # Kernel audit for the two independent coefficients of Theorem 12.6 -/

namespace SHIGURE.AxiomAudit.Part4SagaReading

/-- The Section 12.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Saga.Equations,
  SHIGURE.Saga.Equations.ideal,
  SHIGURE.Saga.Equations.Ring,
  SHIGURE.Saga.Equations.symbolic_zero,
  SHIGURE.Saga.Equations.residual,
  SHIGURE.Saga.Equations.residual_zero,
  SHIGURE.Saga.Equations.cut_residual,
  SHIGURE.Saga.Equations.ideal_le,
  SHIGURE.Saga.Equations.cut,
  SHIGURE.Saga.Equations.cut_mk,
  SHIGURE.Saga.Equations.quotient,
  SHIGURE.Saga.Equations.coeff,
  SHIGURE.Saga.Reading,
  SHIGURE.Saga.Reading.chi,
  SHIGURE.Saga.Reading.chi_map,
  SHIGURE.Saga.Test.even_iff,
  SHIGURE.Saga.Test.same_zero,
  SHIGURE.Saga.Test.different,
  SHIGURE.Saga.Test.survives,
  SHIGURE.Saga.Test.collapse,
  SHIGURE.Saga.Test.parity,
  SHIGURE.Saga.Test.label,
  SHIGURE.Saga.Test.ideal,
  SHIGURE.Saga.Reading.extend,
  SHIGURE.Saga.Reading.extend_of,
  SHIGURE.Saga.Reading.unique,
  SHIGURE.Saga.Reading.extend_map,
  SHIGURE.Saga.Reading.comparison,
  SHIGURE.Saga.Presentation,
  SHIGURE.Saga.Presentation.Word,
  SHIGURE.Saga.Presentation.Group,
  SHIGURE.Saga.Presentation.words,
  SHIGURE.Saga.Presentation.project,
  SHIGURE.Saga.Presentation.project_onto,
  SHIGURE.Saga.Presentation.project_zero,
  SHIGURE.Saga.Presentation.cut,
  SHIGURE.Saga.Presentation.cut_project,
  SHIGURE.Saga.Presentation.semantic,
  SHIGURE.Saga.Presentation.projection
]

end SHIGURE.AxiomAudit.Part4SagaReading

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4SagaReading
