import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionEquationLimit
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionEquationOnto
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionEquationRecovery
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionEquationTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionEquationTower
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionPair
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionPairMap
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionPairTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionProduct
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionRows
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionRun
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionSchedule

/-! # Kernel audit for linear state changes in Construction 13.4 -/

namespace SHIGURE.AxiomAudit.Part4ExhaustionEquations

/-- The Construction 13.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Exhaustion.Equations.iso,
  SHIGURE.Exhaustion.Equations.iso_evaluate,
  SHIGURE.Exhaustion.Equations.extend_onto,
  SHIGURE.Exhaustion.Equations.onto,
  SHIGURE.Exhaustion.Equations.integer_onto,
  SHIGURE.Exhaustion.Equations.recovers,
  SHIGURE.Exhaustion.Equations.integer_compatible,
  SHIGURE.Exhaustion.Equations.Protocol.contrast,
  SHIGURE.Exhaustion.Equations.Protocol.prefix_evaluate,
  SHIGURE.Exhaustion.Equations.Protocol.prefix_onto,
  SHIGURE.Exhaustion.Equations.full,
  SHIGURE.Exhaustion.Equations.part,
  SHIGURE.Exhaustion.Equations.projection,
  SHIGURE.Exhaustion.Equations.transition,
  SHIGURE.Exhaustion.Equations.compatible,
  SHIGURE.Exhaustion.Two.terms,
  SHIGURE.Exhaustion.Two.diff,
  SHIGURE.Exhaustion.Two.sq,
  SHIGURE.Exhaustion.Two.bundle,
  SHIGURE.Exhaustion.Two.bundle_d,
  SHIGURE.Exhaustion.Two.components,
  SHIGURE.Exhaustion.Two.comm,
  SHIGURE.Exhaustion.Two.map,
  SHIGURE.Exhaustion.Two.map_f,
  SHIGURE.Exhaustion.Equations.Protocol.pair,
  SHIGURE.Exhaustion.Equations.Protocol.rows,
  SHIGURE.Exhaustion.Equations.Protocol.prefixStage,
  SHIGURE.Exhaustion.Equations.Protocol.visible,
  SHIGURE.Exhaustion.Equations.Protocol.equation,
  SHIGURE.Exhaustion.Equations.product_recovers,
  SHIGURE.Exhaustion.Equations.Rows,
  SHIGURE.Exhaustion.Equations.Schedule,
  SHIGURE.Exhaustion.Equations.global,
  SHIGURE.Exhaustion.Equations.localMap,
  SHIGURE.Exhaustion.Equations.cut_global,
  SHIGURE.Exhaustion.Equations.res_local,
  SHIGURE.Exhaustion.Equations.eventually_ready,
  SHIGURE.Exhaustion.Equations.earliest
]

end SHIGURE.AxiomAudit.Part4ExhaustionEquations

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4ExhaustionEquations
