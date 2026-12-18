import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.FragmentsGlobalization.DyadicClass
import Formal.SHIGURE.Part4.FragmentsGlobalization.DyadicClassTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.DyadicEquivalence
import Formal.SHIGURE.Part4.FragmentsGlobalization.DyadicExtension
import Formal.SHIGURE.Part4.FragmentsGlobalization.DyadicExtensionTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.DyadicFractions
import Formal.SHIGURE.Part4.FragmentsGlobalization.DyadicFree
import Formal.SHIGURE.Part4.FragmentsGlobalization.DyadicInjective
import Formal.SHIGURE.Part4.FragmentsGlobalization.DyadicIso
import Formal.SHIGURE.Part4.FragmentsGlobalization.DyadicLift
import Formal.SHIGURE.Part4.FragmentsGlobalization.DyadicNaturality
import Formal.SHIGURE.Part4.FragmentsGlobalization.DyadicNormal
import Formal.SHIGURE.Part4.FragmentsGlobalization.DyadicOnto
import Formal.SHIGURE.Part4.FragmentsGlobalization.DyadicProjection
import Formal.SHIGURE.Part4.FragmentsGlobalization.DyadicResolution
import Formal.SHIGURE.Part4.FragmentsGlobalization.DyadicRetraction
import Formal.SHIGURE.Part4.FragmentsGlobalization.DyadicStage
import Formal.SHIGURE.Part4.FragmentsGlobalization.DyadicTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.DyadicTransition
import Formal.SHIGURE.Part4.FragmentsGlobalization.DyadicZero

/-! # Kernel audit for the free resolution and extension class of Proposition 13.7 -/

namespace SHIGURE.AxiomAudit.Part4ProtocolExtension

/-- The Proposition 13.7 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Dyadic.ExtComparison.Classes,
  SHIGURE.Dyadic.ExtComparison.classOf,
  SHIGURE.Dyadic.ExtComparison.compare,
  SHIGURE.Dyadic.ExtComparison.class_eq,
  SHIGURE.Dyadic.ExtComparison.Test.split,
  SHIGURE.Dyadic.ExtComparison.Test.nonzero,
  SHIGURE.Dyadic.ExtComparison.Test.specified,
  SHIGURE.Dyadic.Extension.read_extend,
  SHIGURE.Dyadic.Extension.read_injective,
  SHIGURE.Dyadic.Extension.solutions,
  SHIGURE.Dyadic.Extension.arrows,
  SHIGURE.Dyadic.Extension.evaluate,
  SHIGURE.Dyadic.Extension.evaluate_e,
  SHIGURE.Dyadic.Extension.relations,
  SHIGURE.Dyadic.Extension.E,
  SHIGURE.Dyadic.Extension.project,
  SHIGURE.Dyadic.Extension.includeInt,
  SHIGURE.Dyadic.Extension.sectionMap,
  SHIGURE.Dyadic.Extension.project_pair,
  SHIGURE.Dyadic.Extension.Test.split,
  SHIGURE.Dyadic.Extension.Test.nonsplit,
  SHIGURE.Dyadic.fraction,
  SHIGURE.Dyadic.fraction_e,
  SHIGURE.Dyadic.fraction_val,
  SHIGURE.Dyadic.onto,
  SHIGURE.Dyadic.fraction_comp,
  SHIGURE.Dyadic.F,
  SHIGURE.Dyadic.e,
  SHIGURE.Dyadic.b,
  SHIGURE.Dyadic.relation,
  SHIGURE.Dyadic.free,
  SHIGURE.Dyadic.first,
  SHIGURE.Dyadic.next,
  SHIGURE.Dyadic.injective,
  SHIGURE.Dyadic.ExtComparison.fromSequence,
  SHIGURE.Dyadic.ExtComparison.iso,
  SHIGURE.Dyadic.ExtComparison.comparison,
  SHIGURE.Dyadic.ExtComparison.comparison_apply,
  SHIGURE.Dyadic.Extension.mono,
  SHIGURE.Dyadic.Extension.obstruction,
  SHIGURE.Dyadic.Extension.step,
  SHIGURE.Dyadic.ExtComparison.natural,
  SHIGURE.Dyadic.collect,
  SHIGURE.Dyadic.ExtComparison.projective,
  SHIGURE.Dyadic.ExtComparison.surjective,
  SHIGURE.Dyadic.Extension.quotient,
  SHIGURE.Dyadic.Extension.quotient_project,
  SHIGURE.Dyadic.Extension.quotient_section,
  SHIGURE.Dyadic.Extension.exact_pair,
  SHIGURE.Dyadic.Extension.sequence,
  SHIGURE.Dyadic.Extension.short_exact,
  SHIGURE.Dyadic.exact,
  SHIGURE.Dyadic.resolution,
  SHIGURE.Dyadic.short_exact,
  SHIGURE.Dyadic.Extension.Retractions,
  SHIGURE.Dyadic.Extension.read,
  SHIGURE.Dyadic.Extension.compatible_functional,
  SHIGURE.Dyadic.Extension.extend,
  SHIGURE.Dyadic.Extension.stage,
  SHIGURE.Dyadic.Extension.stage_apply,
  SHIGURE.Dyadic.Extension.stage_mono,
  SHIGURE.Dyadic.Extension.covered,
  SHIGURE.Dyadic.Test.initial,
  SHIGURE.Dyadic.Test.not_relation,
  SHIGURE.Dyadic.Extension.transition,
  SHIGURE.Dyadic.Extension.compatible,
  SHIGURE.Dyadic.Extension.transition_mono,
  SHIGURE.Dyadic.ExtComparison.factor,
  SHIGURE.Dyadic.ExtComparison.zero_iff
]

end SHIGURE.AxiomAudit.Part4ProtocolExtension

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4ProtocolExtension
