import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.PrimitiveLocalData
import Formal.SHIGURE.Part4.DoubleDescent.PrimitiveLocalDetection
import Formal.SHIGURE.Part4.DoubleDescent.PrimitiveLocalExample
import Formal.SHIGURE.Part4.DoubleDescent.PrimitiveLocalGenerators
import Formal.SHIGURE.Part4.DoubleDescent.PrimitiveLocalLocality
import Formal.SHIGURE.Part4.DoubleDescent.PrimitiveLocalPresentation
import Formal.SHIGURE.Part4.DoubleDescent.PrimitiveLocalRestriction
import Formal.SHIGURE.Part4.DoubleDescent.PrimitiveLocalRuleExample
import Formal.SHIGURE.Part4.DoubleDescent.PrimitiveLocalRules
import Formal.SHIGURE.Part4.DoubleDescent.PrimitiveLocalTransport
import Formal.SHIGURE.Part4.DoubleDescent.PrimitiveLocalWitness

/-! # Kernel audit for primitive rule locality in Definition 10.7 -/

namespace SHIGURE.AxiomAudit.Part4PrimitiveLocal

/-- The Section 10.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.PrimitiveLocal.Record,
  SHIGURE.PrimitiveLocal.Tests,
  SHIGURE.PrimitiveLocal.accepts,
  SHIGURE.PrimitiveLocal.factorization,
  SHIGURE.PrimitiveLocal.test,
  SHIGURE.PrimitiveLocal.Example.tests,
  SHIGURE.PrimitiveLocal.Example.check,
  SHIGURE.PrimitiveLocal.Example.positive,
  SHIGURE.PrimitiveLocal.Example.unequal,
  SHIGURE.PrimitiveLocal.Example.collapse,
  SHIGURE.PrimitiveLocal.candidate,
  SHIGURE.PrimitiveLocal.generator,
  SHIGURE.PrimitiveLocal.generator_injective,
  SHIGURE.PrimitiveLocal.words,
  SHIGURE.PrimitiveLocal.locality,
  SHIGURE.PrimitiveLocal.output,
  SHIGURE.PrimitiveLocal.invariant,
  SHIGURE.PrimitiveLocal.comparison,
  SHIGURE.PrimitiveLocal.effective,
  SHIGURE.PrimitiveLocal.presentation,
  SHIGURE.PrimitiveLocal.relations,
  SHIGURE.PrimitiveLocal.evaluate,
  SHIGURE.PrimitiveLocal.relation_iff,
  SHIGURE.PrimitiveLocal.move,
  SHIGURE.PrimitiveLocal.result_comm,
  SHIGURE.PrimitiveLocal.domain,
  SHIGURE.PrimitiveLocal.ruleMap,
  SHIGURE.PrimitiveLocal.Example.raw,
  SHIGURE.PrimitiveLocal.Example.not_parameter,
  SHIGURE.PrimitiveLocal.Example.substitution,
  SHIGURE.PrimitiveLocal.shape,
  SHIGURE.PrimitiveLocal.Parameter,
  SHIGURE.PrimitiveLocal.result,
  SHIGURE.PrimitiveLocal.rules,
  SHIGURE.PrimitiveLocal.admissible,
  SHIGURE.PrimitiveLocal.sound,
  SHIGURE.PrimitiveLocal.transport,
  SHIGURE.PrimitiveLocal.witness,
  SHIGURE.PrimitiveLocal.split
]

end SHIGURE.AxiomAudit.Part4PrimitiveLocal

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4PrimitiveLocal
