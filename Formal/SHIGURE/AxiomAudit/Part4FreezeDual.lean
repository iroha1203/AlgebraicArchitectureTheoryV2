import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.FreezeCardEvaluate
import Formal.SHIGURE.Part4.Ariadne.FreezeCardFinite
import Formal.SHIGURE.Part4.Ariadne.FreezeCardGenerator
import Formal.SHIGURE.Part4.Ariadne.FreezeCardValues
import Formal.SHIGURE.Part4.Ariadne.FreezeCharData
import Formal.SHIGURE.Part4.Ariadne.FreezeCharExtend
import Formal.SHIGURE.Part4.Ariadne.FreezeCharRead
import Formal.SHIGURE.Part4.Ariadne.FreezeExactComparison
import Formal.SHIGURE.Part4.Ariadne.FreezeExactData
import Formal.SHIGURE.Part4.Ariadne.FreezeExactField
import Formal.SHIGURE.Part4.Ariadne.FreezeExactFinite
import Formal.SHIGURE.Part4.Ariadne.FreezeInputData
import Formal.SHIGURE.Part4.Ariadne.FreezeInputInjection
import Formal.SHIGURE.Part4.Ariadne.FreezeInputIntersection
import Formal.SHIGURE.Part4.Ariadne.FreezeInputQuotient

/-! # Kernel audit for the scope inclusions and duality of Theorem 11.23 -/

namespace SHIGURE.AxiomAudit.Part4FreezeDual

/-- The Section 11.11 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Freeze.atOne,
  SHIGURE.Ariadne.Freeze.evaluate,
  SHIGURE.Ariadne.Freeze.cyclicDual,
  SHIGURE.Ariadne.Freeze.cyclic_count,
  SHIGURE.Ariadne.Freeze.circleDual,
  SHIGURE.Ariadne.Freeze.finiteDual,
  SHIGURE.Ariadne.Freeze.character_count,
  SHIGURE.Ariadne.Freeze.generator,
  SHIGURE.Ariadne.Freeze.generator_order,
  SHIGURE.Ariadne.Freeze.cyclicMap,
  SHIGURE.Ariadne.Freeze.cyclicMap_int,
  SHIGURE.Ariadne.Freeze.cyclicMap_one,
  SHIGURE.Ariadne.Freeze.valueEquiv,
  SHIGURE.Ariadne.Freeze.fractions,
  SHIGURE.Ariadne.Freeze.mem_fractions,
  SHIGURE.Ariadne.Freeze.Characters,
  SHIGURE.Ariadne.Freeze.extend,
  SHIGURE.Ariadne.Freeze.separate,
  SHIGURE.Ariadne.Freeze.value_mem,
  SHIGURE.Ariadne.Freeze.narrow,
  SHIGURE.Ariadne.Freeze.widen,
  SHIGURE.Ariadne.Freeze.charactersEquiv,
  SHIGURE.Ariadne.Freeze.fractions_eq_torsionBy,
  SHIGURE.Ariadne.Freeze.restrictChar_eq_compHom',
  SHIGURE.Ariadne.Freeze.pull,
  SHIGURE.Ariadne.Freeze.pull_injective,
  SHIGURE.Ariadne.Freeze.descends,
  SHIGURE.Ariadne.Freeze.pull_zero,
  SHIGURE.Ariadne.Freeze.pull_exact,
  SHIGURE.Ariadne.Freeze.field_exact,
  SHIGURE.Ariadne.Freeze.restrictChar,
  SHIGURE.Ariadne.Freeze.integer_extend,
  SHIGURE.Ariadne.Freeze.character_exact,
  SHIGURE.Ariadne.Freeze.allowed,
  SHIGURE.Ariadne.Freeze.changes,
  SHIGURE.Ariadne.Freeze.closed,
  SHIGURE.Ariadne.Freeze.mem_allowed,
  SHIGURE.Ariadne.Freeze.lift_vertex,
  SHIGURE.Ariadne.Freeze.reflect_change,
  SHIGURE.Ariadne.Freeze.incH1_injective,
  SHIGURE.Ariadne.Freeze.incH1_univ_injective,
  SHIGURE.Ariadne.Freeze.incH1_univ_comp,
  SHIGURE.Ariadne.Freeze.image_changes,
  SHIGURE.Ariadne.Freeze.reflect_closed,
  SHIGURE.Ariadne.Freeze.image_closed,
  SHIGURE.Ariadne.Freeze.numerator,
  SHIGURE.Ariadne.Freeze.denominator,
  SHIGURE.Ariadne.Freeze.restrict,
  SHIGURE.Ariadne.Freeze.project,
  SHIGURE.Ariadne.Freeze.project_onto,
  SHIGURE.Ariadne.Freeze.kernel,
  SHIGURE.Ariadne.Freeze.quotient,
  SHIGURE.Ariadne.Freeze.quotient_inc
]

end SHIGURE.AxiomAudit.Part4FreezeDual

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4FreezeDual
