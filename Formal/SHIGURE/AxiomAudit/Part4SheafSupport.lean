import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.SheafSupportCompare
import Formal.SHIGURE.Part4.DoubleDescent.SheafSupportExample
import Formal.SHIGURE.Part4.DoubleDescent.SheafSupportModels
import Formal.SHIGURE.Part4.DoubleDescent.SheafSupportNamed
import Formal.SHIGURE.Part4.DoubleDescent.SheafSupportPartial
import Formal.SHIGURE.Part4.DoubleDescent.SheafSupportPrimitive
import Formal.SHIGURE.Part4.DoubleDescent.SheafSupportRestriction
import Formal.SHIGURE.Part4.DoubleDescent.SheafSupportTest
import Formal.SHIGURE.Part4.DoubleDescent.SheafSupportTuple
import Formal.SHIGURE.Part4.DoubleDescent.SheafSupportWitness

/-! # Kernel audit for positive Laws on closed supports in Theorem 10.3 -/

namespace SHIGURE.AxiomAudit.Part4SheafSupport

/-- The Theorem 10.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.SheafSupport.chartIso,
  SHIGURE.SheafSupport.formula_chart,
  SHIGURE.SheafSupport.law_chart,
  SHIGURE.SheafSupport.satisfies,
  SHIGURE.SheafSupport.satisfies_iff,
  SHIGURE.SheafSupport.all_chart,
  SHIGURE.SheafSupport.Example.support,
  SHIGURE.SheafSupport.Example.sharedSort,
  SHIGURE.SheafSupport.Example.witness,
  SHIGURE.SheafSupport.Example.labels,
  SHIGURE.SheafSupport.Example.sample,
  SHIGURE.SheafSupport.Example.contrast,
  SHIGURE.SheafSupport.holdsLaw_iff_of_iso,
  SHIGURE.SheafSupport.all_iff_of_iso,
  SHIGURE.SheafSupport.global_iff,
  SHIGURE.SheafSupport.checkedComparison_isEquivalence,
  SHIGURE.SheafSupport.named,
  SHIGURE.SheafSupport.named_together,
  SHIGURE.SheafSupport.named_equivalence,
  SHIGURE.SheafSupport.atInputsHom,
  SHIGURE.SheafSupport.atInputs_hom,
  SHIGURE.SheafSupport.restrict_partial,
  SHIGURE.SheafSupport.restrict_total,
  SHIGURE.SheafSupport.restrict_quantity,
  SHIGURE.SheafSupport.restrict_relation,
  SHIGURE.SheafSupport.restrict_eq,
  SHIGURE.SheafSupport.formula_iff,
  SHIGURE.SheafSupport.holdsLaw_iff,
  SHIGURE.SheafSupport.restrict_onSort,
  SHIGURE.SheafSupport.restrictionIso,
  SHIGURE.SheafSupport.Written,
  SHIGURE.SheafSupport.condition,
  SHIGURE.SheafSupport.Written.atContext,
  SHIGURE.SheafSupport.atInputs_app,
  SHIGURE.SheafSupport.input_comp,
  SHIGURE.SheafSupport.read_comp,
  SHIGURE.SheafSupport.Example.written_contrast
]

end SHIGURE.AxiomAudit.Part4SheafSupport

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4SheafSupport
