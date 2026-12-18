import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.AxisLawExt
import Formal.SHIGURE.Part4.DeformationsObstructions.AxisLawExtTest
import Formal.SHIGURE.Part4.DeformationsObstructions.AxisLawFunctional
import Formal.SHIGURE.Part4.DeformationsObstructions.AxisLawNew
import Formal.SHIGURE.Part4.DeformationsObstructions.AxisLawOld
import Formal.SHIGURE.Part4.DeformationsObstructions.AxisLawPrincipal
import Formal.SHIGURE.Part4.DeformationsObstructions.AxisLawProduct
import Formal.SHIGURE.Part4.DeformationsObstructions.AxisLawRecovery
import Formal.SHIGURE.Part4.DeformationsObstructions.AxisLawRelation

/-! # Kernel audit for obstruction spaces and the loss of equivalence in Proposition 12.23 -/

namespace SHIGURE.AxiomAudit.Part4AxisLawExt

/-- The Proposition 12.23 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.AxisLaw.oldExt,
  SHIGURE.AxisLaw.new_ext_subsingleton,
  SHIGURE.AxisLaw.different,
  SHIGURE.AxisLaw.Test.counts,
  SHIGURE.AxisLaw.readLine,
  SHIGURE.AxisLaw.readLine_apply,
  SHIGURE.AxisLaw.survivor,
  SHIGURE.AxisLaw.free,
  SHIGURE.AxisLaw.free_kernel,
  SHIGURE.AxisLaw.free_conormal,
  SHIGURE.AxisLaw.free_zero,
  SHIGURE.AxisLaw.acts,
  SHIGURE.AxisLaw.zero_dual,
  SHIGURE.AxisLaw.obstructionLine,
  SHIGURE.AxisLaw.multiples,
  SHIGURE.AxisLaw.independent,
  SHIGURE.AxisLaw.principal,
  SHIGURE.AxisLaw.evaluate_term,
  SHIGURE.AxisLaw.evaluate_product,
  SHIGURE.AxisLaw.no_recovery,
  SHIGURE.AxisLaw.not_equivalent,
  SHIGURE.AxisLaw.no_chart_iso,
  SHIGURE.AxisLaw.node,
  SHIGURE.AxisLaw.node_kernel,
  SHIGURE.AxisLaw.relation,
  SHIGURE.AxisLaw.conormal,
  SHIGURE.AxisLaw.conormal_one
]

end SHIGURE.AxiomAudit.Part4AxisLawExt

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4AxisLawExt
