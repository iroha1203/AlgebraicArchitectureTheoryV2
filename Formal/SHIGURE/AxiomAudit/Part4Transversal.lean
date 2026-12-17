import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.TransversalCriterion
import Formal.SHIGURE.Part4.Ariadne.TransversalData
import Formal.SHIGURE.Part4.Ariadne.TransversalExample
import Formal.SHIGURE.Part4.Ariadne.TransversalFrozen
import Formal.SHIGURE.Part4.Ariadne.TransversalImpossible
import Formal.SHIGURE.Part4.Ariadne.TransversalMinimal
import Formal.SHIGURE.Part4.Ariadne.TransversalRepair
import Formal.SHIGURE.Part4.Ariadne.TransversalSeparate
import Formal.SHIGURE.Part4.Ariadne.TransversalZero

/-! # Kernel audit for the dual classification of Theorem 11.8 -/

namespace SHIGURE.AxiomAudit.Part4Transversal

/-- The Section 11.5 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Transversal.criterion,
  SHIGURE.Ariadne.Transversal.support,
  SHIGURE.Ariadne.Transversal.witnesses,
  SHIGURE.Ariadne.Transversal.transversals,
  SHIGURE.Ariadne.Transversal.total,
  SHIGURE.Ariadne.ReferenceExample.loop_transversals,
  SHIGURE.Ariadne.ReferenceExample.frozen_impossible,
  SHIGURE.Ariadne.ReferenceExample.empty_cases,
  SHIGURE.Ariadne.Transversal.empty_support,
  SHIGURE.Ariadne.Transversal.no_transversal,
  SHIGURE.Ariadne.Transversal.minimal_iff,
  SHIGURE.Ariadne.Transversal.family,
  SHIGURE.Ariadne.Transversal.repair_iff,
  SHIGURE.Ariadne.Transversal.separate,
  SHIGURE.Ariadne.Transversal.vanishes,
  SHIGURE.Ariadne.Transversal.family_zero,
  SHIGURE.Ariadne.Transversal.minimal_zero
]

end SHIGURE.AxiomAudit.Part4Transversal

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Transversal
