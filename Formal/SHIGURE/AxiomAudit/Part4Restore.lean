import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.RestoreAssemble
import Formal.SHIGURE.Part4.Ariadne.RestoreData
import Formal.SHIGURE.Part4.Ariadne.RestoreExample
import Formal.SHIGURE.Part4.Ariadne.RestoreExtract
import Formal.SHIGURE.Part4.Ariadne.RestoreFormula
import Formal.SHIGURE.Part4.Ariadne.RestoreInverse
import Formal.SHIGURE.Part4.Ariadne.RestoreProjection
import Formal.SHIGURE.Part4.Ariadne.RestoreRealize
import Formal.SHIGURE.Part4.Ariadne.RestoreSection
import Formal.SHIGURE.Part4.Ariadne.RestoreStrict

/-! # Kernel audit for the section formula in Theorem 11.8 -/

namespace SHIGURE.AxiomAudit.Part4Restore

/-- The Section 11.5 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Restore.combine,
  SHIGURE.Ariadne.Restore.value,
  SHIGURE.Ariadne.Restore.solution,
  SHIGURE.Ariadne.Restore.residual,
  SHIGURE.Ariadne.Restore.residual_iff,
  SHIGURE.Ariadne.Restore.WithValues,
  SHIGURE.Ariadne.ReferenceExample.prescribed_pair,
  SHIGURE.Ariadne.Restore.cochain,
  SHIGURE.Ariadne.Restore.extract,
  SHIGURE.Ariadne.Restore.extracted,
  SHIGURE.Ariadne.Restore.necessary,
  SHIGURE.Ariadne.Restore.lifts,
  SHIGURE.Ariadne.Restore.allRepairs,
  SHIGURE.Ariadne.Restore.formula,
  SHIGURE.Ariadne.Restore.chooseSection,
  SHIGURE.Ariadne.Restore.extract_val,
  SHIGURE.Ariadne.Restore.equivalence,
  SHIGURE.Ariadne.Restore.realizable,
  SHIGURE.Ariadne.Restore.projection,
  SHIGURE.Ariadne.Restore.FiberAt,
  SHIGURE.Ariadne.Restore.realize,
  SHIGURE.Ariadne.Restore.realized,
  SHIGURE.Ariadne.Restore.sectionEquiv,
  SHIGURE.Ariadne.Restore.sectionEquiv_apply_val,
  SHIGURE.Ariadne.Restore.sectionEquiv_symm_apply_val,
  SHIGURE.Ariadne.Restore.strict_iff
]

end SHIGURE.AxiomAudit.Part4Restore

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Restore
