import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.DeclFieldsData
import Formal.SHIGURE.Part4.DoubleDescent.DeclFieldsExample
import Formal.SHIGURE.Part4.DoubleDescent.DeclFieldsFull
import Formal.SHIGURE.Part4.DoubleDescent.DeclFieldsInverse
import Formal.SHIGURE.Part4.DoubleDescent.DeclFieldsRestriction
import Formal.SHIGURE.Part4.DoubleDescent.DeclFieldsTransition

/-! # Kernel audit for primitive structure maps on declaration covers in Theorem 10.3 -/

namespace SHIGURE.AxiomAudit.Part4DeclFields

/-- The Theorem 10.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.DeclFields.scope,
  SHIGURE.DeclFields.inside,
  SHIGURE.DeclFields.Family,
  SHIGURE.DeclFields.Maps,
  SHIGURE.DeclFields.cut,
  SHIGURE.DeclFields.Field,
  SHIGURE.DeclFields.Rules,
  SHIGURE.DeclFields.Model,
  SHIGURE.DeclFields.Hom,
  SHIGURE.DeclFields.hom_ext,
  SHIGURE.DeclFields.category,
  SHIGURE.DeclFields.atSort,
  SHIGURE.DeclFields.Example.kept,
  SHIGURE.DeclFields.Example.unary,
  SHIGURE.DeclFields.Example.rules,
  SHIGURE.DeclFields.Example.two,
  SHIGURE.DeclFields.Example.collapse,
  SHIGURE.DeclFields.Example.endomorphism,
  SHIGURE.DeclFields.Example.restricted,
  SHIGURE.DeclFields.Example.contrast,
  SHIGURE.DeclFields.Example.recovered,
  SHIGURE.DeclFields.Example.not_isIso,
  SHIGURE.DeclFields.assemble,
  SHIGURE.DeclFields.assemble_piece,
  SHIGURE.DeclFields.existsUnique_preimage,
  SHIGURE.DeclFields.comparisonFull,
  SHIGURE.DeclFields.comparisonFaithful,
  SHIGURE.DeclFields.isIso_iff,
  SHIGURE.DeclFields.inverse_app,
  SHIGURE.DeclFields.res,
  SHIGURE.DeclFields.presheaf,
  SHIGURE.DeclFields.comparison,
  SHIGURE.DeclFields.comparison_project,
  SHIGURE.DeclFields.pieceModel,
  SHIGURE.DeclFields.retained,
  SHIGURE.DeclFields.transition,
  SHIGURE.DeclFields.transition_eq,
  SHIGURE.DeclFields.transition_self,
  SHIGURE.DeclFields.transition_comp,
  SHIGURE.DeclFields.transition_comm
]

end SHIGURE.AxiomAudit.Part4DeclFields

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4DeclFields
