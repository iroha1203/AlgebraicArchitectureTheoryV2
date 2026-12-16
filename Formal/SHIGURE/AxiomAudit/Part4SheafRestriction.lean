import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.SheafRestrictionData
import Formal.SHIGURE.Part4.DoubleDescent.SheafRestrictionExample
import Formal.SHIGURE.Part4.DoubleDescent.SheafRestrictionExchange
import Formal.SHIGURE.Part4.DoubleDescent.SheafRestrictionGlobal
import Formal.SHIGURE.Part4.DoubleDescent.SheafRestrictionJoint
import Formal.SHIGURE.Part4.DoubleDescent.SheafRestrictionTests

/-! # Kernel audit for restriction of sheaf transitions in Theorem 10.6 -/

namespace SHIGURE.AxiomAudit.Part4SheafRestriction

/-- The Section 10.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.SheafCover.Nerve.onCharts,
  SHIGURE.SheafCover.Nerve.onPairs,
  SHIGURE.SheafCover.Nerve.reduct,
  SHIGURE.SheafCover.Nerve.reduct_map,
  SHIGURE.SheafCover.Nerve.reduct_transition,
  SHIGURE.SheafCover.Example.noneLeft,
  SHIGURE.SheafCover.Example.drop,
  SHIGURE.SheafCover.Example.reduct_contrast,
  SHIGURE.SheafCover.Nerve.jointChange,
  SHIGURE.SheafCover.Nerve.jointChange_apply,
  SHIGURE.SheafCover.Nerve.jointExchange,
  SHIGURE.SheafCover.Nerve.jointExchange_hom,
  SHIGURE.SheafCover.Nerve.compareReductIso,
  SHIGURE.SheafCover.Nerve.compareReductIso_hom_app,
  SHIGURE.SheafCover.Nerve.compareReductIso_inv_app,
  SHIGURE.SheafCover.Nerve.pieceSource,
  SHIGURE.SheafCover.Nerve.pieceTarget,
  SHIGURE.SheafCover.Nerve.jointReduct,
  SHIGURE.SheafCover.Nerve.jointReduct_atIndex,
  SHIGURE.SheafCover.Nerve.valid_iff_jointReduct,
  SHIGURE.SheafCover.Nerve.jointReductFaithful,
  SHIGURE.SheafCover.Nerve.reduct_apply,
  SHIGURE.SheafCover.Nerve.reduct_iff,
  SHIGURE.SheafCover.Nerve.reduct_valid,
  SHIGURE.SheafCover.Nerve.reduct_detect
]

end SHIGURE.AxiomAudit.Part4SheafRestriction

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4SheafRestriction
