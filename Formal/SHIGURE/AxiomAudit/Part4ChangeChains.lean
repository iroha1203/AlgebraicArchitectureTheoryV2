import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.ChangeChainsAugment
import Formal.SHIGURE.Part4.DeformationsObstructions.ChangeChainsDegrees
import Formal.SHIGURE.Part4.DeformationsObstructions.ChangeChainsExample
import Formal.SHIGURE.Part4.DeformationsObstructions.ChangeChainsHomology
import Formal.SHIGURE.Part4.DeformationsObstructions.ChangeChainsModel
import Formal.SHIGURE.Part4.DeformationsObstructions.ChangeChainsSingle
import Formal.SHIGURE.Part4.DeformationsObstructions.ChangeChainsZero

/-! # Kernel audit for the derived comparison of Theorem 12.9 -/

namespace SHIGURE.AxiomAudit.Part4ChangeChains

/-- The Theorem 12.9 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.LawIntersection.chainChange_augment,
  SHIGURE.LawIntersection.derivedChange_comparison,
  SHIGURE.LawIntersection.derivedChange_zero,
  SHIGURE.LawIntersection.derivedChange_quasiIso,
  SHIGURE.LawIntersection.extendedDegree,
  SHIGURE.LawIntersection.derivedChange_negative,
  SHIGURE.LawIntersection.comparison_change,
  SHIGURE.LawIntersection.rational_self,
  SHIGURE.LawIntersection.rational_homology,
  SHIGURE.LawIntersection.chainChange_homology,
  SHIGURE.LawIntersection.chainChange_quasiIso,
  SHIGURE.LawIntersection.quotientTorIso,
  SHIGURE.LawIntersection.extendedChains,
  SHIGURE.LawIntersection.chainChange,
  SHIGURE.LawIntersection.derivedChange,
  SHIGURE.LawIntersection.targetIso,
  SHIGURE.LawIntersection.targetIso_zero,
  SHIGURE.LawIntersection.extendedAugment,
  SHIGURE.LawIntersection.targetCochainIso,
  SHIGURE.LawIntersection.chainChange_f,
  SHIGURE.LawIntersection.chainChange_zero
]

end SHIGURE.AxiomAudit.Part4ChangeChains

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4ChangeChains
