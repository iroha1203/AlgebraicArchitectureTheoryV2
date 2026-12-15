import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.HomologicalFoundations.KoszulAugment
import Formal.SHIGURE.Part4.HomologicalFoundations.KoszulBottom
import Formal.SHIGURE.Part4.HomologicalFoundations.KoszulCone
import Formal.SHIGURE.Part4.HomologicalFoundations.KoszulExamples
import Formal.SHIGURE.Part4.HomologicalFoundations.KoszulRegular
import Formal.SHIGURE.Part4.HomologicalFoundations.KoszulTensor
import Formal.SHIGURE.Part4.HomologicalFoundations.KoszulTor

/-! # Kernel audit for Lemma C.3 and regular-sequence Tor vanishing -/

namespace SHIGURE.AxiomAudit.Part4Koszul

/-- The C.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Koszul.augmentation,
  SHIGURE.Koszul.augmentation_f_zero,
  SHIGURE.Koszul.augmentation_zero,
  SHIGURE.Koszul.homologyZero,
  SHIGURE.Koszul.bottom_range,
  SHIGURE.Koszul.bottom_exact,
  SHIGURE.Koszul.Chain,
  SHIGURE.Koszul.Chain.complex,
  SHIGURE.Koszul.Chain.complex_d,
  SHIGURE.Koszul.Chain.coneX,
  SHIGURE.Koszul.Chain.coneD,
  SHIGURE.Koszul.Chain.coneD_zero,
  SHIGURE.Koszul.Chain.coneD_succ,
  SHIGURE.Koszul.Chain.coneD_sq,
  SHIGURE.Koszul.Chain.cone,
  SHIGURE.Koszul.Chain.start,
  SHIGURE.Koszul.koszul,
  SHIGURE.Koszul.koszul_append,
  SHIGURE.Koszul.singleton_injective_iff,
  SHIGURE.Koszul.unit_injective,
  SHIGURE.Koszul.zero_not_injective,
  SHIGURE.Koszul.singleton_vanish_iff,
  SHIGURE.Koszul.unit_vanish,
  SHIGURE.Koszul.zero_nonvanish,
  SHIGURE.Koszul.Chain.cone_exact,
  SHIGURE.Koszul.exact_positive,
  SHIGURE.Koszul.exactAt_succ,
  SHIGURE.Koszul.tensorIso,
  SHIGURE.Koszul.tensorComplex,
  SHIGURE.Koszul.tensorHomologyZero,
  SHIGURE.Koszul.tensor_vanish,
  SHIGURE.Koszul.free_terms,
  SHIGURE.Koszul.augmentation_quasiIso,
  SHIGURE.Koszul.quotientResolution,
  SHIGURE.Koszul.quotientResolution_complex,
  SHIGURE.Koszul.tor_vanish
]

end SHIGURE.AxiomAudit.Part4Koszul

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Koszul
