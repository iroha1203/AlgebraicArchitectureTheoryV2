import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalActionTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalAdditive
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalBijective
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalBundle
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalCompare
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalCriterion
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalExact
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalIso
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalIsoTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalIsoValue
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalLaws
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalNormal
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalSequence
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalShort
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalSite
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalSubgroup
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalUnit
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalZeroFiber
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalZeroSheaf

/-! # Kernel audit for the conormal sequence and lifting criterion -/

namespace SHIGURE.AxiomAudit.Part4SiteNormal

/-- The Theorem 12.13 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Conormal.Test.base,
  SHIGURE.Conormal.Test.lifts,
  SHIGURE.Conormal.Test.moves,
  SHIGURE.Conormal.additive,
  SHIGURE.Conormal.additiveMap,
  SHIGURE.Conormal.additive_sheaf,
  SHIGURE.Conormal.Ideals.compare_onto,
  SHIGURE.Conormal.Ideals.compare_injective,
  SHIGURE.Conormal.Ideals.additiveQuotient,
  SHIGURE.Conormal.Ideals.first,
  SHIGURE.Conormal.Ideals.last,
  SHIGURE.Conormal.Ideals.last_onto,
  SHIGURE.Conormal.Ideals.sequence,
  SHIGURE.Conormal.Ideals.short,
  SHIGURE.Conormal.Ideals.enter,
  SHIGURE.Conormal.Ideals.enterClass,
  SHIGURE.Conormal.Ideals.enterClass_apply,
  SHIGURE.Conormal.Ideals.compare,
  SHIGURE.Conormal.Residuals.criterion,
  SHIGURE.Conormal.Residuals.conormal_sheaf,
  SHIGURE.Conormal.Residuals.action,
  SHIGURE.Conormal.Ideals.kernelEquiv,
  SHIGURE.Conormal.Ideals.iota_injective,
  SHIGURE.Conormal.Ideals.image_iff,
  SHIGURE.Conormal.Ideals.conormal,
  SHIGURE.Conormal.Ideals.kernelSheaf,
  SHIGURE.Conormal.Ideals.iso,
  SHIGURE.Conormal.Test.nonzero_class,
  SHIGURE.Conormal.Ideals.iso_hom,
  SHIGURE.Conormal.Ideals.iota,
  SHIGURE.Conormal.Ideals.iota_apply,
  SHIGURE.Conormal.Residuals.local_ideals,
  SHIGURE.Conormal.Residuals.extension,
  SHIGURE.Conormal.Residuals.short_exact,
  SHIGURE.Conormal.Residuals.pi,
  SHIGURE.Conormal.Residuals.last_eq,
  SHIGURE.Conormal.Residuals.square_zero,
  SHIGURE.Conormal.Ideals.normalPresheaf,
  SHIGURE.Conormal.Ideals.coefficients,
  SHIGURE.Conormal.Ideals.coefficients_sheaf,
  SHIGURE.Conormal.Sequence.mono,
  SHIGURE.Conormal.Sequence.zero,
  SHIGURE.Conormal.Sequence.factor,
  SHIGURE.Conormal.Sequence.complex,
  SHIGURE.Conormal.Sequence.short,
  SHIGURE.Conormal.Residuals.kernel,
  SHIGURE.Conormal.Residuals.connecting,
  SHIGURE.Conormal.Residuals.connecting_eq,
  SHIGURE.Conormal.Ideals.sub,
  SHIGURE.Conormal.Ideals.Normal,
  SHIGURE.Conormal.Ideals.modSquare,
  SHIGURE.Conormal.Ideals.modSquare_onto,
  SHIGURE.Conormal.Ideals.modSquare_zero,
  SHIGURE.Conormal.Ideals.cutIdeal,
  SHIGURE.Conormal.Ideals.cutNormal,
  SHIGURE.Conormal.Ideals.cutNormal_apply,
  SHIGURE.Conormal.Test.cover,
  SHIGURE.Conormal.Test.nerve,
  SHIGURE.Conormal.Test.covers,
  SHIGURE.Conormal.Test.sheaf,
  SHIGURE.Conormal.restrictKernel,
  SHIGURE.Conormal.zeroFiber,
  SHIGURE.Conormal.inclusion,
  SHIGURE.Conormal.inclusion_injective,
  SHIGURE.Conormal.kernelSet,
  SHIGURE.Conormal.zeroFiber_sheaf
]

end SHIGURE.AxiomAudit.Part4SiteNormal

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4SiteNormal
