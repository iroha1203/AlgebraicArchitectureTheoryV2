import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.FreezeAnnData
import Formal.SHIGURE.Part4.Ariadne.FreezeAnnField
import Formal.SHIGURE.Part4.Ariadne.FreezeAnnFinite
import Formal.SHIGURE.Part4.Ariadne.FreezeAnnSum
import Formal.SHIGURE.Part4.Ariadne.FreezeQuotData
import Formal.SHIGURE.Part4.Ariadne.FreezeQuotEquiv
import Formal.SHIGURE.Part4.Ariadne.FreezeQuotMap
import Formal.SHIGURE.Part4.Ariadne.FreezeRestrictData
import Formal.SHIGURE.Part4.Ariadne.FreezeRestrictExact
import Formal.SHIGURE.Part4.Ariadne.FreezeRestrictLoss
import Formal.SHIGURE.Part4.Ariadne.FreezeRestrictRange

/-! # Kernel audit for the annihilator quotient of Theorem 11.23 -/

namespace SHIGURE.AxiomAudit.Part4FreezeLoss

/-- The Section 11.11 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Freeze.annihilator,
  SHIGURE.Ariadne.Freeze.mem_ann,
  SHIGURE.Ariadne.Freeze.ann_sup,
  SHIGURE.Ariadne.Freeze.ann_image,
  SHIGURE.Ariadne.Freeze.ann_kernel,
  SHIGURE.Ariadne.Freeze.annihilator_eq_dualAnnihilator,
  SHIGURE.Ariadne.Freeze.linear_onto,
  SHIGURE.Ariadne.Freeze.linear_laws,
  SHIGURE.Ariadne.Freeze.linear_images,
  SHIGURE.Ariadne.Freeze.integer_onto,
  SHIGURE.Ariadne.Freeze.integer_laws,
  SHIGURE.Ariadne.Freeze.integer_images,
  SHIGURE.Ariadne.Freeze.split,
  SHIGURE.Ariadne.Freeze.ann_inf,
  SHIGURE.Ariadne.Freeze.Projection,
  SHIGURE.Ariadne.Freeze.Projection.factors,
  SHIGURE.Ariadne.Freeze.Projection.lower,
  SHIGURE.Ariadne.Freeze.Projection.lower_apply,
  SHIGURE.Ariadne.Freeze.Projection.descend,
  SHIGURE.Ariadne.Freeze.ratio,
  SHIGURE.Ariadne.Freeze.Projection.dual,
  SHIGURE.Ariadne.Freeze.Projection.dual_apply,
  SHIGURE.Ariadne.Freeze.Projection.descend_apply,
  SHIGURE.Ariadne.Freeze.Projection.surjective,
  SHIGURE.Ariadne.Freeze.Projection.descend_ker,
  SHIGURE.Ariadne.Freeze.supported,
  SHIGURE.Ariadne.Freeze.Projection.frozenMap,
  SHIGURE.Ariadne.Freeze.Projection.frozen_apply,
  SHIGURE.Ariadne.Freeze.Projection.frozen_ker,
  SHIGURE.Ariadne.Freeze.lost,
  SHIGURE.Ariadne.Freeze.Projection.into,
  SHIGURE.Ariadne.Freeze.Projection.into_apply,
  SHIGURE.Ariadne.Freeze.Projection.into_injective,
  SHIGURE.Ariadne.Freeze.pull_onto,
  SHIGURE.Ariadne.Freeze.Projection.sequence,
  SHIGURE.Ariadne.Freeze.quotient_range,
  SHIGURE.Ariadne.Freeze.Projection.lostDual,
  SHIGURE.Ariadne.Freeze.Projection.lostDual_apply,
  SHIGURE.Ariadne.Freeze.sums,
  SHIGURE.Ariadne.Freeze.Projection.smallDual,
  SHIGURE.Ariadne.Freeze.Projection.restrict_zero,
  SHIGURE.Ariadne.Freeze.Projection.frozen_range
]

end SHIGURE.AxiomAudit.Part4FreezeLoss

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4FreezeLoss
