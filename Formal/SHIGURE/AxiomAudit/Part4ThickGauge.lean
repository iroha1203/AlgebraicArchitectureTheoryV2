import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickEdges
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickFixed
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickGauge
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickGaugeComp
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickGaugeTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickReference
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickReferenceTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickSquare

/-! # Kernel audit for affine vertex identifications and prescribed edge lifts -/

namespace SHIGURE.AxiomAudit.Part4ThickGauge

/-- The Section 12.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.AffineReduction.Core.Source.Edges,
  SHIGURE.AffineReduction.Core.Source.forget,
  SHIGURE.AffineReduction.Core.Source.lifts,
  SHIGURE.AffineReduction.Core.Source.forget_lifts,
  SHIGURE.AffineReduction.Core.Source.recover,
  SHIGURE.AffineReduction.Core.Source.change_apply,
  SHIGURE.AffineReduction.Core.Prescribed,
  SHIGURE.AffineReduction.Core.inside,
  SHIGURE.AffineReduction.Core.FixedLaw,
  SHIGURE.AffineReduction.Core.word_inside,
  SHIGURE.AffineReduction.Core.Gauge,
  SHIGURE.AffineReduction.Core.Intertwines,
  SHIGURE.AffineReduction.Core.gauges,
  SHIGURE.AffineReduction.Core.gauge_apply,
  SHIGURE.AffineReduction.Core.gauge_symm,
  SHIGURE.AffineReduction.Core.stationary,
  SHIGURE.AffineReduction.Core.gaugeId,
  SHIGURE.AffineReduction.Core.gaugeComp,
  SHIGURE.AffineReduction.Core.gaugeInv,
  SHIGURE.AffineReduction.Core.intertwines_id,
  SHIGURE.AffineReduction.Core.intertwines_comp,
  SHIGURE.AffineReduction.Core.intertwines_inv,
  SHIGURE.AffineReduction.Core.gauges_id,
  SHIGURE.AffineReduction.Core.gauges_comp,
  SHIGURE.AffineReduction.Core.gauges_inv,
  SHIGURE.AffineReduction.Test.nonzero,
  SHIGURE.AffineReduction.Test.self_square,
  SHIGURE.AffineReduction.Test.no_square,
  SHIGURE.AffineReduction.Core.reference,
  SHIGURE.AffineReduction.Core.relative,
  SHIGURE.AffineReduction.Test.region,
  SHIGURE.AffineReduction.Test.specified,
  SHIGURE.AffineReduction.Test.fixed_zero,
  SHIGURE.AffineReduction.Test.fixed_fails,
  SHIGURE.AffineReduction.Test.realized,
  SHIGURE.AffineReduction.Core.Source.square_iff,
  SHIGURE.AffineReduction.Core.Source.intertwines_iff
]

end SHIGURE.AxiomAudit.Part4ThickGauge

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4ThickGauge
