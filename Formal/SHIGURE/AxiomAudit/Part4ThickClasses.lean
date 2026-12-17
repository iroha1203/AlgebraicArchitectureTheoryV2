import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickAut
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickAutTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickGap
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickGapAction
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickGapOnto
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickGapTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickGapZero
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickGroupoid
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickObstruction
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickObstructionTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickSelf
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickTorsor
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickTranslate

/-! # Kernel audit for the classification of affine lifts up to isomorphism -/

namespace SHIGURE.AxiomAudit.Part4ThickClasses

/-- The Section 12.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.AffineReduction.Core.Source.selfEquiv,
  SHIGURE.AffineReduction.Core.Source.aut,
  SHIGURE.AffineReduction.Core.Source.autMinusOne,
  SHIGURE.AffineReduction.Test.fixed_id,
  SHIGURE.AffineReduction.Test.only_id,
  SHIGURE.AffineReduction.Test.excluded,
  SHIGURE.AffineReduction.Core.Source.difference_closed,
  SHIGURE.AffineReduction.Core.Source.difference,
  SHIGURE.AffineReduction.Core.Source.gap,
  SHIGURE.AffineReduction.Core.Source.gap_add,
  SHIGURE.AffineReduction.Difference.Components,
  SHIGURE.AffineReduction.Difference.component,
  SHIGURE.AffineReduction.Difference.component_eq,
  SHIGURE.AffineReduction.Difference.diff,
  SHIGURE.AffineReduction.Difference.diff_component,
  SHIGURE.AffineReduction.Difference.diff_add,
  SHIGURE.AffineReduction.Difference.diff_zero_iff,
  SHIGURE.AffineReduction.Difference.diff_bijective,
  SHIGURE.AffineReduction.Difference.shift,
  SHIGURE.AffineReduction.Difference.diff_shift,
  SHIGURE.AffineReduction.Difference.shift_diff,
  SHIGURE.AffineReduction.Difference.torsor,
  SHIGURE.AffineReduction.Difference.torsor_vsub,
  SHIGURE.AffineReduction.Difference.torsor_vadd_gap,
  SHIGURE.AffineReduction.Core.Source.addCycle,
  SHIGURE.AffineReduction.Core.Source.difference_add,
  SHIGURE.AffineReduction.Core.Source.gap_onto,
  SHIGURE.AffineReduction.Test.initial,
  SHIGURE.AffineReduction.Test.modified,
  SHIGURE.AffineReduction.Test.distinct_components,
  SHIGURE.AffineReduction.Test.moves,
  SHIGURE.AffineReduction.Core.Source.gap_zero,
  SHIGURE.AffineReduction.Core.Source.arrow_ext,
  SHIGURE.AffineReduction.Core.Source.identity,
  SHIGURE.AffineReduction.Core.Source.compose,
  SHIGURE.AffineReduction.Core.Source.reverse,
  SHIGURE.AffineReduction.Core.Source.compose_assoc,
  SHIGURE.AffineReduction.Core.Source.actualGroupoid,
  SHIGURE.AffineReduction.Core.Source.cycle,
  SHIGURE.AffineReduction.Core.Source.obstruction,
  SHIGURE.AffineReduction.Core.Source.obstruction_zero,
  SHIGURE.AffineReduction.Core.Source.classD,
  SHIGURE.AffineReduction.Core.Source.classD_zero,
  SHIGURE.AffineReduction.Test.loose,
  SHIGURE.AffineReduction.Test.shifted_zero,
  SHIGURE.AffineReduction.Test.shifted_nonzero,
  SHIGURE.AffineReduction.Core.Source.self_iff,
  SHIGURE.AffineReduction.Core.Source.stabilizes,
  SHIGURE.AffineReduction.Core.Source.fixes,
  SHIGURE.AffineReduction.Core.Source.torsor,
  SHIGURE.AffineReduction.Core.Source.gapD,
  SHIGURE.AffineReduction.Core.Source.deformationTorsor,
  SHIGURE.AffineReduction.Core.Source.deformation_sub,
  SHIGURE.AffineReduction.Core.Source.coord,
  SHIGURE.AffineReduction.Core.Source.coord_apply,
  SHIGURE.AffineReduction.Core.Source.translate_iff
]

end SHIGURE.AxiomAudit.Part4ThickClasses

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4ThickClasses
