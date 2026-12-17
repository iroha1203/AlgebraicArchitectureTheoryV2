import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickAlignment
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickCellTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickConcat
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickCore
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickDifferential
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickEndpoints
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickScript
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickTelescope
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickWord
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickWordReduce
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickWordTest

/-! # Kernel audit for paths and differentials in Section 12.4 -/

namespace SHIGURE.AxiomAudit.Part4ThickPath

/-- The Section 12.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.AffineReduction.Core.aligned_reduce,
  SHIGURE.AffineReduction.Core.aligned_kernel,
  SHIGURE.AffineReduction.Test.compareWith,
  SHIGURE.AffineReduction.Test.linear_agrees,
  SHIGURE.AffineReduction.Test.linear_fails,
  SHIGURE.AffineReduction.Test.difference_two,
  SHIGURE.AffineReduction.Core.carry_comp,
  SHIGURE.AffineReduction.Core.accumulate_comp,
  SHIGURE.AffineReduction.Core.word_comp,
  SHIGURE.AffineReduction.Core,
  SHIGURE.AffineReduction.Core.tensor,
  SHIGURE.AffineReduction.Core.extend,
  SHIGURE.AffineReduction.Core.carry,
  SHIGURE.AffineReduction.Core.Values,
  SHIGURE.AffineReduction.Core.accumulate,
  SHIGURE.AffineReduction.Core.C0,
  SHIGURE.AffineReduction.Core.C2,
  SHIGURE.AffineReduction.Core.C3,
  SHIGURE.AffineReduction.Core.Aligned,
  SHIGURE.AffineReduction.Core.d0,
  SHIGURE.AffineReduction.Core.sumMap,
  SHIGURE.AffineReduction.Core.d1,
  SHIGURE.AffineReduction.Core.endpoints,
  SHIGURE.AffineReduction.Core.d1_d0,
  SHIGURE.AffineReduction.Core.weight,
  SHIGURE.AffineReduction.Core.replay,
  SHIGURE.AffineReduction.Core.d2,
  SHIGURE.AffineReduction.Core.accumulate_context,
  SHIGURE.AffineReduction.Core.weight_d1,
  SHIGURE.AffineReduction.Core.replay_d1,
  SHIGURE.AffineReduction.Core.d2_d1,
  SHIGURE.AffineReduction.Core.Family,
  SHIGURE.AffineReduction.Core.values,
  SHIGURE.AffineReduction.Core.word,
  SHIGURE.AffineReduction.Core.word_apply,
  SHIGURE.AffineReduction.Core.word_zero,
  SHIGURE.AffineReduction.Core.reduce_word,
  SHIGURE.AffineReduction.Core.reduce_carry,
  SHIGURE.AffineReduction.Core.insert_carry,
  SHIGURE.AffineReduction.Test.loops,
  SHIGURE.AffineReduction.Test.signs,
  SHIGURE.AffineReduction.Test.maps,
  SHIGURE.AffineReduction.Test.forward,
  SHIGURE.AffineReduction.Test.backward,
  SHIGURE.AffineReduction.Test.propagated,
  SHIGURE.AffineReduction.Test.distinct
]

end SHIGURE.AxiomAudit.Part4ThickPath

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4ThickPath
