import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.BandAdjust
import Formal.SHIGURE.Part4.DeformationsObstructions.BandAll
import Formal.SHIGURE.Part4.DeformationsObstructions.BandCoherent
import Formal.SHIGURE.Part4.DeformationsObstructions.BandData
import Formal.SHIGURE.Part4.DeformationsObstructions.BandDiagram
import Formal.SHIGURE.Part4.DeformationsObstructions.BandExample
import Formal.SHIGURE.Part4.DeformationsObstructions.BandExampleData
import Formal.SHIGURE.Part4.DeformationsObstructions.BandFaces
import Formal.SHIGURE.Part4.DeformationsObstructions.BandFormula
import Formal.SHIGURE.Part4.DeformationsObstructions.BandOnPair
import Formal.SHIGURE.Part4.DeformationsObstructions.BandOrder
import Formal.SHIGURE.Part4.DeformationsObstructions.BandRatio
import Formal.SHIGURE.Part4.DeformationsObstructions.BandRestriction
import Formal.SHIGURE.Part4.DeformationsObstructions.BandReverse
import Formal.SHIGURE.Part4.DeformationsObstructions.BandShift
import Formal.SHIGURE.Part4.DeformationsObstructions.BandTag
import Formal.SHIGURE.Part4.DeformationsObstructions.BandTransition
import Formal.SHIGURE.Part4.DeformationsObstructions.BandTriple
import Formal.SHIGURE.Part4.DeformationsObstructions.BandTripleExample

/-! # Kernel audit for the transition maps and triple defects of Proposition 12.7 -/

namespace SHIGURE.AxiomAudit.Part4BandData

/-- The Section 12.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Banded.Transitions.adjust,
  SHIGURE.Banded.Transitions.adjust_apply,
  SHIGURE.Banded.Transitions.aligned_adjust,
  SHIGURE.Banded.Transitions.adjust_iff,
  SHIGURE.Banded.Transitions.reach,
  SHIGURE.Banded.Transitions.adjust_link,
  SHIGURE.Banded.Transitions.Coherent.entry_comp,
  SHIGURE.Banded.Transitions.Coherent,
  SHIGURE.Banded.Transitions.discrepancy_zero,
  SHIGURE.Banded.Band,
  SHIGURE.Banded.Band.Central,
  SHIGURE.Banded.Band.ratio,
  SHIGURE.Banded.Diagram,
  SHIGURE.Banded.Test.aligned,
  SHIGURE.Banded.Test.reversed,
  SHIGURE.Banded.Test.integers,
  SHIGURE.Banded.Test.repeated,
  SHIGURE.Banded.Test.diagram,
  SHIGURE.Banded.Test.coeff,
  SHIGURE.Banded.Test.signed,
  SHIGURE.Banded.Test.inside,
  SHIGURE.Banded.Transitions.restrict_pair,
  SHIGURE.Banded.Transitions.correction_face,
  SHIGURE.Banded.Transitions.formula,
  SHIGURE.Banded.Transitions.link_pair,
  SHIGURE.Banded.Transitions.entry_pair,
  SHIGURE.Banded.Transitions.Coherent.link_comp,
  SHIGURE.Banded.Transitions.Coherent.entry_comp_of_le,
  SHIGURE.Banded.Band.zero,
  SHIGURE.Banded.Band.Central.apply,
  SHIGURE.Banded.Band.recover,
  SHIGURE.Banded.Band.ratio_eq,
  SHIGURE.Banded.Band.ratio_zero,
  SHIGURE.Banded.Diagram.cut_inv,
  SHIGURE.Banded.Band.ratio_apply,
  SHIGURE.Banded.Band.cut_ratio,
  SHIGURE.Banded.Band.Central.cut,
  SHIGURE.Banded.Band.Central.comp,
  SHIGURE.Banded.Transitions.entry,
  SHIGURE.Banded.Transitions.entry_of_lt,
  SHIGURE.Banded.Transitions.entry_of_gt,
  SHIGURE.Banded.Transitions.entry_self,
  SHIGURE.Banded.Transitions.entry_swap,
  SHIGURE.Banded.Transitions.cut_entry,
  SHIGURE.Banded.Band.Central.shift,
  SHIGURE.Banded.Band.triangle_shift,
  SHIGURE.Banded.domain,
  SHIGURE.Banded.Tag,
  SHIGURE.Banded.narrow,
  SHIGURE.Banded.here,
  SHIGURE.Banded.everywhere,
  SHIGURE.Banded.Transitions,
  SHIGURE.Banded.Aligned,
  SHIGURE.Banded.pair_le,
  SHIGURE.Banded.Transitions.link,
  SHIGURE.Banded.Transitions.cut_link,
  SHIGURE.Banded.Aligned.link,
  SHIGURE.Banded.Transitions.defect,
  SHIGURE.Banded.Transitions.defect_eq,
  SHIGURE.Banded.Transitions.discrepancy,
  SHIGURE.Banded.Transitions.cut_defect,
  SHIGURE.Banded.Transitions.compare,
  SHIGURE.Banded.Test.standard,
  SHIGURE.Banded.Test.constant,
  SHIGURE.Banded.Test.compatible,
  SHIGURE.Banded.Test.constant_defect,
  SHIGURE.Banded.Test.zero_defect,
  SHIGURE.Banded.Test.nonzero_defect,
  SHIGURE.Banded.Test.firstThree,
  SHIGURE.Banded.Test.coherent_zero,
  SHIGURE.Banded.Test.incoherent_one,
  SHIGURE.Banded.Test.misaligned
]

end SHIGURE.AxiomAudit.Part4BandData

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4BandData
