import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.LevelData
import Formal.SHIGURE.Part4.Ariadne.LevelExample
import Formal.SHIGURE.Part4.Ariadne.LevelRegion
import Formal.SHIGURE.Part4.Ariadne.LevelStep
import Formal.SHIGURE.Part4.Ariadne.LevelTest
import Formal.SHIGURE.Part4.Ariadne.LevelUnique

/-! # Kernel audit for assembly levels in Theorem 11.7 -/

namespace SHIGURE.AxiomAudit.Part4Level

/-- The Section 11.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Level.nodes,
  SHIGURE.Ariadne.Level.coding,
  SHIGURE.Ariadne.Level.siblings,
  SHIGURE.Ariadne.ReferenceExample.tripleCover,
  SHIGURE.Ariadne.ReferenceExample.triple_covers,
  SHIGURE.Ariadne.ReferenceExample.firstPair,
  SHIGURE.Ariadne.ReferenceExample.visible_at_pair,
  SHIGURE.Ariadne.ReferenceExample.internal_at_root,
  SHIGURE.Ariadne.Level.covers,
  SHIGURE.Ariadne.Level.outside,
  SHIGURE.Ariadne.Level.join,
  SHIGURE.Ariadne.Level.assembleAt,
  SHIGURE.Ariadne.Level.step,
  SHIGURE.Ariadne.ReferenceExample.paired_step,
  SHIGURE.Ariadne.Level.step_iff
]

end SHIGURE.AxiomAudit.Part4Level

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Level
