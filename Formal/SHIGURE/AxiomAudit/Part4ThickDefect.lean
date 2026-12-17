import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickClosed
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickCoherence
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickDefectTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickEquation
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickFace
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickFaceTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickInsertScript
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickMove
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickPaste
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickPasteTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickSource
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickSuffix

/-! # Kernel audit for affine corrections and coherent face defects -/

namespace SHIGURE.AxiomAudit.Part4ThickDefect

/-- The Section 12.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.AffineReduction.Core.Source.closed,
  SHIGURE.AffineReduction.Core.coherent_iff,
  SHIGURE.AffineReduction.Test.offset,
  SHIGURE.AffineReduction.Test.doubled,
  SHIGURE.AffineReduction.Test.actual,
  SHIGURE.AffineReduction.Test.impossible,
  SHIGURE.AffineReduction.Core.Source.change_residual,
  SHIGURE.AffineReduction.Core.Source.repair_iff,
  SHIGURE.AffineReduction.Core.Law,
  SHIGURE.AffineReduction.Core.residual,
  SHIGURE.AffineReduction.Core.residual_apply,
  SHIGURE.AffineReduction.Core.residual_eq,
  SHIGURE.AffineReduction.Core.law_iff,
  SHIGURE.AffineReduction.Test.agree,
  SHIGURE.AffineReduction.Test.law_with,
  SHIGURE.AffineReduction.Test.law_without,
  SHIGURE.AffineReduction.Core.insertFaces,
  SHIGURE.AffineReduction.Core.insert_weight,
  SHIGURE.AffineReduction.Core.insert_replay,
  SHIGURE.AffineReduction.Core.insert_d2,
  SHIGURE.AffineReduction.Core.Source.changeBy,
  SHIGURE.AffineReduction.Core.Source.changes_over,
  SHIGURE.AffineReduction.Core.Source.change_zero,
  SHIGURE.AffineReduction.Core.Source.change_word,
  SHIGURE.AffineReduction.Core.step,
  SHIGURE.AffineReduction.Core.paste,
  SHIGURE.AffineReduction.Core.Coherent,
  SHIGURE.AffineReduction.Core.step_apply,
  SHIGURE.AffineReduction.Core.paste_apply,
  SHIGURE.AffineReduction.Test.twoFaces,
  SHIGURE.AffineReduction.Test.single,
  SHIGURE.AffineReduction.Test.parallel,
  SHIGURE.AffineReduction.Test.matching,
  SHIGURE.AffineReduction.Test.unequal,
  SHIGURE.AffineReduction.Test.mismatch,
  SHIGURE.AffineReduction.Core.lower,
  SHIGURE.AffineReduction.Core.Source,
  SHIGURE.AffineReduction.Core.Source.family,
  SHIGURE.AffineReduction.Core.Source.reduced,
  SHIGURE.AffineReduction.Core.Source.defect,
  SHIGURE.AffineReduction.Core.Source.defect_apply,
  SHIGURE.AffineReduction.Core.word_bijective,
  SHIGURE.AffineReduction.Core.equivalence,
  SHIGURE.AffineReduction.Core.suffix,
  SHIGURE.AffineReduction.Core.suffix_apply
]

end SHIGURE.AxiomAudit.Part4ThickDefect

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4ThickDefect
