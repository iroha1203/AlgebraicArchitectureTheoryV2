import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopAdditive
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopAdditiveTest
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopBand
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopRecovery
import Formal.SHIGURE.Part4.DeformationsObstructions.SevenObjects
import Formal.SHIGURE.Part4.DeformationsObstructions.SevenUpper

/-! # Kernel audit for the abelian case and the seven objects of §12.9 -/

namespace SHIGURE.AxiomAudit.Part4LoopAbelian

/-- The Section 12.9 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Banded.Loop.additive,
  SHIGURE.Banded.Loop.correct_additive,
  SHIGURE.Banded.Loop.around_hom,
  SHIGURE.Banded.Loop.discrepancy,
  SHIGURE.Banded.Loop.Test.unit_loop,
  SHIGURE.Banded.Loop.Test.unchanged_fails,
  SHIGURE.Banded.Loop.Test.negative,
  SHIGURE.Banded.Loop.identify,
  SHIGURE.Banded.Loop.identify_hom,
  SHIGURE.Banded.Loop.unchanged,
  SHIGURE.Banded.Loop.additive_formula,
  SHIGURE.Banded.Loop.vanishing,
  SHIGURE.Banded.Loop.abelian_gluing,
  SHIGURE.Seven.Obj,
  SHIGURE.Seven.start,
  SHIGURE.Seven.single,
  SHIGURE.Seven.leg,
  SHIGURE.Seven.count,
  SHIGURE.Seven.trivial,
  SHIGURE.Seven.Completes,
  SHIGURE.Seven.completes_iff,
  SHIGURE.Seven.pairUnion,
  SHIGURE.Seven.pair_union_upper,
  SHIGURE.Seven.completes_pair,
  SHIGURE.Seven.no_common_upper,
  SHIGURE.Seven.not_completes_univ
]

end SHIGURE.AxiomAudit.Part4LoopAbelian

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4LoopAbelian
