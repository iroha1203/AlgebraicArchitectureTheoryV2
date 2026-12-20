import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Geometry.BettiBlock
import Formal.SHIGURE.Part5.Geometry.BettiFinrank
import Formal.SHIGURE.Part5.Geometry.BettiMinor
import Formal.SHIGURE.Part5.Geometry.BettiOpen
import Formal.SHIGURE.Part5.Geometry.BettiRank
import Formal.SHIGURE.Part5.Geometry.BettiSpecialize
import Formal.SHIGURE.Part5.Geometry.BettiTest

/-! # 補題D.4 の三項複体の一次次元と上半連続性の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Betti

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Diagnostic.Betti.block,
  SHIGURE.Diagnostic.Betti.map_block,
  SHIGURE.Diagnostic.Betti.minor,
  SHIGURE.Diagnostic.Betti.map_minor,
  SHIGURE.Diagnostic.Betti.value,
  SHIGURE.Diagnostic.Betti.finrank_homology,
  SHIGURE.Diagnostic.Betti.le_rank_iff,
  SHIGURE.Diagnostic.Betti.isOpen_le_rank,
  SHIGURE.Diagnostic.Betti.upperSemicontinuous_value,
  SHIGURE.Diagnostic.Betti.rank_block,
  SHIGURE.Diagnostic.Betti.finrank_eq_value,
  SHIGURE.Diagnostic.Betti.tensorBasis,
  SHIGURE.Diagnostic.Betti.tensorBasis_matrix,
  SHIGURE.Diagnostic.Betti.finrank_tensor,
  SHIGURE.Diagnostic.Betti.sample,
  SHIGURE.Diagnostic.Betti.minor_sample,
  SHIGURE.Diagnostic.Betti.sample_test
]

end SHIGURE.AxiomAudit.Part5Betti

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Betti
