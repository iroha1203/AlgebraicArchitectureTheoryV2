import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Arithmetic.LatticeExtend
import Formal.SHIGURE.Part5.Arithmetic.LatticeFormula
import Formal.SHIGURE.Part5.Arithmetic.LatticeFull
import Formal.SHIGURE.Part5.Arithmetic.LatticeGram
import Formal.SHIGURE.Part5.Arithmetic.LatticeImage
import Formal.SHIGURE.Part5.Arithmetic.LatticeIndex
import Formal.SHIGURE.Part5.Arithmetic.LatticeMeasure
import Formal.SHIGURE.Part5.Arithmetic.LatticePositive
import Formal.SHIGURE.Part5.Arithmetic.LatticeProduct
import Formal.SHIGURE.Part5.Arithmetic.LatticeProject
import Formal.SHIGURE.Part5.Arithmetic.LatticeSaturated
import Formal.SHIGURE.Part5.Arithmetic.LatticeSmith
import Formal.SHIGURE.Part5.Arithmetic.LatticeTest
import Formal.SHIGURE.Part5.Arithmetic.LatticeVolume

/-! # 補題C.6 の直交射影と格子体積の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Lattice

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.IntegerRegulator.Lattice.exists_basis_extension_of_saturated,
  SHIGURE.IntegerRegulator.Lattice.projection_formula,
  SHIGURE.IntegerRegulator.Lattice.index_formula,
  SHIGURE.IntegerRegulator.Lattice.span_basis,
  SHIGURE.IntegerRegulator.Lattice.extension_span,
  SHIGURE.IntegerRegulator.Lattice.projected_full,
  SHIGURE.IntegerRegulator.Lattice.det_gram_sum_elim,
  SHIGURE.IntegerRegulator.Lattice.content_sum_elim,
  SHIGURE.IntegerRegulator.Lattice.projected_eq_span,
  SHIGURE.IntegerRegulator.Lattice.content_sum_smul,
  SHIGURE.IntegerRegulator.Lattice.content_eq_relIndex_mul,
  SHIGURE.IntegerRegulator.Lattice.content_reindex,
  SHIGURE.IntegerRegulator.Lattice.volume_eq_content,
  SHIGURE.IntegerRegulator.Lattice.finrank_eq_finrank_span,
  SHIGURE.IntegerRegulator.Lattice.volume_eq_relIndex_mul,
  SHIGURE.IntegerRegulator.Lattice.linearIndependent_basis,
  SHIGURE.IntegerRegulator.Lattice.volume_pos,
  SHIGURE.IntegerRegulator.Lattice.content_eq_one,
  SHIGURE.IntegerRegulator.Lattice.volume_eq_one,
  SHIGURE.IntegerRegulator.Lattice.volume_span,
  SHIGURE.IntegerRegulator.Lattice.volume_product,
  SHIGURE.IntegerRegulator.Lattice.projectedBasis,
  SHIGURE.IntegerRegulator.Lattice.projectedBasis_apply,
  SHIGURE.IntegerRegulator.Lattice.Saturated,
  SHIGURE.IntegerRegulator.Lattice.Saturated.mem,
  SHIGURE.IntegerRegulator.Lattice.saturated_iff_toAddSubgroup,
  SHIGURE.IntegerRegulator.Lattice.saturated_iff,
  SHIGURE.IntegerRegulator.Lattice.smith_coeff_ne_zero,
  SHIGURE.IntegerRegulator.Lattice.saturated_iff_isUnit_smith_coeff,
  SHIGURE.IntegerRegulator.Lattice.top_saturated,
  SHIGURE.IntegerRegulator.Lattice.double_not_saturated,
  SHIGURE.IntegerRegulator.Lattice.zero_volume,
  SHIGURE.IntegerRegulator.Lattice.double_content,
  SHIGURE.IntegerRegulator.Lattice.content,
  SHIGURE.IntegerRegulator.Lattice.content_eq,
  SHIGURE.IntegerRegulator.Lattice.volume,
  SHIGURE.IntegerRegulator.Lattice.volume_eq,
  SHIGURE.IntegerRegulator.Lattice.content_empty,
  SHIGURE.IntegerRegulator.Lattice.volume_zero,
  SHIGURE.IntegerRegulator.Lattice.content_pos
]

end SHIGURE.AxiomAudit.Part5Lattice

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Lattice
