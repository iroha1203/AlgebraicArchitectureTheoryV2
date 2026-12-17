import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.AffineRealData
import Formal.SHIGURE.Part4.Ariadne.AffineRealExample
import Formal.SHIGURE.Part4.Ariadne.AffineRealMoves
import Formal.SHIGURE.Part4.Ariadne.AffineRealObjects
import Formal.SHIGURE.Part4.Ariadne.AffineRealRecovery
import Formal.SHIGURE.Part4.Ariadne.AffineRealTests

/-! # Kernel audit for affine repair rows and reidentifications in Theorem 11.13 -/

namespace SHIGURE.AxiomAudit.Part4AffineReal

/-- The Section 11.9 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.AffineTower.Rows,
  SHIGURE.Ariadne.AffineTower.Moves,
  SHIGURE.Ariadne.AffineTower.Sample.zero_row,
  SHIGURE.Ariadne.AffineTower.Sample.constant_move,
  SHIGURE.Ariadne.AffineTower.move_test_iff,
  SHIGURE.Ariadne.AffineTower.moveEquiv,
  SHIGURE.Ariadne.AffineTower.moveEquiv_apply,
  SHIGURE.Ariadne.AffineTower.moveEquiv_symm_vertex,
  SHIGURE.Ariadne.AffineTower.solutionRows,
  SHIGURE.Ariadne.AffineTower.repairRows,
  SHIGURE.Ariadne.AffineTower.row_value,
  SHIGURE.Ariadne.AffineTower.row_restore,
  SHIGURE.Ariadne.AffineTower.rowHom,
  SHIGURE.Ariadne.AffineTower.move_action,
  SHIGURE.Ariadne.AffineTower.move_comp,
  SHIGURE.Ariadne.AffineTower.row_support,
  SHIGURE.Ariadne.AffineTower.row_equation
]

end SHIGURE.AxiomAudit.Part4AffineReal

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4AffineReal
