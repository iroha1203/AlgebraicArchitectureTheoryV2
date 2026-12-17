import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.AffineExternalArrows
import Formal.SHIGURE.Part4.Ariadne.AffineExternalExample
import Formal.SHIGURE.Part4.Ariadne.AffineExternalPins
import Formal.SHIGURE.Part4.Ariadne.AffineExternalRead
import Formal.SHIGURE.Part4.Ariadne.AffineExternalSpecialize

/-! # Kernel audit for exterior tests and specialization in Theorem 11.13 -/

namespace SHIGURE.AxiomAudit.Part4AffineExternal

/-- The Section 11.9 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.AffineFamily.restoreEquivalence,
  SHIGURE.Ariadne.AffineFamily.familyMoves,
  SHIGURE.Ariadne.AffineFamily.familyMoves_vertex,
  SHIGURE.Ariadne.AffineFamily.familyMoves_action,
  SHIGURE.Ariadne.AffineTower.shared_zero,
  SHIGURE.Ariadne.AffineTower.shared_change,
  SHIGURE.Ariadne.AffineTower.rowProbe,
  SHIGURE.Ariadne.AffineTower.probe_test,
  SHIGURE.Ariadne.AffineTower.rows_points,
  SHIGURE.Ariadne.AffineTower.sharedRows,
  SHIGURE.Ariadne.AffineTower.read_row,
  SHIGURE.Ariadne.AffineTower.read_move,
  SHIGURE.Ariadne.AffineTower.read_range,
  SHIGURE.Ariadne.AffineTower.rows_join,
  SHIGURE.Ariadne.AffineFamily.familyRows,
  SHIGURE.Ariadne.AffineFamily.familyRows_value,
  SHIGURE.Ariadne.AffineFamily.familyRows_operation
]

end SHIGURE.AxiomAudit.Part4AffineExternal

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4AffineExternal
