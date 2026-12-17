import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnRingCut
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnRingData
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnRingEquations
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnRingKernel
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnRingNatural
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnRingQuotient
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnRingReduction
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnRingTest
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnShiftData
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnShiftOrbit
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnShiftTest

/-! # Kernel audit for the equation ring of the primitive cyclic family -/

namespace SHIGURE.AxiomAudit.Part4TurnRing

/-- The Section 12.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Rotation.Graph.cutScalar,
  SHIGURE.Rotation.Graph.cut_scalarAt,
  SHIGURE.Rotation.Graph.cut_write,
  SHIGURE.Rotation.Graph.observations,
  SHIGURE.Rotation.Graph.integersAt,
  SHIGURE.Rotation.Graph.scalars,
  SHIGURE.Rotation.Graph.write,
  SHIGURE.Rotation.Graph.scalarAt,
  SHIGURE.Rotation.Graph.scalar_independent,
  SHIGURE.Rotation.Graph.empty_scalars,
  SHIGURE.Rotation.Graph.equations,
  SHIGURE.Rotation.Graph.period,
  SHIGURE.Rotation.Graph.ideal_kernel,
  SHIGURE.Rotation.Graph.residues_cut,
  SHIGURE.Rotation.Graph.residues_read,
  SHIGURE.Rotation.Graph.residues_constant,
  SHIGURE.Rotation.Graph.residues,
  SHIGURE.Rotation.Graph.residues_mk,
  SHIGURE.Rotation.Graph.modAt,
  SHIGURE.Rotation.Graph.empty_ring,
  SHIGURE.Rotation.Graph.reduce,
  SHIGURE.Rotation.Graph.reduce_apply,
  SHIGURE.Rotation.Graph.reduce_onto,
  SHIGURE.Rotation.Graph.Test.lone,
  SHIGURE.Rotation.Graph.Test.period_zero,
  SHIGURE.Rotation.Graph.Test.one_survives,
  SHIGURE.Rotation.Graph.translate,
  SHIGURE.Rotation.Graph.translate_apply,
  SHIGURE.Rotation.Graph.shifts,
  SHIGURE.Rotation.Graph.cut_translate,
  SHIGURE.Rotation.Graph.free,
  SHIGURE.Rotation.Graph.orbit,
  SHIGURE.Rotation.Graph.Test.loneGraph,
  SHIGURE.Rotation.Graph.Test.loneZero,
  SHIGURE.Rotation.Graph.Test.period_fixes,
  SHIGURE.Rotation.Graph.Test.unit_moves
]

end SHIGURE.AxiomAudit.Part4TurnRing

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4TurnRing
