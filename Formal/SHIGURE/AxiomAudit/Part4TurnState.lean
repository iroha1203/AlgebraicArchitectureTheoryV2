import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnMatchData
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnMatchEntry
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnMatchGlue
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnMatchTest
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnStateChoice
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnStateData
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnStateRestriction
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnStateTest
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnUniformData
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnUniformDifference
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnUniformRatio
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnUniformTest

/-! # Kernel audit for the two state presheaves and actual matching for cyclic operations -/

namespace SHIGURE.AxiomAudit.Part4TurnState

/-- The Section 12.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Rotation.Graph.Families,
  SHIGURE.Rotation.Graph.Agrees,
  SHIGURE.Rotation.Graph.onRegion,
  SHIGURE.Rotation.Graph.collect,
  SHIGURE.Rotation.Graph.entry,
  SHIGURE.Rotation.Graph.entry_eq,
  SHIGURE.Rotation.Graph.point_mem,
  SHIGURE.Rotation.Graph.ordered_entry,
  SHIGURE.Rotation.Graph.common_entry,
  SHIGURE.Rotation.Graph.collect_injective,
  SHIGURE.Rotation.Graph.collect_surjective,
  SHIGURE.Rotation.Graph.collect_bijective,
  SHIGURE.Rotation.Graph.Test.oneVertex,
  SHIGURE.Rotation.Graph.Test.copies,
  SHIGURE.Rotation.Graph.Test.repeatState,
  SHIGURE.Rotation.Graph.Test.equal_copies,
  SHIGURE.Rotation.Graph.Test.unequal_copies,
  SHIGURE.Rotation.Graph.emptyState,
  SHIGURE.Rotation.Graph.emptyLift,
  SHIGURE.Rotation.Graph.rooted,
  SHIGURE.Rotation.Graph.rooted_value,
  SHIGURE.Rotation.Graph.choice,
  SHIGURE.Rotation.Graph.chosenLift,
  SHIGURE.Rotation.Graph.Point,
  SHIGURE.Rotation.Graph.State,
  SHIGURE.Rotation.Graph.Lift,
  SHIGURE.Rotation.Graph.evaluateState,
  SHIGURE.Rotation.Graph.recover,
  SHIGURE.Rotation.Graph.states,
  SHIGURE.Rotation.Graph.cut,
  SHIGURE.Rotation.Graph.cutLift,
  SHIGURE.Rotation.Graph.natural,
  SHIGURE.Rotation.Graph.semantic,
  SHIGURE.Rotation.Graph.equationLifts,
  SHIGURE.Rotation.Graph.Test.isolated,
  SHIGURE.Rotation.Graph.Test.isolated_value,
  SHIGURE.Rotation.Graph.Test.wrong,
  SHIGURE.Rotation.Graph.Uniform,
  SHIGURE.Rotation.Graph.uniform_of_edges,
  SHIGURE.Rotation.Graph.Cover.all_connected,
  SHIGURE.Rotation.Graph.uniform_difference,
  SHIGURE.Rotation.Graph.uniform_ratio,
  SHIGURE.Rotation.Graph.Test.uniform_zero,
  SHIGURE.Rotation.Graph.Test.separatedLift,
  SHIGURE.Rotation.Graph.Test.varying
]

end SHIGURE.AxiomAudit.Part4TurnState

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4TurnState
