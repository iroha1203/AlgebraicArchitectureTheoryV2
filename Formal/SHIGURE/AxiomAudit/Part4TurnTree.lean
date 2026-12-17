import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnGraphCover
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnGraphCoverTest
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnGraphData
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnGraphReach
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnGraphTest
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnStepData
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnStepEvaluation
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnStepPeriod
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnStepRead
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnStepTest
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnTreeCut
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnTreeLaw
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnTreeRoot
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnTreeSum
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnTreeTest
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnTreeUnique

/-! # Kernel audit for primitive cyclic operations and rooted solutions on trees -/

namespace SHIGURE.AxiomAudit.Part4TurnTree

/-- The Section 12.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Rotation.Graph.Cover,
  SHIGURE.Rotation.Graph.Cover.region,
  SHIGURE.Rotation.Graph.Cover.whole_eq,
  SHIGURE.Rotation.Graph.Cover.member,
  SHIGURE.Rotation.Graph.Test.repeated,
  SHIGURE.Rotation.Graph.Test.good,
  SHIGURE.Rotation.Graph.Test.bad,
  SHIGURE.Rotation.Graph,
  SHIGURE.Rotation.Graph.Closed,
  SHIGURE.Rotation.Graph.arrow,
  SHIGURE.Rotation.Graph.Reach,
  SHIGURE.Rotation.Graph.Connected,
  SHIGURE.Rotation.Graph.Tree,
  SHIGURE.Rotation.Graph.across,
  SHIGURE.Rotation.Graph.propagate,
  SHIGURE.Rotation.Graph.vertex,
  SHIGURE.Rotation.Graph.not_loop,
  SHIGURE.Rotation.Graph.Test.single,
  SHIGURE.Rotation.Graph.Test.directed,
  SHIGURE.Rotation.Graph.Test.no_reverse,
  SHIGURE.Rotation.Graph.Test.closed,
  SHIGURE.Rotation.Graph.Test.missing,
  SHIGURE.Rotation.Graph.Test.separated,
  SHIGURE.Rotation.Graph.Test.tree,
  SHIGURE.Rotation.Graph.Test.disconnected,
  SHIGURE.Rotation.Graph.Test.loop,
  SHIGURE.Rotation.step,
  SHIGURE.Rotation.rotations,
  SHIGURE.Rotation.shift,
  SHIGURE.Rotation.shift_apply,
  SHIGURE.Rotation.integer_power,
  SHIGURE.Rotation.power,
  SHIGURE.Rotation.atZero,
  SHIGURE.Rotation.apply_eq,
  SHIGURE.Rotation.atZero_injective,
  SHIGURE.Rotation.atZero_mul,
  SHIGURE.Rotation.turn,
  SHIGURE.Rotation.atZero_turn,
  SHIGURE.Rotation.evaluate,
  SHIGURE.Rotation.identity_iff,
  SHIGURE.Rotation.full,
  SHIGURE.Rotation.distinct,
  SHIGURE.Rotation.step_ne_one,
  SHIGURE.Rotation.atZero_one,
  SHIGURE.Rotation.atZero_inv,
  SHIGURE.Rotation.commute,
  SHIGURE.Rotation.read,
  SHIGURE.Rotation.reconstruct,
  SHIGURE.Rotation.read_iff,
  SHIGURE.Rotation.read_cast,
  SHIGURE.Rotation.turn_add,
  SHIGURE.Rotation.Test.flat,
  SHIGURE.Rotation.Test.twisted,
  SHIGURE.Rotation.Test.four,
  SHIGURE.Rotation.Graph.contribution,
  SHIGURE.Rotation.Graph.across_self,
  SHIGURE.Rotation.Graph.across_other,
  SHIGURE.Rotation.Graph.repair,
  SHIGURE.Rotation.Graph.evaluate_repair,
  SHIGURE.Rotation.Graph.repair_root,
  SHIGURE.Rotation.Graph.forward,
  SHIGURE.Rotation.Graph.backward,
  SHIGURE.Rotation.Graph.equation,
  SHIGURE.Rotation.Graph.repair_unique,
  SHIGURE.Rotation.Graph.potential,
  SHIGURE.Rotation.Graph.potential_root,
  SHIGURE.Rotation.Graph.potential_sub,
  SHIGURE.Rotation.Graph.Test.from_source,
  SHIGURE.Rotation.Graph.Test.from_target,
  SHIGURE.Rotation.Graph.Test.not_constant,
  SHIGURE.Rotation.Graph.difference,
  SHIGURE.Rotation.Graph.potential_unique
]

end SHIGURE.AxiomAudit.Part4TurnTree

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4TurnTree
