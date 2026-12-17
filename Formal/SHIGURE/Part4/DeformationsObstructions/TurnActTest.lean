import Formal.SHIGURE.Part4.DeformationsObstructions.TurnActLaws
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnWordTest
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnGraphTest
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnStateChoice

/-! # The word action on genuine solutions on a directed edge -/

noncomputable section
namespace SHIGURE.Rotation
universe u v w i
variable {V : Type u} {E : Type v} {I : Type i}
variable {m : ℕ}
namespace Graph

namespace Test
open FreeAbelianGroup
variable [NeZero m] (c : Unit → ZMod m)

/-- Take the actual local solution rooted at the source. -/
def sampleState : single.State c Set.univ :=
  single.rooted c tree ⟨false,trivial⟩

/-- The generator for the identity operation fixes the solution. -/
theorem fixes_sample :
    act (of (repeatOp Set.univ 1)) (sampleState c) = sampleState c :=
  act_trivial _ one_relation _

/-- A nontrivial rotation moves the solution and preserves the edge law. -/
theorem moves_sample (a : ZMod m) (h : a ≠ 0) :
    act (of (repeatOp Set.univ (turn a))) (sampleState c) ≠ sampleState c :=
  fun e => nonzero_relation a h ((act_fixed _ _).mp e)

end Test

end Graph
end SHIGURE.Rotation
