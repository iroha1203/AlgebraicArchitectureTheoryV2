import Formal.SHIGURE.Part4.DeformationsObstructions.TurnSagaActions
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnStateChoice
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnReadKernel
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnReadOnto
import Formal.SHIGURE.Part4.DeformationsObstructions.SagaActionLocal

/-! # The actual local comparison data of the cyclic family -/

noncomputable section
namespace SHIGURE.Rotation
universe u v w i
variable {V : Type u} {E : Type v} {I : Type i}
variable {m : ℕ}
namespace Graph

open Cech CategoryTheory Opposite
variable [NeZero m] {G : Graph V E} (c : E → ZMod m)
  {U : I → Set (V ⊕ E)} (H : G.Cover U)
variable [LinearOrder I] [Finite E]

/-- Hypotheses four through six are supplied by the tree construction,
the two completeness calculations and the empty-region computations. -/
def localData : Saga.LocalData (actions c H) where
  state := G.choice c H
  lift := G.chosenLift c H
  complete A _ := (complete (m := m) U (op A)).le
  covers A _ := onto (m := m) U (op A)
  emptySem := empty_semantic m U
  emptyEq A h := empty_ring m U (op A) h

/-- The specified equation lift is evaluation of the specified rotation at zero. -/
theorem choice_comparison (s : Simplex I 0) :
    (actions c H).β _ ((localData c H).state s) = (localData c H).lift s := rfl

omit [LinearOrder I] [Finite E] in
/-- The comparison really acts on the original state space on each region. -/
theorem beta_bijective (A : Region U) :
    Function.Bijective ((actions c H).β (op A)) := (G.states c A.val).bijective

end Graph
end SHIGURE.Rotation
