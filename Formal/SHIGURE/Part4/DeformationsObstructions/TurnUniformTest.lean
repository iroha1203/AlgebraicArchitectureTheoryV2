import Formal.SHIGURE.Part4.DeformationsObstructions.TurnUniformData
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnGraphTest

/-! # The role of connectivity for differences of lifts -/

noncomputable section
namespace SHIGURE.Rotation
universe u v w i
variable {V : Type u} {E : Type v} {I : Type i}
variable {m : ℕ}
namespace Graph

namespace Test

/-- The same residues on the endpoints are forced by a zero edge label. -/
theorem uniform_zero (x : single.Lift (fun _ => (0 : ZMod m)) Set.univ) :
    Uniform x.val := by
  apply uniform_of_edges closed tree.2.1
  intro d hd
  exact (sub_eq_zero.mp (x.property d hd _ _)).symm

/-- Delete the edge but keep both vertices. -/
def separatedLift (a : ZMod m) :
    single.Lift (fun _ => (0 : ZMod m)) (Set.univ \ {Sum.inr ()}) :=
  ⟨fun v => if v.val then a else 0, fun e he => (he.2 (by cases e; rfl)).elim⟩

/-- The difference of two lifts can now fail to be uniform. -/
theorem varying (a : ZMod m) (h : a ≠ 0) :
    ¬Uniform (fun v => (separatedLift a).val v - (separatedLift (0 : ZMod m)).val v) := by
  intro e
  have t := e ⟨true,⟨trivial,fun b => nomatch b⟩⟩ ⟨false,⟨trivial,fun b => nomatch b⟩⟩
  exact h (by simpa [separatedLift] using t)

end Test

end Graph
end SHIGURE.Rotation
