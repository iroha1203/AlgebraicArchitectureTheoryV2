import Formal.SHIGURE.Part4.DeformationsObstructions.TurnStateChoice
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnGraphTest

/-! # States at one vertex and a wrong assignment on one edge -/

noncomputable section
namespace SHIGURE.Rotation
universe u v w i
variable {V : Type u} {E : Type v} {I : Type i}
variable {m : ℕ} [NeZero m]
namespace Graph

namespace Test

/-- On a single retained vertex every prescribed rotation is a state. -/
def isolated (v : V) (G : Graph V E) (c : E → ZMod m) (a : rotations m) :
    G.State c {Sum.inl v} :=
  ⟨fun _ => a,fun _ he => nomatch he⟩

/-- The evaluation of the unique component is the original reading. -/
theorem isolated_value (v : V) (G : Graph V E) (c : E → ZMod m) (a : rotations m) :
    (G.evaluateState c _ (isolated v G c a)).val ⟨v,rfl⟩ = atZero a := rfl

omit [NeZero m] in
/-- The same value at both endpoints contradicts a nonzero edge label. -/
theorem wrong (a : ZMod m) (h : a ≠ 0) (x : single.Lift (fun _ => a) Set.univ) :
    x.val ⟨true,trivial⟩ ≠ x.val ⟨false,trivial⟩ := by
  intro e
  have t := x.property () trivial trivial trivial
  change x.val ⟨true,trivial⟩ - x.val ⟨false,trivial⟩ = a at t
  exact h (t.symm.trans (sub_eq_zero.mpr e))

end Test

end Graph
end SHIGURE.Rotation
