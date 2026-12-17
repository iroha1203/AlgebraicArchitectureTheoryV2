import Formal.SHIGURE.Part4.DeformationsObstructions.TurnUniformData

/-! # Uniform differences of the actual equation lifts -/

noncomputable section
namespace SHIGURE.Rotation
universe u v w i
variable {V : Type u} {E : Type v} {I : Type i}
variable {m : ℕ}
namespace Graph

variable {G : Graph V E} {A : Set (V ⊕ E)} {c : E → ZMod m}

/-- Subtracting the two laws cancels the fixed edge displacement.
Connectedness then gives the same difference at every vertex. -/
theorem uniform_difference (h : G.Closed A) (k : G.Connected A) (x y : G.Lift c A) :
    Uniform (fun i => y.val i - x.val i) := by
  apply uniform_of_edges h k
  intro e he
  dsimp only
  rw [sub_eq_iff_eq_add.mp (y.property e he (h e he).1 (h e he).2),
    sub_eq_iff_eq_add.mp (x.property e he (h e he).1 (h e he).2),add_sub_add_left_eq_sub]

end Graph
end SHIGURE.Rotation
