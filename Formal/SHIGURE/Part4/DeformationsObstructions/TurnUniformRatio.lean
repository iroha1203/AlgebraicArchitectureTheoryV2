import Formal.SHIGURE.Part4.DeformationsObstructions.TurnUniformData

/-! # Uniform relative rotations of actual states in Section 12.4 -/

noncomputable section
namespace SHIGURE.Rotation
universe u v
variable {V : Type u} {E : Type v} {m : ℕ}
namespace Graph

variable {G : Graph V E} {A : Set (V ⊕ E)} {c : E → ZMod m}

/-- Along each edge the relative rotation is conjugated by the edge operation.
Rotations commute, so the relative rotation is constant on a connected region. -/
theorem uniform_ratio (h : G.Closed A) (k : G.Connected A) (x y : G.State c A) :
    Uniform (fun i => y.val i * (x.val i)⁻¹) := by
  apply uniform_of_edges h k
  intro e he
  dsimp only
  rw [y.property e he (h e he).1 (h e he).2, x.property e he (h e he).1 (h e he).2,
    mul_inv_rev, ← mul_assoc, mul_assoc (turn (c e)), commute (turn (c e)),
    mul_inv_cancel_right]

end Graph
end SHIGURE.Rotation
