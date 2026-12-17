import Formal.SHIGURE.Part4.DeformationsObstructions.SquareCoordinate

/-! # Four coordinates of one-cochains and vanishing of two-cochains -/

noncomputable section
namespace SHIGURE.Rotation.Square
open Graph Cech

open CategoryTheory Opposite
variable (m : ℕ) [NeZero m]

/-- Index by the four nonempty intersections. The two empty intersections
have singleton coefficient groups and introduce no extra coordinates. -/
def edges : Cochains (coeff m) 1 ≃+ (Fin 4 → ZMod m) where
  toFun r i := coord m (A := overlap U (position i)) (shared i) (r (position i))
  invFun a s := put m (overlap U s) (a (slot s))
  left_inv r := by
    funext s
    rcases listed s with h|h
    · obtain ⟨i,rfl⟩ : ∃ i, position i = s := ⟨_,h⟩
      dsimp only
      rw [slot_position]
      apply (coord m (A := overlap U (position i)) (shared i)).injective
      exact coord_put m (A := overlap U (position i)) _ _
    · exact (eq_empty m (A := overlap U s) h).elim _ _
  right_inv a := by
    funext i
    dsimp only
    rw [slot_position,coord_put]
  map_add' r t := funext fun i =>
    map_add (coord m (A := overlap U (position i)) (shared i)) _ _

/-- The coordinate reads the actual common vertex. -/
theorem edges_apply (r : Cochains (coeff m) 1) (i : Fin 4) :
    edges m r i = coord m (A := overlap U (position i)) (shared i) (r (position i)) := rfl

/-- The triple equations are all in zero groups. -/
theorem two_zero : Subsingleton (Cochains (coeff m) 2) :=
  ⟨fun _ _ => funext fun s => (eq_empty m (A := overlap U s) (triple_empty s)).elim _ _⟩

/-- Every one-cochain on this cover is closed. -/
theorem closed_cochain (r : Cochains (coeff m) 1) : delta (coeff m) 1 r = 0 :=
  (two_zero m).elim _ _

end SHIGURE.Rotation.Square
