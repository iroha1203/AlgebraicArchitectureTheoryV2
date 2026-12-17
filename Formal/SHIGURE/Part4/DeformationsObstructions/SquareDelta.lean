import Formal.SHIGURE.Part4.DeformationsObstructions.SquareVertices
import Formal.SHIGURE.Part4.DeformationsObstructions.SquareEdges

/-! # The four signs of the degree-zero differential -/

noncomputable section
namespace SHIGURE.Rotation.Square
open Graph Cech

open CategoryTheory Opposite
variable (m : ℕ) [NeZero m]

/-- A face component on a shared vertex reads the same scalar as at
the original source vertex of that member. -/
theorem face_coord (b : Cochains (coeff m) 0) (i : Fin 4) (k : Fin 2) :
    coord m (A := overlap U (position i)) (shared i)
      (component (coeff m) (position i) k b) =
      vertices m b (face (position i) k 0) := by
  rw [vertices_apply]
  exact coord_res m (face_le U (position i) k) _ _ _

/-- The four differences are indexed by ordered pairs, so the closing
term is the third value minus the zeroth. -/
theorem edge_delta (b : Cochains (coeff m) 0) (i : Fin 4) :
    edges m (delta (coeff m) 0 b) i =
      vertices m b (position i 1) - vertices m b (position i 0) := by
  rw [edges_apply,delta_zero,map_sub,face_coord,face_coord]
  rfl

/-- The displayed formula in the four-cycle example. -/
theorem four_differences (b : Cochains (coeff m) 0) :
    let r := edges m (delta (coeff m) 0 b)
    let a := vertices m b
    r 0 = a 1 - a 0 ∧ r 1 = a 2 - a 1 ∧ r 2 = a 3 - a 2 ∧ r 3 = a 3 - a 0 :=
  ⟨edge_delta m b 0,edge_delta m b 1,edge_delta m b 2,edge_delta m b 3⟩

end SHIGURE.Rotation.Square
