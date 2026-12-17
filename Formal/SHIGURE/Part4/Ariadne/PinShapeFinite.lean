import Mathlib.Data.Finite.Sum
import Formal.SHIGURE.Part4.Ariadne.PinShapeNames

/-! # Finiteness of the point environment in Proposition 11.10 -/

namespace SHIGURE.Ariadne.Pin
open Quiver
universe u v w t r s i j
variable {V : Type u} [Quiver.{v} V]
variable {K : Cells.{u,v,r,s} V} (D : Layout K)

/-- The embedding of the original presentation is bijective on vertices. -/
def vertices : V ≃ Node D where
  toFun := (embed D).vertex
  invFun := Node.val
  left_inv _ := rfl
  right_inv _ := rfl

/-- The old face names and one comparison per nonfixed edge exhaust the faces. -/
theorem face_names : (shape D).F = (K.F ⊕ Free D) := rfl

/-- The enlarged presentation has exactly the original three-cell names. -/
theorem triple_names : (shape D).G = K.G := rfl

/-- Adjoining the parallel edges and their comparison faces preserves
finiteness of all four sets of generators. -/
theorem shape_finite (fin : K.IsFinite) : (shape D).IsFinite := by
  letI := fin.vertices
  letI := fin.edges
  letI := fin.faces
  refine ⟨Finite.of_equiv V (vertices D),
    Finite.of_equiv (Edge V ⊕ Free D) (names D).symm, ?_, ?_⟩
  · rw [face_names]
    infer_instance
  · rw [triple_names]
    exact fin.triples

end SHIGURE.Ariadne.Pin
