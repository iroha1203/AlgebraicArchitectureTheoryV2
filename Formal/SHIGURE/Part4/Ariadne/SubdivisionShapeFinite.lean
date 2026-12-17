import Mathlib.Data.Finite.Sum
import Mathlib.Logic.Equiv.Sum
import Formal.SHIGURE.Part4.Ariadne.SubdivisionShapeWord
import Formal.SHIGURE.Part4.Ariadne.SubdivisionShapeNames

/-! # Finiteness of the subdivided presentation in Theorem 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open Quiver
universe u v r s
variable {V : Type u} [Quiver.{v} V] (e : Edge V) {K : Cells.{u,v,r,s} V}

/-- The extra summand isolates the new internal vertex of Theorem 11.12,
even when the two endpoints of the original edge coincide. -/
def vertices : Node e ≃ V ⊕ Unit where
  toFun
    | .old x => .inl x
    | .mid => .inr ()
  invFun
    | .inl x => .old x
    | .inr _ => .mid
  left_inv x := by cases x <;> rfl
  right_inv := by
    rintro (_ | y)
    · rfl
    · cases y
      rfl

/-- The substitution in Theorem 11.12 adds no face, so each new face
coordinate is indexed by its original name. -/
def faceNames (K : Cells V) : (shape e K).F ≃ K.F :=
  Equiv.sumEmpty K.F Empty

/-- Substituting both scripts of each three-cell in Theorem 11.12
leaves its name unchanged. -/
theorem triple_names (K : Cells V) : (shape e K).G = K.G := rfl

/-- Theorem 11.12 preserves finiteness of the four generating sets
without requiring the set of paths to be finite. -/
theorem shape_finite (fin : K.IsFinite) : (shape e K).IsFinite := by
  letI := fin.vertices
  letI := fin.edges
  letI := fin.faces
  refine ⟨Finite.of_equiv (V ⊕ Unit) (vertices e).symm,
    Finite.of_equiv (Rest e ⊕ Bool) (names e).symm,
    Finite.of_equiv K.F (faceNames e K).symm, ?_⟩
  rw [triple_names]
  exact fin.triples

end SHIGURE.Ariadne.Subdivision
