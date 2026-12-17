import Formal.SHIGURE.Part4.DeformationsObstructions.SquareMeet

/-! # All triple intersections on the directed square are empty -/

noncomputable section
namespace SHIGURE.Rotation.Square
open Graph Cech

/-- A vertex cannot be incident with three different edges. -/
theorem triple_empty (s : Simplex (Fin 4) 2) : (overlap U s).val = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro (v|e) h
  · have t : ∀ i j k x : Fin 4, i < j → j < k →
        (x = i ∨ x = i + 1) → (x = j ∨ x = j + 1) → (x = k ∨ x = k + 1) → False := by
      decide
    exact t (s 0) (s 1) (s 2) v (s.strictMono (by decide)) (s.strictMono (by decide))
      (h 0) (h 1) (h 2)
  · exact no_edge _ e (face_le U s 0 h)

end SHIGURE.Rotation.Square
