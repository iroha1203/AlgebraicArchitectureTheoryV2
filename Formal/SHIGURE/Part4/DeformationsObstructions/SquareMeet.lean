import Formal.SHIGURE.Part4.DeformationsObstructions.SquarePairs

/-! # All four nonempty intersections and both empty diagonals -/

noncomputable section
namespace SHIGURE.Rotation.Square
open Graph Cech

/-- Membership in a pair is common membership in its two edges. -/
theorem mem_pair (s : Simplex (Fin 4) 1) (x : Fin 4 ⊕ Fin 4) :
    x ∈ (overlap U s).val ↔ x ∈ U (s 0) ∧ x ∈ U (s 1) := by
  refine ⟨fun h => ⟨h 0,h 1⟩,fun h i => ?_⟩
  rcases (show ∀ k : Fin 2, k = 0 ∨ k = 1 by decide) i with rfl | rfl
  · exact h.1
  · exact h.2

/-- Distinct edges share no edge cell. -/
theorem no_edge (s : Simplex (Fin 4) 1) (e : Fin 4) :
    Sum.inr e ∉ (overlap U s).val := by
  rw [mem_pair,edge_iff,edge_iff]
  exact fun h => (show (0 : Fin 2) ≠ 1 by decide) (s.injective (h.1.symm.trans h.2))

/-- A singleton vertex is the full intersection precisely when it is
the unique common endpoint. -/
theorem singleton (s : Simplex (Fin 4) 1) (v : Fin 4)
    (h : ∀ x : Fin 4, ((x = s 0 ∨ x = s 0 + 1) ∧ (x = s 1 ∨ x = s 1 + 1)) ↔ x = v) :
    (overlap U s).val = {Sum.inl v} := by
  ext (x|e)
  · rw [mem_pair,vertex_iff,vertex_iff, h]
    simp
  · exact ⟨fun h => (no_edge s e h).elim,fun h => nomatch h⟩

/-- The intersection at the end of the first edge. -/
theorem meet01 : (overlap U p01).val = {Sum.inl 1} := singleton _ _ (by decide)

/-- The intersection at the end of the second edge. -/
theorem meet12 : (overlap U p12).val = {Sum.inl 2} := singleton _ _ (by decide)

/-- The intersection at the end of the third edge. -/
theorem meet23 : (overlap U p23).val = {Sum.inl 3} := singleton _ _ (by decide)

/-- Edge three closes the cycle at vertex zero. -/
theorem meet03 : (overlap U p03).val = {Sum.inl 0} := singleton _ _ (by decide)

/-- The diagonal 02 is empty. -/
theorem empty02 : (overlap U p02).val = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro (v|e)
  · rw [mem_pair,vertex_iff,vertex_iff]
    revert v
    decide
  · exact no_edge p02 e

/-- The diagonal 13 is empty. -/
theorem empty13 : (overlap U p13).val = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro (v|e)
  · rw [mem_pair,vertex_iff,vertex_iff]
    revert v
    decide
  · exact no_edge p13 e

end SHIGURE.Rotation.Square
