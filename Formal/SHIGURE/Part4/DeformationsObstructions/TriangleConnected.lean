import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleSpace

/-! # Connected patches and intersections in Example 12.14 -/

noncomputable section
namespace SHIGURE.Triangle
open CategoryTheory CategoryTheory.Limits
universe u v w t
open TopologicalSpace

/-- A patch has no separation because one side contains the vertex. -/
theorem connected (i : Fin 3) : _root_.IsConnected (patch i : Set Point) := by
  refine ⟨⟨vertex i,rfl⟩,?_⟩
  rintro U V hu hv sub ⟨x,hx,a⟩ ⟨y,hy,b⟩
  rcases sub (show vertex i ∈ (patch i : Set Point) from rfl) with e | e
  · exact ⟨y,hy,minimal hu e hy,b⟩
  · exact ⟨x,hx,a,minimal hv e hx⟩

/-- The common edge has the third label. -/
theorem overlap {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    (patch i : Set Point) ∩ patch j = {edge k} := by
  ext p
  cases p with
  | inl a =>
    change (a = i ∧ a = j) ↔ Sum.inl a = Sum.inr k
    simp [show ¬(a = i ∧ a = j) from fun h => ij (h.1.symm.trans h.2)]
  | inr a =>
    change (i ≠ a ∧ j ≠ a) ↔ (Sum.inr a : Point) = Sum.inr k
    rw [Sum.inr.injEq]
    omega

/-- Three distinct patches do not meet. -/
theorem empty {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    (patch i : Set Point) ∩ patch j ∩ patch k = ∅ := by
  rw [overlap ij ik jk]
  exact Set.eq_empty_of_forall_notMem fun p h => by
    obtain ⟨rfl,hp⟩ := h
    exact hp rfl

/-- Every point belongs to at least one patch. -/
theorem covered (x : Point) : ∃ i, x ∈ patch i := by
  rcases x with i|j
  · exact ⟨i,rfl⟩
  · by_cases h : j = 0
    · exact ⟨1,show (1 : Fin 3) ≠ j by omega⟩
    · exact ⟨0,Ne.symm h⟩

end SHIGURE.Triangle
