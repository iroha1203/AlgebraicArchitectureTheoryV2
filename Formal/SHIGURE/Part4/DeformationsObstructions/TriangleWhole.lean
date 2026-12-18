import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleConnected

/-! # Connectedness of the six-point space (Example 12.14) -/

noncomputable section
namespace SHIGURE.Triangle
open CategoryTheory CategoryTheory.Limits
universe u v w t
open TopologicalSpace

/-- A common point of any two patches, including repetitions. -/
theorem meet (i j : Fin 3) : ((patch i : Set Point) ∩ patch j).Nonempty := by
  obtain ⟨k,a,b⟩ : ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by
    by_cases h : i ≠ 0 ∧ j ≠ 0
    · exact ⟨0,h⟩
    by_cases g : i ≠ 1 ∧ j ≠ 1
    · exact ⟨1,g⟩
    exact ⟨2,by omega⟩
  exact ⟨edge k,a,b⟩

/-- All pairwise intersections are connected. -/
theorem pair_connected (i j : Fin 3) : _root_.IsConnected ((patch i : Set Point) ∩ patch j) := by
  by_cases h : i = j
  · rw [h,Set.inter_self]
    exact connected j
  obtain ⟨k,a,b⟩ : ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by
    obtain ⟨x,hx,hy⟩ := meet i j
    rcases x with k|k
    · exact (h ((show k = i from hx).symm.trans hy)).elim
    · exact ⟨k,hx,hy⟩
  rw [overlap h a b]
  exact isConnected_singleton

/-- Any two points lie in a connected union of two patches. -/
theorem whole : _root_.IsConnected (Set.univ : Set Point) := by
  refine ⟨⟨vertex 0,trivial⟩,?_⟩
  rintro U V hu hv sub ⟨x,_,a⟩ ⟨y,_,b⟩
  obtain ⟨i,hi⟩ := covered x
  obtain ⟨j,hj⟩ := covered y
  have h := (connected i).2.union' (meet i j) (connected j).2
  obtain ⟨z,_,hz⟩ := h U V hu hv (fun _ _ => sub trivial)
    ⟨x,Or.inl hi,a⟩ ⟨y,Or.inr hj,b⟩
  exact ⟨z,trivial,hz⟩

end SHIGURE.Triangle
