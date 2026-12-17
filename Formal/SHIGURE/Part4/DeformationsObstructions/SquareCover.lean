import Formal.SHIGURE.Part4.DeformationsObstructions.SquareData

/-! # The tree cover of the four-cycle in Section 12.4 -/

noncomputable section
namespace SHIGURE.Rotation.Square
open Graph Cech

/-- Each member of the four-cycle cover is a tree. Deleting its only edge
leaves the two distinct endpoints with no path between them. -/
theorem tree (i : Fin 4) : graph.Tree (U i) := by
  refine ⟨⟨i,Or.inl rfl⟩,?_,?_⟩
  · have path := across (G := graph) (A := U i) (e := i) rfl
    intro x y hx hy
    rcases (vertex_iff x i).mp hx with hx' | hx' <;>
      rcases (vertex_iff y i).mp hy with hy' | hy' <;> subst x <;> subst y
    · exact .refl _
    · exact path
    · exact .symm _ _ path
    · exact .refl _
  · intro e he path
    have hei := (edge_iff e i).mp he
    apply different e
    refine propagate (G := graph) id ?_ path
    intro f hf
    have hfe := ((edge_iff f i).mp hf.1).trans hei.symm
    exact (hf.2 (congrArg (Sum.inr : Fin 4 → Fin 4 ⊕ Fin 4) hfe)).elim

/-- Two distinct vertices determine at most one member of the four-cycle cover. -/
private theorem same_member : ∀ i j x y : Fin 4, x ≠ y →
    Sum.inl x ∈ U i → Sum.inl y ∈ U i →
    Sum.inl x ∈ U j → Sum.inl y ∈ U j → i = j := by
  simp only [vertex_iff]
  decide

/-- The graph input for the cyclic operations of Section 12.4. An intersection
containing two distinct vertices must be a whole cover member. -/
theorem cover : graph.Cover U := by
  refine ⟨closed,covers,tree,?_⟩
  rintro ⟨A,S,⟨i,hi⟩,rfl⟩ _
  change graph.Connected (⋂ j ∈ S, U j)
  intro x y hx hy
  by_cases h : x = y
  · subst y
    exact .refl _
  have eq : (⋂ j ∈ S, U j) = U i := by
    apply Set.Subset.antisymm
    · exact fun _ hz => Set.mem_iInter₂.mp hz i hi
    · intro z hz
      refine Set.mem_iInter₂.mpr fun j hj => ?_
      have hij := same_member i j x y h
        (Set.mem_iInter₂.mp hx i hi) (Set.mem_iInter₂.mp hy i hi)
        (Set.mem_iInter₂.mp hx j hj) (Set.mem_iInter₂.mp hy j hj)
      exact hij ▸ hz
  rw [eq] at hx hy ⊢
  exact (tree i).2.1 x y hx hy

end SHIGURE.Rotation.Square
