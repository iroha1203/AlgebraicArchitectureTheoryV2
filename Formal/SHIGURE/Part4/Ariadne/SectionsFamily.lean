import Formal.SHIGURE.Part4.Ariadne.SectionsData

/-! # Gluing relative cochains over a cover in Theorem 11.6

The argument works degree by degree. Each cell chooses a piece containing
it, and equality on overlaps makes the resulting value independent of that
choice. Neither the index type nor any individual piece needs an inhabitant.
-/

namespace SHIGURE.Ariadne.Piece
universe u v w
variable {I : Type u} (A : I → Type v) [∀ i, AddCommGroup (A i)]
  (P : Set I) {J : Type w} (U : J → Set I)

/-- The projections in Theorem 11.6 detect equality because every cell is covered. -/
theorem eq_of_project_eq (h : ∀ i, ∃ j, i ∈ U j) {d e : Global A P}
    (he : ∀ j, project A P (U j) d = project A P (U j) e) : d = e := by
  apply Subtype.ext
  funext i
  obtain ⟨j, hi⟩ := h i
  exact congrFun (congrArg Subtype.val (he j)) ⟨i, hi⟩

/-- Theorem 11.6, degreewise gluing after strict agreement on every overlap.
The fixed cells retain their zero values in the unique global cochain. -/
theorem existsUnique_project_eq (h : ∀ i, ∃ j, i ∈ U j)
    (x : ∀ j, Relative A P (U j))
    (hx : ∀ j k,
      restrict A P (show U j ∩ U k ⊆ U j from Set.inter_subset_left) (x j) =
      restrict A P (show U j ∩ U k ⊆ U k from Set.inter_subset_right) (x k)) :
    ∃! d : Global A P, ∀ j, project A P (U j) d = x j := by
  let owner (i : I) := (h i).choose
  have covered (i : I) : i ∈ U (owner i) := (h i).choose_spec
  let d : ∀ i, A i := fun i => (x (owner i)).val ⟨i, covered i⟩
  have fixed : cut A P d = 0 := by
    funext i
    exact (mem_relative A P _).mp (x (owner i.val)).property
      ⟨i.val, covered i.val⟩ i.property
  let g : Global A P := ⟨d, fixed⟩
  have agrees (j : J) : project A P (U j) g = x j := by
    apply Subtype.ext
    funext i
    exact congrFun (congrArg Subtype.val (hx (owner i.val) j))
      ⟨i.val, covered i.val, i.property⟩
  exact ⟨g, agrees, fun _ he =>
    eq_of_project_eq A P U h fun j => (he j).trans (agrees j).symm⟩

end SHIGURE.Ariadne.Piece
