import Formal.SHIGURE.Part4.DeformationsObstructions.SevenObjects

/-! # Pairwise and simultaneous completion in Example 12.19

## Implementation notes

We take unions of the chosen singleton targets. Arbitrary objects of
the seven-object category need not have a common upper bound in pairs.
-/

namespace SHIGURE.Seven
open CategoryTheory

/-- The union of two chosen targets in Example 12.19 still omits a label. -/
def pairUnion (i j : Fin 3) : Obj :=
  ⟨(single i).val ∪ (single j).val, by
    change ({i} : Finset (Fin 3)) ∪ {j} ≠ Finset.univ
    rw [Finset.singleton_union]
    exact (by decide : ∀ a b : Fin 3, ({a, b} : Finset (Fin 3)) ≠ Finset.univ) i j⟩

/-- In Example 12.19 both chosen singletons map to their union. -/
theorem pair_union_upper (i j : Fin 3) :
    Nonempty (single i ⟶ pairUnion i j) ∧ Nonempty (single j ⟶ pairUnion i j) :=
  ⟨⟨homOfLE Finset.subset_union_left⟩, ⟨homOfLE Finset.subset_union_right⟩⟩

/-- The two legs from the empty set in Example 12.19 complete at their union. -/
theorem completes_pair (i j : Fin 3) : Completes {i, j} (pairUnion i j) := by
  apply (completes_iff _ _).mpr
  change ({i, j} : Finset (Fin 3)) ⊆ {i} ∪ {j}
  exact Finset.subset_of_eq (Finset.singleton_union i {j}).symm

/-- A common upper bound in Example 12.19 would contain all three labels. -/
theorem no_common_upper : ¬ ∃ T : Obj, ∀ i : Fin 3, Nonempty (single i ⟶ T) := by
  rintro ⟨T, h⟩
  apply T.property
  apply Finset.eq_univ_of_forall
  intro i
  obtain ⟨f⟩ := h i
  exact (show ({i} : Finset (Fin 3)) ⊆ T.val from leOfHom f) (Finset.mem_singleton_self i)

/-- In Example 12.19 no target completes the three specified legs together. -/
theorem not_completes_univ (T : Obj) : ¬ Completes Finset.univ T := by
  rintro ⟨_, h⟩
  apply no_common_upper
  refine ⟨T, fun i => ?_⟩
  obtain ⟨f, _⟩ := h i (Finset.mem_univ i)
  exact ⟨f⟩

end SHIGURE.Seven
