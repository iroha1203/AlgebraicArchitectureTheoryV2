import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentRules
import Mathlib.Data.Set.Finite.Basic

/-! # Finite supports in the filtered cover of Setting 13.1 -/

namespace SHIGURE.Fragments

universe u v

variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  {c : DeclarationCover U} [Preorder c.Index]

/-- In Setting 13.1, `Filtered.later` brings finitely many references together.
The set of references need not be closed under dependencies. For the empty set
we use the nonemptiness of the indexing preorder. -/
theorem Filtered.exists_piece_of_finite (h : Filtered c) {S : Set (Declaration P)}
    (hS : S.Finite) (hU : S ⊆ U.declarations) :
    ∃ i, S ⊆ (c.piece i).declarations := by
  revert hU
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    intro _
    obtain ⟨i⟩ := h.inhabited
    exact ⟨i, Set.empty_subset _⟩
  | @insert d S _ _ ih =>
    intro hU
    obtain ⟨hd, hS⟩ := Set.insert_subset_iff.mp hU
    obtain ⟨i, hi⟩ := c.covers hd
    obtain ⟨j, hj⟩ := ih hS
    obtain ⟨k, hik, hjk⟩ := h.later i j
    exact ⟨k, Set.insert_subset (h.mono hik hi) (Set.Subset.trans hj (h.mono hjk))⟩

/-- For the local tests of Theorem 13.2, finite support of each rule suffices
for `Rules.visible` under Setting 13.1. The witnessing stage can vary with the
rule, so the family itself can be infinite. -/
theorem Rules.visible_of_finite_support (R : Rules.{u,v} P) (h : Filtered c)
    (hfin : ∀ i, (R.support i).declarations.Finite) : R.visible c := by
  intro i hi
  exact h.exists_piece_of_finite (hfin i) hi

end SHIGURE.Fragments
