import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card

/-! # The seven-object category of Example 12.19

## Implementation notes

The objects are proper finite subsets of three labels. The preorder
category supplies the actual arrows, including the ones with empty
source. We keep the empty set as a distinguished object since the
problem concerns extensions of the specified three-arrow diagram.
-/

namespace SHIGURE.Seven
open CategoryTheory

/-- The full subposet obtained by deleting just the top element. -/
abbrev Obj := {s : Finset (Fin 3) // s ≠ Finset.univ}

/-- The empty subset, the specified starting object. -/
def start : Obj := ⟨∅, by decide⟩

/-- The three distinguished targets. -/
def single (i : Fin 3) : Obj := ⟨{i}, (by decide : ∀ j : Fin 3,
  ({j} : Finset (Fin 3)) ≠ Finset.univ) i⟩

/-- The chosen diagram of three arrows with common source. -/
def leg (i : Fin 3) : start ⟶ single i := homOfLE (Finset.empty_subset _)

/-- Exactly seven objects remain after the deletion. -/
theorem count : Fintype.card Obj = 7 := by decide

/-- Every automorphism of every object is the identity. -/
theorem trivial (T : Obj) (f : Aut T) : f = 1 := Aut.ext (Subsingleton.elim _ _)

/-- Existence of a commuting completion with a specified target. -/
def Completes (s : Finset (Fin 3)) (T : Obj) : Prop :=
  ∃ e : start ⟶ T, ∀ i ∈ s, ∃ f : single i ⟶ T, leg i ≫ f = e

/-- In this category the completion condition is just containment. -/
theorem completes_iff (s : Finset (Fin 3)) (T : Obj) : Completes s T ↔ s ⊆ T.val := by
  constructor
  · rintro ⟨_,h⟩ i hi
    obtain ⟨f,_⟩ := h i hi
    exact (show ({i} : Finset (Fin 3)) ⊆ T.val from leOfHom f) (Finset.mem_singleton_self _)
  · exact fun h => ⟨homOfLE (Finset.empty_subset _),fun i hi =>
      ⟨homOfLE (Finset.singleton_subset_iff.mpr (h hi)), Subsingleton.elim _ _⟩⟩

end SHIGURE.Seven
