import Formal.SHIGURE.Part6.LocalVisibilityGluing.Supplement.Greedy
import Mathlib.Order.Minimal

/-! # Inclusion-minimal completion by repeated deletion

Theorem 20.25 for an arbitrary finite selection test.

## Implementation notes

Minimality is among all sufficient subsets. For a monotone predicate
on finite sets this is equivalent to every single deletion failing.
The initial selection is obtained from the full input label table.
-/

namespace SHIGURE.LocalVisibility.Supplement

universe j
variable {J : Type j} [DecidableEq J] (P : Finset J → Prop) (test : DecidablePred P)

/-- For a monotone test, failure of each single deletion is equivalent
to failure of every proper subset of a passing candidate. -/
theorem minimal_iff_erase (mono : Monotone P) (s : Finset J) :
    Minimal P s ↔ P s ∧ ∀ j ∈ s, ¬ P (s.erase j) := by
  rw [minimal_iff_forall_lt]
  constructor
  · exact fun ⟨hs, h⟩ => ⟨hs, fun _ hj => h (Finset.erase_ssubset hj)⟩
  · rintro ⟨hs, h⟩
    refine ⟨hs, fun t ht hp => ?_⟩
    obtain ⟨j, hj, hsub⟩ := Finset.ssubset_iff_exists_subset_erase.mp ht
    exact h j hj (mono hsub hp)

/-- The deletion pass produces an inclusion-minimal passing subset of
any passing initial choice visited by the list. -/
theorem prune_minimal (mono : Monotone P) (js : List J) (s : Finset J) (hs : P s)
    (visit : ∀ j ∈ s, j ∈ js) : Minimal P (prune P test js s) :=
  (minimal_iff_erase P mono _).mpr
    ⟨prune_passes P test js s hs, fun j hj => prune_essential P test mono js s j
      (visit j (prune_subset P test js s hj)) hj⟩

/-- Theorem 20.25. Start with all listed candidates, and remove each
one if sufficient readings remain. -/
def byDeletion (js : List J) : Finset J := prune P test js js.toFinset

/-- A successful full-set test yields an inclusion-minimal completion
via repeated deletion, independently of any prices. -/
theorem byDeletion_minimal (mono : Monotone P) (js : List J) (h : P js.toFinset) :
    Minimal P (byDeletion P test js) :=
  prune_minimal P test mono js _ h fun _ hj => List.mem_toFinset.mp hj

end SHIGURE.LocalVisibility.Supplement
