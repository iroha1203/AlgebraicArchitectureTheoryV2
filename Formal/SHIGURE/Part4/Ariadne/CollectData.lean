import Mathlib.Data.Set.Basic
import Mathlib.Data.List.Basic

/-! # Reading a cell by finite search in Theorem 11.7, step 5

## Implementation notes

Each value has a type indexed by the cell name. No default value is
needed when a name has no occurrence. This matters when the search
is performed on a proper intermediate region of the original cover.
-/

namespace SHIGURE.Ariadne.Collect
variable {I J : Type*} {A : I → Type*} (U : J → Set I)
  [∀ i, DecidablePred (· ∈ U i)] (v : ∀ i, ∀ d : U i, A d.val)

/-- Theorem 11.7, step 5. Inspect the supplied finite cover in order
until an occurrence of the requested name is reached. -/
def read (d : I) : List J → Option (A d)
  | [] => none
  | i :: l => if h : d ∈ U i then some (v i ⟨d, h⟩) else read d l

/-- Correctness lemma for steps 2 and 4. If all occurrences have the
same value and at least one occurs on the list, every order reads
that value. Repeated indices are harmless. -/
theorem read_eq (d : I) (l : List J) (a : A d)
    (cover : ∃ i ∈ l, d ∈ U i) (h : ∀ i (hi : d ∈ U i), v i ⟨d, hi⟩ = a) :
    read U v d l = some a := by
  induction l with
  | nil => simp at cover
  | cons i l ih =>
    rw [read]
    split
    · exact congrArg some (h i _)
    · rename_i hn
      obtain ⟨j, hj, hd⟩ := cover
      rcases List.mem_cons.mp hj with rfl | hl
      · exact (hn hd).elim
      · exact ih ⟨j, hl, hd⟩

/-- A failed search in step 5 records absence of the name in this
subfamily, even if it occurs elsewhere in the original presentation. -/
theorem read_none (d : I) (l : List J) :
    read U v d l = none ↔ ∀ i ∈ l, d ∉ U i := by
  induction l with
  | nil => simp [read]
  | cons i l ih =>
    by_cases hi : d ∈ U i <;> simp [read, hi, ih]

end SHIGURE.Ariadne.Collect
