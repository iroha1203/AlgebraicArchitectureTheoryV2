import Formal.SHIGURE.Part6.PartialPresentations.AffineDeletion

/-! # Two conflicting values of a quantity over a field or the integers

## Implementation notes

The only quantity is nullary and its output is itself the primitive
coordinate. Two records on the same output give the equations x = 0
and x = 1. Deleting a record therefore deletes exactly one equation.
-/

namespace SHIGURE.Observation.RowExample

open Smith Matrix

/-- A nullary quantity on a single sort. -/
abbrev sig : Signature.{0} where
  SortType := Unit
  Total := Empty
  Partial := Empty
  Rel := Empty
  Quantity := Unit
  totalArity := Empty.elim
  partialArity := Empty.elim
  relInputs := Empty.elim
  quantityArity := fun _ => ⟨[], ()⟩

variable (R : Type) [CommRing R]

/-- The sort is the coefficient ring, with no additional slots. -/
abbrev frame : Frame sig := ⟨fun _ => R, Set.univ, Empty, Empty.elim⟩

/-- Decode a scalar as the measured quantity. -/
def world (r : R) : World (frame R) where
  total := fun i => nomatch i
  partialOp := fun i => nomatch i
  relation := fun i => nomatch i
  quantity := fun _ _ => r
  slot := fun i => nomatch i

/-- The first record prescribes zero, the second one. -/
def target (i : Fin 2) : R := if i = 0 then 0 else 1

/-- Two observations of the same output. -/
def data : Family (frame R) (Fin 2) :=
  ⟨Set.univ, fun i => .output (.quantity ()) .empty (.known (target R i))⟩

/-- Equation (18.1) with no restriction on the initial parameter. -/
def system : Smith.System R 2 1 1 :=
  ⟨0, 1, Matrix.of fun _ _ => 1, target R⟩

/-- The background alone admits every primitive coordinate. -/
theorem free (x : Fin 1 → R) : (restrictRows (system R) some ∅).Admits x := by
  rw [restrictRows_iff]
  refine ⟨⟨x, ?_⟩, by simp, by simp⟩
  change x = 0 + (1 : Mat R 1 1) *ᵥ x
  rw [Matrix.one_mulVec, zero_add]

/-- Coordinates and reconstruction before imposing the two values. -/
def base : Affine ((data R).select ∅) (restrictRows (system R) some ∅) where
  coord := fun w _ => w.quantity () .empty
  sound := fun _ _ => free R _
  decode := fun x _ => ⟨world R (x 0), by rw [Family.select_empty]; exact Set.mem_univ _⟩
  recover := by
    intro x _
    funext i
    exact congrArg x (Subsingleton.elim 0 i)

/-- Matching the record really reads the original quantity. -/
theorem matches_iff (w : World (frame R)) (i) :
    Entry.Matches w ((data R).entry i) ↔ w.quantity () .empty = target R i :=
  w.model.graph_quantity_iff _ _ _

/-- A single encoding works simultaneously for both removals. -/
def encoding : RowEncoding (data R) (system R) some where
  base := base R
  record := by
    intro w _ i
    rw [matches_iff]
    change _ ↔ ∀ j, some j = some i →
      ((Matrix.of fun (_ : Fin 2) (_ : Fin 1) => (1 : R)) *ᵥ
        (fun _ => w.quantity () .empty)) j = target R j
    simp [Matrix.mulVec, dotProduct]

/-- Simultaneous matching would identify zero and one. -/
theorem inconsistent [Nontrivial R] :
    ¬ ((data R).select [0, 1].toFinset).Comp.Nonempty := by
  rintro ⟨w, hw⟩
  have h := ((data R).mem_select _ _ |>.mp hw).2
  have h0 : w.quantity () .empty = 0 := (matches_iff R w 0).mp (h 0 (by decide))
  have h1 : w.quantity () .empty = 1 := (matches_iff R w 1).mp (h 1 (by decide))
  exact zero_ne_one (h0.symm.trans h1)

/-- A single reading is consistent, with the indicated actual structure. -/
theorem single (i : Fin 2) :
    world R (target R i) ∈ ((data R).select {i}).Comp := by
  rw [Family.mem_select]
  refine ⟨Set.mem_univ _, fun j hj => ?_⟩
  rw [Finset.mem_singleton.mp hj, matches_iff]
  rfl

/-- Both labels survive the affine algorithm, independently of the reduction strategy. -/
theorem both [IsDomain R] [DecidableEq R] (D : Strategy R) :
    ((encoding R).minimize D [0, 1] (inconsistent R)).2.core = {0, 1} := by
  let s := ((encoding R).minimize D [0, 1] (inconsistent R)).2.core
  have h := ((encoding R).minimal D [0, 1] (inconsistent R)).2.1
  have keep (i : Fin 2) : i ∈ s := by
    by_contra hi
    have sub : s ⊆ {1 - i} := by
      intro j hj
      have he : ∀ a b : Fin 2, a ≠ b → a = 1 - b := by decide
      exact Finset.mem_singleton.mpr (he j i fun e => hi (e ▸ hj))
    exact h ⟨_, (data R).antitone sub (single R _)⟩
  exact Finset.Subset.antisymm ((encoding R).minimal D [0, 1] (inconsistent R)).1
    (fun i _ => keep i)

/-- Integer specialization using the pivot reduction of Lemma 21.24. -/
theorem both_integer :
    ((encoding ℤ).minimize integerStrategy [0, 1] (inconsistent ℤ)).2.core = {0, 1} :=
  both ℤ integerStrategy

/-- Field specialization using elimination with unit pivots. -/
theorem both_field (K : Type) [Field K] [DecidableEq K] :
    ((encoding K).minimize (fieldStrategy K) [0, 1] (inconsistent K)).2.core = {0, 1} :=
  both K (fieldStrategy K)

end SHIGURE.Observation.RowExample
