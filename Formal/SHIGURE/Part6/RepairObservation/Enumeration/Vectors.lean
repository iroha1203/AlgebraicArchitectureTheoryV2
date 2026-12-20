import Mathlib.Data.Fin.Tuple.Basic

/-! # Enumerating all finite coordinate vectors

## Implementation notes

The direct finite-field method after Proposition 21.9 starts with
an actual list of field elements. Cartesian products via `Fin.cons`
enumerate all input and correction vectors. Filtering a list uses
proof-carrying rows, so the subsequent algorithm works on the very
same fiber as the linear-algebraic sufficiency tests.
-/

namespace SHIGURE.Query.Enumeration

universe u v
variable {K : Type u} {U : Type v}

/-- Proposition 21.9(5). Enumerate every vector, including the unique
vector with zero coordinates. -/
def vectors (field : List K) : (n : ℕ) → List (Fin n → K)
  | 0 => [Fin.elim0]
  | n + 1 => field.flatMap fun a => (vectors field n).map (Fin.cons a)

/-- Every tuple occurs if every scalar occurs in the field table. -/
theorem mem_vectors {field : List K} (all : ∀ a, a ∈ field) (n : ℕ)
    (v : Fin n → K) : v ∈ vectors field n := by
  induction n with
  | zero =>
    rw [vectors, List.mem_singleton]
    exact funext fun i => Fin.elim0 i
  | succ n ih =>
    rw [vectors, List.mem_flatMap]
    exact ⟨v 0, all _, List.mem_map.mpr ⟨Fin.tail v, ih _, Fin.cons_self_tail v⟩⟩

/-- Proposition 21.9(5). Retain exactly rows satisfying the known information. -/
def filterRows (us : List U) (p : U → Prop) [DecidablePred p] : List {x // p x} :=
  us.filterMap fun x => if h : p x then some ⟨x, h⟩ else none

/-- Every actually permitted input vector occurs in the filtered table. -/
theorem mem_filterRows {us : List U} (all : ∀ x, x ∈ us) (p : U → Prop)
    [DecidablePred p] (x : {x // p x}) : x ∈ filterRows us p :=
  List.mem_filterMap.mpr ⟨x.val, all _, dif_pos x.property⟩

/-- Proposition 21.9(5). Include the impossible answer as a real candidate. -/
def withFailure (us : List U) : List (Option U) :=
  none :: us.map some

/-- The output list contains the failure label and every concrete correction. -/
theorem mem_withFailure {us : List U} (all : ∀ x, x ∈ us) :
    ∀ x, x ∈ withFailure us
  | none => List.mem_cons_self
  | some x => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x, all x, rfl⟩)

end SHIGURE.Query.Enumeration
