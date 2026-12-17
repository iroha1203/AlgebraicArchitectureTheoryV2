import Formal.SHIGURE.Part4.Ariadne.CollectData
import Mathlib.Data.List.OfFn
import Mathlib.Data.Set.Lattice
import Mathlib.Logic.Equiv.Defs

/-! # Supplying the finite list of all cover members in Theorem 11.7 -/

namespace SHIGURE.Ariadne.Collect
variable {I J : Type*} {A : I → Type*} (U : J → Set I)
  [∀ i, DecidablePred (· ∈ U i)] (v : ∀ i, ∀ d : U i, A d.val)

/-- Theorem 11.7, step 5. A numbering of the members provides a
complete list for the searches on both edges and vertices. -/
theorem complete {n : ℕ} (e : Fin n ≃ J) (i : J) : i ∈ List.ofFn e :=
  List.mem_ofFn.mpr (e.surjective i)

/-- Step 5. On a complete list of a subfamily, no value is returned
exactly outside its union. The same criterion applies to the empty
subfamily and to cells lying in other members of the original cover. -/
theorem absent (l : List J) (hl : ∀ i, i ∈ l) (d : I) :
    read U v d l = none ↔ d ∉ ⋃ i, U i := by
  rw [read_none, Set.mem_iUnion, not_exists]
  exact ⟨fun h i => h i (hl i), fun h i _ => h i⟩

end SHIGURE.Ariadne.Collect
