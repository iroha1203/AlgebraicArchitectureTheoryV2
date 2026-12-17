import Mathlib.Order.Fin.Basic
import Mathlib.Data.Set.Lattice
import Mathlib.CategoryTheory.Category.Preorder

/-! # The intersection diagram of the inclusion cover in Section 12.4

## Implementation notes

The covered region is the union of the given sets. We use actual subsets
as objects, so different lists giving the same intersection do not create
extra objects. The diagram uses nonempty families of indices, even when
the corresponding intersection is empty. Finiteness of the cover is only
needed when enumerating the diagram and bounding the degrees.
 -/

noncomputable section
namespace SHIGURE.Cech
open CategoryTheory Opposite
universe u v w t
variable {I : Type u} [LinearOrder I] {X : Type v} (U : I → Set X)

/-- The covered region, including the case of an empty family. -/
def whole : Set X := ⋃ i, U i

/-- The poset of regions in the intersection diagram of Theorem 12.6. -/
abbrev Region :=
  {A : Set X // ∃ S : Set I, S.Nonempty ∧ A = ⋂ i ∈ S, U i}

/-- A cover member as a region of the diagram. -/
def piece (i : I) : Region U :=
  ⟨U i, {i}, Set.singleton_nonempty i, by simp⟩

/-- All the ordered indices of a degree n component. -/
abbrev Simplex (I : Type u) [LinearOrder I] (n : ℕ) := Fin (n+1) ↪o I

variable {n : ℕ}

/-- The actual intersection attached to an ordered tuple. -/
def overlap (s : Simplex I n) : Region U :=
  ⟨{x | ∀ i, x ∈ U (s i)}, Set.range s, Set.range_nonempty _, by ext x; simp⟩

/-- Membership in an ordered intersection tests every selected member. -/
theorem mem_overlap (s : Simplex I n) (x : X) :
    x ∈ (overlap U s).val ↔ ∀ i, x ∈ U (s i) := Iff.rfl

/-- Containment in any selected cover member. -/
theorem overlap_le (s : Simplex I n) (i : Fin (n+1)) :
    overlap U s ≤ piece U (s i) :=
  fun _ h => h i

omit [LinearOrder I] in
/-- Every region lies in the union regardless of the presentation chosen. -/
theorem subset_whole (A : Region U) : A.val ⊆ whole U := by
  obtain ⟨A,S,⟨i,hi⟩,rfl⟩ := A
  intro x hx
  exact Set.mem_iUnion.mpr ⟨i,Set.mem_iInter₂.mp hx i hi⟩

end SHIGURE.Cech
