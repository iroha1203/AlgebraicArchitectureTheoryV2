import Formal.SHIGURE.Part6.OverwritePareto.Network.TwoEdges
import Mathlib.LinearAlgebra.Pi

/-! # The independent face equations of Example 21.33

## Implementation notes

The first operation starts at the identity, with a prescribed comparison
by minus one. The second operation adds the input and has the identity
comparison. Neither face uses the other edge. Hence a replacement of the
first operation has no effect on the second obstruction.
-/

namespace SHIGURE.Ariadne.Overwrite.Independent
open Quiver Network
open scoped SHIGURE.Ariadne.Overwrite
universe u
variable (R : Type u) [CommRing R]

/-- Two faces, comparing the two different loops with the empty path. -/
abbrev cells := diagram (fun i : Bool => if i then pathG else pathF) (fun _ => .nil)

/-- The unknown translation occurs only on the second edge. -/
def data : Primitives R R R cells where
  M _ := LinearEquiv.refl R R
  t₀ := 0
  T := LinearMap.single R (fun _ => R) g
  c₀ := fun i : Bool => if i then 0 else -1
  C := 0

/-- Both primitive matrices and the two empty products are the identity. -/
theorem align (i : cells.F) :
    linearPart (data R).M (cells.left i) = linearPart (data R).M (cells.right i) :=
  identity_align R cells i

/-- The first edge has zero shift before any replacement. -/
theorem initial_f (v : R) : (data R).translations v f = 0 := by
  change 0 + (Pi.single g v : Edge Unit → R) f = 0
  rw [Pi.single_eq_of_ne f_ne_g, zero_add]

/-- The input is exactly the shift of the second edge. -/
theorem initial_g (v : R) : (data R).translations v g = v := by
  change 0 + (Pi.single g v : Edge Unit → R) g = v
  rw [Pi.single_eq_same, zero_add]

/-- The two primitive laws require the first resulting translation to
equal one and the second to vanish. -/
theorem laws_iff (K : Finset (Edge Unit)) (a : ↥K → R) (v : R) :
    (data R).Laws K a v ↔
      (data R).shiftsAfter K a v f = 1 ∧ (data R).shiftsAfter K a v g = 0 := by
  constructor
  · intro h
    have hf := h false 0
    have hg := h true 0
    change (-1 + 0) + (0 + (data R).shiftsAfter K a v f) = 0 at hf
    change (0 + 0) + (0 + (data R).shiftsAfter K a v g) = 0 at hg
    rw [add_zero, zero_add, add_comm, ← sub_eq_add_neg, sub_eq_zero] at hf
    exact ⟨hf, by simpa only [zero_add] using hg⟩
  · rintro ⟨hf,hg⟩ i x
    change Bool at i
    cases i with
    | false =>
      change (-1 + 0) + (x + (data R).shiftsAfter K a v f) = x
      rw [add_zero, hf, add_left_comm, neg_add_cancel, add_zero]
    | true =>
      change (0 + 0) + (x + (data R).shiftsAfter K a v g) = x
      rw [zero_add, zero_add, hg, add_zero]

/-- Empty permissions give an inconsistent first face over any nontrivial ring. -/
theorem none_iff (a : ↥noneSet → R) (v : R) :
    (data R).Laws noneSet a v ↔ (0 : R) = 1 ∧ v = 0 := by
  rw [laws_iff, Primitives.shiftsAfter_out _ noneSet a v f (by decide),
    Primitives.shiftsAfter_out _ noneSet a v g (by decide), initial_f, initial_g]

/-- The only new replacement works exactly at zero with its first value one. -/
theorem first_iff (a : ↥first → R) (v : R) :
    (data R).Laws first a v ↔ a fv = 1 ∧ v = 0 := by
  rw [laws_iff, Primitives.shiftsAfter_mem _ first a v f (by decide),
    Primitives.shiftsAfter_out _ first a v g (by decide), initial_g]
  exact Iff.rfl

/-- Every designation in the increased scope must solve the unchanged second face. -/
theorem subset_iff {K : Finset (Edge Unit)} (h : K ⊆ first) (a : ↥K → R) (v : R) :
    (data R).Laws K a v ↔
      (if he : f ∈ K then a ⟨f,he⟩ else 0) = 1 ∧ v = 0 := by
  have hg : g ∉ K := fun hg => (show g ∉ first by decide) (h hg)
  rw [laws_iff, Primitives.shiftsAfter_out _ K a v g hg, initial_g]
  by_cases hf : f ∈ K
  · rw [dif_pos hf, Primitives.shiftsAfter_mem _ K a v f hf]
  · rw [dif_neg hf, Primitives.shiftsAfter_out _ K a v f hf, initial_f]

/-- With no written edge the computed system requires zero to equal one. -/
theorem equation_none_iff (a : ↥noneSet → R) (v : R) :
    (data R).overwriteD noneSet a =
      (data R).overwriteBase noneSet + (data R).overwriteB noneSet v ↔
      (0 : R) = 1 ∧ v = 0 :=
  ((data R).laws_iff noneSet (align R) a v).symm.trans (none_iff R a v)

/-- With the first edge written the system is exactly the two stated equations. -/
theorem equation_first_iff (a : ↥first → R) (v : R) :
    (data R).overwriteD first a =
      (data R).overwriteBase first + (data R).overwriteB first v ↔
      a fv = 1 ∧ v = 0 :=
  ((data R).laws_iff first (align R) a v).symm.trans (first_iff R a v)

end SHIGURE.Ariadne.Overwrite.Independent
