import Formal.SHIGURE.Part6.OverwritePareto.Network.TwoEdges
import Mathlib.LinearAlgebra.Pi

/-! # Parallel translations in Example 21.29

## Implementation notes

Use the same unknown parameter on both loops. The face compares the
two operations directly. The calculation works over any commutative
ring, so specializing to the two-element field only affects the
observation-cost calculation.
-/

namespace SHIGURE.Ariadne.Overwrite.Parallel
open Quiver Network
open scoped SHIGURE.Ariadne.Overwrite
universe u
variable (R : Type u) [CommRing R]

/-- One face comparing the parallel edges. -/
abbrev cells := diagram (fun _ : Unit => pathF) (fun _ => pathG)

/-- Both reference translations equal the same unknown input. -/
def data : Primitives R R R cells where
  M _ := LinearEquiv.refl R R
  t₀ := 0
  T := LinearMap.pi fun _ => LinearMap.id
  c₀ := 0
  C := 0

/-- The two linear parts in this face agree. -/
theorem align (i : cells.F) :
    linearPart (data R).M (cells.left i) = linearPart (data R).M (cells.right i) :=
  identity_align R cells i

/-- There is one common unknown shift on the whole network. -/
theorem translations (v : R) (e : Edge Unit) : (data R).translations v e = v := zero_add v

/-- Both primitive operations act by adding the input. -/
theorem edge (v : R) (e : Edge Unit) (x : R) : (data R).edge v e x = x + v := by
  rw [Primitives.edge, translations]
  rfl

/-- The law after substitution equates exactly the two resulting shifts. -/
theorem laws_iff (K : Finset (Edge Unit)) (a : ↥K → R) (v : R) :
    (data R).Laws K a v ↔
      (data R).shiftsAfter K a v f = (data R).shiftsAfter K a v g := by
  change (∀ _ : Unit, ∀ x : R, (0 + 0) + (x + (data R).shiftsAfter K a v f) =
    x + (data R).shiftsAfter K a v g) ↔ _
  constructor
  · intro h
    simpa only [zero_add] using h () 0
  · intro h _ x
    rw [zero_add, zero_add, h]

/-- The empty designation retains the cancellation at every input. -/
theorem none_iff (a : ↥noneSet → R) (v : R) : (data R).Laws noneSet a v ↔ True := by
  rw [laws_iff, Primitives.shiftsAfter_out _ noneSet a v f (by decide),
    Primitives.shiftsAfter_out _ noneSet a v g (by decide), translations, translations]
  exact iff_true_intro rfl

/-- Writing just the first edge forces its chosen value to equal the input. -/
theorem first_iff (a : ↥first → R) (v : R) : (data R).Laws first a v ↔ a fv = v := by
  rw [laws_iff, Primitives.shiftsAfter_mem _ first a v f (by decide),
    Primitives.shiftsAfter_out _ first a v g (by decide), translations]
  exact Iff.rfl

/-- When both edges are written, the law depends only on the outputs. -/
theorem both_iff (a : ↥both → R) (v : R) : (data R).Laws both a v ↔ a fb = a gb := by
  rw [laws_iff, Primitives.shiftsAfter_mem _ both a v f (by decide),
    Primitives.shiftsAfter_mem _ both a v g (by decide)]
  exact Iff.rfl

/-- The first row of the table, for the generated equation. -/
theorem equation_none_iff (a : ↥noneSet → R) (v : R) :
    (data R).overwriteD noneSet a =
      (data R).overwriteBase noneSet + (data R).overwriteB noneSet v ↔ True :=
  ((data R).laws_iff noneSet (align R) a v).symm.trans (none_iff R a v)

/-- The middle row of the table, for the generated equation. -/
theorem equation_first_iff (a : ↥first → R) (v : R) :
    (data R).overwriteD first a =
      (data R).overwriteBase first + (data R).overwriteB first v ↔ a fv = v :=
  ((data R).laws_iff first (align R) a v).symm.trans (first_iff R a v)

/-- The final row of the table, for the generated equation. -/
theorem equation_both_iff (a : ↥both → R) (v : R) :
    (data R).overwriteD both a =
      (data R).overwriteBase both + (data R).overwriteB both v ↔ a fb = a gb :=
  ((data R).laws_iff both (align R) a v).symm.trans (both_iff R a v)

end SHIGURE.Ariadne.Overwrite.Parallel
