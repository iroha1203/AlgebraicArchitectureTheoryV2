import Formal.SHIGURE.Part4.Ariadne.SymbolicFiberExample
import Formal.SHIGURE.Part4.Ariadne.BlocksFinite
import Formal.SHIGURE.Part4.Ariadne.SymbolicFiberInverse
import Formal.SHIGURE.Part4.Ariadne.SymbolicFiberSlice

/-! # Admissible and impossible fibers for the two fixed loops in Theorem 11.11 -/

noncomputable section
namespace SHIGURE.Ariadne.Symbolic
open Blocks Fiber ReferenceExample
universe o
variable (k : Type o) [Field k]

/-- Generate the section from the fixed two-loop presentation. -/
def frozen_section : Blocks.Section (k := k)
    (X := Partition.Private k frozen ∅ (Closed.whole CellExample.cells)
      (selection (Multiplicative k)))
    (V := Space.C2 k frozen.P (Closed.whole CellExample.cells)
      (selection (Multiplicative k))) (frozenSystem k 0).D := by
  letI := scalar_finite k
  exact finiteSection k (scalar_linear k) frozen ∅ (Closed.whole CellExample.cells)
    (frame (1 : Multiplicative k)) (fun _ h => False.elim h) CellExample.cells_isFinite

/-- The two comparisons give opposite tests on the very same object.
There is no object over the comparison by one, for this section. -/
theorem frozen_layers :
    (∃ a, over (frozenSystem k 0) LinearMap.id (frozen_section k) (frozenSystem k 0).r a ∧
      ¬ over (frozenSystem k 0) LinearMap.id (frozen_section k) (frozenSystem k 1).r a) ∧
    IsEmpty (Layer (frozenSystem k 0) LinearMap.id (frozen_section k) (frozenSystem k 1).r) := by
  have no (a : Object (generate (frozenSystem k 0) LinearMap.id) (frozen_section k))
      (h : over (frozenSystem k 0) LinearMap.id (frozen_section k) (frozenSystem k 1).r a) :
      False := by
    apply one_ne_zero (α := k)
    apply (frozen_fiber k 1).mp
    refine ⟨a.point.1.val.1, ?_⟩
    change a.point.1.val.2 = _ at h
    rw [← h]
    exact a.point.1.property
  obtain ⟨z, hz⟩ := (frozen_fiber k 0).mpr rfl
  exact ⟨⟨⟨⟨⟨_, hz⟩, 0⟩⟩, rfl, no _⟩, ⟨fun a => no a.obj a.property⟩⟩

/-- An empty admissible parameter set gives no solutions even
though the unrestricted generated relation is inhabited. -/
theorem empty_parameters :
    IsEmpty {a : Fiber.Solution (generate (frozenSystem k 0) LinearMap.id) //
      a.val.2.2 ∈ (∅ : Set _)} ∧
      Nonempty (Fiber.Solution (generate (frozenSystem k 0) LinearMap.id)) := by
  obtain ⟨a⟩ := (solvable_iff (frozenSystem k 0) LinearMap.id
    (frozenSystem k 0).r).mpr ((frozen_fiber k 0).mpr rfl)
  exact ⟨⟨fun x => x.property⟩, ⟨place _ _ _ a⟩⟩

end SHIGURE.Ariadne.Symbolic
