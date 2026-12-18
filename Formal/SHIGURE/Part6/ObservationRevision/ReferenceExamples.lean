import Formal.SHIGURE.Part6.ObservationRevision.PrimitiveSupports

/-! # Why all potential targets belong to a support (Setting 19.3)

## Implementation notes

The coordinate at zero selects a natural number. Target n is stored
at n+1. No fixed finite list of entries can cover the test at all
possible selector values. A second example ties every positive index
to the value at zero using a common slot.
-/

namespace SHIGURE.Observation.Revision

/-- A selector ranging over infinitely many entries. -/
def lookupOne : Constraint (fun _ : ℕ => ℕ) :=
  Constraint.reference 0 id Nat.succ (fun _ n => n = 1)

/-- When the selector is n, the test reads exactly entry n+1. -/
theorem lookupOne_iff (x : ℕ → ℕ) : lookupOne.test x ↔ x (x 0 + 1) = 1 := Iff.rfl

/-- Every target can change the result while all other entries stay fixed. -/
theorem target_required {S} (h : DependsOn lookupOne.test S) (n : ℕ) : n + 1 ∈ S := by
  by_contra hn
  let x (i : ℕ) := if i = 0 then n else 0
  let y (i : ℕ) := if i = n + 1 then 1 else x i
  have he := h (x := x) (y := y) fun i hi => (if_neg (show i ≠ n + 1 from fun e => hn (e ▸ hi))).symm
  have hx : ¬ lookupOne.test x := by simp [lookupOne_iff, x]
  have hy : lookupOne.test y := by simp [lookupOne_iff, y, x]
  exact hx (he.mpr hy)

/-- The selector and all candidate targets together suffice. -/
theorem lookup_support : DependsOn lookupOne.test (insert 0 (Set.range Nat.succ)) :=
  Constraint.reference_local (X := fun _ : ℕ => ℕ) 0 id Nat.succ (fun _ n => n = 1)

/-- Keeping only the selector and the target for selector zero loses locality. -/
theorem first_target_insufficient : ¬ DependsOn lookupOne.test {0, 1} := by
  intro h
  have := target_required h 1
  simp at this

/-- Infinitely many occurrences of the same name. -/
def shared : Constraint (fun _ : ℕ => ℕ) :=
  Constraint.sharedSlot 0 Nat.succ (fun _ => id)

/-- The common assignment works, but independently numbering the occurrences fails. -/
theorem shared_examples : shared.test (fun _ => 0) ∧ ¬ shared.test id :=
  ⟨fun _ => rfl, fun h => Nat.one_ne_zero (h 0)⟩

/-- With two simultaneous positive bits the graph has an output but fails uniqueness. -/
theorem graph_checks :
    (Constraint.graphTotal (X := fun _ : Bool => Bool) id (fun _ b => b = true)).test
      (fun _ => true) ∧
    ¬ (Constraint.graphUnique (X := fun _ : Bool => Bool) id (fun _ b => b = true)
      false true).test (fun _ => true) :=
  ⟨⟨true, rfl⟩, fun h => Bool.false_ne_true (h rfl rfl)⟩

end SHIGURE.Observation.Revision
