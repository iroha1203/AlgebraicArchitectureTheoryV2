import Formal.SHIGURE.Part7.LocalReconstruction.FiniteTables
import Formal.SHIGURE.Part1.Models

/-! # Forward preservation and a missing output in Construction 22.1

## Implementation notes

One signature retains all four symbol families. The identity of the
two-point carrier goes only one way when relation and domain membership
are enlarged. A second map actually identifies states. These examples
separate forward preservation from existence of an inverse graph.
-/

namespace SHIGURE.Reconstruction.GraphExamples

/-- Unary operation, relation, partial operation and a named constant as a nullary quantity. -/
def signature : Signature where
  SortType := Unit
  Total := Unit
  Rel := Unit
  Partial := Unit
  Quantity := Unit
  totalArity _ := ⟨[()], ()⟩
  relInputs _ := [()]
  partialArity _ := ⟨[()], ()⟩
  quantityArity _ := ⟨[], ()⟩

/-- Both readings satisfy the equation requiring the unary operation to be the identity. -/
def theory : Theory :=
  ⟨signature, Unit, fun _ => Law.equality (Γ := [()]) (s := ())
    (.app (.total ()) (fun i => .var i)) (.var .here)⟩

/-- Enlarge a relation and the domain of a partial identity simultaneously. -/
def data (full : Bool) : Structure signature where
  carrier _ := Bool
  total _ x := x.head
  relation _ := {x | full = true ∨ x.head = false}
  partialDomain _ := {x | full = true ∨ x.head = false}
  partialValue _ x := x.val.head
  quantity _ _ := false

/-- This gives actual Part 1 models on the same nontrivial carrier. -/
def model (full : Bool) : Model theory :=
  ⟨data full, fun _ => (Law.holds_equality_iff _ _ _).mpr fun x =>
    ⟨x.head, ⟨x, fun _ => rfl, (Structure.graph_total_iff _ _ _ _).mpr rfl⟩, rfl⟩⟩

/-- A noninjective native map into the larger model, preserving the named constant. -/
def collapse : StructureMap (data false) (data true) where
  onSort _ _ := false
  total_comm _ _ := rfl
  relation_mem _ _ _ := .inl rfl
  partial_mem _ _ _ := .inl rfl
  partial_comm _ _ := rfl
  quantity_comm _ _ := rfl

/-- Reading all the finite graphs retains this noninvertible map and both of its equal outputs. -/
theorem collapse_read :
    (MapTable.read collapse.onSort).apply = collapse.onSort ∧
      ¬ Function.Injective ((MapTable.read collapse.onSort).apply ()) := by
  have h := (MapTable.equiv _ _).left_inv collapse.onSort
  change (MapTable.read collapse.onSort).apply = collapse.onSort at h
  rw [h]
  exact ⟨rfl, fun inj => Bool.false_ne_true (inj (a₁ := false) (a₂ := true) rfl)⟩

/-- A compatible family with the true input omitted, on exactly the same two carriers. -/
def missing : Tables (fun _ : GraphSlot (data false).carrier (data true).carrier => Prop) :=
  Tables.read fun s => s.2.1 = false ∧ s.2.2 = false

/-- Restrictions alone do not force totality, even on a two-point carrier. -/
theorem missing_not_total :
    ¬ GraphPresentation.IsTotal (fun x y => missing.value ⟨(), x, y⟩) := by
  intro h
  obtain ⟨_, bad, _⟩ := h.2 true
  cases bad

/-- The reverse identity would take a domain member outside the smaller domain. -/
theorem reverse_identity_fails :
    ¬ ∃ f : StructureMap (data true) (data false), ∀ x, f.onSort () x = x := by
  rintro ⟨f, hf⟩
  have h := f.partial_mem () (Assignment.cons true Assignment.empty) (.inl rfl)
  change false = true ∨ f.onSort () true = false at h
  rw [hf] at h
  exact h.elim Bool.false_ne_true (Ne.symm Bool.false_ne_true)

end SHIGURE.Reconstruction.GraphExamples
