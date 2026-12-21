import Formal.SHIGURE.Part7.LocalReconstruction.NativeReconstruction
import Formal.SHIGURE.Part1.NameOnlyInterpretations
import Mathlib.Data.Fintype.EquivFin

/-! # Constants have a value slot as well as a total graph

## Implementation notes

A nullary total symbol is already a constant in the original signature.
On the natural numbers a finite list of graph queries can miss its value.
Use the same declaration and carrier both for actual models and for a
compatible family whose two ways of reading the constant disagree.
-/

namespace SHIGURE.Reconstruction.ConstantValues

open CategoryTheory

/-- No quantity symbols occur in this signature. -/
def signature : Signature where
  SortType := Unit
  Total := Unit
  Rel := Empty
  Partial := Empty
  Quantity := Empty
  totalArity _ := ⟨[], ()⟩
  relInputs := Empty.elim
  partialArity := Empty.elim
  quantityArity := Empty.elim

/-- Interpret the nullary total operation by the requested natural number. -/
def data (n : ℕ) : Structure signature where
  carrier _ := ℕ
  total _ _ := n
  relation i := nomatch i
  partialDomain i := nomatch i
  partialValue i := nomatch i
  quantity i := nomatch i

/-- The original native model with exactly one named constant. -/
def model (n : ℕ) : Model signature.emptyTheory :=
  ⟨data n, fun i => nomatch i⟩

/-- Reading a singleton and evaluating the recovered operation give exactly the same value. -/
theorem value_test (n : ℕ) :
    (LocalModel.read (model n)).tables.value (.constant () rfl Assignment.empty) = n ∧
    (LocalModel.read (model n)).assemble.obj.total () Assignment.empty = n :=
  ⟨rfl, Primitive.assemble_constant _ (Primitive.valid_read (data n)) () rfl _⟩

/-- Give every graph entry its true value for m, but use n in the singleton value slot. -/
def inconsistent (m n : ℕ) : Primitive (σ := signature) (data m).carrier :=
  Tables.read fun s => match s with
    | .total i x y => ULift.up ((data m).Graph (.total i) x y)
    | .constant _ _ _ => n
    | .domain p _ | .partialOp p _ _ => nomatch p
    | .relation r _ => nomatch r
    | .quantity q _ => nomatch q

/-- Restriction compatibility does not suffice if two readings of a constant disagree. -/
theorem valid_iff (m n : ℕ) : Primitive.Valid (inconsistent m n) ↔ m = n := by
  constructor
  · intro h
    exact ((data m).graph_total_iff () Assignment.empty n).mp
      (h.constant () rfl Assignment.empty)
  · rintro rfl
    have e : inconsistent m m = Primitive.read (data m) := by
      apply Tables.ext
      intro s
      cases s with
      | total | constant => rfl
      | domain p | partialOp p => nomatch p
      | relation r => nomatch r
      | quantity q => nomatch q
    rw [e]
    exact Primitive.valid_read _

/-- A consistent pair is accepted and an inconsistent one rejected. -/
theorem graph_test :
    Primitive.Valid (inconsistent 0 0) ∧ ¬ Primitive.Valid (inconsistent 0 1) :=
  ⟨(valid_iff _ _).mpr rfl, fun h => Nat.zero_ne_one ((valid_iff _ _).mp h)⟩

/-- The value slot separates two actual models missed by any finite set of output candidates. -/
theorem finite_queries (S : Finset ℕ) :
    ∃ m n : ℕ, (∀ y ∈ S,
      Primitive.graph (LocalModel.read (model m)).tables (.total ()) Assignment.empty y ↔
      Primitive.graph (LocalModel.read (model n)).tables (.total ()) Assignment.empty y) ∧
      (LocalModel.read (model m)).tables.value (.constant () rfl Assignment.empty) ≠
        (LocalModel.read (model n)).tables.value (.constant () rfl Assignment.empty) := by
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset S
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (insert m S)
  rw [Finset.mem_insert, not_or] at hn
  refine ⟨m, n, fun y hy => ?_, Ne.symm hn.1⟩
  change (data m).Graph (.total ()) Assignment.empty y ↔
    (data n).Graph (.total ()) Assignment.empty y
  rw [Structure.graph_total_iff, Structure.graph_total_iff]
  exact iff_of_false (ne_of_mem_of_not_mem hy hm).symm (ne_of_mem_of_not_mem hy hn.2).symm

/-- The fixed underlying identity can only extend when it preserves the two recorded values. -/
theorem identity_iff (m n : ℕ) :
    (∃ f : LocalModel.read (model m) ⟶ LocalModel.read (model n),
      ∀ k : ℕ, f.table.apply () k = k) ↔ m = n := by
  constructor
  · rintro ⟨f, h⟩
    have e : f.table.apply () m = n := f.constant () rfl Assignment.empty
    exact (h m).symm.trans e
  · rintro rfl
    exact ⟨𝟙 _, fun k => LocalModel.id_apply (LocalModel.read (model m)) () k⟩

end SHIGURE.Reconstruction.ConstantValues
