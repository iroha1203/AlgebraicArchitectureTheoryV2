import Formal.SHIGURE.Part7.LocalReconstruction.GeometryRows
import Mathlib.Data.Set.Finite.Basic

/-! # Source, extraction and finite Atom families (Example 22.2b)

## Implementation notes

The type names of the source and Atoms are arbitrary and remain visible.
A source may have any number of Atoms. The selected family has its own
membership queries, tested against extraction at the normalized point.
Finiteness is imposed on the set of all positive answers. For composition
and object formation we index by all finite subsets, using the proved
equivalence with finite membership predicates below.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.Geometry

/-- Unconstrained primitive entries of the first layer. -/
structure Base (S A : Type u) where
  /-- The chosen source. -/
  point : S
  /-- Normalization on every source. -/
  normalize : S → S
  /-- Extraction tested on a source and an Atom. -/
  extract : S × A → Prop
  /-- Membership of the selected family. -/
  member : A → Prop

namespace Base

variable {S A : Type u}

/-- The extracted family must be finite as a whole. -/
def Valid (b : Base S A) : Prop :=
  (∀ a, b.member a ↔ b.extract (b.normalize b.point, a)) ∧
    Set.Finite {a | b.member a}

/-- All the primitive rows, before imposing the two tests. -/
def entries (S A : Type u) : Rows (Base S A) :=
  ((Rows.point S).pair ((Rows.graph S S).pair
    ((Rows.entries fun _ : S × A => Prop).pair (Rows.entries fun _ : A => Prop)))).pack
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
      invFun := fun b => (b.point, b.normalize, b.extract, b.member)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The two tests see only the singleton answers of the primitive tables. -/
def rows (S A : Type u) : Rows {b : Base S A // b.Valid} := (entries S A).check Valid

/-- All finite membership predicates are represented by precisely one finite subset. -/
def finiteFamilies (A : Type u) : {s : Set A // s.Finite} ≃ Finset A where
  toFun f := f.property.toFinset
  invFun t := ⟨t, t.finite_toSet⟩
  left_inv f := Subtype.ext f.property.coe_toFinset
  right_inv _ := Finset.ext fun _ => Set.Finite.mem_toFinset _

/-- The actual input to the operation of object formation. -/
def selected (b : {b : Base S A // b.Valid}) : Finset A :=
  finiteFamilies A ⟨{a | b.val.member a}, b.property.2⟩

/-- In every finite query the recovered family answers the original membership bit. -/
theorem mem_selected (t : (rows S A).Data) (a : A) (D : Finset A) (ha : a ∈ D) :
    a ∈ selected ((rows S A).assemble t) ↔ t.val.2.2.2.entry D a ha := by
  rw [← Tables.value_eq]
  exact Set.Finite.mem_toFinset _

/-- A singleton source with any finite or infinite Atom type can select the empty family. -/
def empty (A : Type u) : Base (ULift.{u} Unit) A :=
  ⟨⟨()⟩, id, fun _ => False, fun _ => False⟩

/-- The empty family passes both tests. -/
theorem empty_valid (A : Type u) : (empty A).Valid :=
  ⟨fun _ => Iff.rfl, Set.finite_empty⟩

/-- On the same singleton source one may select all natural-number Atoms. -/
def unbounded : Base (ULift Unit) ℕ :=
  ⟨⟨()⟩, id, fun _ => True, fun _ => True⟩

/-- Finiteness of each query alone fails the test on the recovered whole family. -/
theorem unbounded_invalid :
    ¬ Valid ((entries _ _).assemble ((entries _ _).assemble.symm unbounded)) := by
  rw [Equiv.apply_symm_apply]
  exact fun h => Set.infinite_univ h.2

end Base

end SHIGURE.Reconstruction.Geometry
