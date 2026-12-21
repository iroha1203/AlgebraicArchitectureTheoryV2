import Formal.SHIGURE.Part1.Signature
import Mathlib.Data.Finset.Basic

/-! # Compatible finite tables and relational composition (Construction 22.1)

## Implementation notes

The index can range over all inputs of all operations, even at different
test algebras. The value family allows quantities to share a finite table
with membership bits. The only compatibility imposed at this stage is
restriction. A family has no chosen global section. Reading singletons
constructs that section, including for infinite index types.
-/

universe u v w z

namespace SHIGURE.Reconstruction

/-- Construction 22.1. A value in each slot of each finite table, stable under restriction. -/
structure Tables {I : Type u} (V : I → Type v) where
  /-- A table may be empty and may mix several kinds of slots. -/
  entry : (F : Finset I) → (i : I) → i ∈ F → V i
  /-- Two nested tables agree on the smaller one. -/
  restrict : ∀ {F G : Finset I} (h : F ⊆ G) (i : I) (hi : i ∈ F),
    entry F i hi = entry G i (h hi)

namespace Tables

variable {I : Type u} {V : I → Type v}

/-- Read just the singleton table for the given slot. -/
def value (a : Tables V) (i : I) : V i := a.entry {i} i (Finset.mem_singleton_self i)

/-- Restriction to a singleton recovers the value at every occurrence of a slot. -/
theorem value_eq (a : Tables V) (F : Finset I) (i : I) (h : i ∈ F) :
    a.value i = a.entry F i h :=
  a.restrict (Finset.singleton_subset_iff.mpr h) i (Finset.mem_singleton_self i)

/-- Equality of singleton readings detects equality on all finite tables. -/
@[ext] theorem ext {a b : Tables V} (h : ∀ i, a.value i = b.value i) : a = b := by
  have e : a.entry = b.entry := by
    funext F i hi
    exact (a.value_eq F i hi).symm.trans ((h i).trans (b.value_eq F i hi))
  cases a
  cases b
  cases e
  rfl

/-- Restrict a dependent family of primitive values to every finite support. -/
def read (f : ∀ i, V i) : Tables V where
  entry _ i _ := f i
  restrict _ _ _ := rfl

/-- The normal form for reading one slot is the original primitive value. -/
@[simp] theorem value_read (f : ∀ i, V i) (i : I) : (read f).value i = f i := rfl

/-- Theorem 22.2, the table round trip before imposing any structural conditions. -/
@[simp] theorem read_value (a : Tables V) : read a.value = a := ext fun _ => rfl

/-- Construction 22.1 applies to heterogeneous values without finiteness on the index. -/
def equiv (V : I → Type v) : (∀ i, V i) ≃ Tables V where
  toFun := read
  invFun := value
  left_inv _ := rfl
  right_inv := read_value

/-- Retain slots along a declaration map, allowing repetition and changes of universe. -/
def reindex {J : Type w} (a : Tables V) (f : J → I) : Tables (V ∘ f) :=
  read fun j => a.value (f j)

/-- Assembly commutes with retaining declarations on the same carriers. -/
theorem value_reindex {J : Type w} (a : Tables V) (f : J → I) (j : J) :
    (a.reindex f).value j = a.value (f j) := rfl

end Tables

/-- Graph slots retain the name, input and candidate output together. -/
abbrev GraphSlot {I : Type u} (X : I → Type v) (Y : I → Type w) :=
  Σ i, X i × Y i

/-- Construction 22.1. The two graph conditions are those of Part 1.
No inverse graph or assumption of injectivity is present. -/
structure MapTable {I : Type u} (X : I → Type v) (Y : I → Type w) where
  /-- All finite graph membership tables. -/
  tables : Tables (fun _ : GraphSlot X Y => Prop)
  /-- Each input has precisely one output. -/
  total : ∀ i, GraphPresentation.IsTotal (fun x y => tables.value ⟨i, x, y⟩)

namespace MapTable

variable {I : Type u} {X : I → Type v} {Y : I → Type w} {Z : I → Type z}

/-- Test one slot of the graph. -/
def graph (a : MapTable X Y) (i : I) (x : X i) (y : Y i) : Prop := a.tables.value ⟨i, x, y⟩

/-- Recover the unique output from a compatible graph. -/
noncomputable def apply (a : MapTable X Y) (i : I) (x : X i) : Y i :=
  Classical.choose ((a.total i).2 x)

/-- Membership has the normal form of an equality with the recovered output. -/
theorem graph_iff (a : MapTable X Y) (i : I) (x : X i) (y : Y i) :
    a.graph i x y ↔ a.apply i x = y := by
  have hy : a.graph i x (a.apply i x) := Classical.choose_spec ((a.total i).2 x)
  exact ⟨fun h => (a.total i).1 hy h, fun h => h ▸ hy⟩

/-- Store every finite part of a family of function graphs. -/
def read (f : ∀ i, X i → Y i) : MapTable X Y where
  tables := Tables.read fun a => f a.1 a.2.1 = a.2.2
  total i := ⟨by intro x y z h k; exact Eq.trans (Eq.symm h) k, fun x => ⟨f i x, rfl⟩⟩

/-- A read graph computes the original image at every point. -/
@[simp] theorem apply_read (f : ∀ i, X i → Y i) (i : I) (x : X i) :
    (read f).apply i x = f i x :=
  ((read f).graph_iff i x _).mp rfl

/-- Two function graphs agree as soon as their recovered values do. -/
@[ext] theorem ext {a b : MapTable X Y} (h : ∀ i x, a.apply i x = b.apply i x) : a = b := by
  have e : a.tables = b.tables := by
    apply Tables.ext
    rintro ⟨i, x, y⟩
    exact propext ((a.graph_iff i x y).trans ((h i x) ▸ (b.graph_iff i x y).symm))
  cases a
  cases b
  cases e
  rfl

/-- All finite graph tables return unchanged, including slots recording nonmembership. -/
@[simp] theorem read_apply (a : MapTable X Y) : read a.apply = a :=
  ext (apply_read _)

/-- Reading all graphs and assembling their functions are mutually inverse. -/
noncomputable def equiv (X : I → Type v) (Y : I → Type w) :
    (∀ i, X i → Y i) ≃ MapTable X Y where
  toFun := read
  invFun := apply
  left_inv f := funext fun i => funext (apply_read f i)
  right_inv := read_apply

/-- Equation (22.1) uses an existential middle value in the whole carrier. -/
def comp (a : MapTable X Y) (b : MapTable Y Z) : MapTable X Z where
  tables := Tables.read fun s => ∃ y, a.graph s.1 s.2.1 y ∧ b.graph s.1 y s.2.2
  total i := by
    constructor
    · rintro x y z ⟨u, hu, hy⟩ ⟨v, hv, hz⟩
      have : u = v := (a.total i).1 hu hv
      subst v
      exact (b.total i).1 hy hz
    · intro x
      obtain ⟨y, hy⟩ := (a.total i).2 x
      obtain ⟨z, hz⟩ := (b.total i).2 y
      exact ⟨z, y, hy, hz⟩

/-- Relational composition has exactly the slots specified by (22.1). -/
theorem graph_comp (a : MapTable X Y) (b : MapTable Y Z) (i : I) (x : X i) (z : Z i) :
    (a.comp b).graph i x z ↔ ∃ y, a.graph i x y ∧ b.graph i y z := Iff.rfl

/-- Theorem 22.2, assembly respects the composition of all graph tables. -/
@[simp] theorem apply_comp (a : MapTable X Y) (b : MapTable Y Z) (i : I) (x : X i) :
    (a.comp b).apply i x = b.apply i (a.apply i x) :=
  ((a.comp b).graph_iff i x _).mp ⟨_, (a.graph_iff i x _).mpr rfl, (b.graph_iff i _ _).mpr rfl⟩

end MapTable

end SHIGURE.Reconstruction
