import Formal.SHIGURE.Part7.LocalReconstruction.FiniteTables

/-! # Finite queries with several kinds of slots (Construction 22.1, Theorem 22.2a)

## Implementation notes

Write a slot as a pair consisting of its block and its index in that
block. The blocks may be infinite, and every finite support may mix
them arbitrarily. Restriction to singleton slots shows that one family
of mixed queries is equivalent to separate tables for all blocks.
The result also applies with independent admission tests on the blocks
and to graphs with dependent input and output types.
-/

namespace SHIGURE.Reconstruction

universe u v w z

namespace Tables

variable {I : Type u} {J : I → Type v} {V : ∀ i, J i → Type w}

/-- All mixed finite supports on the indexed collection of blocks. -/
abbrev Mixed (V : ∀ i, J i → Type w) := Tables fun q : Σ i, J i => V q.1 q.2

/-- Merge separate tables without imposing a bound on the number of blocks. -/
def merge (a : ∀ i, Tables (V i)) : Mixed V := read fun q => (a q.1).value q.2

/-- Read the specified block of a mixed family. -/
def block (a : Mixed V) (i : I) : Tables (V i) := a.reindex (Sigma.mk i)

/-- The singleton in a mixed family is exactly the corresponding block singleton. -/
theorem merge_value (a : ∀ i, Tables (V i)) (i : I) (j : J i) :
    (merge a).value ⟨i, j⟩ = (a i).value j := rfl

/-- A query on any mixed finite support has precisely the answer on any
separate finite support containing the given entry. -/
theorem merge_entry (a : ∀ i, Tables (V i)) (F : Finset (Σ i, J i)) (i : I) (j : J i)
    (hf : (⟨i, j⟩ : Σ i, J i) ∈ F) (D : Finset (J i)) (hd : j ∈ D) :
    (merge a).entry F ⟨i, j⟩ hf = (a i).entry D j hd :=
  ((merge a).value_eq F _ hf).symm.trans ((a i).value_eq D j hd)

/-- Separate families determine and are determined by one mixed table. -/
def mixedEquiv (V : ∀ i, J i → Type w) : (∀ i, Tables (V i)) ≃ Mixed V where
  toFun := merge
  invFun := block
  left_inv _ := funext fun _ => ext fun _ => rfl
  right_inv _ := ext fun _ => rfl

/-- The same correspondence with arbitrary blockwise conditions. -/
def mixedSubtype (P : ∀ i, Tables (V i) → Prop) :
    (∀ i, {a : Tables (V i) // P i a}) ≃ {b : Mixed V // ∀ i, P i (block b i)} where
  toFun a := ⟨merge (fun i => (a i).val), fun i => by
    rw [show block (merge (fun i => (a i).val)) i = (a i).val from ext fun _ => rfl]
    exact (a i).property⟩
  invFun b i := ⟨block b.val i, b.property i⟩
  left_inv _ := funext fun _ => Subtype.ext (ext fun _ => rfl)
  right_inv _ := Subtype.ext (ext fun _ => rfl)

end Tables

namespace MapTable

variable {I : Type u} {J : I → Type v} {X : ∀ i, J i → Type w} {Y : ∀ i, J i → Type z}

/-- A graph table with arbitrary mixed source blocks. -/
abbrev Mixed (X : ∀ i, J i → Type w) (Y : ∀ i, J i → Type z) :=
  MapTable (fun q : Σ i, J i => X q.1 q.2) (fun q => Y q.1 q.2)

/-- Retain the graph membership bit and the unique output on each block. -/
def merge (a : ∀ i, MapTable (X i) (Y i)) : Mixed X Y where
  tables := Tables.read fun q => (a q.1.1).tables.value ⟨q.1.2, q.2⟩
  total q := (a q.1).total q.2

/-- All original input and output types are recovered by projection. -/
def block (a : Mixed X Y) (i : I) : MapTable (X i) (Y i) where
  tables := a.tables.reindex (fun q : GraphSlot (X i) (Y i) => ⟨⟨i, q.1⟩, q.2⟩)
  total j := a.total ⟨i, j⟩

/-- Reading any finite mixed query preserves membership and nonmembership
at an arbitrary input and candidate output. -/
theorem merge_entry (a : ∀ i, MapTable (X i) (Y i)) (F : Finset (GraphSlot
    (fun q : Σ i, J i => X q.1 q.2) (fun q => Y q.1 q.2)))
    (i : I) (j : J i) (x : X i j) (y : Y i j) (h : ⟨⟨i, j⟩, x, y⟩ ∈ F) :
    (merge a).tables.entry F ⟨⟨i, j⟩, x, y⟩ h ↔ (a i).graph j x y := Iff.rfl

/-- Mixed queries preserve the recovered value of every input. -/
theorem merge_apply (a : ∀ i, MapTable (X i) (Y i)) (i : I) (j : J i) (x : X i j) :
    (merge a).apply ⟨i, j⟩ x = (a i).apply j x := rfl

/-- Each projected graph evaluates to the original mixed answer. -/
theorem block_apply (a : Mixed X Y) (i : I) (j : J i) (x : X i j) :
    (block a i).apply j x = a.apply ⟨i, j⟩ x := rfl

/-- The original separated and mixed forms of the function graphs are equivalent. -/
def mixedEquiv (X : ∀ i, J i → Type w) (Y : ∀ i, J i → Type z) :
    (∀ i, MapTable (X i) (Y i)) ≃ Mixed X Y where
  toFun := merge
  invFun := block
  left_inv _ := funext fun _ => ext fun _ _ => rfl
  right_inv _ := ext fun _ _ => rfl

/-- Arbitrary blockwise graph conditions can be imposed on the mixed table. -/
def mixedSubtype (P : ∀ i, MapTable (X i) (Y i) → Prop) :
    (∀ i, {a : MapTable (X i) (Y i) // P i a}) ≃ {b : Mixed X Y // ∀ i, P i (block b i)} where
  toFun a := ⟨merge (fun i => (a i).val), fun i => by
    rw [show block (merge (fun i => (a i).val)) i = (a i).val from ext fun _ _ => rfl]
    exact (a i).property⟩
  invFun b i := ⟨block b.val i, b.property i⟩
  left_inv _ := funext fun _ => Subtype.ext (ext fun _ _ => rfl)
  right_inv _ := Subtype.ext (ext fun _ _ => rfl)

end MapTable

end SHIGURE.Reconstruction
