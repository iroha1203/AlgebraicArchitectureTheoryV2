import Formal.SHIGURE.Part1.FixedModels
import Formal.SHIGURE.Part7.LocalReconstruction.LocalMaps

/-! # Restriction to a set of typed names (Theorem 22.2)

## Implementation notes

Retyping uses just the equalities of arities from Part 1. Restriction
is defined already on arbitrary tables. It selects entries, with no
operation, structure or proof of validity as input. Packing the carriers
with those entries gives a single equality to test fixed data, even when
equality of the carrier families is not definitional.
-/

universe u

namespace SHIGURE.Reconstruction

variable {σ τ : Signature.{u}} {X Y : τ.SortType → Type u}

/-- Retain exactly the slots named by the smaller signature, including partial domain bits. -/
def Primitive.restrict (n : SignatureNames σ τ) (a : Primitive (σ := τ) X) :
    Primitive (σ := σ) (X ∘ n.onSort) :=
  Tables.read fun s => match s with
  | .total f x y => a.value (.total (n.onTotal f)
      (congrArg Arity.inputs (n.totalArity f) ▸ x.mapSorts n.onSort)
      (cast (congrArg X (congrArg Arity.output (n.totalArity f))) y))
  | .constant f hf x => cast (congrArg (fun arity => X arity.output) (n.totalArity f).symm)
      (a.value (.constant (n.onTotal f)
        ((congrArg Arity.inputs (n.totalArity f)).symm.trans (by
          change (σ.totalArity f).inputs.map n.onSort = []
          rw [hf]; rfl))
        (congrArg Arity.inputs (n.totalArity f) ▸ x.mapSorts n.onSort)))
  | .relation r x => a.value (.relation (n.onRel r) (n.relInputs r ▸ x.mapSorts n.onSort))
  | .domain p x => a.value (.domain (n.onPartial p)
      (congrArg Arity.inputs (n.partialArity p) ▸ x.mapSorts n.onSort))
  | .partialOp p x y => a.value (.partialOp (n.onPartial p)
      (congrArg Arity.inputs (n.partialArity p) ▸ x.mapSorts n.onSort)
      (cast (congrArg X (congrArg Arity.output (n.partialArity p))) y))
  | .quantity q x => cast (congrArg (fun arity => X arity.output) (n.quantityArity q).symm)
      (a.value (.quantity (n.onQuantity q)
        (congrArg Arity.inputs (n.quantityArity q) ▸ x.mapSorts n.onSort)))

/-- Selection of every finite subtable commutes with reading an actual structure. -/
theorem Primitive.restrict_read (n : SignatureNames σ τ) (A : Structure τ) :
    restrict n (read A) = read (n.restrict A) := by
  apply Tables.ext
  intro s
  cases s with
  | total f x y =>
    exact congrArg ULift.up (propext (n.restrict_graph_iff A (.total f) x y).symm)
  | partialOp p x y =>
    exact congrArg ULift.up (propext (n.restrict_graph_iff A (.partialOp p) x y).symm)
  | constant | quantity | relation | domain => rfl

/-- Theorem 22.2. Valid restricted tables read precisely the reduct of the recovered structure. -/
theorem Primitive.restrict_assemble (n : SignatureNames σ τ)
    (a : Primitive (σ := τ) X) (h : Valid a) :
    restrict n a = read (n.restrict (assemble a h)) := by
  rw [← restrict_read, read_assemble]

/-- In particular restricting a valid local family is again valid. -/
theorem Primitive.valid_restrict (n : SignatureNames σ τ)
    (a : Primitive (σ := τ) X) (h : Valid a) : Valid (restrict n a) := by
  rw [restrict_assemble n a h]
  exact valid_read _

/-- On objects, the order of assembly and restriction is immaterial. -/
theorem Primitive.assemble_restrict (n : SignatureNames σ τ)
    (a : Primitive (σ := τ) X) (h : Valid a) :
    assemble (restrict n a) (valid_restrict n a h) = n.restrict (assemble a h) := by
  exact (assemble_congr (restrict_assemble n a h) _ (valid_read _)).trans (assemble_read _)
where
  assemble_congr {A B : Primitive (σ := σ) (X ∘ n.onSort)} (e : A = B)
      (p : Valid A) (q : Valid B) : assemble A p = assemble B q := by cases e; rfl

/-- The corresponding restriction on any comparison graph keeps all pairs at the chosen sorts. -/
def MapTable.restrict (n : SignatureNames σ τ) (f : MapTable X Y) :
    MapTable (X ∘ n.onSort) (Y ∘ n.onSort) where
  tables := f.tables.reindex fun (t : GraphSlot (X ∘ n.onSort) (Y ∘ n.onSort)) =>
    ⟨n.onSort t.1, t.2⟩
  total s := f.total (n.onSort s)

/-- Restriction on arrows is computed on the carrier maps, with no inverse condition. -/
theorem MapTable.apply_restrict (n : SignatureNames σ τ) (f : MapTable X Y) (s x) :
    (f.restrict n).apply s x = f.apply (n.onSort s) x := by
  exact ((f.restrict n).graph_iff s x _).mp ((f.graph_iff _ _ _).mpr rfl)

/-- Reading a map after restricting its components agrees on every finite pair table. -/
theorem MapTable.restrict_read (n : SignatureNames σ τ) (f : ∀ i, X i → Y i) :
    (read f).restrict n = read (fun s => f (n.onSort s)) := by
  apply ext
  intro s x
  rw [apply_restrict, apply_read, apply_read]

/-- All carrier names and finite tables together, without a validity condition. -/
structure Raw (σ : Signature.{u}) where
  /-- The family indexed by the given sorts. -/
  carrier : σ.SortType → Type u
  /-- All primitive slots, including quantities on these same carriers. -/
  tables : Primitive (σ := σ) carrier

/-- The complete reading of a specified structure on a subsignature. -/
def Raw.read (A : Structure σ) : Raw σ := ⟨A.carrier, Primitive.read A⟩

/-- Equality of the complete reading tests the whole structure even on varying carriers. -/
theorem Raw.read_injective : Function.Injective (@read σ) := by
  intro A B h
  exact (Primitive.assemble_read A).symm.trans
    ((same h (Primitive.valid_read A) (Primitive.valid_read B)).trans (Primitive.assemble_read B))
where
  same {a b : Raw σ} (e : a = b) (p : Primitive.Valid a.tables) (q : Primitive.Valid b.tables) :
      Primitive.assemble a.tables p = Primitive.assemble b.tables q := by cases e; rfl

variable {T : Theory.{u}}

/-- The fixed-data test of Construction 22.1 uses only selected slots and carrier names. -/
def LocalModel.reduct (n : SignatureNames σ T.signature) (a : LocalModel T) : Raw σ :=
  ⟨a.carrier ∘ n.onSort, Primitive.restrict n a.tables⟩

/-- On a reading the fixed-data test is exactly equality of Part 1 reducts. -/
theorem LocalModel.reduct_read (n : SignatureNames σ T.signature) (A : Model T) :
    reduct n (read A) = Raw.read (n.restrict A.obj) :=
  congrArg (Raw.mk _) (Primitive.restrict_read n A.obj)

/-- Theorem 22.2. Local equality reflects and preserves the entire fixed-data condition. -/
theorem LocalModel.reduct_eq_iff (n : SignatureNames σ T.signature)
    (a : LocalModel T) (M : Structure σ) :
    reduct n a = Raw.read M ↔ n.restrict a.assemble.obj = M := by
  have e : reduct n a = Raw.read (n.restrict a.assemble.obj) :=
    congrArg (Raw.mk _) (Primitive.restrict_assemble n a.tables a.valid)
  rw [e, Raw.read_injective.eq_iff]

end SHIGURE.Reconstruction
