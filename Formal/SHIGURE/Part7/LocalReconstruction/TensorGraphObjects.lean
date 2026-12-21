import Formal.SHIGURE.Part2.Realizations.TensorStructures
import Formal.SHIGURE.Part7.LocalReconstruction.MultilinearGraphs

/-! # Tensor carriers and their two families of operation tables (Theorem 22.2a)

## Implementation notes

The input for each sort is a table of the module operations, including
every scalar. Each operation table uses the recovered addition and scaling
for its position tests. Choosing a basis for these tests would exclude
general modules and would attach extra data even to free carriers.
Dependent sums allow us to replace the carrier tables by their assemblies
after the two families of operations have been recovered.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.TensorGraphs

open ModuleGraphs

variable {R : Type u} [CommRing R] {σ : Signature.{u}}

/-- The finite tests for a single typed operation or quantity. -/
abbrev Operation {S : Type u} (C : S → Local.{u,u} R) (a : Arity S) :=
  MultilinearGraphs.Table R (fun i : (s : S) × Var a.inputs s => (C i.1).assemble)
    (C a.output).assemble

/-- The carrier, operation and quantity graphs are given independently. -/
structure Object (R : Type u) [CommRing R] (σ : Signature.{u}) where
  /-- A module table on an arbitrary set for each sort. -/
  carrier : σ.SortType → Local.{u,u} R
  /-- Graphs for all total operations, including constants. -/
  total (f : σ.Total) : Operation carrier (σ.totalArity f)
  /-- The quantities use their own arities. -/
  quantity (q : σ.Quantity) : Operation carrier (σ.quantityArity q)

namespace Object

/-- Recover the three components of a tensor structure. -/
def assemble (A : Object R σ) : TensorStructure R σ where
  carrier s := (A.carrier s).assemble
  total f := MultilinearGraphs.assemble (A.total f)
  quantity q := MultilinearGraphs.assemble (A.quantity q)

/-- The operation graph tests precisely the value of the native operation. -/
theorem total_iff (A : Object R σ) (f : σ.Total) (x y) :
    (A.total f).val.graph () x y ↔ A.assemble.total f x = y :=
  MultilinearGraphs.graph_iff (A.total f) x y

/-- The quantity graph tests precisely the value of the native quantity. -/
theorem quantity_iff (A : Object R σ) (q : σ.Quantity) (x y) :
    (A.quantity q).val.graph () x y ↔ A.assemble.quantity q x = y :=
  MultilinearGraphs.graph_iff (A.quantity q) x y

/-- The two dependent table families over a fixed choice of carrier graphs. -/
private abbrev Tables (σ : Signature.{u}) (C : σ.SortType → Local.{u,u} R) :=
  ((f : σ.Total) → Operation C (σ.totalArity f)) ×
  ((q : σ.Quantity) → Operation C (σ.quantityArity q))

/-- The corresponding primitive operations on the native modules. -/
private abbrev Maps (σ : Signature.{u}) (M : σ.SortType → ModuleCat.{u} R) :=
  ((f : σ.Total) → TensorOperation R M (σ.totalArity f)) ×
  ((q : σ.Quantity) → TensorOperation R M (σ.quantityArity q))

/-- Separate the carrier graphs from the two families of operation tables. -/
private def unpack : Object R σ ≃ Σ C : σ.SortType → Local.{u,u} R, Tables σ C where
  toFun A := ⟨A.carrier, A.total, A.quantity⟩
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Recombine the recovered operation families with the native carriers. -/
private def pack : (Σ M : σ.SortType → ModuleCat.{u} R, Maps σ M) ≃ TensorStructure R σ where
  toFun t := ⟨t.1, t.2.1, t.2.2⟩
  invFun A := ⟨A.carrier, A.total, A.quantity⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Assemble both families at once without changing the carrier index. -/
private def families (σ : Signature.{u}) (C : σ.SortType → Local.{u,u} R) :
    Tables σ C ≃ Maps σ (fun s => (C s).assemble) :=
  Equiv.prodCongr
    (Equiv.piCongrRight fun _ => MultilinearGraphs.equiv R _ _)
    (Equiv.piCongrRight fun _ => MultilinearGraphs.equiv R _ _)

/-- An object is recovered exactly, even for an empty signature or a nullary operation. -/
def equiv (R : Type u) [CommRing R] (σ : Signature.{u}) :
    Object R σ ≃ TensorStructure R σ :=
  let e : (σ.SortType → Local.{u,u} R) ≃ (σ.SortType → ModuleCat.{u} R) :=
    Equiv.piCongrRight fun _ => (Local.equiv R).symm
  unpack.trans ((Equiv.sigmaCongrRight (families σ)).trans
    ((Equiv.sigmaCongrLeft (β := Maps σ) e).trans pack))

/-- The forward equivalence is componentwise assembly. -/
theorem equiv_apply (A : Object R σ) : equiv R σ A = A.assemble := rfl

/-- Read every carrier and both operation families. -/
def read (A : TensorStructure R σ) : Object R σ := (equiv R σ).symm A

/-- Reading the carrier uses the actual native module at that sort. -/
theorem read_carrier (A : TensorStructure R σ) (s : σ.SortType) :
    (read A).carrier s = Local.read (A.carrier s) := rfl

/-- All native components return unchanged after reading. -/
@[simp] theorem assemble_read (A : TensorStructure R σ) : (read A).assemble = A :=
  (equiv R σ).apply_symm_apply A

/-- Every entry of every finite table returns after assembly. -/
@[simp] theorem read_assemble (A : Object R σ) : read A.assemble = A :=
  (equiv R σ).symm_apply_apply A

/-- Equality of the assembled components suffices for equality of local data. -/
theorem ext {A B : Object R σ} (h : A.assemble = B.assemble) : A = B :=
  (equiv R σ).injective h

end Object
end SHIGURE.Reconstruction.TensorGraphs
