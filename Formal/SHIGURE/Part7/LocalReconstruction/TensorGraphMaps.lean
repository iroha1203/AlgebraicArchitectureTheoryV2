import Formal.SHIGURE.Part7.LocalReconstruction.TensorGraphObjects
import Formal.SHIGURE.Part7.LocalReconstruction.ModuleGraphMaps

/-! # All tensor comparisons recovered from their graphs (Theorem 22.2a)

## Implementation notes

A comparison has one module graph per sort. The two preservation
equations are tests on its singleton entries and the independently
supplied operation graphs. Requiring the carrier maps to be invertible
would rule out the comparisons with nontrivial kernels in Chapter 4.
The category structure uses graph composition even on such maps.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.TensorGraphs.Object

open CategoryTheory ModuleGraphs FunctionGraph

variable {R : Type u} [CommRing R] {σ : Signature.{u}} {A B C : Object R σ}

/-- Graphs of comparisons, with one test per total operation or quantity and input. -/
structure Hom (A B : Object R σ) where
  /-- A graph preserving addition and the scalar actions on each sort. -/
  onSort (s : σ.SortType) : A.carrier s ⟶ B.carrier s
  /-- The operations are preserved on every input. -/
  total (f : σ.Total) (x : ∀ i : (s : σ.SortType) × Var (σ.totalArity f).inputs s,
      (A.carrier i.1).carrier) :
    value (onSort _).val (value (A.total f).val x) =
      value (B.total f).val (fun i => value (onSort i.1).val (x i))
  /-- The same test on the quantity entries. -/
  quantity (q : σ.Quantity) (x : ∀ i : (s : σ.SortType) × Var (σ.quantityArity q).inputs s,
      (A.carrier i.1).carrier) :
    value (onSort _).val (value (A.quantity q).val x) =
      value (B.quantity q).val (fun i => value (onSort i.1).val (x i))

/-- Two comparisons coincide if every carrier graph does. -/
@[ext] theorem Hom.ext {f g : Hom A B} (e : ∀ s, f.onSort s = g.onSort s) : f = g := by
  cases f
  cases g
  cases funext e
  rfl

/-- The diagonal graphs preserve every primitive entry. -/
def identity (A : Object R σ) : Hom A A where
  onSort s := Local.identity (A.carrier s)
  total n x := by
    rw [Local.identity_apply]
    exact congrArg (value (A.total n).val)
      (funext fun i => (Local.identity_apply (A := A.carrier i.1) (x i)).symm)
  quantity n x := by
    rw [Local.identity_apply]
    exact congrArg (value (A.quantity n).val)
      (funext fun i => (Local.identity_apply (A := A.carrier i.1) (x i)).symm)

/-- Composite records use the unique middle value on each sort. -/
def compose (f : Hom A B) (g : Hom B C) : Hom A C where
  onSort s := Local.compose (f.onSort s) (g.onSort s)
  total n x := by
    rw [Local.compose_apply, f.total, g.total]
    exact congrArg (value (C.total n).val)
      (funext fun i => (Local.compose_apply (f.onSort i.1) (g.onSort i.1) (x i)).symm)
  quantity n x := by
    rw [Local.compose_apply, f.quantity, g.quantity]
    exact congrArg (value (C.quantity n).val)
      (funext fun i => (Local.compose_apply (f.onSort i.1) (g.onSort i.1) (x i)).symm)

/-- All maps preserving the operation tables form a category. -/
instance : Category.{u} (Object R σ) where
  Hom := Hom
  id := identity
  comp := compose
  id_comp f := Hom.ext fun s => Category.id_comp (f.onSort s)
  comp_id f := Hom.ext fun s => Category.comp_id (f.onSort s)
  assoc f g h := Hom.ext fun s => Category.assoc (f.onSort s) (g.onSort s) (h.onSort s)

/-- The witnessed composition formula (22.1) on each carrier. -/
theorem comp_iff (f : A ⟶ B) (g : B ⟶ C) (s : σ.SortType)
    (x : (A.carrier s).carrier) (z : (C.carrier s).carrier) :
    ((f ≫ g).onSort s).val.graph () x z ↔
      ∃ y, (f.onSort s).val.graph () x y ∧ (g.onSort s).val.graph () y z :=
  Local.comp_graph (f.onSort s) (g.onSort s) x z

/-- Construct the native comparison with the observed action on every element. -/
def assembleMap (f : A ⟶ B) : A.assemble ⟶ B.assemble where
  onSort s := Local.linear (f.onSort s)
  preservesTotal := f.total
  preservesQuantity := f.quantity

/-- The graph of every tensor homomorphism satisfies the primitive tests. -/
def readMap (f : A.assemble ⟶ B.assemble) : A ⟶ B where
  onSort s := Local.graph (A := A.carrier s) (B := B.carrier s) (f.onSort s)
  total i x := by
    rw [Local.graph_apply]
    exact (f.preservesTotal i x).trans (congrArg (value (B.total i).val)
      (funext fun j => (Local.graph_apply (A := A.carrier j.1) (B := B.carrier j.1)
        (f.onSort j.1) (x j)).symm))
  quantity q x := by
    rw [Local.graph_apply]
    exact (f.preservesQuantity q x).trans (congrArg (value (B.quantity q).val)
      (funext fun j => (Local.graph_apply (A := A.carrier j.1) (B := B.carrier j.1)
        (f.onSort j.1) (x j)).symm))

/-- Recover each comparison exactly, without identifying different maps on a kernel. -/
def homEquiv (A B : Object R σ) : (A ⟶ B) ≃ (A.assemble ⟶ B.assemble) where
  toFun := assembleMap
  invFun := readMap
  left_inv f := Hom.ext fun s => Local.graph_linear (f.onSort s)
  right_inv f := TensorStructure.Hom.ext (funext fun s =>
    Local.linear_graph (A := A.carrier s) (B := B.carrier s) (f.onSort s))

/-- Assembly respects the actual identities and compositions. -/
def assembly (R : Type u) [CommRing R] (σ : Signature.{u}) :
    Object R σ ⥤ TensorStructure R σ where
  obj := assemble
  map := assembleMap
  map_id _ := TensorStructure.Hom.ext (funext fun _ => LinearMap.ext Local.identity_apply)
  map_comp f g := TensorStructure.Hom.ext (funext fun s =>
    LinearMap.ext (Local.compose_apply (f.onSort s) (g.onSort s)))

/-- Explicit preimages on all comparisons. -/
def fullyFaithful (R : Type u) [CommRing R] (σ : Signature.{u}) :
    (assembly R σ).FullyFaithful where
  preimage {A B} := (homEquiv A B).symm
  map_preimage {A B} := (homEquiv A B).apply_symm_apply
  preimage_map {A B} := (homEquiv A B).symm_apply_apply

/-- The tensor structure case of Theorem 22.2a, allowing arbitrary modules. -/
def categoryIso (R : Type u) [CommRing R] (σ : Signature.{u}) :
    Cat.of (TensorStructure R σ) ≅ Cat.of (Object R σ) :=
  ReadingFunctor.iso (fullyFaithful R σ) read assemble_read read_assemble

end SHIGURE.Reconstruction.TensorGraphs.Object
