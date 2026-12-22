import Formal.SHIGURE.Part7.LocalReconstruction.ModuleSheafOperations
import Formal.SHIGURE.Part7.LocalReconstruction.ModuleSheafQuasiCoherent
import Formal.SHIGURE.Part7.LocalReconstruction.TensorGraphObjects
import Formal.SHIGURE.Part2.Families.SchemeRealizations

/-! # Recovering all primitive operations and quantities on quasi-coherent carriers

## Implementation notes

The carrier tables pass the principal localization tests independently
of the operations. For each primitive symbol we use all the multilinear
graphs on all opens and their restriction equations. Dependent sums let us
change the carriers after recovering the two families of operations.
The result is the full quasi-coherent part of the scheme structures of
Definition 6.1. Evaluation on any one open agrees with mode 1 over its ring.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.ModuleSheaf

open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies

/-- The sheaf family obtained from the tables of a sort family. -/
def modules {X : Scheme.{u}} {S : Type u} (C : S → Table X) : S → X.Modules :=
  fun s => assemble (C s)

/-- Quasi-coherent section tables with two families of primitive graphs.
Conditions on the ranks and Laws are imposed separately. -/
structure TensorTables (X : Scheme.{u}) (σ : Signature.{u}) where
  /-- Each sort has an independent section and restriction table. -/
  carrier : σ.SortType → Table X
  /-- The quasi-coherence test is on the original restriction maps. -/
  coherent (s : σ.SortType) : QuasiCoherent (carrier s)
  /-- All total operation graphs are multilinear and commute with restriction. -/
  total (f : σ.Total) : Operation (modules carrier) (σ.totalArity f)
  /-- Quantities use their own arities and the same tests. -/
  quantity (q : σ.Quantity) : Operation (modules carrier) (σ.quantityArity q)

namespace TensorTables

variable {X : Scheme.{u}} {σ : Signature.{u}}

/-- Coherence of the native carrier modules is a consequence of the tests. -/
theorem quasi (A : TensorTables X σ) (s : σ.SortType) :
    IsQuasiCoherentModule (modules A.carrier s) :=
  (quasiCoherent_iff _).mp (A.coherent s)

/-- The actual sheaf structure with all the recovered primitive morphisms. -/
def structureData (A : TensorTables X σ) : SchemeTensorStructure X σ where
  carrier := modules A.carrier
  total f := assembleOperation A.quasi (A.total f)
  quantity q := assembleOperation A.quasi (A.quantity q)

/-- The assembled object in the quasi-coherent category of Definition 6.1. -/
def assemble (A : TensorTables X σ) : QuasiCoherentSchemeTensorStructure X σ :=
  ⟨A.structureData, A.quasi⟩

/-- The mode 1 tensor table over the ring of any open set. -/
def onOpen (A : TensorTables X σ) (U : X.Opens) : TensorGraphs.Object Γ(X, U) σ where
  carrier s := (A.carrier s).localData U
  total f := (A.total f).val U
  quantity q := (A.quantity q).val U

/-- The tables on the given open recover exactly the native section
structure on that open. This includes non-affine opens and constants. -/
theorem onOpen_assemble (A : TensorTables X σ) (U : X.Opens) :
    (A.onOpen U).assemble = sectionsStructure A.structureData U := by
  refine congrArg₂ (fun t q =>
    (⟨(A.onOpen U).assemble.carrier, t, q⟩ : TensorStructure Γ(X, U) σ)) ?_ ?_
  · exact funext fun f => MultilinearMap.ext fun x =>
      (assembleOperation_pure A.quasi (A.total f) U x).symm
  · exact funext fun q => MultilinearMap.ext fun x =>
      (assembleOperation_pure A.quasi (A.quantity q) U x).symm

/-- A table for each sort, with its principal localization tests. -/
private abbrev Carriers (X : Scheme.{u}) (σ : Signature.{u}) :=
  {C : σ.SortType → Table X // ∀ s, QuasiCoherent (C s)}

/-- The corresponding family of quasi-coherent sheaves after assembly. -/
private abbrev Families (X : Scheme.{u}) (σ : Signature.{u}) :=
  {E : σ.SortType → X.Modules // ∀ s, IsQuasiCoherentModule (E s)}

/-- Compatible section graphs of all total operations and quantities
on a fixed family of carrier tables. -/
private abbrev Graphs (σ : Signature.{u}) (C : Carriers X σ) :=
  ((f : σ.Total) → Operation (modules C.val) (σ.totalArity f)) ×
    ((q : σ.Quantity) → Operation (modules C.val) (σ.quantityArity q))

/-- The two families of sheaf morphisms from the tensor inputs of the
same symbols, with the underlying module sheaves held fixed. -/
private abbrev Arrows (σ : Signature.{u}) (E : Families X σ) :=
  ((f : σ.Total) → tensorModules E.val (σ.totalArity f).inputs ⟶ E.val (σ.totalArity f).output) ×
    ((q : σ.Quantity) → tensorModules E.val (σ.quantityArity q).inputs ⟶
      E.val (σ.quantityArity q).output)

/-- On every carrier the inverse is the existing sheaf-table reading. -/
private def carriers (X : Scheme.{u}) (σ : Signature.{u}) : Carriers X σ ≃ Families X σ where
  toFun C := ⟨modules C.val, fun s => (quasiCoherent_iff _).mp (C.property s)⟩
  invFun E := ⟨fun s => ModuleSheaf.read (E.val s), fun s => (quasiCoherent_read _).mpr (E.property s)⟩
  left_inv C := Subtype.ext (funext fun s => ModuleSheaf.read_assemble (C.val s))
  right_inv E := Subtype.ext (funext fun s => ModuleSheaf.assemble_read (E.val s))

/-- Isolate the local operation graphs over the original carrier family. -/
private def unpack : TensorTables X σ ≃ Σ C : Carriers X σ, Graphs σ C where
  toFun A := ⟨⟨A.carrier, A.coherent⟩, A.total, A.quantity⟩
  invFun d := ⟨d.1.val, d.1.property, d.2.1, d.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Once both families of arrows have been obtained they are exactly the
two fields of the structure on the prescribed quasi-coherent carriers. -/
private def pack : (Σ E : Families X σ, Arrows σ E) ≃
    QuasiCoherentSchemeTensorStructure X σ where
  toFun d := ⟨⟨d.1.val, d.2.1, d.2.2⟩, d.1.property⟩
  invFun A := ⟨⟨A.obj.carrier, A.property⟩, A.obj.total, A.obj.quantity⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Operations and quantities are reconstructed separately over fixed
carriers, using the global multilinear comparison. -/
private def operations (σ : Signature.{u}) (C : Carriers X σ) :
    Graphs σ C ≃ Arrows σ (carriers X σ C) :=
  Equiv.prodCongr
    (Equiv.piCongrRight fun f => operationEquiv (carriers X σ C).property (σ.totalArity f))
    (Equiv.piCongrRight fun q => operationEquiv (carriers X σ C).property (σ.quantityArity q))

/-- All primitive structures on quasi-coherent sheaves correspond to
table structures, with no local frames or gluing witnesses chosen. -/
def equiv (X : Scheme.{u}) (σ : Signature.{u}) :
    TensorTables X σ ≃ QuasiCoherentSchemeTensorStructure X σ :=
  unpack.trans ((Equiv.sigmaCongrRight (operations σ)).trans
    ((Equiv.sigmaCongrLeft (β := Arrows σ) (carriers X σ)).trans pack))

/-- Read both families of operations together with the carriers. -/
def read (A : QuasiCoherentSchemeTensorStructure X σ) : TensorTables X σ :=
  (equiv X σ).symm A

/-- Reading on a sort uses the original section and restriction graphs. -/
theorem read_carrier (A : QuasiCoherentSchemeTensorStructure X σ) (s : σ.SortType) :
    (read A).carrier s = ModuleSheaf.read (A.obj.carrier s) := rfl

/-- Recover all the native data up to equality. -/
theorem assemble_read (A : QuasiCoherentSchemeTensorStructure X σ) :
    (read A).assemble = A := (equiv X σ).apply_symm_apply A

/-- Recover every finite table, including arrows on the non-affine opens. -/
theorem read_assemble (A : TensorTables X σ) :
    read A.assemble = A := (equiv X σ).symm_apply_apply A

end TensorTables

end SHIGURE.Reconstruction.ModuleSheaf
