import Formal.SHIGURE.Part7.LocalReconstruction.ModuleSheafStructures
import Formal.SHIGURE.Part7.LocalReconstruction.TensorGraphMaps

/-! # Arbitrary maps of the scheme operation tables (Theorem 22.2a)

## Implementation notes

The primitive tests compare each tuple of sections with its tuple of
images. On every affine chart pure tensors detect equality of the global
tensor-sheaf maps. Consequently the tests give exactly the diagrams of
Definition 6.1. The preimage of an arbitrary comparison is computed by
reading its actual maps of module sheaves separately at each sort.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.ModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent TensorRealization
open RealizationFamilies FunctionGraph

variable {X : Scheme.{u}} {S : Type u} {C D L : S → Table X} {a : Arity S}

/-- The tuple test for preservation of a primitive operation or quantity. -/
def Intertwines (m : ∀ s, C s ⟶ D s)
    (d : Operation (modules C) a) (e : Operation (modules D) a) : Prop :=
  ∀ (U : X.Opens) (x : ∀ i : TensorPosition a.inputs, (C i.1).carrier U),
    value ((m a.output).val U) (value (d.val U).val x) =
      value (e.val U).val (fun i => value ((m i.1).val U) (x i))

/-- The diagonal preserves all the primitive output equations. -/
theorem Intertwines.identity (d : Operation (modules C) a) :
    Intertwines (fun s => 𝟙 (C s)) d d := by
  intro U x
  exact (identity_apply U _).trans
    (congrArg (value (d.val U).val) (funext fun i => (identity_apply U (x i)).symm))

/-- The tuple equations are preserved by relational composition. -/
theorem Intertwines.comp {m : ∀ s, C s ⟶ D s} {n : ∀ s, D s ⟶ L s}
    {d : Operation (modules C) a} {e : Operation (modules D) a} {b : Operation (modules L) a}
    (h : Intertwines m d e) (k : Intertwines n e b) :
    Intertwines (fun s => m s ≫ n s) d b := by
  intro U x
  exact (compose_apply (m a.output) (n a.output) U _).trans
    ((congrArg (value ((n a.output).val U)) (h U x)).trans
      ((k U _).trans (congrArg (value (b.val U).val)
        (funext fun i => (compose_apply (m i.1) (n i.1) U (x i)).symm))))

/-- The primitive tuple tests are equivalent to the entire diagram of
the two actual operations on the sheaf tensor. -/
theorem intertwines_iff (hC : ∀ s, IsQuasiCoherentModule (modules C s))
    (hD : ∀ s, IsQuasiCoherentModule (modules D s)) (m : ∀ s, C s ⟶ D s)
    (d : Operation (modules C) a) (e : Operation (modules D) a) :
    Intertwines m d e ↔
    assembleOperation hC d ≫ (assembly X).map (m a.output) =
      tensorModulesMap (fun s => (assembly X).map (m s)) a.inputs ≫ assembleOperation hD e := by
  let p := fun s => (assembly X).map (m s)
  have left (U : X.Opens) (x : ∀ i : TensorPosition a.inputs, (C i.1).carrier U) :
      (assembleOperation hC d ≫ p a.output).val.app (op U)
          (pureTensorSections (modules C) U a.inputs x) =
        value ((m a.output).val U) (value (d.val U).val x) :=
    congrArg (value ((m a.output).val U)) (assembleOperation_pure hC d U x)
  have right (U : X.Opens) (x : ∀ i : TensorPosition a.inputs, (C i.1).carrier U) :
      (tensorModulesMap p a.inputs ≫ assembleOperation hD e).val.app (op U)
          (pureTensorSections (modules C) U a.inputs x) =
        value (e.val U).val (fun i => value ((m i.1).val U) (x i)) :=
    (congrArg (fun z => (assembleOperation hD e).val.app (op U) z)
      (pureTensorSections_naturality p U a.inputs x)).trans (assembleOperation_pure hD e U _)
  constructor
  · intro h
    exact tensor_hom_ext (modules C) hC a.inputs fun U x =>
      (left U.1 x).trans ((h U.1 x).trans (right U.1 x).symm)
  · intro h U x
    exact (left U x).symm.trans
      ((congrArg (fun f => f.val.app (op U) (pureTensorSections (modules C) U a.inputs x)) h).trans
        (right U x))

namespace TensorTables

variable {σ : Signature.{u}} {A B : TensorTables X σ}

/-- All structure-preserving graphs, without an invertibility condition. -/
structure Hom (A B : TensorTables X σ) where
  /-- Restriction-compatible linear graphs on every sort. -/
  onSort (s : σ.SortType) : A.carrier s ⟶ B.carrier s
  /-- Every total operation passes its tuple tests. -/
  total (f : σ.Total) : Intertwines onSort (A.total f) (B.total f)
  /-- Every quantity passes its tuple tests. -/
  quantity (q : σ.Quantity) : Intertwines onSort (A.quantity q) (B.quantity q)

/-- Maps are determined by their underlying comparisons of section tables. -/
theorem Hom.ext {f g : Hom A B} (h : ∀ s, f.onSort s = g.onSort s) : f = g := by
  have e := funext h
  cases f
  cases g
  cases e
  rfl

/-- The pointwise diagrams inherit composition from the section tables. -/
instance : Category.{u} (TensorTables X σ) where
  Hom := Hom
  id A := ⟨fun _ => 𝟙 _, fun f => .identity (A.total f), fun q => .identity (A.quantity q)⟩
  comp f g := ⟨fun s => f.onSort s ≫ g.onSort s, fun i => (f.total i).comp (g.total i),
    fun i => (f.quantity i).comp (g.quantity i)⟩
  id_comp f := Hom.ext fun s => Category.id_comp (f.onSort s)
  comp_id f := Hom.ext fun s => Category.comp_id (f.onSort s)
  assoc f g h := Hom.ext fun s => Category.assoc (f.onSort s) (g.onSort s) (h.onSort s)

/-- Evaluation on an open recovers the mode 1 graph comparison on its
ring of sections. -/
def evaluate (U : X.Opens) : TensorTables X σ ⥤ TensorGraphs.Object Γ(X, U) σ where
  obj A := A.onOpen U
  map m := ⟨fun s => component (m.onSort s) U, fun f => m.total f U, fun q => m.quantity q U⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The tuple tests give the required diagrams without assumptions on
the kernel or image of any carrier map. -/
def structureMap (m : A ⟶ B) : A.structureData ⟶ B.structureData where
  onSort s := (ModuleSheaf.assembly X).map (m.onSort s)
  preservesTotal f := (intertwines_iff A.quasi B.quasi m.onSort _ _).mp (m.total f)
  preservesQuantity q := (intertwines_iff A.quasi B.quasi m.onSort _ _).mp (m.quantity q)

/-- Assembly on the category with quasi-coherent carriers. -/
def assembly (X : Scheme.{u}) (σ : Signature.{u}) :
    TensorTables X σ ⥤ QuasiCoherentSchemeTensorStructure X σ where
  obj := assemble
  map m := ObjectProperty.homMk (structureMap m)
  map_id A := ObjectProperty.hom_ext _ (SchemeTensorStructure.Hom.ext fun s =>
    (ModuleSheaf.assembly X).map_id (A.carrier s))
  map_comp f g := ObjectProperty.hom_ext _ (SchemeTensorStructure.Hom.ext fun s =>
    (ModuleSheaf.assembly X).map_comp (f.onSort s) (g.onSort s))

/-- Read every comparison from its primitive maps on sections. -/
def readMap (m : A.assemble ⟶ B.assemble) : A ⟶ B where
  onSort s := (ModuleSheaf.fullyFaithful X).preimage (m.hom.onSort s)
  total f := by
    apply (intertwines_iff A.quasi B.quasi _ _ _).mpr
    simp only [(ModuleSheaf.fullyFaithful X).map_preimage]
    exact m.hom.preservesTotal f
  quantity q := by
    apply (intertwines_iff A.quasi B.quasi _ _ _).mpr
    simp only [(ModuleSheaf.fullyFaithful X).map_preimage]
    exact m.hom.preservesQuantity q

/-- The full Hom correspondence, using the actual graphs on all opens. -/
def fullyFaithful (X : Scheme.{u}) (σ : Signature.{u}) : (assembly X σ).FullyFaithful where
  preimage := readMap
  map_preimage m := ObjectProperty.hom_ext _ (SchemeTensorStructure.Hom.ext fun s =>
    (ModuleSheaf.fullyFaithful X).map_preimage (m.hom.onSort s))
  preimage_map f := Hom.ext fun s => (ModuleSheaf.fullyFaithful X).preimage_map (f.onSort s)

/-- Reading and assembly on the entire quasi-coherent structure category. -/
def categoryIso (X : Scheme.{u}) (σ : Signature.{u}) :
    Cat.of (QuasiCoherentSchemeTensorStructure X σ) ≅ Cat.of (TensorTables X σ) :=
  ReadingFunctor.iso (fullyFaithful X σ) read assemble_read read_assemble

/-- The reading functor uses the prescribed primitive tables on objects. -/
def reading (X : Scheme.{u}) (σ : Signature.{u}) :
    QuasiCoherentSchemeTensorStructure X σ ⥤ TensorTables X σ :=
  (categoryIso X σ).hom.toFunctor

/-- The first functor round trip returns every structure-preserving sheaf map. -/
theorem reading_assembly (X : Scheme.{u}) (σ : Signature.{u}) :
    reading X σ ⋙ assembly X σ = 𝟭 _ :=
  congrArg Cat.Hom.toFunctor (categoryIso X σ).hom_inv_id

/-- The second returns every table comparison. -/
theorem assembly_reading (X : Scheme.{u}) (σ : Signature.{u}) :
    assembly X σ ⋙ reading X σ = 𝟭 _ :=
  congrArg Cat.Hom.toFunctor (categoryIso X σ).inv_hom_id

end TensorTables

end SHIGURE.Reconstruction.ModuleSheaf
