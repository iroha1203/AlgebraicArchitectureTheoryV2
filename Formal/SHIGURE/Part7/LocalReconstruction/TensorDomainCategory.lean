import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainArrows

/-! # The category of tensor tables with submodule declarations

## Implementation notes

In Theorem 22.2a(1) the composite is given by the witnessed graph
composition (22.1) on the ordinary carriers. Positive membership and
partial-graph tests are stable under this composition. Transferring the
category laws through a choice of representatives would obscure that
pointwise formula and add data to the recovery of an inclusion.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.TensorDomains.Object

open CategoryTheory TensorRealization

variable {R : Type u} [CommRing R] {σ : Signature.{u}}

/-- The diagonal carrier graphs induce the actual identity tensor morphism. -/
private theorem ordinary_id (A : TensorGraphs.Object R σ) :
    TensorGraphs.Object.assembleMap (𝟙 A) = 𝟙 A.assemble :=
  (TensorGraphs.Object.assembly R σ).map_id A

/-- The carrier composition has the expected action on tensor structures. -/
private theorem ordinary_comp {A B C : TensorGraphs.Object R σ}
    (f : A ⟶ B) (g : B ⟶ C) :
    TensorGraphs.Object.assembleMap (f ≫ g) =
      TensorGraphs.Object.assembleMap f ≫ TensorGraphs.Object.assembleMap g :=
  (TensorGraphs.Object.assembly R σ).map_comp f g

/-- The chosen carrier graphs induce the input map of any identified
assembly, including the cases of identities and composites below. -/
theorem onInput_of_assembly {A B : TensorGraphs.Object R σ}
    (f : A ⟶ B) (g : A.assemble ⟶ B.assemble)
    (h : TensorGraphs.Object.assembleMap f = g) (Γ : List σ.SortType) :
    onInput f Γ = TensorDomainStructure.inputMap g Γ :=
  congrArg (fun m => TensorDomainStructure.inputMap m Γ) h

/-- Identities fix the entire input tensor for every list of sort declarations. -/
theorem onInput_id (A : TensorGraphs.Object R σ) (Γ : List σ.SortType) :
    onInput (𝟙 A) Γ = LinearMap.id := by
  rw [onInput_of_assembly _ _ (ordinary_id A)]
  exact PiTensorProduct.map_id (s := fun i : TensorPosition Γ => A.assemble.carrier i.1)

/-- Composition on input tensors uses the intermediate module at every occurrence. -/
theorem onInput_comp {A B C : TensorGraphs.Object R σ}
    (f : A ⟶ B) (g : B ⟶ C) (Γ : List σ.SortType) :
    onInput (f ≫ g) Γ = (onInput g Γ).comp (onInput f Γ) := by
  rw [onInput_of_assembly _ _ (ordinary_comp f g)]
  exact PiTensorProduct.map_comp (R := R)
    (s := fun i : TensorPosition Γ => A.assemble.carrier i.1)
    (t := fun i : TensorPosition Γ => B.assemble.carrier i.1)
    (t' := fun i : TensorPosition Γ => C.assemble.carrier i.1)
    (fun i : TensorPosition Γ => (TensorGraphs.Object.assembleMap g).onSort i.1)
    (fun i : TensorPosition Γ => (TensorGraphs.Object.assembleMap f).onSort i.1)

variable {A B C : Object R σ}

/-- Diagonal carrier graphs pass the two extra tests in Theorem 22.2a(1). -/
def identity (A : Object R σ) : Hom A A where
  underlying := 𝟙 A.ordinary
  relation r := by
    rw [onInput_id]
    exact (A.rel r).sends_id
  partialGraph p := by
    rw [onInput_id, ordinary_id]
    exact (A.op p).preserves_id

/-- Compose the ordinary graphs and propagate both positive membership conditions. -/
def compose (f : Hom A B) (g : Hom B C) : Hom A C where
  underlying := f.underlying ≫ g.underlying
  relation r := by
    rw [onInput_comp]
    exact (f.relation r).comp (g.relation r)
  partialGraph p := by
    rw [onInput_comp, ordinary_comp]
    exact (f.partialGraph p).comp (g.partialGraph p)

/-- The category of all such tables and graph comparisons. -/
instance : Category.{u} (Object R σ) where
  Hom := Hom
  id := identity
  comp := compose
  id_comp f := Hom.ext (Category.id_comp f.underlying)
  comp_id f := Hom.ext (Category.comp_id f.underlying)
  assoc f g h := Hom.ext (Category.assoc f.underlying g.underlying h.underlying)

/-- The ordinary operations and all carrier comparisons survive forgetting
relations and partial values. -/
def forget (R : Type u) [CommRing R] (σ : Signature.{u}) :
    Object R σ ⥤ TensorGraphs.Object R σ where
  obj A := A.ordinary
  map f := f.underlying
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The graph of a composite still uses exactly the witnesses in (22.1). -/
theorem comp_iff (f : A ⟶ B) (g : B ⟶ C) (s : σ.SortType)
    (x : (A.ordinary.carrier s).carrier) (z : (C.ordinary.carrier s).carrier) :
    ((f ≫ g).underlying.onSort s).val.graph () x z ↔
      ∃ y, (f.underlying.onSort s).val.graph () x y ∧ (g.underlying.onSort s).val.graph () y z :=
  TensorGraphs.Object.comp_iff f.underlying g.underlying s x z

/-- Assemble every graph comparison as a morphism of the actual Part 2 diagrams. -/
def assembly (R : Type u) [CommRing R] (σ : Signature.{u}) :
    Object R σ ⥤ TensorDomainStructure.Diagrams R σ where
  obj := assemble
  map {A B} := homEquiv A B
  map_id A := TensorDomainStructure.hom_ext fun s =>
    congrFun (congrArg TensorStructure.Hom.onSort (ordinary_id A.ordinary)) s
  map_comp f g := TensorDomainStructure.hom_ext fun s =>
    congrFun (congrArg TensorStructure.Hom.onSort (ordinary_comp f.underlying g.underlying)) s

/-- Every native diagram comparison has a unique preimage, with all
factorizations certified by its membership and partial-graph tests. -/
def fullyFaithful (R : Type u) [CommRing R] (σ : Signature.{u}) :
    (assembly R σ).FullyFaithful where
  preimage {A B} := (homEquiv A B).symm
  map_preimage {A B} := (homEquiv A B).apply_symm_apply
  preimage_map {A B} := (homEquiv A B).symm_apply_apply

/-- Theorem 22.2a(1) on diagrams, before imposing the written tensor equations. -/
def categoryIso (R : Type u) [CommRing R] (σ : Signature.{u}) :
    Cat.of (TensorDomainStructure.Diagrams R σ) ≅ Cat.of (Object R σ) :=
  ReadingFunctor.iso (fullyFaithful R σ) read assemble_read read_assemble

/-- Reading of submodule diagrams, including comparisons on every sort. -/
def reading (R : Type u) [CommRing R] (σ : Signature.{u}) :
    TensorDomainStructure.Diagrams R σ ⥤ Object R σ :=
  (categoryIso R σ).hom.toFunctor

/-- Apply the object projection before expanding the dependent diagram. -/
private theorem reading_value {L C : Type (u + 1)} [Category.{u} L] [Category.{u} C]
    {F : L ⥤ C} (f : F.FullyFaithful) (N : C → L)
    (r : ∀ X, F.obj (N X) = X) (s : ∀ X, N (F.obj X) = X) (X : C) :
    ((ReadingFunctor.iso f N r s).hom.toFunctor.obj X) = N X := rfl

/-- The reading functor uses the componentwise records of the object comparison. -/
theorem reading_obj (X : TensorDomainStructure.Diagrams R σ) :
    (reading R σ).obj X = read X :=
  reading_value (fullyFaithful R σ) read assemble_read read_assemble X

/-- Recovery of the original submodule diagrams, on objects and all arrows. -/
theorem reading_assembly (R : Type u) [CommRing R] (σ : Signature.{u}) :
    reading R σ ⋙ assembly R σ = 𝟭 _ :=
  congrArg Cat.Hom.toFunctor (categoryIso R σ).hom_inv_id

/-- Recovery of the independent primitive records, on objects and all arrows. -/
theorem assembly_reading (R : Type u) [CommRing R] (σ : Signature.{u}) :
    assembly R σ ⋙ reading R σ = 𝟭 _ :=
  ReadingFunctor.assembly_reading (fullyFaithful R σ) read assemble_read read_assemble

end SHIGURE.Reconstruction.TensorDomains.Object
