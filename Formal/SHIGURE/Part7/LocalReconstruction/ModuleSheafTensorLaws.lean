import Formal.SHIGURE.Part7.LocalReconstruction.ModuleSheafTensorMaps
import Formal.SHIGURE.Part7.LocalReconstruction.ModuleSheafLocallyFree
import Formal.SHIGURE.Part7.LocalReconstruction.TensorGraphExpressions

/-! # Written Laws and specified ranks on general schemes (Theorem 22.2a)

## Implementation notes

Each affine open uses its own ring and the given map to the base.
The tensor tests evaluate every vector. The polynomial tests retain
all coefficient extensions quantified by the native polynomial Law.
The resulting category is full, so rank and Law tests impose no
extra restriction on the structure-preserving comparisons.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.ModuleSheaf.TensorTables

open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies

variable {X : Scheme.{u}} {k : Type u} [CommRing k] {σ : Signature.{u}}
  (P : AffineLawPresentation k σ) (n : σ.SortType → ℕ)
  (b : X ⟶ Spec (CommRingCat.of k))

/-- The written tests on the original primitive graphs and the module
operations recovered separately at each affine open. -/
def Laws (A : TensorTables X σ) : Prop :=
  ∀ U : X.affineOpens,
    (∀ i, (A.onOpen U.1).Satisfies ((P.tensorLaw i).mapScalars (sectionBaseMap b U.1))) ∧
    (∀ i, (P.polynomialLaw i).Holds (sectionBaseMap b U.1) (A.onOpen U.1).assemble)

/-- Comparison with Definition 6.1 uses the actual section structures. -/
theorem laws_iff (A : TensorTables X σ) :
    Laws P b A ↔ SatisfiesSchemeLaws P b A.structureData := by
  constructor
  · intro h U
    simpa only [TensorGraphs.Object.satisfies_iff, onOpen_assemble] using h U
  · intro h U
    simpa only [TensorGraphs.Object.satisfies_iff, onOpen_assemble] using
      And.intro (h.tensor U) (h.polynomial U)

/-- Ranks come from the localizations of the carriers' own affine section
modules. No marked frames are part of this property. -/
def conditions : ObjectProperty (TensorTables X σ) := fun A =>
  (∀ s, Rank (n s) (A.carrier s)) ∧ Laws P b A

/-- Each side of the reconstruction reflects the rank and Law conditions. -/
theorem conditions_iff (A : TensorTables X σ) :
    conditions P n b A ↔ schemeRealizationProperty P n b A.structureData :=
  and_congr (forall_congr' fun s => rank_iff (A.carrier s) (n s)) (laws_iff P b A)

/-- Table models of the written theory, with every preserving comparison. -/
abbrev Models := (conditions P n b).FullSubcategory

/-- Assembly restricted to the models of the specified theory. -/
def modelAssembly : Models P n b ⥤ SchemeRealization P n b where
  obj A := ⟨A.obj.structureData, (conditions_iff P n b A.obj).mp A.property⟩
  map f := ObjectProperty.homMk (structureMap f.hom)
  map_id A := ObjectProperty.hom_ext _ (SchemeTensorStructure.Hom.ext fun s =>
    (ModuleSheaf.assembly X).map_id (A.obj.carrier s))
  map_comp f g := ObjectProperty.hom_ext _ (SchemeTensorStructure.Hom.ext fun s =>
    (ModuleSheaf.assembly X).map_comp (f.hom.onSort s) (g.hom.onSort s))

/-- All comparisons of realizations, including non-isomorphisms, are read
by their graphs on the original sorts. -/
def modelFullyFaithful : (modelAssembly P n b).FullyFaithful where
  preimage {A B} m := ObjectProperty.homMk
    (readMap (A := A.obj) (B := B.obj) (ObjectProperty.homMk m.hom))
  map_preimage m := ObjectProperty.hom_ext _ (SchemeTensorStructure.Hom.ext fun s =>
    (ModuleSheaf.fullyFaithful X).map_preimage (m.hom.onSort s))
  preimage_map f := ObjectProperty.hom_ext _ (Hom.ext fun s =>
    (ModuleSheaf.fullyFaithful X).preimage_map (f.hom.onSort s))

/-- Read a realization using its quasi-coherent carriers. -/
def readModel (M : SchemeRealization P n b) : Models P n b :=
  let E := (schemeRealizationToQuasiCoherent P n b).obj M
  ⟨read E, (conditions_iff P n b (read E)).mpr (by
    change schemeRealizationProperty P n b (read E).assemble.obj
    rw [assemble_read]
    exact M.property)⟩

/-- The two object tests have no effect on the round trip at a realization. -/
theorem modelAssembly_read (M : SchemeRealization P n b) :
    (modelAssembly P n b).obj (readModel P n b M) = M :=
  ObjectProperty.FullSubcategory.ext (congrArg
    (fun E : QuasiCoherentSchemeTensorStructure X σ => E.obj)
    (assemble_read ((schemeRealizationToQuasiCoherent P n b).obj M)))

/-- The reverse direction also retains every original model table. -/
theorem read_modelAssembly (A : Models P n b) :
    readModel P n b ((modelAssembly P n b).obj A) = A :=
  ObjectProperty.FullSubcategory.ext (read_assemble A.obj)

/-- The requested reconstruction of all models and comparisons with
the actual category of Definition 6.1. -/
def modelIso : Cat.of (SchemeRealization P n b) ≅ Cat.of (Models P n b) :=
  ReadingFunctor.iso (modelFullyFaithful P n b) (readModel P n b)
    (modelAssembly_read P n b) (read_modelAssembly P n b)

/-- The prescribed reading functor, including the morphisms. -/
def modelReading : SchemeRealization P n b ⥤ Models P n b :=
  (modelIso P n b).hom.toFunctor

/-- Every realization and comparison is returned by assembly after reading. -/
theorem modelReading_assembly : modelReading P n b ⋙ modelAssembly P n b = 𝟭 _ :=
  congrArg Cat.Hom.toFunctor (modelIso P n b).hom_inv_id

/-- Reading after assembly returns every object and arrow of table models. -/
theorem modelAssembly_reading : modelAssembly P n b ⋙ modelReading P n b = 𝟭 _ :=
  congrArg Cat.Hom.toFunctor (modelIso P n b).inv_hom_id

end SHIGURE.Reconstruction.ModuleSheaf.TensorTables
