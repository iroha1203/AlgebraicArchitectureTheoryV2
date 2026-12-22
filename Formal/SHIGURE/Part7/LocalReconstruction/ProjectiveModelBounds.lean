import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveModelCategory
import Formal.SHIGURE.Part2.Schemes.FiniteLocallyFreeDescent

/-! # Fixed ranks and degrees over the affine base

## Implementation notes

Degree tests apply to each original typed graph in every free chart. To
handle a change of module presentation, transport the structure along
its carrier isomorphisms and then back. Both directions preserve the
specified bounds by linearity. The rank labels are checked independently,
also over the zero ring. Full faithfulness restricts to the original
bounded category, with essential surjectivity by the same carrier transport.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveTests.ModelTable

open AlgebraicGeometry CategoryTheory PolynomialRealizations SchemeDescent

noncomputable section

section Transport

variable {σ : Signature.{u}} [IsEmpty σ.Rel] [IsEmpty σ.Partial]
  {X : Scheme.{u}} (A : SheafPolynomialStructure X σ)
  (F : σ.SortType → X.Modules) (e : ∀ s, A.carrier s ≅ F s)

/-- Assignments recover all original variables under mutually inverse carrier maps. -/
private theorem assignment_cancel (Y : Scheme.{u}) (g : Y ⟶ X) (Γ : List σ.SortType)
    (x : Assignment (A.toStructure Y g).carrier Γ) :
    (x.map fun s z => z ≫ (Scheme.Modules.pullback g).map (e s).hom).map
      (fun s z => z ≫ (Scheme.Modules.pullback g).map (e s).inv) = x := by
  apply Assignment.ext
  intro s i
  change (x.get i ≫ (Scheme.Modules.pullback g).map (e s).hom) ≫
      (Scheme.Modules.pullback g).map (e s).inv = x.get i
  rw [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]

/-- Expressing a structure in other carriers and back recovers every original operation. -/
theorem transport_cancel :
    (A.transport F e).transport A.carrier (fun s => (e s).symm) = A := by
  refine SheafPolynomialStructure.ext ?_ ?_ ?_
  · rfl
  · apply heq_of_eq
    funext f
    apply SheafNaturalMap.ext
    intro Y g x
    obtain ⟨a, rfl⟩ := (polynomialInputPointEquiv A.carrier
      (σ.totalArity f).inputs g).symm.surjective x
    change (((A.transport F e).transport A.carrier (fun s => (e s).symm)).toStructure Y g).total f a =
      (A.toStructure Y g).total f a
    rw [SheafPolynomialStructure.transport_total, SheafPolynomialStructure.transport_total]
    simp only [Iso.symm_inv, Iso.symm_hom, assignment_cancel A F e, Category.assoc,
      ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]
  · apply heq_of_eq
    funext q
    apply SheafNaturalMap.ext
    intro Y g x
    obtain ⟨a, rfl⟩ := (polynomialInputPointEquiv A.carrier
      (σ.quantityArity q).inputs g).symm.surjective x
    change (((A.transport F e).transport A.carrier (fun s => (e s).symm)).toStructure Y g).quantity q a =
      (A.toStructure Y g).quantity q a
    rw [SheafPolynomialStructure.transport_quantity, SheafPolynomialStructure.transport_quantity]
    simp only [Iso.symm_inv, Iso.symm_hom, assignment_cancel A F e, Category.assoc,
      ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]

/-- The degree test is independent of the particular finite locally free carriers chosen. -/
theorem transport_bounds_iff (h : ∀ s, IsFiniteLocallyFreeModule (A.carrier s))
    (d : SheafPolynomialDegreeBounds σ) :
    (A.transport F e).HasDegreeBounds d ↔ A.HasDegreeBounds d := by
  have hF : ∀ s, IsFiniteLocallyFreeModule (F s) := fun s => (h s).ofIso (e s)
  refine ⟨fun b => ?_, SheafPolynomialStructure.HasDegreeBounds.transport A F e h hF d⟩
  have old := SheafPolynomialStructure.HasDegreeBounds.transport
    (A.transport F e) A.carrier (fun s => (e s).symm) hF h d b
  rw [transport_cancel] at old
  exact old

end Transport

variable (R : Type u) [CommRing R] (T : Theory.{u}) [IsEmpty T.signature.Rel]
  [IsEmpty T.signature.Partial] (rank : T.signature.SortType → ℕ)
  (d : SheafPolynomialDegreeBounds T.signature)

/-- Exactly the prescribed ranks and high-coefficient vanishings for every primitive. -/
def bounds : ObjectProperty (ModelTable R T) := fun A =>
  A.data.rank = rank ∧
    (∀ f, (Primitive.toSheaf (M := A.data.carrier) (A.data.total f)).Bounded (d.total f)) ∧
     ∀ q, (Primitive.toSheaf (M := A.data.carrier) (A.data.quantity q)).Bounded (d.quantity q)

/-- The full subcategory with prescribed ranks and degrees. -/
abbrev Bounded := (bounds R T rank d).FullSubcategory

/-- The independent degree criterion is equivalent to the one on the assembled model. -/
theorem bounds_iff (A : ModelTable R T) :
    bounds R T rank d A ↔ A.data.rank = rank ∧ A.data.assemble.HasDegreeBounds d := by
  exact and_congr_right fun _ => and_congr
    (forall_congr' fun f =>
      (Primitive.toSheaf (M := A.data.carrier) (A.data.total f)).bounded_iff (d.total f))
    (forall_congr' fun q =>
      (Primitive.toSheaf (M := A.data.carrier) (A.data.quantity q)).bounded_iff (d.quantity q))

/-- Reading preserves and reflects all original labels and degree conditions. -/
theorem bounds_read_iff (A : LocallyFreePolynomialModels (Spec (.of R)) T) :
    bounds R T rank d ((reading R T).obj A) ↔ A.1 = rank ∧ A.str.HasDegreeBounds d := by
  rw [bounds_iff]
  let P := Presentation.choose A
  change A.1 = rank ∧ P.data.assemble.HasDegreeBounds d ↔ _
  rw [P.assemble_data]
  exact and_congr_right fun _ => transport_bounds_iff A.str P.family P.iso
    (fun s => (A.2.property.1 s).1) d

variable {R T rank d}

/-- The bounded affine tables assemble on their actual finite locally free carriers. -/
def boundedAssemble (A : Bounded R T rank d) :
    SheafPolynomialModel (Spec (.of R)) T rank d where
  str := A.obj.data.assemble
  carrierRank s := by
    rw [← congrFun A.property.1 s]
    exact A.obj.data.assemble_rank s
  bounded := ((bounds_iff R T rank d A.obj).mp A.property).2
  holds := A.obj.assemble.2.property.2

/-- The bounded reading uses the same underlying tables as the general one. -/
def boundedRead (A : SheafPolynomialModel (Spec (.of R)) T rank d) : Bounded R T rank d :=
  ⟨(reading R T).obj (LocallyFreePolynomialModels.ofBounded A),
    (bounds_read_iff _ _ _ _ _).mpr ⟨rfl, A.bounded⟩⟩

/-- Every linear comparison between the underlying sheaf models of two
fixed-rank objects gives a unique comparison at the specified degree labels. -/
def embeddingFullyFaithful (R : Type u) [CommRing R]
    (rank : T.signature.SortType → ℕ) (d : SheafPolynomialDegreeBounds T.signature) :
    (LocallyFreePolynomialModels.boundedEmbedding (X := Spec (.of R)) rank d).FullyFaithful where
  preimage {A B} := (LocallyFreePolynomialModels.boundedHomEquiv A B).symm
  map_preimage {A B} := (LocallyFreePolynomialModels.boundedHomEquiv A B).apply_symm_apply
  preimage_map {A B} := (LocallyFreePolynomialModels.boundedHomEquiv A B).symm_apply_apply

/-- The bounded round trip restores the original model on its actual typed carriers. -/
def boundedRecover (A : SheafPolynomialModel (Spec (.of R)) T rank d) :
    boundedAssemble (boundedRead A) ≅ A :=
  (embeddingFullyFaithful R rank d).preimageIso
    (Presentation.choose (LocallyFreePolynomialModels.ofBounded A)).recover

/-- The bounded recovery is the original chosen presentation on each model. -/
theorem boundedRecover_forget (A : SheafPolynomialModel (Spec (.of R)) T rank d) :
    (LocallyFreePolynomialModels.boundedEmbedding rank d).mapIso (boundedRecover A) =
      (Presentation.choose ((LocallyFreePolynomialModels.boundedEmbedding rank d).obj A)).recover := by
  apply Iso.ext
  exact (embeddingFullyFaithful R rank d).map_preimage _

/-- Assemble the whole original bounded arrow on the given family of modules. -/
def boundedMap {A B : Bounded R T rank d} (H : A ⟶ B) :
    boundedAssemble A ⟶ boundedAssemble B :=
  ⟨(Hom.assemble H.hom).onSort, (Hom.assemble H.hom).total_comm,
    (Hom.assemble H.hom).quantity_comm⟩

/-- Read every bounded arrow as the same full comparison of the underlying tables. -/
def boundedReadMap {A B : Bounded R T rank d} (H : boundedAssemble A ⟶ boundedAssemble B) :
    A ⟶ B :=
  ObjectProperty.homMk (Hom.read ⟨H.onSort, H.total_comm, H.quantity_comm⟩)

/-- The local round trip retains every bounded comparison. -/
theorem boundedReadMap_map {A B : Bounded R T rank d} (H : A ⟶ B) :
    boundedReadMap (boundedMap H) = H :=
  ObjectProperty.hom_ext _ (Hom.read_assemble H.hom)

/-- The Part 3 round trip retains every original sheaf map at the prescribed degrees. -/
theorem boundedMap_readMap {A B : Bounded R T rank d} (H : boundedAssemble A ⟶ boundedAssemble B) :
    boundedMap (boundedReadMap H) = H :=
  SheafPolynomialHom.ext ((Components.equiv A.obj B.obj).apply_symm_apply H.onSort)

variable (R T rank d)

/-- The original bounded Part 3 model functor on the specified full subcategory. -/
def boundedAssembly : Bounded R T rank d ⥤ SheafPolynomialModel (Spec (.of R)) T rank d where
  obj := boundedAssemble
  map := boundedMap
  map_id A := by
    apply SheafPolynomialHom.ext
    exact congrArg LocallyFreePolynomialModels.Hom.onSort (Hom.assemble_identity A.obj)
  map_comp H K := by
    apply SheafPolynomialHom.ext
    exact congrArg LocallyFreePolynomialModels.Hom.onSort (Hom.assemble_comp H.hom K.hom)

/-- The entire Hom correspondence restricts to the original bounded model category. -/
def boundedFullyFaithful : (boundedAssembly R T rank d).FullyFaithful where
  preimage := boundedReadMap
  map_preimage := boundedMap_readMap
  preimage_map := boundedReadMap_map

/-- Read each bounded object on the specified presentation and every original bounded arrow. -/
def boundedReading : SheafPolynomialModel (Spec (.of R)) T rank d ⥤ Bounded R T rank d where
  obj A := boundedRead A
  map {A B} H := (boundedFullyFaithful R T rank d).preimage
    ((boundedRecover A).hom ≫ H ≫ (boundedRecover B).inv)
  map_id A := by
    apply (boundedFullyFaithful R T rank d).map_injective
    rw [(boundedFullyFaithful R T rank d).map_preimage, CategoryTheory.Functor.map_id,
      Category.id_comp, Iso.hom_inv_id]
  map_comp {A B C} H K := by
    apply (boundedFullyFaithful R T rank d).map_injective
    rw [Functor.map_comp, (boundedFullyFaithful R T rank d).map_preimage,
      (boundedFullyFaithful R T rank d).map_preimage,
      (boundedFullyFaithful R T rank d).map_preimage]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The bounded map acts by the semantic arrow between the two given presentations. -/
theorem boundedReading_map {A B : SheafPolynomialModel (Spec (.of R)) T rank d} (H : A ⟶ B) :
    (boundedAssembly R T rank d).map ((boundedReading R T rank d).map H) =
      (boundedRecover A).hom ≫ H ≫ (boundedRecover B).inv :=
  (boundedFullyFaithful R T rank d).map_preimage _

/-- Restore the prescribed bounded model, naturally in every bounded comparison. -/
def boundedReadingAssembly : boundedReading R T rank d ⋙ boundedAssembly R T rank d ≅ 𝟭 _ :=
  NatIso.ofComponents (fun A => boundedRecover A) (by
    intro A B H
    rw [Functor.comp_map, boundedReading_map, Functor.id_map,
      Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id])

/-- Recover the bounded graph tables by the comparison of their assembled carriers. -/
def boundedAssemblyReading : boundedAssembly R T rank d ⋙ boundedReading R T rank d ≅ 𝟭 _ :=
  NatIso.ofComponents (fun A => (boundedFullyFaithful R T rank d).preimageIso
    ((boundedReadingAssembly R T rank d).app ((boundedAssembly R T rank d).obj A))) (by
      intro A B H
      apply (boundedFullyFaithful R T rank d).map_injective
      rw [Functor.map_comp, Functor.map_comp, Functor.FullyFaithful.preimageIso_hom,
        Functor.FullyFaithful.preimageIso_hom, (boundedFullyFaithful R T rank d).map_preimage,
        (boundedFullyFaithful R T rank d).map_preimage]
      exact (boundedReadingAssembly R T rank d).hom.naturality ((boundedAssembly R T rank d).map H))

/-- Theorem 22.2a(3). Reconstruction with the specified ranks and degrees,
using no frame or cover as part of the algebra-test objects. -/
def boundedEquivalence : Bounded R T rank d ≌ SheafPolynomialModel (Spec (.of R)) T rank d :=
  CategoryTheory.Equivalence.mk (boundedAssembly R T rank d) (boundedReading R T rank d)
    (boundedAssemblyReading R T rank d).symm (boundedReadingAssembly R T rank d)

end

end SHIGURE.Reconstruction.ProjectiveTests.ModelTable
