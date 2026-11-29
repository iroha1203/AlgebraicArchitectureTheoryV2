import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Whiskering

/-! # Equivalence of pseudofunctors from equivalences on their fibers

The given strong transformation is retained as the forward arrow. Its inverse
uses the supplied inverse functors. All comparison maps and modifications are
constructed from the transformation and the fiber equivalences.

## Implementation notes

The inverse comparison is lifted through the fully faithful forward fiber
functor. Its image is specified using the counits and the original naturality
isomorphism. This avoids choosing new inverse functors, which would disconnect
the inverse from an explicit descent construction supplied by the caller.
-/

namespace SHIGURE.SchemeDescent.PseudofunctorEquivalenceOfFibers

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Pseudofunctor
open scoped CategoryTheory.Pseudofunctor.StrongTrans

noncomputable section

universe u v w z

variable {C : Type u} [Category.{v} C]
variable {F G : Pseudofunctor (LocallyDiscrete C) Cat.{w,z}}
variable (η : StrongTrans F G)
variable (e : ∀ X, CategoryTheory.Equivalence (F.obj X) (G.obj X))
variable (h : ∀ X, (η.app X).toFunctor ≅ (e X).functor)

/-- Align the forward fiber functor with the actual component of the transformation. -/
def fiberEquivalence (X : LocallyDiscrete C) : CategoryTheory.Equivalence (F.obj X) (G.obj X) :=
  (e X).changeFunctor (h X).symm

/-- The image of the inverse comparison under the forward fiber functor. -/
def imageNaturality {X Y : LocallyDiscrete C} (f : X ⟶ Y) :
    ((G.map f).toFunctor ⋙ (fiberEquivalence η e h Y).inverse) ⋙
        (fiberEquivalence η e h Y).functor ≅
      ((fiberEquivalence η e h X).inverse ⋙ (F.map f).toFunctor) ⋙
        (fiberEquivalence η e h Y).functor :=
  NatIso.ofComponents (fun A =>
    (fiberEquivalence η e h Y).counitIso.app ((G.map f).toFunctor.obj A) ≪≫
      (G.map f).toFunctor.mapIso ((fiberEquivalence η e h X).counitIso.symm.app A) ≪≫
      (Cat.Hom.toNatIso (η.naturality f)).symm.app
        ((fiberEquivalence η e h X).inverse.obj A)) (by
    intro A B k
    dsimp
    rw [← Category.assoc, (fiberEquivalence η e h Y).counit_naturality]
    simp only [Category.assoc]
    congr 1
    rw [← (G.map f).toFunctor.map_comp_assoc,
      ← (fiberEquivalence η e h X).counitInv_naturality,
      (G.map f).toFunctor.map_comp_assoc]
    congr 1
    simpa only [Cat.Hom.comp_toFunctor, Functor.comp_map] using
      (η.naturality f).inv.toNatTrans.naturality
        ((fiberEquivalence η e h X).inverse.map k))

/-- The actual inverse comparison is the unique fully faithful lift of its image. -/
def inverseNaturality {X Y : LocallyDiscrete C} (f : X ⟶ Y) :
    (G.map f).toFunctor ⋙ (fiberEquivalence η e h Y).inverse ≅
      (fiberEquivalence η e h X).inverse ⋙ (F.map f).toFunctor :=
  ((fiberEquivalence η e h Y).fullyFaithfulFunctor.whiskeringRight (G.obj X)).preimageIso
    (imageNaturality η e h f)

/-- The forward fiber functor sends the inverse comparison to its defining counit diagram. -/
theorem inverseNaturality_hom_map {X Y : LocallyDiscrete C} (f : X ⟶ Y) (A : G.obj X) :
    (fiberEquivalence η e h Y).functor.map ((inverseNaturality η e h f).hom.app A) =
      (imageNaturality η e h f).hom.app A := by
  exact congrArg (fun t => t.app A)
    (((fiberEquivalence η e h Y).fullyFaithfulFunctor.whiskeringRight (G.obj X)).map_preimage
      (imageNaturality η e h f).hom)

/-- The identity coherence of the original transformation after inversion. -/
private theorem naturality_id_inv_app (X : LocallyDiscrete C) (B : F.obj X) :
    (η.naturality (𝟙 X)).inv.toNatTrans.app B ≫
        (η.app X).toFunctor.map ((F.mapId X).hom.toNatTrans.app B) =
      (G.mapId X).hom.toNatTrans.app ((η.app X).toFunctor.obj B) := by
  have hn := congrArg (fun t => t.toNatTrans.app B) (η.naturality_id_inv X)
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app, Cat.rightUnitor_hom_toNatTrans, Cat.leftUnitor_inv_toNatTrans, Functor.rightUnitor_hom_app, Functor.leftUnitor_inv_app, Category.id_comp] at hn
  rw [hn]
  simp [← Functor.map_comp, Category.assoc]

/-- The composition coherence of the original transformation after inversion. -/
private theorem naturality_comp_inv_app {X Y Z : LocallyDiscrete C}
    (f : X ⟶ Y) (g : Y ⟶ Z) (B : F.obj X) :
    (η.naturality (f ≫ g)).inv.toNatTrans.app B ≫
        (η.app Z).toFunctor.map ((F.mapComp f g).hom.toNatTrans.app B) =
      (G.mapComp f g).hom.toNatTrans.app ((η.app X).toFunctor.obj B) ≫
        (G.map g).toFunctor.map ((η.naturality f).inv.toNatTrans.app B) ≫
          (η.naturality g).inv.toNatTrans.app ((F.map f).toFunctor.obj B) := by
  have hn := congrArg (fun t => t.toNatTrans.app B) (η.naturality_comp_inv f g)
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app, Cat.associator_hom_toNatTrans, Cat.associator_inv_toNatTrans, Functor.associator_hom_app, Functor.associator_inv_app] at hn
  rw [hn]
  simp [← Functor.map_comp, Category.assoc]

/-- The fiber inverse functors form a strong transformation. -/
def inverse : StrongTrans G F where
  app X := (fiberEquivalence η e h X).inverse.toCatHom
  naturality f := Cat.Hom.isoMk (inverseNaturality η e h f)
  naturality_naturality t := by
    obtain rfl := obj_ext_of_isDiscrete t
    rw [show t = 𝟙 _ from Subsingleton.elim _ _]
    simp
  naturality_id X := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    apply (fiberEquivalence η e h X).functor.map_injective
    dsimp
    simp only [Functor.map_comp, inverseNaturality_hom_map]
    dsimp [imageNaturality]
    simp only [Category.assoc, Functor.map_id, Category.comp_id]
    change (fiberEquivalence η e h X).counitIso.hom.app ((G.map (𝟙 X)).toFunctor.obj A) ≫
      (G.map (𝟙 X)).toFunctor.map ((fiberEquivalence η e h X).counitIso.inv.app A) ≫
      (η.naturality (𝟙 X)).inv.toNatTrans.app ((fiberEquivalence η e h X).inverse.obj A) ≫
      (η.app X).toFunctor.map
        ((F.mapId X).hom.toNatTrans.app ((fiberEquivalence η e h X).inverse.obj A)) = _
    rw [naturality_id_inv_app η]
    have hn := (G.mapId X).hom.toNatTrans.naturality
      ((fiberEquivalence η e h X).counitIso.inv.app A)
    change (G.map (𝟙 X)).toFunctor.map ((fiberEquivalence η e h X).counitIso.inv.app A) ≫
      (G.mapId X).hom.toNatTrans.app
        ((η.app X).toFunctor.obj ((fiberEquivalence η e h X).inverse.obj A)) =
      (G.mapId X).hom.toNatTrans.app A ≫
        (fiberEquivalence η e h X).counitIso.inv.app A at hn
    rw [hn]
    exact (CategoryTheory.Equivalence.fun_inv_map (fiberEquivalence η e h X) _ _
      ((G.mapId X).hom.toNatTrans.app A)).symm
  naturality_comp {X Y Z} f g := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    apply (fiberEquivalence η e h _).functor.map_injective
    dsimp
    simp only [Functor.map_comp, inverseNaturality_hom_map]
    dsimp [imageNaturality]
    simp only [Functor.map_id, Category.id_comp, Category.comp_id, Category.assoc]
    rw [(fiberEquivalence η e h Z).counit_naturality_assoc]
    congr 1
    change (G.map (f ≫ g)).toFunctor.map
      ((fiberEquivalence η e h X).counitIso.inv.app A) ≫
      (η.naturality (f ≫ g)).inv.toNatTrans.app ((fiberEquivalence η e h X).inverse.obj A) ≫
      (η.app Z).toFunctor.map
        ((F.mapComp f g).hom.toNatTrans.app ((fiberEquivalence η e h X).inverse.obj A)) = _
    rw [naturality_comp_inv_app η]
    have hn := (η.naturality g).inv.toNatTrans.naturality
      ((inverseNaturality η e h f).hom.app A)
    change (G.map g).toFunctor.map
      ((fiberEquivalence η e h Y).functor.map ((inverseNaturality η e h f).hom.app A)) ≫
      (η.naturality g).inv.toNatTrans.app
        ((F.map f).toFunctor.obj ((fiberEquivalence η e h X).inverse.obj A)) =
      (η.naturality g).inv.toNatTrans.app
        ((fiberEquivalence η e h Y).inverse.obj ((G.map f).toFunctor.obj A)) ≫
      (fiberEquivalence η e h Z).functor.map
        ((F.map g).toFunctor.map ((inverseNaturality η e h f).hom.app A)) at hn
    rw [← hn]
    rw [inverseNaturality_hom_map]
    dsimp [imageNaturality]
    simp only [← Functor.map_comp_assoc, Iso.inv_hom_id_app_assoc]
    have hk := (G.mapComp f g).hom.toNatTrans.naturality
      ((fiberEquivalence η e h X).counitIso.inv.app A)
    change (G.map (f ≫ g)).toFunctor.map
      ((fiberEquivalence η e h X).counitIso.inv.app A) ≫
      (G.mapComp f g).hom.toNatTrans.app
        ((η.app X).toFunctor.obj ((fiberEquivalence η e h X).inverse.obj A)) =
      (G.mapComp f g).hom.toNatTrans.app A ≫
      (G.map g).toFunctor.map
        ((G.map f).toFunctor.map ((fiberEquivalence η e h X).counitIso.inv.app A)) at hk
    rw [reassoc_of% hk]
    simp only [Functor.map_comp, Category.assoc]

/-- The supplied units are natural for the original transformation and its inverse. -/
def unit : 𝟙 F ≅ η ≫ inverse η e h :=
  StrongTrans.isoMk (fun X => Cat.Hom.isoMk ((fiberEquivalence η e h X).unitIso)) (by
    intro X Y f
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    apply (fiberEquivalence η e h Y).functor.map_injective
    dsimp [inverse]
    simp only [Functor.map_comp, inverseNaturality_hom_map]
    dsimp [imageNaturality]
    simp only [Functor.map_id, Category.id_comp, Category.comp_id]
    rw [(fiberEquivalence η e h Y).counit_naturality_assoc]
    have ht := (fiberEquivalence η e h Y).functor_unit_comp ((F.map f).toFunctor.obj A)
    change (fiberEquivalence η e h Y).functor.map
      ((fiberEquivalence η e h Y).unitIso.hom.app ((F.map f).toFunctor.obj A)) ≫
      (fiberEquivalence η e h Y).counitIso.hom.app
        ((η.app Y).toFunctor.obj ((F.map f).toFunctor.obj A)) = 𝟙 _ at ht
    rw [reassoc_of% ht]
    have hx := (fiberEquivalence η e h X).counitInv_app_functor A
    change (fiberEquivalence η e h X).counitIso.inv.app ((η.app X).toFunctor.obj A) =
      (η.app X).toFunctor.map ((fiberEquivalence η e h X).unitIso.hom.app A) at hx
    rw [hx]
    have hn := (η.naturality f).hom.toNatTrans.naturality
      ((fiberEquivalence η e h X).unitIso.hom.app A)
    simp only [Cat.Hom.comp_toFunctor, Functor.comp_map] at hn
    rw [← reassoc_of% hn]
    change (η.app Y).toFunctor.map
      ((F.map f).toFunctor.map ((fiberEquivalence η e h X).unitIso.hom.app A)) ≫
      (η.naturality f).hom.toNatTrans.app
        ((fiberEquivalence η e h X).inverse.obj ((η.app X).toFunctor.obj A)) ≫
      (η.naturality f).inv.toNatTrans.app
        ((fiberEquivalence η e h X).inverse.obj ((η.app X).toFunctor.obj A)) =
      (η.app Y).toFunctor.map
        ((F.map f).toFunctor.map ((fiberEquivalence η e h X).unitIso.hom.app A))
    rw [Cat.Hom.hom_inv_id_toNatTrans_app]
    exact Category.comp_id _)

/-- The supplied counits are natural for the inverse round trip. -/
def counit : inverse η e h ≫ η ≅ 𝟙 G :=
  StrongTrans.isoMk (fun X => Cat.Hom.isoMk ((fiberEquivalence η e h X).counitIso)) (by
    intro X Y f
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    dsimp [inverse]
    simp only [Category.id_comp, Category.comp_id, Category.assoc]
    change _ = (fiberEquivalence η e h Y).functor.map
      ((inverseNaturality η e h f).hom.app A) ≫
      (η.naturality f).hom.toNatTrans.app ((fiberEquivalence η e h X).inverse.obj A) ≫
      (G.map f).toFunctor.map ((fiberEquivalence η e h X).counitIso.hom.app A)
    rw [inverseNaturality_hom_map]
    dsimp [imageNaturality]
    simp [Category.assoc, ← Functor.map_comp])

/-- The actual strong transformation is an equivalence when its fibers are equivalences. -/
def equivalence : Bicategory.Equivalence F G :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (unit η e h) (counit η e h)

/-- The forward arrow of the equivalence is the original transformation. -/
@[simp] theorem equivalence_hom : (equivalence η e h).hom = η := rfl

/-- The inverse on each fiber is the supplied inverse functor. -/
@[simp] theorem equivalence_inv_app (X : LocallyDiscrete C) :
    ((equivalence η e h).inv.app X).toFunctor = (e X).inverse := rfl

end
end SHIGURE.SchemeDescent.PseudofunctorEquivalenceOfFibers
