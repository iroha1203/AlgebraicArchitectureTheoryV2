import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
import Mathlib.CategoryTheory.Groupoid.Discrete
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Core

/-! # Groupoid fibers used by Chapter 8

## Implementation notes

The two-fiber products are mathlib's `CategoricalPullback`, rather than a
second implementation of the same construction. The pullback groupoid instance
supplies componentwise inverses when both source categories are groupoids.
The singleton leg is a discrete category, including when the fixed object
has nontrivial automorphisms.
-/

universe u₁ u₂ u₃ u₄ u₅ u₆ v₁ v₂ v₃ v₄ v₅ v₆

namespace SHIGURE.ConstrainedChanges

open CategoryTheory CategoryTheory.Limits

/-- The full subcategories used for independent admissibility retain
all inverses from their ambient comparison groupoid. -/
instance fullSubcategoryGroupoid {G : Type u₁} [Groupoid.{v₁} G]
    (P : ObjectProperty G) : Groupoid P.FullSubcategory :=
  Groupoid.ofFullyFaithfulToGroupoid P.ι P.fullyFaithfulι

variable {C : Type u₁} {M : Type u₂} {D : Type u₃}
  [Category.{v₁} C] [Category.{v₂} M] [Category.{v₃} D]

/-- Groupoid instance for Construction 8.8 and Definition 8.11. Componentwise invertibility in the
two input categories supplies inverses for compatible pairs in the pullback. -/
noncomputable instance categoricalPullbackGroupoid [IsGroupoid C] [IsGroupoid D]
    (F : C ⥤ M) (G : D ⥤ M) :
    Groupoid (CategoricalPullback F G) :=
  Groupoid.ofIsIso fun f => (CategoricalPullback.isIso_iff F G f).mpr ⟨inferInstance, inferInstance⟩

/-- The fixed-endpoint two-fiber of Construction 8.8; the specified
isomorphism is retained as data. -/
abbrev EndpointFiber (F : C ⥤ M) (a : M) :=
  CategoricalPullback F ((Functor.const (Discrete PUnit.{1})).obj a)

/-- Object constructor for Construction 8.8. The chosen endpoint isomorphism supplies the gluing
data over the unique object of the terminal groupoid. -/
@[simps!]
def endpointFiberObj (F : C ⥤ M) (a : M) (c : C) (α : F.obj c ≅ a) :
    EndpointFiber F a := ⟨c, ⟨PUnit.unit⟩, α⟩

/-- The exact comparison condition of Construction 8.8. -/
theorem endpointFiber_hom_condition (F : C ⥤ M) (a : M)
    {x y : EndpointFiber F a} (f : x ⟶ y) :
    F.map f.fst ≫ y.iso.hom = x.iso.hom := by
  simp

/-- Constructor API for endpoint comparisons; no change of fixed
identification is forgotten. -/
@[simps!]
def endpointFiberHom (F : C ⥤ M) (a : M) {x y : EndpointFiber F a}
    (f : x.fst ⟶ y.fst) (comm : F.map f ≫ y.iso.hom = x.iso.hom) : x ⟶ y where
  fst := f
  snd := eqToHom (Subsingleton.elim _ _)
  w := by simpa using comm

variable {C' : Type u₄} {M' : Type u₅} {D' : Type u₆}
  [Category.{v₄} C'] [Category.{v₅} M'] [Category.{v₆} D']

/-- Transport API: component functors and their commuting comparison
isomorphisms act on the actual mathlib two-fiber product. This is the
fiberwise operation behind coefficient and context pseudonaturality. -/
@[simps!]
def pullbackMap {F : C ⥤ M} {G : D ⥤ M} {F' : C' ⥤ M'} {G' : D' ⥤ M'}
    (L : C ⥤ C') (B : M ⥤ M') (R : D ⥤ D')
    (eL : L ⋙ F' ≅ F ⋙ B) (eR : R ⋙ G' ≅ G ⋙ B) :
    CategoricalPullback F G ⥤ CategoricalPullback F' G' where
  obj x :=
    { fst := L.obj x.fst
      snd := R.obj x.snd
      iso := eL.app x.fst ≪≫ B.mapIso x.iso ≪≫ (eR.app x.snd).symm }
  map {x y} f :=
    { fst := L.map f.fst
      snd := R.map f.snd
      w := by
        have hl := eL.hom.naturality f.fst
        have hr := eR.inv.naturality f.snd
        dsimp only [Functor.comp_map] at hl hr
        dsimp
        simp only [Category.assoc]
        rw [reassoc_of% hl, ← B.map_comp_assoc, f.w, B.map_comp_assoc, hr] }
  map_id _ := CategoricalPullback.hom_ext (by simp) (by simp)
  map_comp _ _ := CategoricalPullback.hom_ext (by simp) (by simp)

/-- Pullback transport preserves the displayed gluing isomorphism,
including both pseudofunctor comparison components. -/
theorem pullbackMap_obj_iso {F : C ⥤ M} {G : D ⥤ M}
    {F' : C' ⥤ M'} {G' : D' ⥤ M'}
    (L : C ⥤ C') (B : M ⥤ M') (R : D ⥤ D')
    (eL : L ⋙ F' ≅ F ⋙ B) (eR : R ⋙ G' ≅ G ⋙ B)
    (x : CategoricalPullback F G) :
    ((pullbackMap L B R eL eR).obj x).iso =
      eL.app x.fst ≪≫ B.mapIso x.iso ≪≫ (eR.app x.snd).symm := rfl

end SHIGURE.ConstrainedChanges
