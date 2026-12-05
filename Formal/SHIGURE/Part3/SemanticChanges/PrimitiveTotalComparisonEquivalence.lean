import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveTotalComparisonGroupoid
import Mathlib.CategoryTheory.Equivalence

/-! # Explicit equivalence for every primitive changing-theory object

Theorem 7.6: primitive objects and their independent comparison data present
the entire actual total-model change groupoid.

## Implementation notes

The inverse reads the actual Arrow endpoints and original primitive quotient.
Its map transports the given actual comparison along the proved whole-object
recovery equalities. The unit and counit are those equality isomorphisms, so
no chosen essential-surjectivity witness or completed equivalence is input.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges

open CategoryTheory

/-- The object bijection of Theorem 7.6, including the complete primitive sum. -/
def primitiveTotalComparisonObjectEquiv :
    PrimitiveTotalComparisonGroupoid.{u} ≃ ChangeGroupoid TotalModel.{u} where
  toFun := PrimitiveChangeObject.toCore
  invFun Y := PrimitiveChangeObject.ofArrow Y.of
  left_inv := PrimitiveChangeObject.ofArrow_toArrow
  right_inv Y := congrArg Core.mk (PrimitiveChangeObject.toArrow_ofArrow Y.of)

/-- The actual object is recovered whole; this equality orients the counit. -/
theorem primitiveTotalComparison_object_counit (Y : ChangeGroupoid TotalModel.{u}) :
    (PrimitiveChangeObject.ofArrow Y.of).toCore = Y :=
  primitiveTotalComparisonObjectEquiv.apply_symm_apply Y

/-- Counit component from whole actual-object recovery. -/
def primitiveTotalComparisonCounitComponent (Y : ChangeGroupoid TotalModel.{u}) :
    (PrimitiveChangeObject.ofArrow Y.of).toCore ≅ Y :=
  eqToIso (primitiveTotalComparison_object_counit Y)

/-- Explicit inverse: read the original object data, and transport every given
actual map along its two complete object-recovery isomorphisms. -/
def primitiveTotalComparisonInverse :
    ChangeGroupoid TotalModel.{u} ⥤ PrimitiveTotalComparisonGroupoid.{u} where
  obj Y := PrimitiveChangeObject.ofArrow Y.of
  map {Y Z} f := InducedCategory.homMk
    ((primitiveTotalComparisonCounitComponent Y).hom ≫ f ≫
      (primitiveTotalComparisonCounitComponent Z).inv)
  map_id Y := by
    apply InducedCategory.hom_ext
    change (primitiveTotalComparisonCounitComponent Y).hom ≫ 𝟙 _ ≫
      (primitiveTotalComparisonCounitComponent Y).inv = 𝟙 _
    simp only [Category.id_comp, Iso.hom_inv_id]
  map_comp {Y Z W} f g := by
    apply InducedCategory.hom_ext
    change (primitiveTotalComparisonCounitComponent Y).hom ≫ (f ≫ g) ≫
        (primitiveTotalComparisonCounitComponent W).inv =
      ((primitiveTotalComparisonCounitComponent Y).hom ≫ f ≫
        (primitiveTotalComparisonCounitComponent Z).inv) ≫
      ((primitiveTotalComparisonCounitComponent Z).hom ≫ g ≫
        (primitiveTotalComparisonCounitComponent W).inv)
    simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The inverse object retains the original Arrow with no representative choice. -/
@[simp] theorem primitiveTotalComparisonInverse_obj (Y : ChangeGroupoid TotalModel.{u}) :
    primitiveTotalComparisonInverse.obj Y = PrimitiveChangeObject.ofArrow Y.of := rfl

/-- The inverse on every map is precisely conjugation by whole-object recovery. -/
theorem primitiveTotalComparisonInverse_map {Y Z : ChangeGroupoid TotalModel.{u}}
    (f : Y ⟶ Z) :
    (primitiveTotalComparisonInverse.map f).hom =
      (primitiveTotalComparisonCounitComponent Y).hom ≫ f ≫
        (primitiveTotalComparisonCounitComponent Z).inv := rfl

/-- Every original primitive object, including both theories, models and quotient,
survives the object round trip. The normal form is the original input. -/
@[simp] theorem primitiveTotalComparisonInverse_obj_forward
    (X : PrimitiveTotalComparisonGroupoid.{u}) :
    primitiveTotalComparisonInverse.obj (primitiveTotalComparisonFunctor.obj X) = X :=
  PrimitiveChangeObject.ofArrow_toArrow X

/-- Every actual object survives the object round trip, including its actual map.
The normal form is the original actual input. -/
@[simp] theorem primitiveTotalComparisonFunctor_obj_inverse
    (Y : ChangeGroupoid TotalModel.{u}) :
    primitiveTotalComparisonFunctor.obj (primitiveTotalComparisonInverse.obj Y) = Y :=
  primitiveTotalComparison_object_counit Y

/-- Unit component from whole primitive-object recovery, oriented toward the inverse. -/
def primitiveTotalComparisonUnitComponent (X : PrimitiveTotalComparisonGroupoid.{u}) :
    X ≅ primitiveTotalComparisonInverse.obj (primitiveTotalComparisonFunctor.obj X) :=
  eqToIso (primitiveTotalComparisonInverse_obj_forward X).symm

/-- The unit's forward image is the inverse counit component. This transport
identity also reconciles the two independently proved object inverse laws. -/
theorem primitiveTotalComparison_map_unit_hom (X : PrimitiveTotalComparisonGroupoid.{u}) :
    primitiveTotalComparisonFunctor.map (primitiveTotalComparisonUnitComponent X).hom =
      (primitiveTotalComparisonCounitComponent (primitiveTotalComparisonFunctor.obj X)).inv := by
  change primitiveTotalComparisonFunctor.map
      (eqToHom (primitiveTotalComparisonInverse_obj_forward X).symm) =
    eqToHom (primitiveTotalComparison_object_counit
      (primitiveTotalComparisonFunctor.obj X)).symm
  rw [eqToHom_map]

/-- The inverse unit has the matching forward counit transport. -/
theorem primitiveTotalComparison_map_unit_inv (X : PrimitiveTotalComparisonGroupoid.{u}) :
    primitiveTotalComparisonFunctor.map (primitiveTotalComparisonUnitComponent X).inv =
      (primitiveTotalComparisonCounitComponent (primitiveTotalComparisonFunctor.obj X)).hom := by
  change primitiveTotalComparisonFunctor.map
      (eqToHom (primitiveTotalComparisonInverse_obj_forward X)) =
    eqToHom (primitiveTotalComparison_object_counit
      (primitiveTotalComparisonFunctor.obj X))
  rw [eqToHom_map]

/-- Unit naturality for every primitive comparison, checked in the faithful actual groupoid. -/
theorem primitiveTotalComparison_unit_naturality
    {X Y : PrimitiveTotalComparisonGroupoid.{u}} (f : X ⟶ Y) :
    f ≫ (primitiveTotalComparisonUnitComponent Y).hom =
      (primitiveTotalComparisonUnitComponent X).hom ≫
        primitiveTotalComparisonInverse.map (primitiveTotalComparisonFunctor.map f) := by
  apply primitiveTotalComparisonFunctor.map_injective
  rw [Functor.map_comp, Functor.map_comp, primitiveTotalComparison_map_unit_hom,
    primitiveTotalComparison_map_unit_hom]
  change f.hom ≫ (primitiveTotalComparisonCounitComponent Y.toCore).inv =
    (primitiveTotalComparisonCounitComponent X.toCore).inv ≫
      ((primitiveTotalComparisonCounitComponent X.toCore).hom ≫ f.hom ≫
        (primitiveTotalComparisonCounitComponent Y.toCore).inv)
  simp only [Iso.inv_hom_id_assoc]

/-- Counit naturality for every actual comparison follows from the explicit transported map. -/
theorem primitiveTotalComparison_counit_naturality
    {Y Z : ChangeGroupoid TotalModel.{u}} (f : Y ⟶ Z) :
    primitiveTotalComparisonFunctor.map (primitiveTotalComparisonInverse.map f) ≫
        (primitiveTotalComparisonCounitComponent Z).hom =
      (primitiveTotalComparisonCounitComponent Y).hom ≫ f := by
  simp only [primitiveTotalComparisonFunctor_map, primitiveTotalComparisonInverse_map,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The explicit unit natural isomorphism uses whole primitive-object recovery. -/
def primitiveTotalComparisonUnitIso :
    𝟭 PrimitiveTotalComparisonGroupoid.{u} ≅
      primitiveTotalComparisonFunctor ⋙ primitiveTotalComparisonInverse :=
  NatIso.ofComponents primitiveTotalComparisonUnitComponent
    (fun f => primitiveTotalComparison_unit_naturality f)

/-- The explicit counit natural isomorphism uses whole actual-object recovery. -/
def primitiveTotalComparisonCounitIso :
    primitiveTotalComparisonInverse ⋙ primitiveTotalComparisonFunctor ≅
      𝟭 (ChangeGroupoid TotalModel.{u}) :=
  NatIso.ofComponents primitiveTotalComparisonCounitComponent
    (fun f => primitiveTotalComparison_counit_naturality f)

/-- The triangle identity is the cancellation of the same object-recovery transport. -/
theorem primitiveTotalComparison_triangle (X : PrimitiveTotalComparisonGroupoid.{u}) :
    primitiveTotalComparisonFunctor.map (primitiveTotalComparisonUnitComponent X).hom ≫
      (primitiveTotalComparisonCounitComponent (primitiveTotalComparisonFunctor.obj X)).hom =
        𝟙 (primitiveTotalComparisonFunctor.obj X) := by
  rw [primitiveTotalComparison_map_unit_hom, Iso.inv_hom_id]

/-- Theorem 7.6: all primitive objects and independent comparison data are
explicitly equivalent to the whole actual total-model change groupoid. -/
def primitiveTotalComparisonEquivalence :
    PrimitiveTotalComparisonGroupoid.{u} ≌ ChangeGroupoid TotalModel.{u} where
  functor := primitiveTotalComparisonFunctor
  inverse := primitiveTotalComparisonInverse
  unitIso := primitiveTotalComparisonUnitIso
  counitIso := primitiveTotalComparisonCounitIso
  functor_unitIso_comp := primitiveTotalComparison_triangle

/-- Every primitive comparison is recovered with its unit endpoint transports. -/
theorem primitiveTotalComparison_hom_roundtrip
    {X Y : PrimitiveTotalComparisonGroupoid.{u}} (f : X ⟶ Y) :
    (primitiveTotalComparisonUnitIso.app X).hom ≫
        primitiveTotalComparisonInverse.map (primitiveTotalComparisonFunctor.map f) ≫
      (primitiveTotalComparisonUnitIso.app Y).inv = f := by
  change (primitiveTotalComparisonUnitComponent X).hom ≫ _ ≫
    (primitiveTotalComparisonUnitComponent Y).inv = f
  rw [← Category.assoc, ← primitiveTotalComparison_unit_naturality]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Every actual comparison is recovered with its counit endpoint transports. -/
theorem actualTotalComparison_hom_roundtrip
    {Y Z : ChangeGroupoid TotalModel.{u}} (f : Y ⟶ Z) :
    (primitiveTotalComparisonCounitIso.app Y).inv ≫
        primitiveTotalComparisonFunctor.map (primitiveTotalComparisonInverse.map f) ≫
      (primitiveTotalComparisonCounitIso.app Z).hom = f := by
  change (primitiveTotalComparisonCounitComponent Y).inv ≫ _ ≫
    (primitiveTotalComparisonCounitComponent Z).hom = f
  simp only [primitiveTotalComparisonFunctor_map, primitiveTotalComparisonInverse_map,
    Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- Recovering a raw comparison after the whole equivalence round trip restores
all four original independent isomorphisms and their two equations together. -/
theorem PrimitiveTotalComparison.equivalence_roundtrip
    {X Y : PrimitiveTotalComparisonGroupoid.{u}} (c : PrimitiveTotalComparison X Y) :
    PrimitiveTotalComparison.ofHom
      ((primitiveTotalComparisonUnitIso.app X).hom ≫
          primitiveTotalComparisonInverse.map (primitiveTotalComparisonFunctor.map c.toHom) ≫
        (primitiveTotalComparisonUnitIso.app Y).inv) = c := by
  rw [primitiveTotalComparison_hom_roundtrip, PrimitiveTotalComparison.ofHom_toHom]

/-- The literal dependent four-isomorphism input is restored as a whole Σ. -/
theorem PrimitiveTotalComparison.equivalence_roundtrip_data
    {X Y : PrimitiveTotalComparisonGroupoid.{u}} (c : PrimitiveTotalComparison X Y) :
    (PrimitiveTotalComparison.ofHom
      ((primitiveTotalComparisonUnitIso.app X).hom ≫
          primitiveTotalComparisonInverse.map (primitiveTotalComparisonFunctor.map c.toHom) ≫
        (primitiveTotalComparisonUnitIso.app Y).inv)).val = c.val :=
  congrArg Subtype.val c.equivalence_roundtrip

/-- Every actual comparison's entire Arrow isomorphism is restored by the round trip. -/
theorem actualTotalComparison_iso_roundtrip
    {Y Z : ChangeGroupoid TotalModel.{u}} (f : Y ⟶ Z) :
    ((primitiveTotalComparisonCounitIso.app Y).inv ≫
        primitiveTotalComparisonFunctor.map (primitiveTotalComparisonInverse.map f) ≫
      (primitiveTotalComparisonCounitIso.app Z).hom).iso = f.iso :=
  congrArg CoreHom.iso (actualTotalComparison_hom_roundtrip f)

end SHIGURE.SemanticChanges
