import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorTotalObjects
import Formal.SHIGURE.Part3.SemanticChanges.TotalComparisonArrowIsomorphisms

/-! # All original tensor mixed comparisons in the actual total change groupoid

The four independent component isomorphisms and both explicit squares come
from the completed generic TotalComparison API. Mathlib's induced equivalence
uses the proved whole-object bijection and its original inverse objects.
-/

universe u j h
noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory

open CategoryTheory

variable {k : Type u} [CommRing k] {J : Type j} [Category.{h} J]

/-- The original independent object data biject with all actual total change objects. -/
def totalMixedObjectEquiv (E : J ⥤ Presentation k) (R : CommAlgCat.{u} k) :
    TotalMixedObject E R ≃ ChangeGroupoid (TotalCategory (mixedSemantics E R)) where
  toFun X := ⟨X.toArrow⟩
  invFun X := TotalMixedObject.ofArrow X.of
  left_inv := TotalMixedObject.ofArrow_toArrow
  right_inv X := by
    cases X with
    | mk a => exact congrArg Core.mk (TotalMixedObject.toArrow_ofArrow a)

/-- The native mixed groupoid reuses the existing actual total change comparisons. -/
abbrev TotalMixedGroupoid (E : J ⥤ Presentation k) (R : CommAlgCat.{u} k) :=
  InducedCategory (ChangeGroupoid (TotalCategory (mixedSemantics E R)))
    (totalMixedObjectEquiv E R)

/-- All mixed objects and all comparisons use mathlib's existing induced equivalence. -/
def totalMixedEquivalence (E : J ⥤ Presentation k) (R : CommAlgCat.{u} k) :
    TotalMixedGroupoid E R ≌ ChangeGroupoid (TotalCategory (mixedSemantics E R)) :=
  Equivalence.induced (totalMixedObjectEquiv E R)

variable {E : J ⥤ Presentation k} {R : CommAlgCat.{u} k}

/-- The explicit inverse reads the original index, both models, and all primitive maps. -/
@[simp] theorem totalMixedEquivalence_inverse_obj
    (X : ChangeGroupoid (TotalCategory (mixedSemantics E R))) :
    (totalMixedEquivalence E R).inverse.obj X = TotalMixedObject.ofArrow X.of := rfl

/-- The forward functor retains the entire originally generated total arrow. -/
@[simp] theorem totalMixedEquivalence_functor_obj (X : TotalMixedGroupoid E R) :
    ((totalMixedEquivalence E R).functor.obj X).of = X.toArrow := rfl

/-- Theorem 7.6 tensor inverse law. Reconstructing the total arrow recovers the chosen index arrow,
independent models and primitive linear maps together. -/
@[simp] theorem totalMixedEquivalence_inverse_forward (X : TotalMixedGroupoid E R) :
    (totalMixedEquivalence E R).inverse.obj ((totalMixedEquivalence E R).functor.obj X) = X :=
  TotalMixedObject.ofArrow_toArrow X

/-- Every actual total change object is recovered whole. -/
@[simp] theorem totalMixedEquivalence_forward_inverse
    (X : ChangeGroupoid (TotalCategory (mixedSemantics E R))) :
    (totalMixedEquivalence E R).functor.obj ((totalMixedEquivalence E R).inverse.obj X) = X :=
  (totalMixedObjectEquiv E R).apply_symm_apply X

/-- The independent original α, β, a and b satisfy the actual theory and κ-state squares. -/
abbrev TotalMixedComparison (X Y : TotalMixedGroupoid E R) :=
  TotalComparison (mixedSemantics E R) X.edge Y.edge

namespace TotalMixedComparison

variable {X Y : TotalMixedGroupoid E R}

/-- The completed generic comparison classification recovers every native mixed comparison. -/
def homEquiv (X Y : TotalMixedGroupoid E R) : TotalMixedComparison X Y ≃ (X ⟶ Y) :=
  (totalComparisonChangeHomEquiv (mixedSemantics E R) X.edge Y.edge).trans
    (InducedCategory.homEquiv
      (D := ChangeGroupoid (TotalCategory (mixedSemantics E R)))
      (F := totalMixedObjectEquiv E R) (X := X) (Y := Y)).symm

/-- Assemble a whole actual comparison from the four independent original isomorphisms. -/
def toHom (c : TotalMixedComparison X Y) : X ⟶ Y := homEquiv X Y c

/-- Extract the four original isomorphisms and both complete square equations from any comparison. -/
def ofHom (f : X ⟶ Y) : TotalMixedComparison X Y := (homEquiv X Y).symm f

/-- The whole original comparison input survives the forward and reverse construction. -/
@[simp] theorem ofHom_toHom (c : TotalMixedComparison X Y) : ofHom c.toHom = c :=
  (homEquiv X Y).symm_apply_apply c

/-- Every native comparison is reconstructed in its entirety. -/
@[simp] theorem toHom_ofHom (f : X ⟶ Y) : (ofHom f).toHom = f :=
  (homEquiv X Y).apply_symm_apply f

/-- The generated core morphism retains the original complete actual arrow isomorphism. -/
@[simp] theorem toHom_iso (c : TotalMixedComparison X Y) :
    c.toHom.hom.iso = c.toArrowIso :=
  totalComparisonChangeHomEquiv_iso (mixedSemantics E R) X.edge Y.edge c

/-- The original source theory comparison is retained exactly. -/
@[simp] theorem toHom_sourceTheory (c : TotalMixedComparison X Y) :
    c.toHom.hom.iso.hom.left.base = c.val.source.theoryIso.hom := by
  rw [toHom_iso]
  exact TotalComparison.toArrowIso_sourceTheoryHom c

/-- The independent original target theory comparison is retained exactly. -/
@[simp] theorem toHom_targetTheory (c : TotalMixedComparison X Y) :
    c.toHom.hom.iso.hom.right.base = c.val.target.theoryIso.hom := by
  rw [toHom_iso]
  exact TotalComparison.toArrowIso_targetTheoryHom c

/-- The whole original source-state comparison is retained exactly. -/
@[simp] theorem toHom_sourceState (c : TotalMixedComparison X Y) :
    c.toHom.hom.iso.hom.left.fiber = c.val.source.stateIso.hom :=
  TotalComparison.toArrowIso_sourceStateHom c

/-- The whole independent original target-state comparison is retained exactly. -/
@[simp] theorem toHom_targetState (c : TotalMixedComparison X Y) :
    c.toHom.hom.iso.hom.right.fiber = c.val.target.stateIso.hom :=
  TotalComparison.toArrowIso_targetStateHom c

end TotalMixedComparison

/-- The full original native mixed map is recovered with the actual unit endpoint transports. -/
theorem totalMixedEquivalence_map_roundtrip {X Y : TotalMixedGroupoid E R} (f : X ⟶ Y) :
    ((totalMixedEquivalence E R).unitIso.app X).hom ≫
        (totalMixedEquivalence E R).inverse.map ((totalMixedEquivalence E R).functor.map f) ≫
      ((totalMixedEquivalence E R).unitIso.app Y).inv = f := by
  have n := (totalMixedEquivalence E R).unit_naturality f
  change ((totalMixedEquivalence E R).unitIso.app X).hom ≫
      (totalMixedEquivalence E R).inverse.map ((totalMixedEquivalence E R).functor.map f) =
    f ≫ ((totalMixedEquivalence E R).unitIso.app Y).hom at n
  have afterInverse := congrArg
    (fun q => q ≫ ((totalMixedEquivalence E R).unitIso.app Y).inv) n
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using afterInverse

/-- Whole raw comparison recovery includes both theory and both original state isomorphisms. -/
theorem totalMixedComparison_roundtrip {X Y : TotalMixedGroupoid E R}
    (c : TotalMixedComparison X Y) :
    TotalMixedComparison.ofHom
      (((totalMixedEquivalence E R).unitIso.app X).hom ≫
          (totalMixedEquivalence E R).inverse.map
            ((totalMixedEquivalence E R).functor.map c.toHom) ≫
        ((totalMixedEquivalence E R).unitIso.app Y).inv) = c := by
  rw [totalMixedEquivalence_map_roundtrip, TotalMixedComparison.ofHom_toHom]

end SHIGURE.SemanticChanges.TensorTheory

namespace SHIGURE.SemanticChanges.TensorTheory.Specified

open CategoryTheory

variable {k : Type u} [CommRing k] {J : Type j} [Category.{h} J]

/-- The original independent object data biject with all actual total change objects. -/
def totalMixedObjectEquiv (E : J ⥤ Presentation k) (R : CommAlgCat.{u} k) :
    TotalMixedObject E R ≃ ChangeGroupoid (TotalCategory (mixedSemantics E R)) where
  toFun X := ⟨X.toArrow⟩
  invFun X := TotalMixedObject.ofArrow X.of
  left_inv := TotalMixedObject.ofArrow_toArrow
  right_inv X := by
    cases X with
    | mk a => exact congrArg Core.mk (TotalMixedObject.toArrow_ofArrow a)

/-- The native mixed groupoid reuses the existing actual total change comparisons. -/
abbrev TotalMixedGroupoid (E : J ⥤ Presentation k) (R : CommAlgCat.{u} k) :=
  InducedCategory (ChangeGroupoid (TotalCategory (mixedSemantics E R)))
    (totalMixedObjectEquiv E R)

/-- All mixed objects and all comparisons use mathlib's existing induced equivalence. -/
def totalMixedEquivalence (E : J ⥤ Presentation k) (R : CommAlgCat.{u} k) :
    TotalMixedGroupoid E R ≌ ChangeGroupoid (TotalCategory (mixedSemantics E R)) :=
  Equivalence.induced (totalMixedObjectEquiv E R)

variable {E : J ⥤ Presentation k} {R : CommAlgCat.{u} k}

/-- The explicit inverse reads the original index, both models, and all primitive maps. -/
@[simp] theorem totalMixedEquivalence_inverse_obj
    (X : ChangeGroupoid (TotalCategory (mixedSemantics E R))) :
    (totalMixedEquivalence E R).inverse.obj X = TotalMixedObject.ofArrow X.of := rfl

/-- The forward functor retains the entire originally generated total arrow. -/
@[simp] theorem totalMixedEquivalence_functor_obj (X : TotalMixedGroupoid E R) :
    ((totalMixedEquivalence E R).functor.obj X).of = X.toArrow := rfl

/-- Theorem 7.6 specified inverse law. The arrow reconstruction retains the full mixed object,
including the endpoints with their specified domains. -/
@[simp] theorem totalMixedEquivalence_inverse_forward (X : TotalMixedGroupoid E R) :
    (totalMixedEquivalence E R).inverse.obj ((totalMixedEquivalence E R).functor.obj X) = X :=
  TotalMixedObject.ofArrow_toArrow X

/-- Every actual total change object is recovered whole. -/
@[simp] theorem totalMixedEquivalence_forward_inverse
    (X : ChangeGroupoid (TotalCategory (mixedSemantics E R))) :
    (totalMixedEquivalence E R).functor.obj ((totalMixedEquivalence E R).inverse.obj X) = X :=
  (totalMixedObjectEquiv E R).apply_symm_apply X

/-- The independent original α, β, a and b satisfy the actual theory and κ-state squares. -/
abbrev TotalMixedComparison (X Y : TotalMixedGroupoid E R) :=
  TotalComparison (mixedSemantics E R) X.edge Y.edge

namespace TotalMixedComparison

variable {X Y : TotalMixedGroupoid E R}

/-- The completed generic comparison classification recovers every native mixed comparison. -/
def homEquiv (X Y : TotalMixedGroupoid E R) : TotalMixedComparison X Y ≃ (X ⟶ Y) :=
  (totalComparisonChangeHomEquiv (mixedSemantics E R) X.edge Y.edge).trans
    (InducedCategory.homEquiv
      (D := ChangeGroupoid (TotalCategory (mixedSemantics E R)))
      (F := totalMixedObjectEquiv E R) (X := X) (Y := Y)).symm

/-- Assemble a whole actual comparison from the four independent original isomorphisms. -/
def toHom (c : TotalMixedComparison X Y) : X ⟶ Y := homEquiv X Y c

/-- Extract the four original isomorphisms and both complete square equations from any comparison. -/
def ofHom (f : X ⟶ Y) : TotalMixedComparison X Y := (homEquiv X Y).symm f

/-- The whole original comparison input survives the forward and reverse construction. -/
@[simp] theorem ofHom_toHom (c : TotalMixedComparison X Y) : ofHom c.toHom = c :=
  (homEquiv X Y).symm_apply_apply c

/-- Every native comparison is reconstructed in its entirety. -/
@[simp] theorem toHom_ofHom (f : X ⟶ Y) : (ofHom f).toHom = f :=
  (homEquiv X Y).apply_symm_apply f

/-- The generated core morphism retains the original complete actual arrow isomorphism. -/
@[simp] theorem toHom_iso (c : TotalMixedComparison X Y) :
    c.toHom.hom.iso = c.toArrowIso :=
  totalComparisonChangeHomEquiv_iso (mixedSemantics E R) X.edge Y.edge c

/-- The original source theory comparison is retained exactly. -/
@[simp] theorem toHom_sourceTheory (c : TotalMixedComparison X Y) :
    c.toHom.hom.iso.hom.left.base = c.val.source.theoryIso.hom := by
  rw [toHom_iso]
  exact TotalComparison.toArrowIso_sourceTheoryHom c

/-- The independent original target theory comparison is retained exactly. -/
@[simp] theorem toHom_targetTheory (c : TotalMixedComparison X Y) :
    c.toHom.hom.iso.hom.right.base = c.val.target.theoryIso.hom := by
  rw [toHom_iso]
  exact TotalComparison.toArrowIso_targetTheoryHom c

/-- The whole original source-state comparison is retained exactly. -/
@[simp] theorem toHom_sourceState (c : TotalMixedComparison X Y) :
    c.toHom.hom.iso.hom.left.fiber = c.val.source.stateIso.hom :=
  TotalComparison.toArrowIso_sourceStateHom c

/-- The whole independent original target-state comparison is retained exactly. -/
@[simp] theorem toHom_targetState (c : TotalMixedComparison X Y) :
    c.toHom.hom.iso.hom.right.fiber = c.val.target.stateIso.hom :=
  TotalComparison.toArrowIso_targetStateHom c

end TotalMixedComparison

/-- The full original native mixed map is recovered with the actual unit endpoint transports. -/
theorem totalMixedEquivalence_map_roundtrip {X Y : TotalMixedGroupoid E R} (f : X ⟶ Y) :
    ((totalMixedEquivalence E R).unitIso.app X).hom ≫
        (totalMixedEquivalence E R).inverse.map ((totalMixedEquivalence E R).functor.map f) ≫
      ((totalMixedEquivalence E R).unitIso.app Y).inv = f := by
  have n := (totalMixedEquivalence E R).unit_naturality f
  change ((totalMixedEquivalence E R).unitIso.app X).hom ≫
      (totalMixedEquivalence E R).inverse.map ((totalMixedEquivalence E R).functor.map f) =
    f ≫ ((totalMixedEquivalence E R).unitIso.app Y).hom at n
  have afterInverse := congrArg
    (fun q => q ≫ ((totalMixedEquivalence E R).unitIso.app Y).inv) n
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using afterInverse

/-- Whole raw comparison recovery includes both theory and both original state isomorphisms. -/
theorem totalMixedComparison_roundtrip {X Y : TotalMixedGroupoid E R}
    (c : TotalMixedComparison X Y) :
    TotalMixedComparison.ofHom
      (((totalMixedEquivalence E R).unitIso.app X).hom ≫
          (totalMixedEquivalence E R).inverse.map
            ((totalMixedEquivalence E R).functor.map c.toHom) ≫
        ((totalMixedEquivalence E R).unitIso.app Y).inv) = c := by
  rw [totalMixedEquivalence_map_roundtrip, TotalMixedComparison.ofHom_toHom]

end SHIGURE.SemanticChanges.TensorTheory.Specified
