import Formal.SHIGURE.Part7.LocalReconstruction.ReadingFunctor
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-! # Restricting a primitive comparison to written conditions (Theorem 22.2a)

## Implementation notes

The table tests and the semantic Laws are separate object properties.
Defining admissible tables as an essential image would hide the reverse
implication. We instead use a pointwise comparison of the tests and keep
the original maps on the two full subcategories. This also permits rank
and carrier conditions with no chosen frames in the data.
-/

universe u v

namespace SHIGURE.Reconstruction.ReadingFunctor

open CategoryTheory

variable {L C : Type u} [Category.{v} L] [Category.{v} C]
    {A : L ⥤ C} {P : ObjectProperty L} {Q : ObjectProperty C}
    (tests : ∀ X, P X ↔ Q (A.obj X))

/-- Restrict assembly to the objects satisfying the specified independent tests. -/
def restrict : P.FullSubcategory ⥤ Q.FullSubcategory where
  obj X := ⟨A.obj X.obj, (tests X.obj).mp X.property⟩
  map f := ObjectProperty.homMk (A.map f.hom)
  map_id X := ObjectProperty.hom_ext _ (A.map_id X.obj)
  map_comp f g := ObjectProperty.hom_ext _ (A.map_comp f.hom g.hom)

/-- The map on the full subcategory is the original map on comparisons. -/
theorem restrict_map {X Y : P.FullSubcategory} (f : X ⟶ Y) :
    ((restrict tests).map f).hom = A.map f.hom := rfl

/-- Every comparison of admitted structures can still be read on the prescribed tables. -/
def restrictFullyFaithful (a : A.FullyFaithful) : (restrict tests).FullyFaithful where
  preimage f := ObjectProperty.homMk (a.preimage f.hom)
  map_preimage f := ObjectProperty.hom_ext _ (a.map_preimage f.hom)
  preimage_map f := ObjectProperty.hom_ext _ (a.preimage_map f.hom)

variable (N : C → L) (recover : ∀ X, A.obj (N X) = X)

/-- The local test holds on a reading by reflection of each written condition. -/
def readObject (X : Q.FullSubcategory) : P.FullSubcategory :=
  ⟨N X.obj, (tests _).mpr ((recover X.obj).symm ▸ X.property)⟩

/-- Both strict round trips restrict to the two full subcategories. -/
def restrictIso (a : A.FullyFaithful) (back : ∀ X, N (A.obj X) = X) :
    Cat.of Q.FullSubcategory ≅ Cat.of P.FullSubcategory :=
  iso (restrictFullyFaithful tests a) (readObject tests N recover)
    (fun X => ObjectProperty.FullSubcategory.ext (recover X.obj))
    (fun X => ObjectProperty.FullSubcategory.ext (back X.obj))

end SHIGURE.Reconstruction.ReadingFunctor
