import Formal.SHIGURE.Part4.DoubleDescent.TensorCoverEquivalence

/-!
# Restricting effective descent by local conditions

## Implementation notes

A Law is a property of a structure. It adds no new data to a morphism.
We therefore use mathlib full subcategories on both sides and keep the
original restriction on arrows. Requiring the condition to be invariant
under isomorphism only on the target suffices for essential surjectivity.
-/

noncomputable section
namespace SHIGURE.TensorLaws
open CategoryTheory
universe u v w t
variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{t} D]
  (F : C ⥤ D) (P : ObjectProperty C) (Q : ObjectProperty D)
  (test : ∀ A, P A ↔ Q (F.obj A))

/-- Restriction to structures satisfying a condition tested locally. -/
def restrict : P.FullSubcategory ⥤ Q.FullSubcategory :=
  Q.lift (P.ι ⋙ F) (fun A => (test A.obj).mp A.property)

/-- Local conditions leave the underlying arrows unchanged. -/
theorem restrict_map {A B : P.FullSubcategory} (m : A ⟶ B) :
    ((restrict F P Q test).map m).hom = F.map m.hom := rfl

/-- Restriction remains an equivalence for any condition which can be
tested on the cover and transported along the comparison isomorphism. -/
theorem restrict_isEquivalence [F.IsEquivalence]
    (transport : ∀ {A B}, (A ≅ B) → Q A → Q B) :
    (restrict F P Q test).IsEquivalence where
  faithful := ⟨fun {_ _} _ _ h =>
    ObjectProperty.hom_ext _ (F.map_injective (congrArg (fun x => x.hom) h))⟩
  full := ⟨fun {_ _} m => ⟨ObjectProperty.homMk (F.preimage m.hom),
    ObjectProperty.hom_ext _ (F.map_preimage m.hom)⟩⟩
  essSurj := ⟨fun A => ⟨⟨F.objPreimage A.obj, (test _).mpr
    (transport (F.objObjPreimageIso A.obj).symm A.property)⟩,
    ⟨ObjectProperty.isoMk _ (F.objObjPreimageIso A.obj)⟩⟩⟩

end SHIGURE.TensorLaws
