import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Functor.FullyFaithful

/-! # Realizations with specified local identifications in Theorem 10.6

## Implementation notes

A preimage up to isomorphism without the chosen isomorphism would
lose the condition that the comparison preserve the given local
identifications. Keep that map in the data, separately for every
local object. The projection to the global category is unrestricted:
the arrows to be lifted need not be isomorphisms.
-/

noncomputable section
namespace SHIGURE.Reconstruction
open CategoryTheory
universe u v w t
variable {A : Type u} [Category.{v} A] {D : Type w} [Category.{t} D] {R : A ⥤ D}
  {X Y Z : D}

/-- A global object equipped with the identification with the prescribed local data. -/
structure Lift (R : A ⥤ D) (X : D) where
  /-- The recovered object. -/
  obj : A
  /-- The specified identification of its restrictions. -/
  localIso : R.obj obj ≅ X

/-- A single reconstruction from an essentially surjective comparison. -/
def choose (R : A ⥤ D) [R.EssSurj] (X : D) : Lift R X :=
  ⟨R.objPreimage X, R.objObjPreimageIso X⟩

/-- A reconstruction for a second standard presentation uses the same global object. -/
def change {S : A ⥤ D} (e : R ≅ S) (B : Lift S X) : Lift R X :=
  ⟨B.obj, e.app B.obj ≪≫ B.localIso⟩

/-- In the new presentation the comparison is inserted before the identification. -/
theorem change_hom {S : A ⥤ D} (e : R ≅ S) (B : Lift S X) :
    (change e B).localIso.hom = e.hom.app B.obj ≫ B.localIso.hom := rfl

namespace Lift
variable (B : Lift R X) (C : Lift R Y) [R.Full]

/-- Recover any structure map from its local family. -/
def descend (f : X ⟶ Y) : B.obj ⟶ C.obj :=
  R.preimage (B.localIso.hom ≫ f ≫ C.localIso.inv)

/-- The local formula, with the prescribed trivializations on both sides. -/
theorem formula (f : X ⟶ Y) :
    R.map (B.descend C f) = B.localIso.hom ≫ f ≫ C.localIso.inv :=
  R.map_preimage _

/-- The recovered structure map induces precisely the given map. -/
theorem comm (f : X ⟶ Y) :
    R.map (B.descend C f) ≫ C.localIso.hom = B.localIso.hom ≫ f := by
  rw [B.formula C, Category.assoc, Category.assoc, C.localIso.inv_hom_id, Category.comp_id]

/-- Local agreement forces equality of the recovered arrows. -/
theorem unique [R.Faithful] {f : X ⟶ Y} (g : B.obj ⟶ C.obj)
    (h : R.map g ≫ C.localIso.hom = B.localIso.hom ≫ f) : g = B.descend C f :=
  R.map_injective ((cancel_mono C.localIso.hom).mp (h.trans (B.comm C f).symm))

end Lift
end SHIGURE.Reconstruction
