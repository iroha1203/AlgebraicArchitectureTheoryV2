import Mathlib.CategoryTheory.Category.Cat

/-! # Strict inversion of a functor bijective on objects and arrows for Corollary 11.25

## Implementation notes

Unify.inverse takes a chosen fully faithful structure and uses its
preimage operation. Here the proofs for the original restriction and
for the change of shared coordinates both give bijections on hom sets.
Choosing directly from these proofs exposes the transported arrow in
lift_map and lets the existence test use back with only the object
bijection. This avoids a separate choice of fully faithful structure.
-/

noncomputable section
namespace SHIGURE.Ariadne.Replacement
open CategoryTheory
universe u v w t
variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{t} D]
  (F : C ⥤ D) (h : Function.Bijective F.obj)
  (p : ∀ a b, Function.Bijective (F.map (X := a) (Y := b)))

/-- Recover an object from its image by uniqueness. -/
def back (x : D) : C := (h.2 x).choose

/-- Recovery preserves the specified object, even before passing to isomorphism. -/
theorem back_eq (x : D) : F.obj (back F h x) = x := (h.2 x).choose_spec

/-- Transport the two endpoints, then use the unique arrow above the resulting map. -/
def lift {x y : D} (f : x ⟶ y) : back F h x ⟶ back F h y :=
  ((p _ _).2 (eqToHom (back_eq F h x) ≫ f ≫ eqToHom (back_eq F h y).symm)).choose

/-- The lifted arrow returns the original one up to equality transport. -/
theorem lift_map {x y : D} (f : x ⟶ y) :
    F.map (lift F h p f) = eqToHom (back_eq F h x) ≫ f ≫ eqToHom (back_eq F h y).symm :=
  ((p _ _).2 _).choose_spec

/-- The inverse functor obtained from the two bijections. -/
def inverse : D ⥤ C where
  obj := back F h
  map := lift F h p
  map_id _ := by apply (p _ _).1; simp [lift_map]
  map_comp _ _ := by apply (p _ _).1; simp [lift_map]

/-- Strict right inverse, with no change of the shared datum. -/
theorem inverse_project : inverse F h p ⋙ F = 𝟭 D :=
  CategoryTheory.Functor.ext (back_eq F h) fun _ _ f => lift_map F h p f

/-- Strict left inverse on actual objects and comparisons. -/
theorem project_inverse : F ⋙ inverse F h p = 𝟭 C := by
  refine CategoryTheory.Functor.ext (fun x => h.1 (back_eq F h (F.obj x))) ?_
  intro x y f
  apply (p _ _).1
  change F.map (lift F h p (F.map f)) = _
  rw [lift_map,F.map_comp,F.map_comp,eqToHom_map,eqToHom_map]
  rfl

end SHIGURE.Ariadne.Replacement
