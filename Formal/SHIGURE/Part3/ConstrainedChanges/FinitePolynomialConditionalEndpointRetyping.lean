import Mathlib.CategoryTheory.Core

/-! # Retyping endpoint triangles along model isomorphisms -/

namespace SHIGURE.ConstrainedChanges

open CategoryTheory

variable {M : Type*} [Category M]

/-- The core comparison equation retains the exact equation of the
underlying forwards arrows. -/
theorem coreEndpointTriangle {X Y Z : Core M}
    {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (triangle : f ≫ g = h) :
    f.iso.hom ≫ g.iso.hom = h.iso.hom :=
  congrArg (fun u => u.iso.hom) triangle

/-- A commuting change of endpoint presentation gives the corresponding
crossed equation with the presentation isomorphism reversed. -/
theorem endpointPresentation_inverse {X X' Y Y' : M}
    (x : X ≅ X') (y : Y ≅ Y') {f : X ⟶ Y} {g : X' ⟶ Y'}
    (natural : f ≫ y.hom = x.hom ≫ g) :
    g ≫ y.inv = x.inv ≫ f := by
  calc
    _ = (x.inv ≫ (x.hom ≫ g)) ≫ y.inv := by
      rw [Iso.inv_hom_id_assoc]
    _ = (x.inv ≫ (f ≫ y.hom)) ≫ y.inv := by rw [natural]
    _ = _ := by simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Read a fixed-endpoint triangle in the retyped endpoints, without
changing the original native arrows. -/
theorem retypeEndpointTriangle {X Y Z X' Y' Z' : M}
    (x : X ≅ X') (y : Y ≅ Y') (z : Z ≅ Z') {f : X ⟶ Y} {g : X' ⟶ Y'}
    {αX : X ⟶ Z} {αY : Y ⟶ Z}
    (natural : f ≫ y.hom = x.hom ≫ g) (triangle : f ≫ αY = αX) :
    g ≫ (y.inv ≫ αY ≫ z.hom) = x.inv ≫ αX ≫ z.hom := by
  calc
    _ = (g ≫ y.inv) ≫ (αY ≫ z.hom) := (Category.assoc _ _ _).symm
    _ = (x.inv ≫ f) ≫ (αY ≫ z.hom) :=
      congrArg (fun h => h ≫ αY ≫ z.hom) (endpointPresentation_inverse x y natural)
    _ = x.inv ≫ (f ≫ αY) ≫ z.hom := by simp only [Category.assoc]
    _ = _ := by rw [triangle]

/-- Put a retyped fixed-endpoint triangle back in its original presentations. -/
theorem unretypeEndpointTriangle {X Y Z X' Y' Z' : M}
    (x : X ≅ X') (y : Y ≅ Y') (z : Z ≅ Z') {f : X ⟶ Y} {g : X' ⟶ Y'}
    {αX : X' ⟶ Z'} {αY : Y' ⟶ Z'}
    (natural : f ≫ y.hom = x.hom ≫ g) (triangle : g ≫ αY = αX) :
    f ≫ (y.hom ≫ αY ≫ z.inv) = x.hom ≫ αX ≫ z.inv := by
  calc
    _ = (f ≫ y.hom) ≫ (αY ≫ z.inv) := (Category.assoc _ _ _).symm
    _ = (x.hom ≫ g) ≫ (αY ≫ z.inv) := congrArg (fun h => h ≫ αY ≫ z.inv) natural
    _ = x.hom ≫ (g ≫ αY) ≫ z.inv := by simp only [Category.assoc]
    _ = _ := by rw [triangle]

end SHIGURE.ConstrainedChanges
