import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Category.Preorder

/-!
# Restriction comparisons for descent on inclusion covers (Definition 10.2)

## Implementation notes

Use the strict category-valued presheaf of Chapter 3 as input. Its
composition equalities give the comparison isomorphisms between
successive restrictions and a single restriction. These comparisons
occur even on a pair of identical patches.
-/

noncomputable section
namespace SHIGURE.Inclusion
open CategoryTheory Opposite
universe u v w
variable {C : Type u} [Preorder C] (F : Cᵒᵖ ⥤ Cat.{v,w}) {U V W Z : C}

/-- Category of realizations at a context. -/
abbrev Fiber (U : C) := F.obj (op U)

/-- Restriction of realizations and all their morphisms. -/
abbrev res (h : V ≤ U) : Fiber F U ⥤ Fiber F V :=
  (F.map (homOfLE h).op).toFunctor

/-- Comparison equality for a chain of two inclusions. -/
theorem res_comp (h : V ≤ U) (g : W ≤ V) :
    res F h ⋙ res F g = res F (g.trans h) := by
  exact (congrArg Cat.Hom.toFunctor (F.map_comp (homOfLE h).op (homOfLE g).op)).symm

/-- Comparison at an individual object. -/
theorem successive (h : V ≤ U) (g : W ≤ V) (A : Fiber F U) :
    (res F g).obj ((res F h).obj A) = (res F (g.trans h)).obj A :=
  Functor.congr_obj (res_comp F h g) A

/-- Restrict an arrow between two reducts along a further inclusion. -/
def pull {T : C} {h : V ≤ U} {k : V ≤ T} {A : Fiber F U} {B : Fiber F T}
    (f : (res F h).obj A ⟶ (res F k).obj B) (g : W ≤ V) :
    (res F (g.trans h)).obj A ⟶ (res F (g.trans k)).obj B :=
  eqToHom (successive F h g A).symm ≫ (res F g).map f ≫ eqToHom (successive F k g B)

end SHIGURE.Inclusion
