import Formal.SHIGURE.Part4.DoubleDescent.InclusionRestriction

/-!
# Descent data for a presheaf on a preorder (Definition 10.2)

## Implementation notes

Test an overlap on each common subcontext. Compatibility with further
restriction makes these exactly the isomorphisms induced by their values
on the binary intersections when those exist. This presentation avoids
choosing differently parenthesized triple intersections.
Writing restrictions using the strict presheaf equalities of Chapter 3
gives direct formulas on retained carriers. The comparison in
`InclusionMathlib` sends the same overlap maps and arrows to the descent
category of the associated mathlib pseudofunctor.
-/

noncomputable section
namespace SHIGURE.Inclusion
open CategoryTheory Opposite
universe u v w t
variable {C : Type u} [Preorder C] (F : Cᵒᵖ ⥤ Cat.{v,w}) {I : Type t} (U : I → C)

/-- Local objects and identifications directed from the second patch
to the first, normalized on the diagonal and transitive over triples. -/
structure Data where
  /-- Realization on each patch. -/
  obj (i : I) : Fiber F (U i)
  /-- The isomorphism on each common subcontext. -/
  iso (i j : I) {V : C} (hi : V ≤ U i) (hj : V ≤ U j) :
    (res F hj).obj (obj j) ≅ (res F hi).obj (obj i)
  /-- The same gluing map is used on smaller subcontexts. -/
  restrict (i j : I) {V W : C} (hi : V ≤ U i) (hj : V ≤ U j) (g : W ≤ V) :
    pull F (iso i j hi hj).hom g = (iso i j (g.trans hi) (g.trans hj)).hom
  /-- Diagonal normalization. -/
  unit (i : I) {V : C} (hi : V ≤ U i) : (iso i i hi hi).hom = 𝟙 _
  /-- The triangle of identifications commutes. -/
  cocycle (i j l : I) {V : C} (hi : V ≤ U i) (hj : V ≤ U j) (hl : V ≤ U l) :
    (iso j l hj hl).hom ≫ (iso i j hi hj).hom = (iso i l hi hl).hom

namespace Data
variable {F U} (A B D : Data F U)

/-- Morphisms of descent data in Definition 10.2, with no invertibility condition. -/
structure Hom where
  /-- A structure-preserving map at every patch. -/
  app (i : I) : A.obj i ⟶ B.obj i
  /-- Every overlap square commutes. -/
  comm (i j : I) {V : C} (hi : V ≤ U i) (hj : V ≤ U j) :
    (A.iso i j hi hj).hom ≫ (res F hi).map (app i) =
      (res F hj).map (app j) ≫ (B.iso i j hi hj).hom

/-- The identity acts identically on every local realization. -/
def identity : Hom A A where
  app i := 𝟙 _
  comm _ _ _ _ _ := by simp

variable {A B D}

/-- Composition uses the original local hom sets. -/
def compose (f : Hom A B) (g : Hom B D) : Hom A D where
  app i := f.app i ≫ g.app i
  comm i j _ hi hj := by
    rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, f.comm, Category.assoc,
      g.comm, Category.assoc]

/-- Morphisms are determined by the family of structure-preserving maps. -/
theorem ext {f g : Hom A B} (h : ∀ i, f.app i = g.app i) : f = g := by
  cases f
  cases g
  congr
  exact funext h

/-- The descent category of Definition 10.2. -/
instance category : Category (Data F U) where
  Hom := Hom
  id := identity
  comp := compose
  id_comp _ := ext fun _ => Category.id_comp _
  comp_id _ := ext fun _ => Category.comp_id _
  assoc _ _ _ := ext fun _ => Category.assoc _ _ _

/-- Projection to a local realization and its unrestricted morphisms. -/
def project (i : I) : Data F U ⥤ Fiber F (U i) where
  obj A := A.obj i
  map f := f.app i
  map_id _ := rfl
  map_comp _ _ := rfl

end Data
end SHIGURE.Inclusion
