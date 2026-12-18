import Mathlib.CategoryTheory.IsomorphismClasses

/-! # What is lost by passing to classes after Theorem 13.3 -/

noncomputable section
namespace SHIGURE.Solutions
universe u v w t r z
open CategoryTheory
variable (C : Type u) [Groupoid.{v} C]

/-- The discrete groupoid of isomorphism classes discards the maps
realizing equality in the quotient. -/
def classes : C ⥤ Discrete (isomorphismClasses.obj (Cat.of C)) where
  obj X := ⟨Quotient.mk (isIsomorphicSetoid C) X⟩
  map f := eqToHom (congrArg Discrete.mk (Quotient.sound
    (show IsIsomorphic _ _ from ⟨asIso f⟩)))

/-- Every loop has the same image as the identity. -/
theorem classes_loop {X : C} (f : X ⟶ X) :
    (classes C).map f = (classes C).map (𝟙 X) := Subsingleton.elim _ _

/-- Even a single nonidentity automorphism rules out recovery by
equivalence with the discrete quotient. -/
theorem not_faithful {X : C} {f : X ⟶ X} (h : f ≠ 𝟙 X) :
    ¬ (classes C).Faithful := by
  intro a
  exact h ((classes C).map_injective (classes_loop C f))

end SHIGURE.Solutions
