import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCoefficientBase

/-! # Acting on equality of prescribed values

## Implementation notes

Extend the canonical action on pulled sections to an arbitrary
arrow of the category of elements before choosing any matrix groups.
-/

universe u v w a b
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open CategoryTheory

variable {C : Type u} [Category.{v} C] (F : C ⥤ Type w)
    (D : F.Elements → Cat.{a,b})
    (M : ∀ {X Y : C} (f : X ⟶ Y) (d : F.obj X),
      D (F.elementsMk X d) ⥤ D (F.elementsMk Y (F.map f d)))

/-- Theorem 8.6 supplies an action for the pulled values of
Definition 8.5. An arrow identifies them with its chosen target. -/
def extendCoefficientAction {A B : F.Elements} (f : A ⟶ B) : D A ⥤ D B := by
  rcases B with ⟨Y, d⟩
  rcases f with ⟨g, h⟩
  change A.1 ⟶ Y at g
  change F.map g A.2 = d at h
  subst d
  exact M g A.2

/-- On the canonical change of Definition 8.5, the action is
literally the given choice of coefficient functor. -/
theorem extendCoefficientAction_map {X Y : C} (f : X ⟶ Y) (d : F.obj X) :
    extendCoefficientAction F D M (A := F.elementsMk X d) (B := F.elementsMk Y (F.map f d))
      ⟨f, rfl⟩ = M f d := rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
