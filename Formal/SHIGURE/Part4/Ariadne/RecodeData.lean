import Mathlib.CategoryTheory.Functor.Basic

/-! # Comparison through a common groupoid in Theorem 11.7

## Implementation notes

Use strict functor equalities so that consecutive comparisons have
literally the same effect on vertex labels. Distinct covers need not
have their indices in the same universe. Keeping the source and
target categories separate avoids a common universe restriction on
objects that bundling both in a single category would impose.
-/

namespace SHIGURE.Ariadne.Recode
open CategoryTheory

/-- A coordinate system on A with strict recovery on objects and arrows. -/
structure Coding (A X : Type*) [Category A] [Category X] where
  /-- Put the actual operations into the chosen coordinates. -/
  put : A ⥤ X
  /-- Read the actual operations in those coordinates. -/
  get : X ⥤ A
  /-- All operations and comparisons are recovered. -/
  put_get : put ⋙ get = 𝟭 A
  /-- Every coordinate and arrow is recovered. -/
  get_put : get ⋙ put = 𝟭 X

variable {A X Y Z : Type*} [Category A] [Category X] [Category Y] [Category Z]
  (P : Coding A X) (Q : Coding A Y) (R : Coding A Z)

/-- Change representation by reading, then projecting into the new one. -/
def changeTo : X ⥤ Y := P.get ⋙ Q.put

/-- Applying recovery after comparison gives the original recovery functor. -/
theorem restore : changeTo P Q ⋙ Q.get = P.get := by
  change P.get ⋙ (Q.put ⋙ Q.get) = P.get
  rw [Q.put_get]
  rfl

/-- Any two successive changes agree with changing directly. -/
theorem trans : changeTo P Q ⋙ changeTo Q R = changeTo P R := by
  change (changeTo P Q ⋙ Q.get) ⋙ R.put = _
  rw [restore]
  rfl

/-- Reversing a comparison is a strict inverse. -/
theorem cancel : changeTo P Q ⋙ changeTo Q P = 𝟭 _ := (trans P Q P).trans P.get_put

/-- Change of coordinates respects any compatible family of inclusions. -/
theorem natural {A' X' Y' : Type*} [Category A'] [Category X'] [Category Y']
    (P' : Coding A' X') (Q' : Coding A' Y') (i : X ⥤ X') (j : A ⥤ A') (l : Y ⥤ Y')
    (h : i ⋙ P'.get = P.get ⋙ j) (g : j ⋙ Q'.put = Q.put ⋙ l) :
    i ⋙ changeTo P' Q' = changeTo P Q ⋙ l := by
  change (i ⋙ P'.get) ⋙ Q'.put = _
  rw [h]
  change P.get ⋙ (j ⋙ Q'.put) = _
  rw [g]
  rfl

end SHIGURE.Ariadne.Recode
