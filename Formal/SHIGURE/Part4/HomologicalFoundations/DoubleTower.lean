import Mathlib.Algebra.Category.CommAlgCat.Basic

/-! # Towers of algebras over k with fixed augmentation target A (C.1)

## Implementation notes

A tower represents an arrow in the slice of k-algebras over A. We store
P → Q and Q → A, so that the augmentation P → A is their composite
by definition. In the two simplicial directions both levels can move
while the coefficient algebra A stays fixed. Using `Arrow (Over A)`
directly would give a separate augmentation for P and a commutativity
proof. Here the composite supplies the scalar action on A for the lower
forms directly, and `Hom.square` and `Hom.over` imply its compatibility
with both level maps in `over_left`.
-/

namespace SHIGURE.Transitivity
open CategoryTheory
universe u
variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

/-- The two polynomial stages are viewed over k with a composite map to A.
The intermediate stage need not itself surject onto A. -/
structure Tower where
  /-- The algebra resolving the intermediate ring. -/
  P : CommAlgCat.{u} k
  /-- The algebra resolving A over P. -/
  Q : CommAlgCat.{u} k
  /-- The structure map of the second stage. -/
  base : P →ₐ[k] Q
  /-- The augmentation of the second stage. -/
  aug : Q →ₐ[k] A

namespace Tower
variable {A}

/-- Maps of both levels commute with the base map and preserve the augmentation. -/
@[ext]
structure Hom (T U : Tower A) where
  /-- Action on the first level. -/
  left : T.P →ₐ[k] U.P
  /-- Action on the second level. -/
  right : T.Q →ₐ[k] U.Q
  /-- Compatibility with the intermediate map. -/
  square : ∀ x, right (T.base x) = U.base (left x)
  /-- Compatibility with the fixed target. -/
  over : ∀ y, U.aug (right y) = T.aug y

/-- Identity and composition are computed on each of the two algebras. -/
instance towerCategory : Category (Tower A) where
  Hom := Hom
  id _ := ⟨AlgHom.id _ _, AlgHom.id _ _, fun _ => rfl, fun _ => rfl⟩
  comp f g := ⟨g.left.comp f.left, g.right.comp f.right,
    fun x => (congrArg g.right (f.square x)).trans (g.square _),
    fun y => (g.over _).trans (f.over y)⟩
  id_comp _ := by rfl
  comp_id _ := by rfl
  assoc _ _ _ := by rfl

/-- Both level maps respect the augmentation on the first algebra. -/
theorem over_left {T U : Tower A} (f : T ⟶ U) (x : T.P) :
    U.aug (U.base (f.left x)) = T.aug (T.base x) := by
  rw [← f.square, f.over]

end Tower
end SHIGURE.Transitivity
