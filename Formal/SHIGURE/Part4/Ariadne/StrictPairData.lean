import Formal.SHIGURE.Part3.ConstrainedChanges.CategoricalPullback

/-! # The strict pullback of full groupoids in Theorem 11.9

## Implementation notes

The pair records equality of the shared objects. Its comparison
is forced to be the identity transported along that equality.
Inducing the groupoid along this assignment therefore imposes
exactly the strict square on arrows, without allowing an extra
choice of a matching automorphism.
-/

noncomputable section
namespace SHIGURE.Ariadne.StrictPair
open CategoryTheory Limits
universe u v w t a b c d i j l m
variable {I : Type u} [Groupoid.{v} I] {I' : Type w} [Groupoid.{t} I']
  {B : Type a} [Groupoid.{b} B] {J : Type c} [Groupoid.{d} J]
  {β : I ⥤ B} {β' : I' ⥤ B} {γ : J ⥤ B}
  {P : Set I} {P' : Set I'} {Q : Set J}

/-- Objects of the full groupoid allowed by a scope in Section 11.6.
Candidate names need not be the same on the two sides of a pullback. -/
def allowed {E : Type i} {A : E → Type j} [∀ d, Zero (A d)]
    (z : ∀ d, I → A d) (S : Set E) : Set I :=
  {x | ∀ d, d ∉ S → z d x = 0}

/-- A strictly matching pair of objects in the indicated full subcategories. -/
structure Pair (β : I ⥤ B) (γ : J ⥤ B) (P : Set I) (Q : Set J) where
  /-- Internal object. -/
  left : I
  /-- External object. -/
  right : J
  /-- Internal permissions. -/
  internal : left ∈ P
  /-- External permissions. -/
  external : right ∈ Q
  /-- Both objects have the same shared value. -/
  same : β.obj left = γ.obj right

/-- View the chosen equality as a gluing isomorphism. -/
def view (x : Pair β γ P Q) : CategoricalPullback β γ :=
  ⟨x.left, x.right, eqToIso x.same⟩

/-- Theorem 11.9. Use the arrows of the categorical pullback between
the specified strict pairs, with the groupoid laws inherited. -/
instance pairGroupoid : Groupoid (Pair β γ P Q) :=
  InducedCategory.groupoid _ (view (β := β) (γ := γ) (P := P) (Q := Q))

/-- The internal component of a strict arrow. -/
def left {x y : Pair β γ P Q} (f : x ⟶ y) : x.left ⟶ y.left := f.hom.fst

/-- The external component of a strict arrow. -/
def right {x y : Pair β γ P Q} (f : x ⟶ y) : x.right ⟶ y.right := f.hom.snd

/-- The shared morphisms agree after transporting the endpoints. -/
theorem square {x y : Pair β γ P Q} (f : x ⟶ y) :
    β.map (left f) ≫ eqToHom y.same = eqToHom x.same ≫ γ.map (right f) := f.hom.w

end SHIGURE.Ariadne.StrictPair
