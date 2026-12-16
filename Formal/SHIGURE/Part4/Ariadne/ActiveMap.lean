import Formal.SHIGURE.Part4.Ariadne.ActiveCategory

/-! # Primitive comparisons between regular action data in Proposition 11.5a

## Implementation notes

A comparison preserves the named maps and additions by external elements.
We work before the face and edge tests, so this description is also valid
for failed data. The theorem on translation is a consequence of action
preservation alone. The equivalence in the next module specializes these raw maps
to all morphisms of models once the tests are passed.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r a
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}
variable {R : Selection p q X} {H : Frame K R}


/-- A comparison of regular data given by its actual functions. -/
structure RegularMap (R : Selection p q X) (op op' : ActiveOps R.A) where
  /-- No affine formula is postulated. -/
  app : ∀ x, R.A x → R.A x
  /-- Equivariance at each vertex. -/
  equivariant : ∀ x g b, app x (g + b) = g + app x b
  /-- The square on each named edge. -/
  square : ∀ (e : Edge V) b, app e.2.1 (op e b) = op' e (app e.1 b)

namespace RegularMap
variable {op op' : ActiveOps R.A}

/-- Read the translation parameters at the origins. -/
def offset (f : RegularMap R op op') : R.C0 := fun x => f.app x 0

/-- Each component is necessarily a translation. -/
theorem translation (f : RegularMap R op op') (x : V) (b : R.A x) :
    f.app x b = b + f.offset x :=
  (congrArg (f.app x) (add_zero b).symm).trans (f.equivariant x b 0)

/-- The parameters are unique at all vertices, including isolated ones. -/
theorem offset_injective : Function.Injective (offset (R := R) (op := op) (op' := op')) := by
  intro f g h
  have e : f.app = g.app := by
    funext x b
    rw [f.translation, g.translation, h]
  cases f
  cases g
  cases e
  rfl

/-- All primitive comparisons are bijective at every vertex. -/
theorem bijective (f : RegularMap R op op') (x : V) : Function.Bijective (f.app x) := by
  constructor
  · intro a b h
    rw [f.translation, f.translation] at h
    exact add_right_cancel h
  · intro b
    exact ⟨b - f.offset x, (f.translation _ _).trans (sub_add_cancel _ _)⟩

/-- The inverse functions preserve both the external group and the named edges. -/
def reverse (f : RegularMap R op op') : RegularMap R op' op where
  app x b := b - f.offset x
  equivariant _ _ _ := add_sub_assoc _ _ _
  square e b := by
    apply (f.bijective e.2.1).injective
    rw [f.square, f.translation, sub_add_cancel, f.translation, sub_add_cancel]

end RegularMap
end SHIGURE.Ariadne
