import Formal.SHIGURE.Part4.Ariadne.ActiveData

/-! # The category of models for the primitive actions of Proposition 11.5a

## Implementation notes

Morphisms have a function at each active sort. Since both models
use the very same external groups, preserving the action with the
original parameter expresses the identity on the external sorts.
No invertibility or choice of origin is required of these functions.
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


namespace Active

/-- Maps of the active carriers preserving every primitive operation. -/
structure Hom (M N : Active H) where
  /-- The components on the active sorts. -/
  app : ∀ v, M.carrier v → N.carrier v
  /-- The same external element acts on both sides. -/
  equivariant : ∀ v g b, app v ((M.action v).vadd g b) = (N.action v).vadd g (app v b)
  /-- The square on each named operation commutes. -/
  square : ∀ e b, app e.2.1 (M.op e b) = N.op e (app e.1 b)

/-- Identity functions preserve all the specified operations. -/
def identity (M : Active H) : Hom M M where
  app _ b := b
  equivariant _ _ _ := rfl
  square _ _ := rfl

/-- Composition is pointwise on the active sorts. -/
def compose {M N P : Active H} (f : Hom M N) (g : Hom N P) : Hom M P where
  app v b := g.app v (f.app v b)
  equivariant v a b := by rw [f.equivariant, g.equivariant]
  square e b := by rw [f.square, g.square]

/-- The action models and all their homomorphisms form a category. -/
instance category : Category (Active H) where
  Hom := Hom
  id := identity
  comp := compose
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The active functions detect equality of model homomorphisms. -/
theorem hom_ext {M N : Active H} {f g : M ⟶ N} (h : ∀ v b, f.app v b = g.app v b) : f = g := by
  have e : f.app = g.app := funext fun v => funext (h v)
  cases f
  cases g
  cases e
  rfl

end Active
end SHIGURE.Ariadne
