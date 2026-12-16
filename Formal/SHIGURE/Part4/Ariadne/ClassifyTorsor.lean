import Formal.SHIGURE.Part4.Ariadne.ClassifyComponents
import Mathlib.Algebra.AddTorsor.Defs

/-! # The torsor of repair components in (11.5)

## Implementation notes

Invert the bijection of differences from the component being acted
upon. The proof of nonemptiness is needed only for the torsor
structure itself. Translation can be evaluated by adding any
representative cocycle to any representative repair.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}
variable {R : Selection p q X} {L : Layout K} {S T : Set L.Candidate} {H : Frame K R}

namespace Components

/-- Translate a component by a class in degree one. -/
def shift (k : L.H1 S H) (a : Components H L S) : Components H L S :=
  (Equiv.ofBijective _ (diff_bijective a)).symm k

/-- Translation adds exactly the requested class. -/
theorem diff_shift (k : L.H1 S H) (a : Components H L S) : diff (shift k a) a = k :=
  (Equiv.ofBijective _ (diff_bijective a)).apply_symm_apply k

/-- Translation by the difference recovers the other component. -/
theorem shift_diff (a b : Components H L S) : shift (diff a b) b = a :=
  (Equiv.ofBijective _ (diff_bijective b)).symm_apply_apply a

/-- The action is addition of a representative to the edge correction. -/
theorem shift_component (z : L.Z1 R S) (A : Repair H L S) :
    shift (L.class1 S H z) A.component = (A.addCycle z).component := by
  apply (diff_bijective A.component).injective
  change diff _ _ = diff _ _
  rw [diff_shift, diff_component, Repair.gap, A.difference_addCycle]

/-- The canonical simply transitive action of degree one in (11.5). -/
def torsor (hne : Nonempty (Repair H L S)) : AddTorsor (L.H1 S H) (Components H L S) where
  nonempty := hne.map Repair.component
  vadd := shift
  vsub := diff
  zero_vadd a := (diff_zero_iff _ _).mp (diff_shift 0 a)
  add_vadd k l a := by
    apply (diff_bijective a).injective
    change diff (shift (k + l) a) a = diff (shift k (shift l a)) a
    rw [diff_shift, ← diff_add _ (shift l a) a, diff_shift, diff_shift]
  vsub_vadd' := shift_diff
  vadd_vsub' := diff_shift

end Components
end SHIGURE.Ariadne
