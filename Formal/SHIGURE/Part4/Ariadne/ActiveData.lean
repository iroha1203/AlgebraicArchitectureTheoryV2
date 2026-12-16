import Formal.SHIGURE.Part4.Ariadne.AdjustmentFace
import Mathlib.Algebra.Group.Action.Defs

/-! # Primitive action data of Proposition 11.5a

## Implementation notes

The external groups and their transports are parameters of the theory.
Only active sorts vary. With these parameters fixed, an action is a mathlib
additive action, including on the empty type. Keep the operations available
before imposing equivariance or face Laws so failures can be tested.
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


/-- One operation for each named edge, without a Law or preservation test. -/
abbrev ActiveOps (Y : V → Type a) := ∀ e : Edge V, Y e.1 → Y e.2.1

/-- Evaluate a path by actual operations, starting at the input element. -/
def ActiveOps.run {Y : V → Type a} (op : ActiveOps Y) {x : V} :
    ∀ {y : V}, Path x y → Y x → Y y
  | _, .nil, b => b
  | _, .cons w e, b => op ⟨_, _, e⟩ (run op w b)

/-- Active carriers, external actions and edge operations. -/
structure ActionData (R : Selection p q X) where
  /-- The carriers can be empty. -/
  carrier : V → Type a
  /-- The group is fixed at each vertex. -/
  action : ∀ v, AddAction (R.A v) (carrier v)
  /-- Operations are independent of any cochain presentation. -/
  op : ActiveOps carrier

namespace ActionData
variable (M : ActionData R)

/-- The primitive equivariance test on each named edge. -/
def Equivariant : Prop := ∀ (e : Edge V) (g : R.A e.1) (b : M.carrier e.1),
  M.op e ((M.action e.1).vadd g b) =
    (M.action e.2.1).vadd (R.edgeRho e g) (M.op e b)

/-- The Law on a face uses the actual defect of the reference operations. -/
def Laws (H : Frame K R) : Prop := ∀ (f : K.F) (b : M.carrier (K.src f)),
  (M.action (K.tgt f)).vadd (H.delta f) (ActiveOps.run M.op (K.left f) b) =
    ActiveOps.run M.op (K.right f) b

/-- Raw operations on the regular carriers, with left translation as the action. -/
def regular (op : ActiveOps R.A) : ActionData R where
  carrier := R.A
  action _ := inferInstance
  op := op

end ActionData

/-- A model of the primitive action theory from Proposition 11.5a. -/
structure Active (H : Frame K R) extends ActionData R where
  /-- Each named map intertwines the actions through the specified transport. -/
  equivariant : toActionData.Equivariant
  /-- The designated comparison acts on the value along the left path. -/
  laws : toActionData.Laws H

end SHIGURE.Ariadne
