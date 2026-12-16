import Formal.SHIGURE.Part4.Ariadne.ActiveMap
import Formal.SHIGURE.Part4.Ariadne.ActiveInitial

/-! # Invertibility on regular targets in Proposition 11.5a -/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r a
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}
variable {R : Selection p q X} {H : Frame K R}


/-- A regular action model once the two primitive tests have passed. -/
def Active.regular (H : Frame K R) (op : ActiveOps R.A)
    (e : (ActionData.regular (R := R) op).Equivariant)
    (l : (ActionData.regular (R := R) op).Laws H) : Active H :=
  ⟨ActionData.regular op, e, l⟩

namespace RegularMap
variable {op op' : ActiveOps R.A}
  (e : (ActionData.regular (R := R) op).Equivariant)
  (l : (ActionData.regular (R := R) op).Laws H)
  (e' : (ActionData.regular (R := R) op').Equivariant)
  (l' : (ActionData.regular (R := R) op').Laws H)

/-- Every homomorphism between regular models is accounted for by the primitive maps. -/
def homEquiv : RegularMap R op op' ≃ (Active.regular H op e l ⟶ Active.regular H op' e' l') where
  toFun f := ⟨f.app, f.equivariant, f.square⟩
  invFun f := ⟨f.app, f.equivariant, f.square⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The inverse translation is an actual model homomorphism. -/
def modelIso (f : RegularMap R op op') :
    Active.regular H op e l ≅ Active.regular H op' e' l' where
  hom := homEquiv e l e' l' f
  inv := homEquiv e' l' e l f.reverse
  hom_inv_id := by
    apply Active.hom_ext
    intro v b
    change R.A v at b
    change f.app v b - f.offset v = b
    rw [f.translation, add_sub_cancel_right]
  inv_hom_id := by
    apply Active.hom_ext
    intro v b
    change R.A v at b
    change f.app v (b - f.offset v) = b
    rw [f.translation, sub_add_cancel]

/-- Thus the full model-isomorphism type is already recovered. -/
def isoEquiv : RegularMap R op op' ≃ (Active.regular H op e l ≅ Active.regular H op' e' l') where
  toFun := modelIso e l e' l'
  invFun g := (homEquiv e l e' l').symm g.hom
  left_inv _ := rfl
  right_inv _ := Iso.ext rfl

/-- The same comparison automatically preserves the change from the initial model. -/
theorem state_naturality (f : RegularMap R op op') :
    Active.state _ ≫ (modelIso e l e' l' f).hom = Active.state _ :=
  Active.state_comp _

end RegularMap
end SHIGURE.Ariadne
