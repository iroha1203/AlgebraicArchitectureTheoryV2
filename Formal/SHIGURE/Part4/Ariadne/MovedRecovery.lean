import Formal.SHIGURE.Part4.Ariadne.MovedGroupoid

/-! # Both comparisons of the recorded presentation in Proposition 11.5a -/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}
variable {R : Selection p q X} {L : Layout K} {S T : Set L.Candidate} {H : Frame K R}


namespace MovedHom
variable {A B : Moved H L S}

/-- The comparison on displayed diagrams is forced by the reidentification. -/
theorem gamma_eq (f : A ⟶ B) :
    f.gamma = A.changeIso.symm ≪≫ f.beta.rigid.iso ≪≫ B.changeIso := by
  rw [← f.square, Iso.symm_self_id_assoc]

/-- Transport in the other direction recovers the natural isomorphism
of the original diagrams. -/
theorem beta_eq (f : A ⟶ B) :
    f.beta.rigid.iso = A.changeIso ≪≫ f.gamma ≪≫ B.changeIso.symm := by
  rw [← Iso.trans_assoc, f.square, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

/-- The original reidentification is recovered component by component. -/
theorem beta_app (f : A ⟶ B) (x : V) :
    arrow (f.beta.app x) =
      A.changeIso.hom.app (Shape.vertex K x) ≫ f.gamma.hom.app (Shape.vertex K x) ≫
        B.changeIso.inv.app (Shape.vertex K x) :=
  congrArg (fun i => i.hom.app (Shape.vertex K x)) f.beta_eq

/-- The displayed isomorphism determines the whole pair. -/
theorem ext_gamma {f g : A ⟶ B} (e : f.gamma = g.gamma) : f = g := by
  apply MovedHom.ext
  apply Reident.ext
  intro x
  apply arrow_injective
  rw [beta_app, beta_app, e]

/-- Given a reidentification, use conjugation to form the other component. -/
def fromBeta (A B : Moved H L S) (f : A.original ⟶ B.original) : A ⟶ B where
  beta := f
  gamma := A.changeIso.symm ≪≫ f.rigid.iso ≪≫ B.changeIso
  square := Iso.self_symm_id_assoc _ _

/-- No extra choices or restrictions on the reidentification are introduced. -/
def betaEquiv (A B : Moved H L S) : (A ⟶ B) ≃ (A.original ⟶ B.original) where
  toFun f := f.beta
  invFun := fromBeta A B
  left_inv _ := MovedHom.ext rfl
  right_inv _ := rfl

end MovedHom
end SHIGURE.Ariadne
