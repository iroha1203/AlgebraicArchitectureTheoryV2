import Formal.SHIGURE.Part4.Ariadne.MovedVertical

/-! # Exactly the vertical Chapter 8 comparisons in Proposition 11.5a -/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}
variable {R : Selection p q X} {L : Layout K} {S T : Set L.Candidate} {H : Frame K R}


namespace Moved
open CategoryTheory.Limits
variable {A B : Moved H L S}

/-- Recover the original repair comparison from the natural isomorphism
after transporting it back to strict coordinates. -/
def recoverBeta (h : L.P.Fixed H) (f : A.completion h ⟶ B.completion h)
    (v : ∀ x, p.map (f.fst.iso.hom.app (Shape.vertex K x)) = 𝟙 (p.obj (X x))) :
    A.original ⟶ B.original :=
  let k := (strictIso h f v).reident
  { app := k.app, fixed := k.fixed, square := k.square }

/-- Reading back the recovered comparison gives the full conjugated isomorphism. -/
theorem recoverBeta_iso (h : L.P.Fixed H) (f : A.completion h ⟶ B.completion h)
    (v : ∀ x, p.map (f.fst.iso.hom.app (Shape.vertex K x)) = 𝟙 (p.obj (X x))) :
    (recoverBeta h f v).rigid.iso = A.changeIso ≪≫ f.fst.iso ≪≫ B.changeIso.symm :=
  Iso.ext (Shape.natTrans_ext fun _ => rfl)

/-- The displayed comparison and the recovered reidentification form a commuting pair. -/
def fromCompletion (h : L.P.Fixed H) (f : A.completion h ⟶ B.completion h)
    (v : ∀ x, p.map (f.fst.iso.hom.app (Shape.vertex K x)) = 𝟙 (p.obj (X x))) :
    A ⟶ B where
  beta := recoverBeta h f v
  gamma := f.fst.iso
  square := by rw [recoverBeta_iso, Iso.trans_assoc, Iso.trans_assoc, Iso.symm_self_id,
    Iso.trans_refl]

/-- Every vertical Chapter 8 comparison is realized uniquely between the records. -/
def completionHomEquiv (A B : Moved H L S) (h : L.P.Fixed H) :
    (A ⟶ B) ≃ {f : A.completion h ⟶ B.completion h //
      ∀ x, p.map (f.fst.iso.hom.app (Shape.vertex K x)) = 𝟙 (p.obj (X x))} where
  toFun f := ⟨(completionFunctor H L S h).map f, gamma_vertical f⟩
  invFun f := fromCompletion h f.val f.property
  left_inv _ := MovedHom.ext_gamma rfl
  right_inv _ := Subtype.ext (CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _))

/-- The pair of comparisons can be recovered from the displayed natural isomorphism. -/
theorem completion_faithful (H : Frame K R) (L : Layout K) (S : Set L.Candidate)
    (h : L.P.Fixed H) : (completionFunctor H L S h).Faithful where
  map_injective {A B} _ _ e := (completionHomEquiv A B h).injective (Subtype.ext e)

end Moved
end SHIGURE.Ariadne
