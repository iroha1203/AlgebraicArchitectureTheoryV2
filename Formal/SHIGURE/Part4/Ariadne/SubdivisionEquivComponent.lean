import Formal.SHIGURE.Part4.Ariadne.SubdivisionEquivFunctors

/-! # The canonical reidentification of Theorem 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {R : Selection p q X} {e : Edge V} {K : Cells.{u,v,s,r} V}
  {x y z : V}

namespace Factor
variable (F : Factor R e) (L : Layout K) (h : e ∈ L.always) (S : Set L.Candidate) (H : Frame K R)

/-- Two reidentifications with fixed endpoints coincide if they
agree at the old vertices, by the hom set comparison. -/
theorem old_ext {A B : Repair (F.frame H) (layout e L) (scope e L h S)} {f g : A ⟶ B}
    (he : ∀ x, f.app (Node.old x) = g.app (Node.old x)) : f = g :=
  (F.oldHom L h S H A B).injective (Reident.ext he)

/-- Lift the identity on the contraction to the specified pair of
expansions, starting at the one with first correction zero. -/
def restoreAt (A : Repair (F.frame H) (layout e L) (scope e L h S)) :
    (F.insertZero L h S H).obj ((F.shrink L h S H).obj A) ⟶ A :=
  (F.oldHom L h S H _ _).symm (eqToHom (congrArg
    (fun G : Repair H L S ⥤ Repair H L S => G.obj ((F.shrink L h S H).obj A))
    (F.insertZero_shrink L h S H)))

/-- The lifted identity fixes every old vertex. -/
theorem restoreAt_old (A : Repair (F.frame H) (layout e L) (scope e L h S)) (x : V) :
    (F.restoreAt L h S H A).app (Node.old x) = 1 := by
  rw [← F.oldHom_app L h S H, restoreAt, Equiv.apply_symm_apply, Reident.eqToHom_app]

/-- At the inserted vertex the component is exactly the first
correction. This recovers the sign of the natural isomorphism. -/
theorem restoreAt_mid (A : Repair (F.frame H) (layout e L) (scope e L h S)) :
    (F.restoreAt L h S H A).vertex Node.mid = A.coord (first e) := by
  rw [F.middle_label L h S H]
  have hv : (F.restoreAt L h S H A).vertex (Node.old e.1) = 0 := by
    unfold Reident.vertex
    rw [F.restoreAt_old]
    rfl
  change A.coord (first e) - ((F.insertZero L h S H).obj
    ((F.shrink L h S H).obj A)).coord (first e) + _ = _
  rw [hv, map_zero, add_zero, (F.insertZero_coord L h S H _).1, sub_zero]

end Factor

end SHIGURE.Ariadne.Subdivision
