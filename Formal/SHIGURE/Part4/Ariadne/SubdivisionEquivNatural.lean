import Formal.SHIGURE.Part4.Ariadne.SubdivisionEquivComponent

/-! # The specified equivalence of Theorem 11.12 -/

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

/-- Restoring the first correction is natural because both composites
have the same old components, which determine the new one uniquely. -/
def restore : F.shrink L h S H ⋙ F.insertZero L h S H ≅ 𝟭 _ :=
  NatIso.ofComponents (fun A => asIso (F.restoreAt L h S H A)) (by
    intro A B f
    apply F.old_ext L h S H
    intro x
    rw [Reident.comp_app, Reident.comp_app]
    change (F.restoreAt L h S H B).app (Node.old x) * f.app (Node.old x) =
      f.app (Node.old x) * (F.restoreAt L h S H A).app (Node.old x)
    rw [F.restoreAt_old, F.restoreAt_old, one_mul, mul_one])

/-- The inverse comparison is also the identity on the old vertices. -/
theorem restore_inv_old (A : Repair (F.frame H) (layout e L) (scope e L h S)) (x : V) :
    ((F.restore L h S H).inv.app A).app (Node.old x) = 1 := by
  have he := congrArg (fun f => Reident.app f (Node.old x))
    ((F.restore L h S H).hom_inv_id_app A)
  dsimp only at he
  rw [Reident.comp_app] at he
  change _ * (F.restoreAt L h S H A).app (Node.old x) = 1 at he
  rwa [F.restoreAt_old, mul_one] at he

/-- Use the displayed natural isomorphism itself and equality
transport for the counit. The triangle is checked on every old vertex. -/
def equivalence :
    Repair (F.frame H) (layout e L) (scope e L h S) ≌ Repair H L S where
  functor := F.shrink L h S H
  inverse := F.insertZero L h S H
  unitIso := (F.restore L h S H).symm
  counitIso := eqToIso (F.insertZero_shrink L h S H)
  functor_unitIso_comp A := by
    apply Reident.ext
    intro x
    rw [Reident.comp_app, eqToIso.hom, eqToHom_app, Reident.eqToHom_app, one_mul]
    exact F.restore_inv_old L h S H A x

end Factor

end SHIGURE.Ariadne.Subdivision
