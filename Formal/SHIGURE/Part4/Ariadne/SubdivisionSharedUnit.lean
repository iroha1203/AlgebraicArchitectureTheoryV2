import Formal.SHIGURE.Part4.Ariadne.SubdivisionSharedRead

/-! # Shared components of the unit and counit in Theorem 11.12 -/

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

universe l o
variable {U : Type l} {N : Type o} (a : U → Rest e) (b : N → V)

/-- In the shared groupoid the identity label determines the
transport along any given equality of endpoints. -/
private theorem shared_id {W : Type l} {G : Type o} [Group G]
    {A B : Expose.Reading W G} (f : A ⟶ B) (w : A = B) (hf : Expose.label f = 1) :
    f = eqToHom w := hf.trans (Expose.transport w).symm

/-- Equality transport for the shared objects carries no extra
automorphism. The inverse restoring arrow has exactly this image. -/
theorem shared_unit (A : Repair (F.frame H) (layout e L) (scope e L h S)) :
    (F.sharedRead L h S H a b).map
      ((F.restore L h S H).symm.hom.app A) =
      eqToHom ((CategoryTheory.Functor.congr_obj (F.insertZero_shared L h S H a b)
        ((F.shrink L h S H).obj A)).trans
          (CategoryTheory.Functor.congr_obj (F.shrink_shared L h S H a b) A)).symm := by
  apply shared_id
  exact funext fun n => F.restore_inv_old L h S H A (b n)

/-- On the old side, the strict recovery equality contributes only
the identity on each shared vertex. -/
theorem shared_counit (A : Repair H L S) :
    (Expose.read (fun u => (a u).val) b H L S).map
      ((eqToIso (F.insertZero_shrink L h S H)).hom.app A) =
      eqToHom ((CategoryTheory.Functor.congr_obj (F.shrink_shared L h S H a b)
        ((F.insertZero L h S H).obj A)).trans
          (CategoryTheory.Functor.congr_obj (F.insertZero_shared L h S H a b) A)) := by
  rw [eqToIso.hom, eqToHom_app]
  rw [eqToHom_map]

end Factor

end SHIGURE.Ariadne.Subdivision
