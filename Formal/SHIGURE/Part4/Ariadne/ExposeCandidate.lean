import Formal.SHIGURE.Part4.Ariadne.ExposeRead
import Formal.SHIGURE.Part4.Ariadne.ExposeStrict

/-! # The candidate readings of the actual repair comparison in Theorem 11.9 -/

noncomputable section
namespace SHIGURE.Ariadne.Expose
open Rename Relabel
open CategoryTheory
universe u v w t i j m n r s u' v' r' s' l o h z
variable {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
variable {V : Type u} [Quiver.{v} V] {W : Type u'} [Quiver.{v'} W]
  {X : V → E} {Y : W → E} {x y : V} {x' y' : W}
  {K : Cells.{u,v,r,s} V} {K' : Cells.{u',v',r',s'} W}
  {R : Selection p q X} {T : Selection p q Y} {H : Frame K R} {H' : Frame K' T}
  {C : Comparison H H'} {L : Layout K} {M : Layout K'}
variable {U : Type l} {N : Type o} (a : U → Edge V) (b : N → V)
variable (D : Marking C L M) (S : Set L.Candidate)

/-- Read the correction at each candidate by its original name. -/
def value (H : Frame K R) (L : Layout K) (S : Set L.Candidate) (d : L.Candidate)
    (A : Repair H L S) : R.A d.val.2.1 := A.coord d.val

/-- Read the renamed correction under the same name, identifying
the two kernel groups via the given object isomorphism. -/
def imageValue (d : L.Candidate) (A : Repair H' M (scope D S)) : R.A d.val.2.1 :=
  (Conjugate.kernel R T (C.j d.val.2.1)).symm (A.coord (names D d).val)

/-- Theorem 11.9. Identified candidate values are preserved exactly. -/
theorem forward_value (d : L.Candidate) (A : Repair H L S) :
    imageValue D S d ((forward D S).obj A) = value H L S d A := by
  rw [imageValue, candidate, AddEquiv.symm_apply_apply]
  rfl

/-- Theorem 11.9. Reading after the actual inverse functor
restores the value in the same coordinates. -/
theorem backward_value (d : L.Candidate) (A : Repair H' M (scope D S)) :
    value H L S d ((backward D S).obj A) = imageValue D S d A :=
  inverse_values _ _ (backward_forward D S) _ _ (forward_value D S) d A

/-- The strict pullback permission condition on the target side
is precisely vanishing at each corresponding forbidden name. -/
theorem allowed_image (P : Set L.Candidate) (A : Repair H' M (scope D S)) :
    A ∈ StrictPair.allowed (imageValue D S) P ↔
      ∀ d : M.Candidate, d ∉ scope D P → A.coord d.val = 0 := by
  rw [← (names D).forall_congr_right]
  apply forall_congr'
  intro d
  rw [mem_scope]
  exact imp_congr_right fun _ => map_eq_zero_iff _ (Conjugate.kernel R T (C.j d.val.2.1)).symm.injective

end SHIGURE.Ariadne.Expose
