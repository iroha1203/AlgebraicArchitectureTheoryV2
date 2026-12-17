import Formal.SHIGURE.Part4.Ariadne.AffineLawFrame
import Formal.SHIGURE.Part4.Ariadne.RepairRecovery

/-! # Evaluating and recovering affine edge corrections in Theorem 11.13 -/

noncomputable section
namespace SHIGURE.Ariadne.AffineTower
open CategoryTheory
universe u v w t r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
variable {V : Type w} [Quiver.{t} V] (L R : Edge V → (A ≃ᵃ[k] A))

/-- The second identity of (11.11) holds for every edge cochain,
even before imposing the face laws and scope restrictions. -/
theorem adjusted_apply (h : (selection L R).C1) (e : Edge V) (x : A) :
    (show A ≃ᵃ[k] A from (selection L R).adjusted h e) x =
      (R e).linear x + R e 0 + label L R e.2.1 (h e) := by
  change (show A ≃ᵃ[k] A from (selection L R).base e ≫ (selection L R).act (h e)) x = _
  rw [base, action]
  change label L R e.2.1 (h e) + R e x = _
  rw [add_comm, evaluate (R e) x]

variable (K : Cells.{w,t,r,s} V) (c : K.F → A)
  (align : ∀ f, (word R (K.left f)).linear = (word R (K.right f)).linear)
variable {D : Layout K} {S : Set D.Candidate} (a : Repair (frame L R K c align) D S)

/-- Theorem 11.13. The coordinates extracted from the lifts of a
repair in Definition 11.4 recover its actual operations by (11.11). -/
theorem repair_apply (e : Edge V) (x : A) :
    (show A ≃ᵃ[k] A from a.op e) x =
      (R e).linear x + R e 0 + label L R e.2.1 (a.coord e) := by
  rw [← a.adjusted_coord]
  exact adjusted_apply L R a.coord e x

/-- The inverse of (11.11) on each edge of a repair uses only
the values at zero of the repaired and reference operations. -/
theorem repair_coord (e : Edge V) :
    label L R e.2.1 (a.coord e) = (show A ≃ᵃ[k] A from a.op e) 0 - R e 0 := by
  rw [eq_sub_iff_add_eq, repair_apply, map_zero (R e).linear, zero_add, add_comm]

end SHIGURE.Ariadne.AffineTower
