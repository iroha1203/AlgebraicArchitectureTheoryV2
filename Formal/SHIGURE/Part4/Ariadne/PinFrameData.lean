import Formal.SHIGURE.Part4.Ariadne.PinShapeLayout
import Formal.SHIGURE.Part4.Ariadne.AffineLawDefect

/-! # The original and reference operations of Proposition 11.10 -/

noncomputable section
namespace SHIGURE.Ariadne.Pin
open Quiver AffineTower
universe u v w t r s i j
variable {V : Type u} [Quiver.{v} V]
variable {K : Cells.{u,v,r,s} V} (D : Layout K)
variable {k : Type w} [Field k] {A : Type t} [AddCommGroup A] [Module k A]
  (L R : Edge V → (A ≃ᵃ[k] A)) (c : K.F → A) (v : Edge V → A)
  (align : ∀ f, (word R (K.left f)).linear = (word R (K.right f)).linear)
variable {x y : V}

/-- Evaluate old edges and their copies independently. -/
def duplicate {B : Type*} (p : Edge V → B) (q : Free D → B) (a : Edge (Node D)) : B :=
  Sum.elim p q (names D a)

/-- Keep the original operation even on a fresh name. -/
def source : Edge (Node D) → (A ≃ᵃ[k] A) := duplicate D L (fun e => L e.val)

/-- Translate only the reference of the new parallel edge.
The variable is a vector family before any face tests. -/
def reference : Edge (Node D) → (A ≃ᵃ[k] A) :=
  duplicate D R (fun e => shift k (v e.val) * R e.val)

/-- New comparisons are identities. -/
def compareAt : (shape D).F → A := Sum.elim c (fun _ => 0)

/-- The old original operations are unchanged. -/
theorem source_old (a : Edge V) : source D L (old D a) = L a := rfl

/-- The identification of original operations on parallel names. -/
theorem source_copy (a : Free D) : source D L (copy D a) = L a.val := rfl

/-- The old reference operations are unchanged. -/
theorem reference_old (a : Edge V) : reference D R v (old D a) = R a := rfl

/-- Formula for the newly prescribed reference. -/
theorem reference_copy (a : Free D) :
    reference D R v (copy D a) = shift k (v a.val) * R a.val := rfl

/-- Proposition 11.10. The core of every new edge is the old core. -/
theorem core_copy (a : Free D) :
    (selection (source D L) (reference D R v)).core (copy D a) =
      (selection L R).core a.val := by
  apply arrow_injective
  rw [core, core, reference_copy, source_copy]
  rw [show (shift k (v a.val) * R a.val).linear =
    (shift k (v a.val)).linear * (R a.val).linear from
      map_mul AffineEquiv.linearHom _ _, shift_linear, one_mul]

/-- Proposition 11.10. The actual upper lift is the product
of the translation with the original core reselection. -/
theorem lift_copy (a : Free D) :
    (selection (source D L) (reference D R v)).lift (copy D a) =
      upper (shift k (v a.val)) * (selection L R).lift a.val := by
  apply arrow_injective
  rw [arrow_mul, arrow_upper, lift, lift, reference_copy, source_copy]
  exact mul_assoc (shift k (v a.val)) (R a.val) (L a.val)⁻¹

end SHIGURE.Ariadne.Pin
