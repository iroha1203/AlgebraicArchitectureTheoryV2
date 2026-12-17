import Formal.SHIGURE.Part4.Ariadne.PinFramePath

/-! # The actual point environment of Proposition 11.10 -/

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

/-- Use the new affine operations and comparisons directly in
the frame of Theorem 11.13. No law on the chosen vector is
required for constructing the presentation. -/
abbrev environment (align : ∀ f, (word R (K.left f)).linear = (word R (K.right f)).linear) :
    Frame (shape D) (selection (source D L) (reference D R v)) :=
  frame (source D L) (reference D R v) (shape D) (compareAt D c) (aligned D R v align)

/-- On each fresh comparison face the actual defect has the
negative sign, before imposing any correction. -/
theorem new_defect (e : Free D) :
    label (source D L) (reference D R v) ((shape D).tgt (Sum.inr e))
      ((environment D L R c v align).delta (Sum.inr e)) = -v e.val := by
  rw [delta, word_left, word_right]
  change 0 + R e.val 0 - (v e.val + R e.val 0) = -v e.val
  rw [zero_add, sub_add_eq_sub_sub_swap, sub_self, zero_sub]

/-- A fresh comparison detects precisely the vanishing of
the selected value on that edge, over every field. -/
theorem new_zero (e : Free D) :
    (environment D L R c v align).delta (Sum.inr e) = 0 ↔ v e.val = 0 := by
  rw [← (label (source D L) (reference D R v)
    ((shape D).tgt (Sum.inr e))).injective.eq_iff, map_zero, new_defect, neg_eq_zero]

end SHIGURE.Ariadne.Pin
