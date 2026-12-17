import Formal.SHIGURE.Part4.Ariadne.PinFrameData

/-! # Reading the inherited paths in Proposition 11.10 -/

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

/-- Evaluate any primitive operation on the inherited path.
Only the values on old edge names matter. -/
theorem word_embed (M : Edge (Node D) → (A ≃ᵃ[k] A))
    (h : ∀ e, M (old D e) = R e) (p : Path x y) :
    word M ((embed D).path p) = word R p := by
  induction p with
  | nil => rfl
  | @cons y z p e ih =>
    change M (old D ⟨y, z, e⟩) * word M ((embed D).path p) =
      R ⟨y, z, e⟩ * word R p
    rw [h, ih]

/-- The reference word is preserved on both sides of old faces
and on the contexts of every old step. -/
theorem word_reference (p : Path x y) :
    word (reference D R v) ((embed D).path p) = word R p :=
  word_embed D R _ (reference_old D R v) p

/-- The comparison face is oriented from the old edge to its copy. -/
theorem word_left (e : Free D) :
    word (reference D R v) ((shape D).left (Sum.inr e)) = R e.val :=
  mul_one (R e.val)

/-- The right side carries exactly the prescribed translation. -/
theorem word_right (e : Free D) :
    word (reference D R v) ((shape D).right (Sum.inr e)) =
      shift k (v e.val) * R e.val :=
  mul_one (shift k (v e.val) * R e.val)

include align in
/-- All new and old face cores match. -/
theorem aligned :
    ∀ f, (word (reference D R v) ((shape D).left f)).linear =
      (word (reference D R v) ((shape D).right f)).linear := by
  rintro (f | e)
  · change (word (reference D R v) ((embed D).path (K.left f))).linear =
      (word (reference D R v) ((embed D).path (K.right f))).linear
    rw [word_reference, word_reference, align f]
  · rw [word_left, word_right]
    change _ = (shift k (v e.val)).linear * (R e.val).linear
    rw [shift_linear, one_mul]

end SHIGURE.Ariadne.Pin
