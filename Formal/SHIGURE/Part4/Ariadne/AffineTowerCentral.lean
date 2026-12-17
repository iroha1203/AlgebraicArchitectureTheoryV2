import Formal.SHIGURE.Part4.Ariadne.AffineTowerKernel

/-! # Conjugation and the centralizer of the affine kernel in Theorem 11.13

The transport formula and centralizer criterion use the action on every vector,
so they also apply before choosing a finite basis. The categorical
criterion uses the same order of composition as Setting 11.1.
-/

noncomputable section
namespace SHIGURE.Ariadne.AffineTower
open CategoryTheory
universe u v w t r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]

/-- The intertwining equation of Theorem 11.13 gives the translation
after an arbitrary invertible affine operation in (11.1). -/
theorem move (g : A ≃ᵃ[k] A) (a : A) :
    g * shift k a = shift k (g.linear a) * g := by
  apply AffineEquiv.ext
  intro x
  exact g.map_vadd x a

/-- Theorem 11.13. Conjugation acts on the kernel by the linear part,
independently of the image of the origin. -/
theorem conjugate_shift (g : A ≃ᵃ[k] A) (a : A) :
    g * shift k a * g⁻¹ = shift k (g.linear a) := by
  rw [move, mul_inv_cancel_right]

/-- Theorem 11.13. Evaluating commutation at the origin detects every
vector moved by the linear part of a proposed comparison. -/
theorem centralizes_iff (g : A ≃ᵃ[k] A) :
    (∀ a : A, g * shift k a = shift k a * g) ↔ g.linear = 1 := by
  constructor
  · intro h
    apply LinearEquiv.ext
    intro a
    have ha := congrArg (fun f : A ≃ᵃ[k] A => f 0) (h a)
    change g (a + 0) = a + g 0 at ha
    rw [add_zero, evaluate g a] at ha
    exact add_right_cancel ha
  · intro h a
    have ha : g.linear a = a := congrArg (fun M : A ≃ₗ[k] A => M a) h
    rw [move, ha]

/-- Theorem 11.13. An arbitrary upper vertical comparison satisfies
the centralization condition of Setting 11.1 on the entire first
vertical group exactly when its arrow is a translation. -/
theorem centralizes_kernel_iff (g : Vertical (linear k A ⋙ terminal k A) (point k A)) :
    (∀ a : Vertical (linear k A) (point k A), arrow a ≫ arrow g = arrow g ≫ arrow a) ↔
      ∃ x : A, arrow g = shift k x := by
  let f : A ≃ᵃ[k] A := arrow g
  constructor
  · intro h
    have hf := (centralizes_iff f).mp (fun a => h (translate k a))
    exact ⟨f 0, (linear_one f).mp hf⟩
  · rintro ⟨x, hx⟩ a
    have hf : f = shift k x := hx
    have hl : f.linear = 1 := by rw [hf, shift_linear]
    rw [← translate_vector a]
    exact (centralizes_iff f).mpr hl (vector a)

end SHIGURE.Ariadne.AffineTower
