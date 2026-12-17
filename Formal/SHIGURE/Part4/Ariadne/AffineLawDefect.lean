import Formal.SHIGURE.Part4.Ariadne.AffineLawFrame

/-! # Reading the actual comparison in (11.11) -/

noncomputable section
namespace SHIGURE.Ariadne.AffineTower
open CategoryTheory
universe u v w t r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
variable {V : Type w} [Quiver.{t} V] (L R : Edge V → (A ≃ᵃ[k] A))
variable {x y z : V}
variable (K : Cells.{w,t,r,s} V) (c : K.F → A)
  (align : ∀ f, (word R (K.left f)).linear = (word R (K.right f)).linear)

/-- Theorem 11.13, first identity of (11.11). Evaluating the
unique comparison at zero gives its vector with the indicated sign. -/
theorem delta (f : K.F) :
    label L R (K.tgt f) ((frame L R K c align).delta f) =
      c f + word R (K.left f) 0 - word R (K.right f) 0 := by
  have h := (frame L R K c align).delta_spec f
  rw [reference_path, reference_path, compare, action] at h
  have t := congrArg (fun g : A ≃ᵃ[k] A => g 0)
    (show shift k (c f) * word R (K.left f) =
      shift k (label L R (K.tgt f) ((frame L R K c align).delta f)) *
        word R (K.right f) from h)
  exact eq_sub_iff_add_eq.mpr t.symm

end SHIGURE.Ariadne.AffineTower
