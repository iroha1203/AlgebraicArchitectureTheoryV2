import Formal.SHIGURE.Part4.Ariadne.AffineTowerKernel

/-! # Original affine operations and core reselections in Theorem 11.13

## Implementation notes

The original and reference operations need not have the same
linear part. Take their ratio in the full upper fiber, obtaining
the core by projection. No choice of lift beyond the given
reference edge is needed.
-/

noncomputable section
namespace SHIGURE.Ariadne.AffineTower
open CategoryTheory
universe u v w t r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
variable {V : Type w} [Quiver.{t} V] (L R : Edge V → (A ≃ᵃ[k] A))

/-- Theorem 11.13. Use the original affine maps on every named
edge and the ratio of the two operations as the chosen lift. -/
def selection : Selection (linear k A) (terminal k A) (fun _ : V => point k A) where
  original a := L a
  strong a := Strong.iso _ (upper (L a)).val
  projected a := Strong.iso _ ((linear k A).mapIso (upper (L a)).val)
  core a := projection _ _ _ (upper (R a * (L a)⁻¹))
  lift a := upper (R a * (L a)⁻¹)
  over _ := rfl
  comm _ := comm k A

/-- The initially supplied operation has been kept. -/
theorem original (a : Edge V) : (selection L R).original a = L a := rfl

/-- The upper reference lift is precisely the stated ratio. -/
theorem lift (a : Edge V) : arrow ((selection L R).lift a) = R a * (L a)⁻¹ := rfl

/-- The core is the corresponding ratio of the two linear parts. -/
theorem core (a : Edge V) :
    arrow ((selection L R).core a) = (R a).linear * (L a).linear⁻¹ := rfl

/-- The reference edge recovered after reselection is the input map. -/
theorem base (a : Edge V) : (selection L R).base a = R a := by
  change (R a * (L a)⁻¹) * L a = R a
  exact inv_mul_cancel_right _ _

end SHIGURE.Ariadne.AffineTower
