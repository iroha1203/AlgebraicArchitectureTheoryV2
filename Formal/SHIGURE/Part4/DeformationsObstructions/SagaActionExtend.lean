import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.Algebra.AddTorsor.Defs

/-! # From equivariance on generators to equivariance on words in Theorem 12.6 -/

noncomputable section
namespace SHIGURE.Saga

section
variable {S X Y Q : Type*} [AddCommGroup Q] [AddAction (FreeAbelianGroup S) X]
  [AddAction Q Y] (f : FreeAbelianGroup S →+ Q) (β : X → Y)

/-- Induct on actual words. The inverse case uses the generator law at a translated point. -/
theorem word_equivariant
    (generator : ∀ a : S, ∀ x : X,
      β (FreeAbelianGroup.of a +ᵥ x) = f (FreeAbelianGroup.of a) +ᵥ β x)
    (g : FreeAbelianGroup S) : ∀ x : X, β (g +ᵥ x) = f g +ᵥ β x := by
  induction g using FreeAbelianGroup.induction_on with
  | C0 => intro x; rw [map_zero,zero_vadd,zero_vadd]
  | C1 a => exact generator a
  | Cn a ih =>
    intro x
    have h := ih (-FreeAbelianGroup.of a +ᵥ x)
    rw [← add_vadd,add_neg_cancel,zero_vadd] at h
    rw [map_neg,h,← add_vadd,neg_add_cancel,zero_vadd]
  | Cp a b ha hb =>
    intro x
    rw [add_vadd,ha,hb,map_add,add_vadd]

/-- With a free target action every stabilizing word maps to zero. -/
theorem stabilizer_zero
    (equiv : ∀ g : FreeAbelianGroup S, ∀ x : X, β (g +ᵥ x) = f g +ᵥ β x)
    (free : ∀ y : Y, Function.Injective fun a : Q => a +ᵥ y)
    (g : FreeAbelianGroup S) (x : X) (h : g +ᵥ x = x) : f g = 0 := by
  apply free (β x)
  exact (equiv g x).symm.trans ((congrArg β h).trans (zero_vadd _ _).symm)

end

end SHIGURE.Saga
