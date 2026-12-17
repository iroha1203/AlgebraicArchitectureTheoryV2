import Formal.SHIGURE.Part4.Ariadne.AffineBasisTable

/-! # Separating samples in Theorem 11.13 -/

noncomputable section
namespace SHIGURE.Ariadne.AffineTower
universe u v w t r s i
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
variable {ι : Type i} (b : Module.Basis ι k A)

/-- For the same samples of the linear part (the identity),
the value at zero distinguishes every translation from the
identity except for translation by zero. -/
theorem translation_test (a : A) :
    sample b (shift k a) = sample b (1 : A ≃ᵃ[k] A) ↔ a = 0 := by
  constructor
  · intro h
    have e := congrArg Prod.fst h
    change a + 0 = 0 at e
    exact (add_zero _).symm.trans e
  · rintro rfl
    apply congrArg (sample b)
    apply table_injective
    funext x
    exact zero_add x

end SHIGURE.Ariadne.AffineTower
